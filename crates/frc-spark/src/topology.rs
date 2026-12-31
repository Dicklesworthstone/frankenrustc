//! Which cores there are, and where a worker runs (plan §6.11).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::thread::available_parallelism;

/// A physical core.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Core {
    /// The CPU to pin to: the first hardware thread of the core. `None` if the system does not say, or cannot pin.
    pub cpu: Option<u32>,
    /// Cores with the same number share an L3 cache.
    pub domain: u32,
}

/// The physical cores that this process may use, those with a common L3 cache next to each other.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Topology {
    /// The cores.
    pub cores: Vec<Core>,
}

impl Topology {
    /// Asks the system. The result has at least one core.
    pub fn detect() -> Self {
        let known = if cfg!(target_os = "linux") {
            Topology::read(Path::new("/sys/devices/system/cpu"), &allowed_cpus())
        } else {
            Topology { cores: Vec::new() }
        };
        if !known.cores.is_empty() {
            return known;
        }
        let cores = available_parallelism().map_or(1, |cores| cores.get());
        Topology { cores: vec![Core { cpu: None, domain: 0 }; cores] }
    }

    /// Reads Linux's description of the CPUs in the folder `cpus`. Cores without an allowed CPU are left out, and so are
    /// CPUs that are not described.
    ///
    /// What one CPU says about its core and its cache is not read again for the other CPUs that it names. Every session
    /// waits for this, and a processor with 128 CPUs has 768 such files.
    pub fn read(cpus: &Path, allowed: &[u32]) -> Self {
        // The key puts cores with the same cache together.
        let mut cores = BTreeMap::new();
        let mut has_core = BTreeSet::new();
        let mut domains = BTreeMap::new();
        for &cpu in allowed {
            if has_core.contains(&cpu) {
                continue;
            }
            let folder = cpus.join(format!("cpu{cpu}"));
            let list = |file: &str| {
                let text = fs::read_to_string(folder.join(file)).ok()?;
                parse_cpu_list(text.trim()).filter(|list| !list.is_empty())
            };
            let Some(threads) = list("topology/thread_siblings_list") else { continue };
            let first = threads.iter().copied().find(|thread| allowed.contains(thread)).unwrap_or(cpu);
            has_core.extend(threads);
            let domain = domains.get(&cpu).copied().unwrap_or_else(|| {
                let l3 = (0..10).map(|index| format!("cache/index{index}")).find(|cache| {
                    fs::read_to_string(folder.join(cache).join("level")).is_ok_and(|level| level.trim() == "3")
                });
                let sharing = l3.and_then(|cache| list(&format!("{cache}/shared_cpu_list"))).unwrap_or_default();
                domains.extend(sharing.iter().map(|other| (*other, sharing[0])));
                sharing.first().copied().unwrap_or(0)
            });
            cores.insert((domain, first), Core { cpu: Some(first), domain });
        }
        Topology { cores: cores.into_values().collect() }
    }

    /// The cores for a session: at most `limit`, and no more than the CPU time that a container may use.
    pub fn choose(&self, limit: Option<usize>) -> &[Core] {
        // The standard library reads the affinity mask and the quotas of both cgroup versions.
        let quota = available_parallelism().map_or(usize::MAX, |cores| cores.get());
        let count = self.cores.len().min(quota).min(limit.unwrap_or(usize::MAX));
        &self.cores[..count.clamp(1, frc_unsafe_sync::MAX_WORKERS)]
    }
}

/// Reads a list like `0-3,8,10-11`. Returns `None` if the text is something else.
pub fn parse_cpu_list(text: &str) -> Option<Vec<u32>> {
    let mut cpus = Vec::new();
    for range in text.split(',').filter(|range| !range.is_empty()) {
        let (first, last) = range.split_once('-').unwrap_or((range, range));
        cpus.extend(first.parse::<u32>().ok()?..=last.parse::<u32>().ok()?);
    }
    Some(cpus)
}

/// The CPUs on which Linux may run the calling thread.
fn allowed_cpus() -> Vec<u32> {
    let status = fs::read_to_string("/proc/thread-self/status").unwrap_or_default();
    let list = status.lines().find_map(|line| line.strip_prefix("Cpus_allowed_list:"));
    list.and_then(|list| parse_cpu_list(list.trim())).unwrap_or_default()
}

/// Where a worker asked to run, and what the system made of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Placement {
    /// The kernel confirms that the thread runs on this CPU only.
    Pinned(u32),
    /// The thread asked for a CPU and did not get it.
    Refused {
        /// The CPU it asked for.
        wanted: u32,
        /// The CPUs on which it may run.
        allowed: Vec<u32>,
        /// Why, if the system said so.
        error: Option<String>,
    },
    /// macOS confirms this class for the thread. It decides itself on which core the thread runs.
    Class(u32),
    /// The thread did not ask, or the system offers nothing.
    Anywhere,
}

/// Places the calling thread, the worker with this index, on its core.
pub(crate) fn place(index: usize, core: Core) -> Placement {
    #[cfg(target_os = "linux")]
    if let Some(wanted) = core.cpu {
        let error = frc_unsafe_sys::pin_current_thread(wanted).err().map(|error| error.to_string());
        let allowed = allowed_cpus();
        return if allowed == [wanted] {
            Placement::Pinned(wanted)
        } else {
            Placement::Refused { wanted, allowed, error }
        };
    }
    #[cfg(target_os = "macos")]
    {
        use frc_unsafe_sys::{QualityOfService, fastest_cores, set_quality_of_service};
        // As many workers as there are fast cores ask for the highest class. The first worker, which runs the root of the
        // session, is one of them.
        let fast = fastest_cores().is_none_or(|cores| index < cores);
        let class = if fast { QualityOfService::UserInteractive } else { QualityOfService::UserInitiated };
        if let Ok(granted) = set_quality_of_service(class) {
            return Placement::Class(granted);
        }
    }
    let _ = (index, core);
    Placement::Anywhere
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lists_of_cpus() {
        assert_eq!(parse_cpu_list("0-3,8,10-11"), Some(vec![0, 1, 2, 3, 8, 10, 11]));
        assert_eq!(parse_cpu_list(""), Some(vec![]));
        assert_eq!(parse_cpu_list("0-x"), None);
        assert_eq!(parse_cpu_list("-1"), None);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_refused_request_shows_as_refused() {
        let place = |cpu| std::thread::spawn(move || (allowed_cpus(), place(0, Core { cpu: Some(cpu), domain: 0 })));
        let (before, placement) = place(8000).join().unwrap();
        let Placement::Refused { wanted: 8000, allowed, error: Some(_) } = placement else { panic!("{placement:?}") };
        assert_eq!(allowed, before);
        let (_, placement) = place(before[0]).join().unwrap();
        assert_eq!(placement, Placement::Pinned(before[0]));
    }
}

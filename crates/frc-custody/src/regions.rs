//! What follows from the pairs of regions of which one has to outlive the other.

/// Answers are worked out when somebody asks for them. The numbers of regions are those of [`crate::collect`].
#[derive(Default)]
pub(crate) struct Regions {
    /// A region of the same class with a lower number, or itself.
    parent: Vec<u32>,
    /// Where the regions that each region has to outlive begin in `shorter`. Empty until somebody asks.
    first: Vec<u32>,
    shorter: Vec<u32>,
    seen: Vec<bool>,
    reached: Vec<u32>,
}

impl Regions {
    /// Puts regions into one class if one of them has to outlive the other. The lowest number stands for the class.
    pub fn start(&mut self, count: usize, outlives: &[(u32, u32)]) {
        self.parent.clear();
        self.parent.extend(0..count as u32);
        self.first.clear();
        for &(longer, shorter) in outlives {
            let (one, other) = (self.class(longer), self.class(shorter));
            let (low, high) = (one.min(other), one.max(other));
            self.parent[high as usize] = low;
        }
    }

    #[inline]
    pub fn class(&mut self, mut region: u32) -> u32 {
        loop {
            let parent = self.parent[region as usize];
            if parent == region {
                return region;
            }
            let next = self.parent[parent as usize];
            self.parent[region as usize] = next;
            region = next;
        }
    }

    /// The region itself and all regions that it has to outlive.
    pub fn outlived(&mut self, outlives: &[(u32, u32)], region: u32) -> &[u32] {
        if self.first.is_empty() {
            self.sort(outlives);
        }
        for region in self.reached.drain(..) {
            self.seen[region as usize] = false;
        }
        self.reached.push(region);
        self.seen[region as usize] = true;
        let mut next = 0;
        while let Some(&region) = self.reached.get(next) {
            next += 1;
            let range = self.first[region as usize] as usize..self.first[region as usize + 1] as usize;
            for &shorter in &self.shorter[range] {
                if !std::mem::replace(&mut self.seen[shorter as usize], true) {
                    self.reached.push(shorter);
                }
            }
        }
        &self.reached
    }

    fn sort(&mut self, outlives: &[(u32, u32)]) {
        let count = self.parent.len();
        self.first.resize(count + 1, 0);
        for &(longer, _) in outlives {
            self.first[longer as usize] += 1;
        }
        let mut end = 0;
        for first in &mut self.first {
            end += *first;
            *first = end;
        }
        self.shorter.clear();
        self.shorter.resize(outlives.len(), 0);
        for &(longer, shorter) in outlives {
            let first = &mut self.first[longer as usize];
            *first -= 1;
            self.shorter[*first as usize] = shorter;
        }
        self.reached.clear();
        self.seen.clear();
        self.seen.resize(count, false);
    }
}

#[cfg(test)]
mod tests {
    use super::Regions;

    #[test]
    fn a_class_joins_what_the_direction_keeps_apart() {
        let outlives = [(3, 1), (3, 2), (5, 4)];
        let mut regions = Regions::default();
        regions.start(6, &outlives);
        assert_eq!([0, 1, 1, 1, 4, 4], std::array::from_fn(|n| regions.class(n as u32)));
        let mut reached = |region| {
            let mut found = regions.outlived(&outlives, region).to_vec();
            found.sort_unstable();
            found
        };
        assert_eq!([reached(3), reached(1), reached(5)], [vec![1, 2, 3], vec![1], vec![4, 5]]);
    }
}

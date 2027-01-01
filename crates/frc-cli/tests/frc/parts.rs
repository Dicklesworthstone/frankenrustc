//! Parts of the command that only matter if something goes wrong at the wrong moment.

use crate::place::Place;
use frc_cargo::facts::digest;
use frc_cli::linker::{join, prepare};
use frc_cli::publish::publish;
use frc_cli::record::{Record, contents, look, stamp};
use frc_cli::report::Diagnostic;
use std::collections::BTreeMap;
use std::os::unix::fs::{MetadataExt as _, symlink};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, SystemTime};
use std::{fs, thread};

#[test]
fn a_linker_of_an_old_build_is_waited_for_or_ends() {
    let place = Place::with("linkers", &[]);
    let folder = place.folder.join("linker");
    let old = prepare(&folder).expect("the first build");
    let (first, second) = (join(&old).expect("a linker"), join(&old).expect("another one at the same time"));
    let is_new = AtomicBool::new(false);
    thread::scope(|scope| {
        let next = scope.spawn(|| {
            let build = prepare(&folder).expect("the next build");
            is_new.store(true, Ordering::SeqCst);
            build
        });
        drop(first);
        thread::sleep(Duration::from_millis(50));
        assert!(!is_new.load(Ordering::SeqCst), "the second linker still works");
        drop(second);
        let build = next.join().expect("it ends");
        join(&build).expect("a linker of the next build");
    });

    // One that had the file open before it was removed does not write anything either.
    let old = prepare(&folder).expect("a build");
    let late = fs::File::open(&old).expect("the file");
    late.lock().expect("nobody has it");
    thread::scope(|scope| {
        let linker = scope.spawn(|| join(&old));
        thread::sleep(Duration::from_millis(50));
        fs::remove_file(&old).expect("it is there");
        drop(late);
        linker.join().expect("it ends").expect_err("its build is over");
    });
    join(&old).expect_err("nothing is there");
}

/// What a record rests on in these tests.
const FACTS: &[(&str, &str)] =
    &[("known source.rs", "one"), ("source.rs", "two"), ("result", "made"), ("input/a", "a"), ("package/b", "b")];

/// A record of a unit that started at a moment and read `known source.rs` when it still said "one".
fn record(place: &Place, start: SystemTime) -> Record {
    let (work, known) = (place.work(), digest(b"one"));
    let sources = format!(
        "app.d: known\\ source.rs source.rs\n\nknown\\ source.rs:\nsource.rs:\n\n# env-dep:SET=a\\nb\\\\c\n\
         # env-dep:UNSET\n# checksum:sha256={known} file_len:3 known source.rs\n"
    );
    let mut record =
        Record { inputs: "inputs".into(), id: "7-1".into(), said: "a \"b\"\n\u{e9}\n".into(), ..Record::default() };
    record.add_sources(&sources, &work, start, |_| true).expect("the files are there");
    record.results.push((work.join("result"), stamp(&work.join("result")).expect("a file")));
    record.watch([work.join("input")], start);
    record.package = Some(look(&package(place), Some(start)));
    let diagnostic =
        |can_fix| Diagnostic { level: "warning".into(), text: "\u{1b}[1mwarning\u{1b}[0m".into(), can_fix };
    record.diagnostics = vec![diagnostic(true), diagnostic(false)];
    record
}

/// The files of the package in these tests.
fn package(place: &Place) -> Vec<PathBuf> {
    let files = fs::read_dir(place.work().join("package")).expect("a folder");
    let mut files: Vec<PathBuf> = files.map(|file| file.expect("a file").path()).collect();
    files.sort();
    files
}

fn holds(place: &Place, record: &Record, inputs: &str, variables: &[(&str, &str)]) -> bool {
    let variables: BTreeMap<String, String> =
        variables.iter().map(|(name, value)| ((*name).to_owned(), (*value).to_owned())).collect();
    record.holds(inputs, |name| variables.get(name)) && record.package == Some(look(&package(place), None))
}

/// Long enough for the clock of the file system.
fn wait() {
    thread::sleep(Duration::from_millis(60));
}

const SET: &[(&str, &str)] = &[("SET", "a\nb\\c"), ("OTHER", "1")];

#[test]
fn a_record_holds_until_something_changes() {
    let place = Place::with("record", FACTS);
    for (file, text, is_same) in [
        ("other", "nobody has read this", true),
        ("known source.rs", "one", true),
        ("known source.rs", "eno", false),
        ("source.rs", "two", true),
        ("source.rs", "owt", false),
        ("source.rs", "", false),
        // A result with the same text was still written by somebody else. So were files that scripts read, for Cargo.
        ("result", "made", false),
        ("input/a", "a", false),
        ("input/more", "a", false),
        ("package/b", "b", false),
        ("package/more", "b", false),
    ] {
        FACTS.iter().for_each(|(file, text)| place.write(&format!("work/{file}"), text));
        wait();
        let record = record(&place, SystemTime::now());
        assert!(holds(&place, &record, "inputs", SET), "{file}");
        wait();
        place.write(&format!("work/{file}"), text);
        assert_eq!(holds(&place, &record, "inputs", SET), is_same, "{file} says {text:?}");
    }
    FACTS.iter().for_each(|(file, text)| place.write(&format!("work/{file}"), text));
    wait();
    let record = record(&place, SystemTime::now());
    for (inputs, variables, is_same) in [
        ("inputs", SET, true),
        ("others", SET, false),
        ("inputs", &[("SET", "a")], false),
        ("inputs", &[], false),
        ("inputs", &[SET[0], ("UNSET", "")], false),
    ] {
        assert_eq!(holds(&place, &record, inputs, variables), is_same, "{inputs} {variables:?}");
    }
    for file in ["known source.rs", "source.rs", "result", "input", "package/b"] {
        let (path, aside) = (place.work().join(file), place.folder.join("aside"));
        fs::rename(&path, &aside).expect("it is there");
        assert!(!holds(&place, &record, "inputs", SET), "{file} is gone");
        fs::rename(&aside, &path).expect("nothing is there");
        // The folder around it has another time now, but nobody has asked for that.
        assert!(holds(&place, &record, "inputs", SET), "{file} is back");
    }
    // A script that wants to know about something that is not there runs each time, as with Cargo.
    let mut record = record;
    record.watch([place.work().join("nowhere")], SystemTime::now());
    assert!(!holds(&place, &record, "inputs", SET));
}

/// Nobody can know what a program has read if the file was changed while it ran.
#[test]
fn what_changes_while_it_is_read_is_not_trusted() {
    for (file, is_known) in [("known source.rs", true), ("source.rs", false), ("input/a", false), ("package/b", false)]
    {
        let place = Place::with("while", FACTS);
        wait();
        let start = SystemTime::now();
        let (_, old) = FACTS.iter().find(|(name, _)| *name == file).expect("a fact");
        place.write(&format!("work/{file}"), "another");
        let record = record(&place, start);
        assert!(!holds(&place, &record, "inputs", SET), "{file} was not like this all the time");
        place.write(&format!("work/{file}"), old);
        // rustc says what it has read. Build scripts do not.
        assert_eq!(holds(&place, &record, "inputs", SET), is_known, "{file}");
    }
}

/// A link changes if it leads elsewhere, and if what is at its end changes.
#[test]
fn a_link_looks_like_itself_and_like_its_end() {
    let place = Place::with("links", &[("one", "1"), ("two", "1")]);
    let (link, aside) = (place.work().join("link"), place.work().join("aside"));
    symlink("one", &link).expect("a link");
    let now = || look(std::slice::from_ref(&link), None);
    let first = now();
    assert_eq!(now(), first);
    wait();
    place.write("work/two", "nobody has asked for this one");
    assert_eq!(now(), first);
    place.write("work/one", "2");
    let second = now();
    assert_ne!(second, first, "there is something else at its end");
    fs::rename(place.work().join("one"), &aside).expect("it is there");
    let third = now();
    assert_ne!(third, second, "nothing is at its end");
    assert_eq!(now(), third, "and that is no change each time");
    fs::rename(&aside, place.work().join("one")).expect("nothing is there");
    assert_eq!(now(), second, "it is back");
    // The same file under another name: only the link is new.
    fs::hard_link(place.work().join("one"), place.work().join("other")).expect("another name");
    symlink("other", &aside).expect("a link");
    fs::rename(&aside, &link).expect("the link is there");
    assert_ne!(now(), second, "it leads elsewhere");
}

/// What a build script made is compared with what it made before. A folder behind a link belongs to it.
#[test]
fn a_folder_says_the_same_if_everything_in_it_does() {
    let place = Place::with("contents", &[("out/a", "one"), ("out/in/b", "two"), ("far/c", "three")]);
    let out = place.work().join("out");
    symlink("../far", out.join("link")).expect("a link");
    symlink("nowhere", out.join("nothing")).expect("a link");
    symlink("..", out.join("in/up")).expect("a link");
    let all = || contents(&out, &out, 100);
    let first = all().expect("it is not much");
    for (file, text, is_same) in [("out/a", "one", true), ("far/c", "three", true), ("far/c", "3", false)] {
        place.write(&format!("work/{file}"), text);
        assert_eq!(all().as_ref() == Some(&first), is_same, "{file} says {text:?}");
    }
    place.write("work/far/c", "three");
    assert_eq!(all().as_ref(), Some(&first));
    place.write("work/out/nowhere", "");
    assert_ne!(all().as_ref(), Some(&first), "there is a new file");
    assert_eq!(contents(&out, &out, 10), None, "three files with 11 bytes");
    // It could be anything, and reading it could take for ever.
    symlink("/dev/null", out.join("device")).expect("a link");
    assert_eq!(all(), None);
}

#[test]
fn a_record_is_read_as_it_was_written_or_not_at_all() {
    let place = Place::with("written", FACTS);
    wait();
    let (record, file) = (record(&place, SystemTime::now()), place.folder.join("record.json"));
    record.write(&file).expect("a file");
    assert_eq!(Record::read(&file), Some(record));
    let whole = fs::read(&file).expect("a file");
    for length in 0..whole.len() {
        fs::write(&file, &whole[..length]).expect("a file");
        assert_eq!(Record::read(&file), None, "the first {length} of {} bytes", whole.len());
    }
}

#[test]
fn a_result_gets_its_name_at_once() {
    let place =
        Place::with("publish", &[("one", "1"), ("two", "22"), ("out/.app.frc-new", "left by a build that was killed")]);
    let (one, two, app) = (place.work().join("one"), place.work().join("two"), place.work().join("out/app"));
    let text = || fs::read_to_string(&app).expect("a file");
    assert!(publish(&one, &app).expect("no file is there"));
    assert_eq!(text(), "1");
    assert!(!publish(&one, &app).expect("the same file is there"), "nothing is to be done");
    assert!(publish(&two, &app).expect("an old file is there"));
    assert_eq!((text(), fs::read_to_string(&one).expect("a file")), ("22".into(), "1".into()));
    // A copy with the same text is another file: it could be one that somebody has changed and changed back.
    fs::remove_file(&app).expect("it is there");
    fs::write(&app, "22").expect("a file");
    assert!(publish(&two, &app).expect("another file is there"));
    assert_eq!(fs::metadata(&app).expect("a file").ino(), fs::metadata(&two).expect("a file").ino());
    // Somebody reads all the time, and there is always a whole file.
    let is_over = AtomicBool::new(false);
    thread::scope(|scope| {
        let reader = scope.spawn(|| {
            let mut read = 0;
            while !is_over.load(Ordering::SeqCst) {
                assert!(matches!(text().as_str(), "1" | "22"));
                read += 1;
            }
            read
        });
        for from in [&one, &two].into_iter().cycle().take(200) {
            publish(from, &app).expect("an old file is there");
        }
        is_over.store(true, Ordering::SeqCst);
        assert!(reader.join().expect("always whole") > 0);
    });
    let left: Vec<_> = fs::read_dir(app.parent().expect("a folder")).expect("a folder").flatten().collect();
    assert_eq!(left.len(), 1, "{left:?}");
}

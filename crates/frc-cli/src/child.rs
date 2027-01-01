//! Starts a program, listens to it, and waits until it is gone.

use asupersync::cx::Cx;
use asupersync::io::ext::AsyncBufReadExt;
use asupersync::io::{AsyncRead, AsyncReadExt, BufReader};
use asupersync::process::{self, ExitStatus, Stdio};
use frc_cargo::command::Command;
use frc_cargo::config::Environment;
use std::future::{Future, poll_fn};
use std::io;
use std::pin::pin;
use std::task::Poll;

/// How a program ended, and everything that it printed on its standard output.
#[derive(Debug)]
pub struct Ending {
    pub status: ExitStatus,
    pub output: Vec<u8>,
}

/// Runs a program to its end. `line` gets each line of its standard error output as soon as it is there, without the end of
/// the line. If this is dropped or canceled the program ends at once, and on Linux also if we end in any way.
pub async fn run(
    cx: &Cx,
    command: &Command,
    environment: &Environment,
    line: impl FnMut(&[u8]),
) -> Result<Ending, String> {
    let mut start = process::Command::new(&command.program); // ubs:ignore - rustc, Igor or a build script of the project
    start.args(&command.arguments).current_dir(&command.folder);
    start.env_clear().envs(environment).envs(&command.variables);
    for name in command.without.iter().filter(|name| !command.variables.contains_key(**name)) {
        start.env_remove(name);
    }
    start.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).kill_on_drop(true);
    if cfg!(target_os = "linux") {
        // SIGKILL. Nothing that it was about to write is of use then, because the unit has no record yet.
        start.parent_death_signal(Some(9));
    }
    let fails = |error: &dyn std::fmt::Display| format!("`{}` does not run: {error}", command.program.display());
    let mut child = start.spawn().map_err(|error| fails(&error))?;
    let (Some(output), Some(errors)) = (child.stdout(), child.stderr()) else {
        return Err(fails(&"its output is not there"));
    };
    let (output, errors) = both(all(output), lines(errors, line)).await;
    let output = output.and_then(|output| errors.map(|()| output)).map_err(|error| fails(&error))?;
    let status = child.wait_async(cx).await.map_err(|error| fails(&error))?;
    Ok(Ending { status, output })
}

async fn all(mut from: impl AsyncRead + Unpin) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    from.read_to_end(&mut bytes).await?;
    Ok(bytes)
}

async fn lines(from: impl AsyncRead + Unpin, mut each: impl FnMut(&[u8])) -> io::Result<()> {
    let mut from = BufReader::new(from);
    let mut line = Vec::new();
    while from.read_until(b'\n', &mut line).await? > 0 {
        each(line.strip_suffix(b"\n").unwrap_or(&line));
        line.clear();
    }
    Ok(())
}

/// Waits for two things at the same time.
async fn both<A: Future, B: Future>(a: A, b: B) -> (A::Output, B::Output) {
    let (mut a, mut b) = (pin!(a), pin!(b));
    let (mut first, mut second) = (None, None);
    poll_fn(move |context| {
        if first.is_none()
            && let Poll::Ready(value) = a.as_mut().poll(context)
        {
            first = Some(value);
        }
        if second.is_none()
            && let Poll::Ready(value) = b.as_mut().poll(context)
        {
            second = Some(value);
        }
        match (first.take(), second.take()) {
            (Some(one), Some(other)) => Poll::Ready((one, other)),
            (one, other) => {
                (first, second) = (one, other);
                Poll::Pending
            }
        }
    })
    .await
}

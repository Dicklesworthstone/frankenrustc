//! `frc-ld`: links a program or a shared library for x86-64 Linux, with the arguments that a C compiler gives to `ld`. See
//! [`frc_suture::linker`].

use std::process::ExitCode;

fn main() -> ExitCode {
    frc_suture::linker::main()
}

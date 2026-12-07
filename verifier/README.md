# zygmund-verify

`zygmund-verify` is the Rust command-line tool we use to automate this repository’s Linux release checks. It runs Lean to build the independent specification and proofs separately, records the axioms Lean reports, and passes the exports to Comparator and two standalone checkers.

- [Run the verification on Linux](../verification/LINUX-SETUP.md) gives the setup instructions, commands, and location of the results.
- [What the verification checks](../VERIFYING.md) explains the role of each checker and the scope of the release verification.

To run the verifier’s own tests, use `cargo test --locked` from this directory.

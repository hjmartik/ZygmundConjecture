# Checking the formalization

<a id="mathematical-scope"></a>
<a id="checking-scope"></a>
<a id="what-has-been-checked"></a>
<a id="what-is-being-checked"></a>
<a id="versions-and-setup-details"></a>

## What we verified for this release

We ran `lake comparator --paranoid` on the main theorems and supporting results. Comparator checked that the theorem statements in the proof library and the definitions they use agree with the [independent Lean specification](https://hjmartik.github.io/ZygmundConjecture/api/index.html). All six kernels, including con-leche and con-ron, then checked and accepted the proofs. The proofs use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The axiom check follows every lemma a proof depends on, so it also rules out an admitted proof (`sorry`) anywhere in that chain. [Main theorems](MAIN-STATEMENTS.md) · [Supporting results](SUPPORTING-STATEMENTS.md) · [Definition guide](lean/Zygmund/Statements/DEFINITIONS.md)

We also ran con-leche and con-ron separately on both the specification and the proof library. Each independently confirmed that the library supplied what the specification required for all 276 comparison targets. We ran these checks in a fresh Linux virtual machine with **Lean 4.36.0 and Mathlib v4.36.0**. [Verification record](verification/RESULTS.json) · [Comparison targets](verification/comparator/TARGETS.json) · [Pinned versions](verification/inputs/PIN.json)

Independent reviewers checked that the Lean statements and definitions faithfully express the results of the paper. Separate reviews checked that the formal proofs follow the paper’s arguments.

<a id="verification-details"></a>
<a id="ordinary-kernel-replay"></a>
<a id="what-the-programs-do"></a>
<a id="what-that-command-checks"></a>
<a id="what-remains-trusted"></a>

## How the verification works

Lean checks the proofs when you build the library with Lake. To compare them with the independent specification, you can run Comparator and the standalone checkers directly.

For convenience, this repository includes `zygmund-verify`, the Rust command-line tool we used for the Linux release checks. It sets up separate builds with read-only inputs and no network access using Bubblewrap, runs the checking tools, and records their results. [Rust CLI source](verifier/)

- **The statements.** Lean first compiles the specification in a sandbox with the pinned dependencies and no access to the proof library. The CLI compares the types, definitions and dependencies of the 739 specification declarations with their recorded forms. Lean’s exporter produces the *Challenge*, which states what the library must prove.
- **The proofs.** Lean compiles all 720 library modules in a separate build. The CLI compares the exact axioms Lean reports for each target with its recorded dependencies. It also invokes Lean’s `leanchecker` to check the saved proof terms in 124 selected modules a second time, without rerunning the tactics that constructed them. Lean’s exporter produces the *Solution* from this build. The 10 optional example modules compile separately against the library. [Build and replay inventory](verification/inputs/SNAPSHOT.json) · [Axioms by target](verification/comparator/AXIOMS.json)
- **The comparison.** The CLI passes both exports to `lake comparator --paranoid`. Comparator checks the Solution against the Challenge and enforces the list of permitted axioms. It then passes the Solution alone to Lean’s default kernel, Lean in paranoid mode, lean4lean, Nanoda, con-leche and con-ron for proof checking.

The versions of con-leche and con-ron bundled with Lean 4.36.0 accept a single export. To have each checker verify for itself that the Solution satisfies the Challenge, we built pinned versions that accept both exports via `--compare`. The CLI runs each in verified mode on the same pair of files and checks that it justifies every expected target by name. [Checker revisions](verification/inputs/PIN.json)

Before the project build, the CLI tests the sandbox and runs the checkers on small examples with known outcomes. These include a matching proof, a changed hypothesis, a changed definition and a proof admitted with `sorry`. A separate test checks that a failure from any one of Comparator’s external kernels is reported. [Test cases and expected outcomes](verification/PACKAGING-TESTS.md)

<a id="recommended-verify-the-main-results"></a>
<a id="recommended-sandboxed-checking-on-linux"></a>
<a id="repeat-the-release-check-on-linux"></a>

To reproduce the release verification, follow the [Linux instructions](verification/LINUX-SETUP.md).

<a id="ordinary-compilation"></a>

## Build the library locally

To read the proofs interactively on macOS or Linux, install [elan](https://github.com/leanprover/elan) and run these commands from the top of the repository.

```sh
cd lean
lake exe cache get
lake build Zygmund
```

Open `lean/` as your editor’s Lean project. Use `import Zygmund.Statements` for the independent specification or `import Zygmund` for the public proofs. To explore the optional examples, run `lake build ZygmundExamples` and use `import ZygmundExamples`.

<a id="local-checking-on-macos"></a>

### Compare the local build on macOS

After the local build, stay in `lean/` and run the following command with Python 3 and a fresh output directory. This shorter check runs paranoid Comparator on the local build and trusts the local project code. It runs without the Linux sandbox.

```sh
lake env python3 -B ../tools/local-comparison.py ../mac-comparison
```

Lean prints warnings about the open proof obligations when compiling the Challenge. The Solution supplies those proofs. On success Comparator reports `Your solution is okay!`.

# Verify the proofs on Linux

These instructions reproduce our release check using `zygmund-verify`, the Rust CLI we provide to automate the procedure. Run it from an ordinary user account in a fresh Linux VM. It obtains the pinned Lean toolchain, Mathlib and the checkers, then runs the proof checks offline. For an ordinary build with Lake, see [Build the library locally](../VERIFYING.md#build-the-library-locally).

<a id="what-the-sandbox-protects"></a>

## 1. Prepare the VM

The release check completed on an 8 GiB Ubuntu ARM64 VM with one build job and no swap. The VM had 60 GiB of free disk space before verification. Building Mathlib from source requires more space than using its official cache.

On Ubuntu or Debian, install the system packages.

```sh
sudo apt-get update
sudo apt-get install bubblewrap git elan build-essential curl ca-certificates zstd gzip pkg-config
```

Install [Rustup](https://rustup.rs/) for the ordinary user and run `rustup toolchain install stable`. The verifier uses Rust to build the standalone con-ron checker even when you use the prebuilt verifier. Bubblewrap needs permission to create unprivileged user namespaces. If its startup check fails on Ubuntu, check the kernel log for an AppArmor denial involving user namespaces.

## 2. Obtain the repository

```sh
git clone https://github.com/hjmartik/ZygmundConjecture.git
cd ZygmundConjecture
```

Check out the release you want to verify. Run the remaining commands from the repository root.

<a id="3-prepare-the-libraries-and-test-the-setup"></a>

## 3. Obtain the verifier

To build the verifier from the source in this checkout, run

```sh
cargo build --locked --release --manifest-path verifier/Cargo.toml
verifier=./verifier/target/release/zygmund-verify
```

For 64-bit ARM Linux with glibc, you can also use the executable that performed the release verification. Download `zygmund-verify-aarch64-unknown-linux-gnu` from the matching [GitHub release](https://github.com/hjmartik/ZygmundConjecture/releases) into the repository root. Verify its checksum before use.

```sh
sha256sum -c verification/records/linux/zygmund-verify-aarch64-unknown-linux-gnu.sha256
chmod +x zygmund-verify-aarch64-unknown-linux-gnu
verifier=./zygmund-verify-aarch64-unknown-linux-gnu
```

<a id="4-check-the-statements-and-proofs"></a>

## 4. Run the verification

```sh
"$verifier" check --allow-downloads --jobs 1
```

On the first run, `--allow-downloads` lets the verifier install the pinned dependencies in the work directory. For a later run with the same installation, you can omit that option. Each run produces fresh evidence. By default, the verifier stores its installation and results in `../zygmund-verification`, next to the repository. To choose another directory, use `--work DIR`.

### Check your result

A successful run writes `PASS.json` in the directory printed by the CLI. Its `verdicts` field shows that all six kernels in `lake comparator --paranoid` accepted the proofs and that both standalone checkers confirmed every comparison target. If a check fails, the CLI prints the error and the path to its diagnostics. [Published Linux run](records/linux/PASS.json)

When you repeat the check for this release, `reference_status: matched` also confirms that your run reproduced the published target list and both export files. [Release verification record](RESULTS.json)

The matching [GitHub release](https://github.com/hjmartik/ZygmundConjecture/releases) includes `zygmund-verification-linux-aarch64.tar.gz` with the published run’s logs, exports and receipts. [Evidence archive checksum](records/linux/zygmund-verification-linux-aarch64.tar.gz.sha256)

Keep the run directory, including its `exports/` and `logs/`, together with the provisioning receipt identified in `PASS.json` if you want to preserve the evidence for your run.

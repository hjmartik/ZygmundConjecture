# Tests of the checking programs

The Linux verification driver runs the following controls before checking the project.

| Control | Required outcome |
| --- | --- |
| Filesystem and network isolation | The test process can read its input, cannot write to it or see the outside test file, and runs in a separate network namespace. |
| Matching exports | Standalone con-leche and con-ron both justify the expected target. Paranoid Comparator accepts the matching pair with all six kernels. |
| Added hypothesis | Paranoid Comparator and each standalone checker reject the changed statement and identify the affected theorem. |
| Changed definition | Paranoid Comparator and each standalone checker identify the changed definition as the reason the comparison fails. |
| Admitted proof | The example has the correct statement but uses `sorry` for its proof. Comparator reports the forbidden axiom `sorryAx`. Both standalone checkers decline the solution and identify the same axiom. |
| Failure in one external kernel | Each of the five external kernel slots is exercised in turn. Its test executable writes a marker, returns the chosen failure status, and causes Comparator to reject while the other kernels accept. |

The matching and mismatching exports are in [the control cases](comparator/controls/). The [verification driver](../verifier/src/verify.rs) checks the exit statuses, messages and target names. The checker outcomes are in `controls.json`. The sandbox test is recorded in the command log (`commands.jsonl`). The final `PASS.json` records the SHA-256 digests of both files. [Release control outcomes](records/linux/controls.json) · [Release command journal](records/linux/commands.jsonl)

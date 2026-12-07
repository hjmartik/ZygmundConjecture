"""Compare locally built proofs on a trusted Mac. Invoke through lake env after lake build."""
import argparse
import json
import os
from pathlib import Path
import subprocess

case = Path(__file__).resolve().parents[1] / "verification/comparator"


def compare(output):
    output = output.resolve()
    output.mkdir(exist_ok=False)
    config = case / "comparator.json"
    names = json.loads(config.read_text())["theorem_names"]
    roots = names + (case / "builtin-roots.txt").read_text().splitlines()
    for role in ("Challenge", "Solution"):
        source = case / f"{role}.lean"
        subprocess.run(["lean", "-DautoImplicit=false", "--root=" + str(case),
                        "-o", output / f"{role}.olean", source], check=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), os.environ["LEAN_PATH"]]))
        with (output / f"{role}.ndjson").open("xb") as stream:
            subprocess.run(["leanexport", role, "--", *roots], stdout=stream, env=env, check=True)
    subprocess.run(["lake", "comparator", "--paranoid", "--inadvisably-no-sandbox", "--config", config,
                    "--challenge-from-export", output / "Challenge.ndjson",
                    "--solution-from-export", output / "Solution.ndjson"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New directory for the compiled wrappers and exports")
    compare(parser.parse_args().output)

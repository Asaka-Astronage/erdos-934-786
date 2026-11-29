"""Rebuild the Lean reduction and replay the 50 external LRAT certificates."""

import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify(cnf_directory):
    with (ROOT / "manifest-135.tsv").open() as stream:
        cases = list(csv.DictReader(stream, delimiter="\t"))
    if len(cases) != 50:
        raise ValueError("Expected 50 cases")

    with tempfile.TemporaryDirectory(prefix="h35-131-") as directory:
        scratch = Path(directory)
        sources = scratch / "sources"
        objects = scratch / "objects"
        proofs = scratch / "proofs"
        objects.mkdir()
        for archive in sorted(ROOT.glob("135-edge-lrat-*.zip")):
            with zipfile.ZipFile(archive) as zipped:
                zipped.extractall(proofs)
        checker = scratch / "lratcheck"
        other = scratch / "check_lrat"
        subprocess.run(["cc", "-O2", "-o", checker, ROOT / "lratcheck.c"], check=True)
        subprocess.run(["c++", "-std=c++17", "-O2", "-o", other, ROOT / "check_lrat.cpp"], check=True)

        if cnf_directory is None:
            with zipfile.ZipFile(ROOT / "h35-131-lean-sources.zip") as zipped:
                zipped.extractall(sources)
            lean_path = os.pathsep.join(filter(None, [str(objects), os.environ.get("LEAN_PATH")]))
            environment = {**os.environ, "LEAN_PATH": lean_path}
            built = set()

            def build(name):
                if name in built:
                    return
                source = sources / (name + ".lean")
                for dependency in re.findall(r"^import (H35\w*)$", source.read_text(), re.M):
                    build(dependency)
                print(f"Checking {source.name}", flush=True)
                subprocess.run(
                    ["lean", "-j1", f"--root={sources}", "-o", objects / (name + ".olean"), source],
                    env=environment, check=True,
                )
                built.add(name)

            build("H35_131c")
            build("H35Gadgets")

        for index, case in enumerate(cases, 1):
            cnf = scratch / "instance.cnf"
            if cnf_directory is None:
                subprocess.run(
                    ["lean", "-j1", "--run", sources / "H35CNF.lean", str(index), cnf],
                    env=environment, check=True,
                )
            else:
                cnf = cnf_directory / f"{index}.cnf"
            proof = proofs / (case["instance"] + ".lrat")
            with cnf.open("rb") as stream:
                header = stream.readline().decode().split()
            if header != ["p", "cnf", case["variables"], case["clauses"]]:
                raise ValueError(f"DIMACS header mismatch for case {index}")
            if digest(cnf) != case["cnf_sha256"] or digest(proof) != case["lrat_sha256"]:
                raise ValueError(f"SHA-256 mismatch for case {index}")

            for program, expected in ((checker, "s VERIFIED"), (other, "VERIFIED ")):
                result = subprocess.run([program, cnf, proof], check=True, text=True, capture_output=True)
                if not any(line.startswith(expected) for line in result.stdout.splitlines()):
                    raise ValueError(f"{program.name} did not verify case {index}: {result.stdout}")
            print(f"{index:02d} {case['instance']} VERIFIED (both checkers)", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cnf-directory", type=Path,
        help="check LRAT only, against previously exported 1.cnf through 50.cnf",
    )
    verify(parser.parse_args().cnf_directory)

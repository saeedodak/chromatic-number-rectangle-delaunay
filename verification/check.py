"""Run from the root of a project built with lax build --replay ."""
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
record = json.loads((root / "build-output.json").read_text())
if record["id"] != "lax-191628" or not record["localValidation"]["replay"]:
    raise SystemExit("Rebuild lax-191628 using lax build --replay .")
statements = {s["id"] for c in record["concepts"] for s in c["statements"]}
proofs = record["proofs"]
chain = ["Lax191628.Scale.construction", "Lax191628.LowerBound.lowerBound",
         "Lax191628.Chromatic.chromatic"]
edges = {p["conclusion"]: p["assumptions"] for p in proofs}
if statements != set(chain) or len(proofs) != 3 or edges != {
    chain[0]: [], chain[1]: [chain[0]], chain[2]: [chain[1]]
}:
    raise SystemExit(f"Unexpected dependencies: {edges}")
print("Verified closed proof network:", " -> ".join(chain), flush=True)
marks = {m["id"] for m in record["paper"]["marks"]}
expected = {c["id"] for c in record["concepts"]} | {p["id"] for p in proofs}
if expected - marks:
    raise SystemExit(f"Missing paper links: {expected - marks}")
print("All concepts and proofs linked from the paper.", flush=True)
subprocess.run(["lake", "env", "lean", "../verification/Audit.lean"],
               cwd=root / "proofs", check=True)

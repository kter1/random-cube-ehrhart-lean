"""Build the Lean library, audit dependencies and replay the project modules."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CLAIMS = (
    "deterministic_one_crossing", "numerator_crossing", "hull_crossing",
    "one_crossing", "Crossings.unique", "Crossings.last_step", "rank_limits",
    "simple_iff_dip", "no_dip", "three_point", "no_small_double", "one_pair",
    "lc_persists", "eval_step", "hull_insertion", "halves_change", "thirds_change",
    "Centers.covered", "Covered.thirds", "vertices", "low_of_vertices", "demo_crossings",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(f"FAIL  {message}")


def run(*cmd, reject=False):
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if reject:
        require(result.returncode != 0 and "type mismatch" in result.stdout.lower(),
                "unexpected result of negative control\n" + result.stdout)
    elif result.returncode:
        raise SystemExit(result.stdout or f"{cmd[0]} failed with code {result.returncode}")
    return result.stdout


def main():
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    files = [Path("CubeCrossing.lean"), *sorted(Path(ROOT / "CubeCrossing").rglob("*.lean"))]
    files = [p.relative_to(ROOT) if p.is_absolute() else p for p in files]
    banned = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b")
    for src in files:
        require(not banned.search((ROOT / src).read_text()), f"review proof source {src}")
    print(run("lake", "build").strip(), flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import CubeCrossing\n" + "".join(
            f"#print axioms CubeCrossing.{name}\n" for name in CLAIMS))
        text = run("lake", "env", "lean", "-DwarningAsError=true", str(audit))
        for name in CLAIMS:
            full = "CubeCrossing." + name
            match = re.search(r"'" + re.escape(full) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
            if match is None:
                require(f"'{full}' does not depend on any axioms" in text, text)
            else:
                deps = {item.strip() for item in match[1].split(",")}
                require(deps <= ALLOWED, f"{name} uses unexpected axioms {deps - ALLOWED}")
        print(f"PASS  {len(CLAIMS)} axiom reports, standard axioms only", flush=True)
        for i, j in [(15, 25), (16, 26)]:
            audit.write_text("import CubeCrossing\nopen CubeCrossing\n"
                             f"example : Crossings demo 6 31 {i} {j} := demo_crossings\n")
            run("lake", "env", "lean", str(audit), reject=True)
        print("PASS  both shifted statements rejected by Lean", flush=True)
    print("Replaying project declarations with LeanChecker", flush=True)
    text = run("lake", "env", "leanchecker", "-v", "CubeCrossing")
    replayed = set(re.findall(r"^replaying (CubeCrossing[\w.]*)$", text, re.M))
    expected = {".".join(p.with_suffix("").parts) for p in files}
    require(replayed == expected, f"replay module mismatch {replayed ^ expected}\n{text}")
    print(f"PASS  kernel replay of {len(replayed)} project modules")


if __name__ == "__main__":
    main()

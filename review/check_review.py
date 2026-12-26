"""Run inside lake env from the built Lean project, with Python 3.10+."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# In build order. Keep expected names independent of the source scanner.
MODULES = {
    "Lattice": ("lattice_agrees",),
    "RootCheck": ("all_iff", "pair_count"),
    "SampleCheck": ("start_eq", "hull_eq", "size_of_space", "positive"),
    "SeriesCheck": ("series_coeff",),
    "Manuscript": ("unique_numerator", "translation", "fraction_eq", "finite_bound",
                   "manuscript_one_crossing"),
    "Stress": ("degree_needed", "adjacent", "top_vanish", "reversal_degree"),
    "Positive": ("positive_of_initial", "positive_finite_bound", "positive_one_crossing",
                 "positiveFraction_eq", "positive_fraction_bound", "positive_fraction_limit"),
}
PUBLIC = re.compile(r"^[ \t]*(?:protected[ \t]+)?(?:theorem|lemma)[ \t]+([\w'.]+)", re.M)
STANDARD = {"Classical.choice", "propext", "Quot.sound"}
BANNED = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b")


def check(ok, why):
    if not ok:
        raise SystemExit("FAIL  " + why)


def run(*args):
    res = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(res.returncode == 0, res.stdout or str(args[0]))
    return res.stdout


def review_names():
    sources = {src.stem for src in HERE.glob("*.lean")}
    check(sources == set(MODULES), f"review module mismatch {sources ^ set(MODULES)}")
    names = []
    for mod, expected in MODULES.items():
        src = HERE / (mod + ".lean")
        text = src.read_text()
        check(not BANNED.search(text), f"inspect {src}")
        found = PUBLIC.findall(text)
        check(sorted(found) == sorted(expected),
              f"{mod} expected {expected}, found {found}")
        names.extend(expected)
    check(len(set(names)) == len(names), "duplicate Referee declaration")
    return names


def main():
    check(Path(".lake/build/lib/lean/CubeCrossing.olean").is_file(), "Build the project first")
    check(os.getenv("LEAN_PATH"), "Run under lake env")
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    with tempfile.TemporaryDirectory(dir=".lake") as d:
        out = Path(d).resolve()
        os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ["LEAN_PATH"]
        names = review_names()
        for mod in MODULES:
            src = HERE / (mod + ".lean")
            run("lean", "-j1", "-DwarningAsError=true", "--root=" + str(HERE),
                "-o", str(out / (mod + ".olean")), str(src))
            print("PASS ", mod, flush=True)
        probe = out / "Probe.lean"
        imports = "".join(f"import {mod}\n" for mod in MODULES)
        probe.write_text(imports + """
open Referee Filter Topology
example {n : ℕ} (hn : 1000000 ≤ n) :
    1 - Real.exp (-((n:ℝ)^3/4)) ≤
      (Nat.card {σ : Drawing n // PositiveEvent σ} : ℝ) / Nat.factorial (2^n) :=
  positive_fraction_bound hn
example : Tendsto positiveFraction atTop (𝓝 1) := positive_fraction_limit
""" + "".join(
            f"#print axioms Referee.{name}\n" for name in names))
        reports = run("lean", "-j1", "-DwarningAsError=true", str(probe))
        for name in names:
            full = "Referee." + name
            found = re.search(r"'" + re.escape(full) + r"' depends on axioms:\s*\[([^\]]*)\]",
                              reports)
            if found:
                deps = {dep.strip() for dep in found[1].split(",")}
                check(deps <= STANDARD, full + " " + str(deps))
            else:
                check("'" + full + "' does not depend on any axioms" in reports, reports)
        print("PASS  strengthened ordering fraction, finite bound and limit one", flush=True)
        print("PASS ", len(names), "theorem reports, standard axioms only", flush=True)
        log = run("leanchecker", "-v", *MODULES)
        check(set(re.findall(r"^replaying (\w+)$", log, re.M)) == set(MODULES), log)
        print("PASS  kernel replay of all", len(MODULES), "review modules")


if __name__ == "__main__":
    main()

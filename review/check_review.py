"""Run inside lake env from the built Lean project, with Python 3.10+."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("Lattice", "RootCheck", "SampleCheck", "SeriesCheck", "Manuscript", "Stress")
STANDARD = {"Classical.choice", "propext", "Quot.sound"}
BANNED = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|extern|implemented_by)\b")


def check(ok, why):
    if not ok:
        raise SystemExit("FAIL  " + why)


def run(*args):
    res = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(res.returncode == 0, res.stdout or str(args[0]))
    return res.stdout


def main():
    check(Path(".lake/build/lib/lean/CubeCrossing.olean").is_file(), "Build the project first")
    check(os.getenv("LEAN_PATH"), "Run under lake env")
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    with tempfile.TemporaryDirectory(dir=".lake") as d:
        out = Path(d).resolve()
        os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ["LEAN_PATH"]
        names = []
        for mod in MODULES:
            src = HERE / (mod + ".lean")
            text = src.read_text()
            check(not BANNED.search(text), f"inspect {src}")
            names.extend(re.findall(r"^theorem (\w+)", text, re.M))
            run("lean", "-j1", "-DwarningAsError=true", "--root=" + str(HERE),
                "-o", str(out / (mod + ".olean")), str(src))
            print("PASS ", mod, flush=True)
        check(len(set(names)) == len(names) == 17, "expected 17 distinct public theorems")
        probe = out / "Probe.lean"
        probe.write_text("import Stress\n" + "".join(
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
        print("PASS ", len(names), "theorem reports, standard axioms only", flush=True)
        log = run("leanchecker", "-v", *MODULES)
        check(set(re.findall(r"^replaying (\w+)$", log, re.M)) == set(MODULES), log)
        print("PASS  kernel replay of all", len(MODULES), "review modules")


if __name__ == "__main__":
    main()

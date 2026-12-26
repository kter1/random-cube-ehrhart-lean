"""Build the Lean library, audit dependencies and replay the project modules."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CLAIMS = (
    "RandomHull.probabilistic_one_crossing", "RandomHull.one_crossing_probability",
    "RandomHull.rank_concentration", "RandomHull.exists_success", "RandomHull.success_of_initial",
    "RandomHull.simultaneous_coverage", "RandomHull.sustained_coverage", "RandomHull.initial_coverage",
    "RandomHull.high_probability", "RandomHull.prefix_failure", "RandomHull.independent_failure",
    "RandomHull.firstRank_valid", "RandomHull.initial_rate", "firstRank_small", "location_close",
    "RandomHull.prefix_growth", "RandomHull.prefix_size", "RandomHull.mem_prefixSet",
    "RandomHull.chance_union", "RandomHull.chance_compl", "RandomHull.avoid_bound",
    "RandomHull.independent_univ", "RandomHull.independent_avoid_eq", "RandomHull.independent_avoid",
    "RandomHull.independent_union", "RandomHull.candidate_card", "RandomHull.obstruction",
    "RandomHull.forbidden_size", "RandomHull.local_obstruction", "RandomHull.local_size",
    "RandomHull.lift_midpoint", "RandomHull.vertex_card", "RandomHull.center_card",
    "RandomHull.antipodal_count", "RandomHull.witness", "RandomHull.antipode_score",
    "covered_crossing", "covered_rank_limits", "Growth.prefix_series", "covered_single_hull",
    "covered_window", "covered_deficits", "covered_series", "Covered.contains",
    "Covered.contains_interior", "Cone.good_iff", "Cone.tent_interior", "Cone.box_rep",
    "Cone.optimal", "Cone.Active.inj", "Cone.Generic.nz", "Cone.direction",
    "Cone.Frame.forward", "Cone.Frame.backward", "Cone.Frame.unique", "Cone.partition_exists",
    "Cone.codes_exist", "Cone.Partition.codes", "Cone.Codes.count", "Cone.Codes.rev_zero",
    "Cone.Codes.bad_forward", "Cone.Codes.bad_reverse", "Cone.Codes.no_top", "Cone.Codes.bounds",
    "digit_mean", "digit_coarse", "digit_fine", "bad_coarse", "bad_fine", "cube_series",
    "central_range", "small_terms", "coarse_loss", "fine_loss", "absorb_rate",
    "Cone.enumerator_series", "Cone.identify", "Cone.mirror_eval", "Cone.coefficient_bound",
    "Cone.central_error", "Cone.extract", "Eulerian.peak", "Eulerian.coeff_mirror", "Eulerian.row_margin",
    "shape_of_deficits", "tails_of_coeff",
    "crossing_from_structural", "crossing_from_deficits", "SingleHull.structural", "binary_card", "linear_deficit",
    "budget_tilt", "halves_exp", "thirds_exp", "budgets_of_ge",
    "scale_large", "firstRank_large", "third_large", "start_large", "finish_large",
    "Eulerian.series_eval", "Eulerian.reciprocal", "Eulerian.A_coeff_pos",
    "Eulerian.A_natDegree", "Eulerian.A_linear", "Eulerian.A_quadratic",
    "Eulerian.z_strict", "Eulerian.end_node", "Eulerian.central_node", "Eulerian.end_margin",
    "Eulerian.qexp_poles", "Eulerian.qexp_even", "Eulerian.qexp_odd",
    "Eulerian.phase", "Eulerian.odd_bound", "Eulerian.even_bound",
    "Eulerian.base_min", "Eulerian.base_exp", "Eulerian.central_margins",
    "Eulerian.sign_estimates", "Eulerian.sign_uniform", "Eulerian.sign_local",
    "Eulerian.eval_close", "Eulerian.eval_close_except_linear", "Eulerian.perturbation",
    "Eulerian.descent_simple", "Eulerian.full_grid", "Eulerian.third_grid",
    "Eulerian.central_clearance", "Eulerian.outer_clearance", "Eulerian.linear_error",
    "Eulerian.eval_quadratic", "Eulerian.hull_sign", "Eulerian.hull_grid",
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
        audit.write_text("""import CubeCrossing
open CubeCrossing
example {n k : ℕ} (hn : 1000000 ≤ n)
    (B : Finset (Point n)) (hb : ∀ w ∈ B, Binary w)
    (hc : Centers (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ)) :
    DeficitBounds B := covered_deficits hn hb hc.covered hk
example {n : ℕ} (hn : 1000000 ≤ n) {A : ℕ → Finset (Point n)}
    (g : Growth A (cutoff n) (firstRank n) (2^n)) :
    ∃ i j, Crossings (prefixNumerator A) (firstRank n) (2^n) i j ∧
      RankLocation n (scale n) (1/(n:ℝ)) i j := covered_crossing hn g
example : Budgets 512 (cutoff 512) (scale 512) := budgets_of_ge le_rfl
example : (1 : ℝ)/4 * (2/Real.pi)^4 ≤ Eulerian.ratio (Eulerian.A 3) 2 (Eulerian.node 3 2) :=
  Eulerian.sign_uniform le_rfl (by decide) (by decide)
example : SimpleNegative (Eulerian.A 3) := Eulerian.descent_simple le_rfl
open CubeCrossing.RandomHull Filter Topology
example {n m k : ℕ} (hm : m ≤ 2^n) :
    chance (fun σ : Orderings n => ¬ Centers (prefixSet σ m : Set (Point n)) k) ≤
      3^n * (2^k)^(k+1) * Real.exp (-((m:ℝ) * 2^k / (2 * 2^n))) :=
  prefix_failure k hm
example {n : ℕ} (hn : 1000000 ≤ n) :
    1 - Real.exp (-((n:ℝ)^3/4)) ≤
      (Nat.card {σ : Orderings n // Success σ} : ℝ) / Fintype.card (Orderings n) :=
  one_crossing_probability hn
example : Tendsto (fun n => chance (@Success n)) atTop (𝓝 1) := probabilistic_one_crossing
""" + "".join(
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
        print("PASS  center coverage implies deficit bounds, Growth implies crossings", flush=True)
        print("PASS  budget at n = 512, midpoint and simple negative roots of A₃", flush=True)
        print("PASS  coverage bound, finite ordering fraction and limit one", flush=True)
        # Run the five incorrect statements in one Lean session. Require a type
        # mismatch on each proof line so an unrelated elaboration error cannot pass.
        negative = """import CubeCrossing
open CubeCrossing
example : Crossings demo 6 31 15 25 :=
  demo_crossings
example : Crossings demo 6 31 16 26 :=
  demo_crossings
example : (1 : ℝ)/4 * (2/Real.pi)^4 ≤ -Eulerian.ratio (Eulerian.A 3) 2 (Eulerian.node 3 2) :=
  Eulerian.sign_uniform (n := 3) (j := 2) le_rfl (by decide) (by decide)
example {n : ℕ} {B : Finset (Point n)} (h : DeficitBounds B) (hn : 3 ≤ n) :
    1 - (realPoly (numerator B)).coeff 1 / (Eulerian.A n).coeff 1 ≤
      (n:ℝ) * (98/100:ℝ)^n :=
  (h.relative 2 le_rfl (by omega)).2
open CubeCrossing.RandomHull Filter Topology
example : Tendsto (fun n => chance (@Success n)) atTop (𝓝 0) :=
  probabilistic_one_crossing
"""
        audit.write_text(negative)
        errors = run("lake", "env", "lean", str(audit), reject=True)
        reports = re.findall(r"Audit\.lean:(\d+):\d+: error[^:]*: ([^\n]*)", errors)
        require(sorted(int(line) for line, _ in reports) == [4, 6, 8, 12, 15] and
                all("type mismatch" in msg.lower() for _, msg in reports), errors)
        print("PASS  shifted ranks, flipped sign, exceptional index and wrong probability limit rejected", flush=True)
    print("Replaying project declarations with LeanChecker", flush=True)
    text = run("lake", "env", "leanchecker", "-v", "CubeCrossing")
    replayed = set(re.findall(r"^replaying (CubeCrossing[\w.]*)$", text, re.M))
    expected = {".".join(p.with_suffix("").parts) for p in files}
    require(replayed == expected, f"replay module mismatch {replayed ^ expected}\n{text}")
    print(f"PASS  kernel replay of {len(replayed)} project modules")


if __name__ == "__main__":
    main()

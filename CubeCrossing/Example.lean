import CubeCrossing.Crossing
import Mathlib.Tactic.ComputeDegree

/-!
# A cubic family satisfying the finite hypotheses

The linear coefficient increases by one at each step. The other coefficients
are fixed, so the scaled remainder is the same at every index.
-/

noncomputable section
namespace CubeCrossing
open Polynomial

def demo (m : ℕ) : ℤ[X] :=
  X ^ 3 + C 100 * X ^ 2 + C ((m : ℤ) - 5) * X + 1

theorem demo_a (m : ℕ) : a (demo m) 10 = ((m : ℝ) - 5) / 10 := by
  norm_num [a, demo, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]

private theorem demo_b (m : ℕ) : b (demo m) 10 = 1 := by
  norm_num [b, demo, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]

private theorem demo_eval (m : ℕ) (x : ℝ) :
    (realPoly (demo m)).eval x = x ^ 3 + 100 * x ^ 2 + (m - 5 : ℝ) * x + 1 := by
  norm_num [realPoly, demo]

private theorem demo_tail (m : ℕ) (u : ℝ) (hu : 0 < u) :
    tail (demo m) 10 u = -(u ^ 2) / 1000 := by
  rw [tail, demo_eval, demo_a, demo_b]
  field_simp
  ring

theorem demo_rank (m : ℕ) (lo : 6 ≤ m) (hi : m ≤ 31) :
    AtRank (demo m) 4 10 (1/100) := by
  have hd : (demo m).natDegree = 3 := by unfold demo; compute_degree!
  have hlo : (6 : ℝ) ≤ m := by exact_mod_cast lo
  have hhi : (m : ℝ) ≤ 31 := by exact_mod_cast hi
  refine ⟨?_, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold demo
    monicity!
  · norm_num [demo, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]
  · rw [demo_a]
    linarith
  · norm_num [demo_b]
  · intro u hu hu3
    rw [demo_tail m u hu, abs_le]
    constructor <;> nlinarith [sq_nonneg u]
  · intro i hi2 hi3
    have : i = 2 := by omega
    subst i
    norm_num [demo, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_one]
    omega
  · have hleft : (realPoly (demo m)).eval (-101) < 0 := by
      rw [demo_eval]
      linarith
    have hright : 0 < (realPoly (demo m)).eval (-1) := by
      rw [demo_eval]
      linarith
    refine ⟨-1, by norm_num, hright, fun _ ↦ -101, fun _ ↦ -1, ?_, ?_⟩
    · exact fun _ ↦ ⟨by norm_num, le_rfl, mul_neg_of_neg_of_pos hleft hright⟩
    · intro i j hij
      omega

theorem demo_step (m : ℕ) : Insertion (demo m) (demo (m+1)) 10 := by
  constructor
  · rw [demo_a, demo_a, Nat.cast_add, Nat.cast_one]
    ring
  · norm_num [demo_b]
  · intro u hu _
    norm_num [demo_tail _ u hu]

/-- Full regression for the abstract theorem. Rank 15 meets the first
comparison with equality, and rank 25 has a negative value at u = 1. -/
theorem demo_crossings : Crossings demo 6 31 16 25 := by
  have step : ∀ m : ℕ, 6 ≤ m → m < 31 → Insertion (demo m) (demo (m+1)) 10 :=
    fun m _ _ => demo_step m
  obtain ⟨i, j, hc, hl⟩ := one_crossing (by decide : 3 ≤ 4) (by norm_num : (3:ℝ) < 10)
    (by norm_num : (1:ℝ)/100 ≤ 1/20) (by decide : 6 ≤ 31) demo_rank step
    (by rw [demo_a]; norm_num) (by rw [demo_a]; norm_num)
  have hi : ¬ StrictLC (demo 15) := by
    rw [lc_iff (by decide) (by norm_num) (demo_rank 15 (by decide) (by decide))]
    norm_num [demo_a, demo_b]
  have hj : Dip (demo 25) 10 := by
    refine ⟨1, by norm_num, by norm_num, ?_⟩
    rw [demo_eval]
    norm_num
  have hi' : ¬ i ≤ 15 := fun h => hi ((hc.lc 15 (by decide) (by decide)).mpr h)
  have hj' := (hc.real 25 (by decide) (by decide)).mp
    (dip_simple (by decide) (by norm_num) (demo_rank 25 (by decide) (by decide)) hj)
  have hiu := hl.lc_upper
  have hjl := hl.real_lower
  rw [demo_a] at hiu hjl
  have hi17 : i < 17 := by exact_mod_cast (show (i : ℝ) < 17 by linarith)
  have hj24 : 24 < j := by exact_mod_cast (show (24:ℝ) < j by linarith)
  have ei : i = 16 := by omega
  have ej : j = 25 := by omega
  rwa [ei, ej] at hc

end CubeCrossing

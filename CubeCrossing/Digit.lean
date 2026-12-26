import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exponential estimates in a single coordinate

A chord of the exponential handles all dilations from two onward. For
large dilations two geometric sums give the stronger rate in (4).
-/

namespace CubeCrossing
noncomputable section
open Real Finset

/-- Twice the normalized distance of the digit from the nearer endpoint. -/
def digit (m : ℕ) (j : Fin (m+1)) : ℝ :=
  2 * min ((j.val:ℝ)/m) (1-(j.val:ℝ)/m)

private def distanceSum (m : ℕ) := ∑ j ∈ range (m+1), min j (m-j)

private theorem distance_step (m : ℕ) :
    distanceSum (m+2) = distanceSum m + (m+1) := by
  unfold distanceSum
  rw [sum_range_succ, sum_range_succ']
  have h : ∑ j ∈ range (m+1), min (j+1) (m+2-(j+1)) =
      ∑ j ∈ range (m+1), (min j (m-j) + 1) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    omega
  rw [h, sum_add_distrib]
  simp

private theorem mean_nat {m : ℕ} (hm : 2 ≤ m) :
    m * (m+1) ≤ 6 * distanceSum m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 4
    · rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m-2, by omega⟩
    rw [distance_step]
    nlinarith only [ih k (by omega) (by omega)]

private theorem digit_range {m : ℕ} (hm : 2 ≤ m) (j : Fin (m+1)) :
    0 ≤ digit m j ∧ digit m j ≤ 1 := by
  have hj : (j.val:ℝ) / m ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast (show j.val ≤ m by omega))
  unfold digit
  constructor
  · exact mul_nonneg (by norm_num) (le_min (by positivity) (by linarith))
  · linarith only [min_le_left ((j.val:ℝ)/m) (1-(j.val:ℝ)/m),
      min_le_right ((j.val:ℝ)/m) (1-(j.val:ℝ)/m)]

theorem digit_mean {m : ℕ} (hm : 2 ≤ m) :
    ((m:ℝ)+1)/3 ≤ ∑ j : Fin (m+1), digit m j := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h (j : Fin (m+1)) :
      digit m j = 2 * (min j.val (m-j.val) : ℕ) / (m:ℝ) := by
    have hj : j.val ≤ m := by omega
    rw [digit, Nat.cast_min, Nat.cast_sub hj, mul_div_assoc, ← min_div_div_right hm'.le,
      sub_div, div_self hm'.ne']
  simp_rw [h]
  simp_rw [div_eq_mul_inv _ (m:ℝ)]
  rw [← sum_mul, ← div_eq_mul_inv, ← mul_sum, ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun j => min j (m-j)), le_div_iff₀ hm']
  have hnat : (m:ℝ) * (m+1) ≤ 6 * (distanceSum m:ℝ) := by exact_mod_cast mean_nat hm
  unfold distanceSum at hnat
  linarith only [hnat]

private theorem chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    exp (1/2 * (11/50 - x)) ≤ 112/100 - 43/100 * x := by
  have hu : exp (11/100) ≤ 112/100 :=
    (exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  have hl : exp (-(39/100)) ≤ 69/100 := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 39/100)]
  have h := convexOn_exp.2 (Set.mem_univ (11/100:ℝ)) (Set.mem_univ (-(39/100):ℝ))
    (sub_nonneg.mpr hx') hx (by ring)
  simp only [smul_eq_mul] at h
  rw [show 1/2 * (11/50-x) = (1-x)*(11/100) + x*(-(39/100)) by ring]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left hl hx]

theorem digit_coarse {m : ℕ} (hm : 2 ≤ m) :
    (∑ j : Fin (m+1), exp ((1/2:ℝ) * (11/50 - digit m j))) ≤
      (98/100:ℝ) * ((m:ℝ)+1) := by
  refine (sum_le_sum (s := univ) fun j _ =>
    chord (digit_range hm j).1 (digit_range hm j).2).trans ?_
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  push_cast
  linarith only [digit_mean hm, Nat.cast_nonneg (α := ℝ) m]

private theorem geometric {m : ℕ} (hm : 0 < m) :
    (∑ j : Fin (m+1), exp (-(9/(m:ℝ))) ^ j.val) ≤ (m:ℝ)/9 + 1 := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hq : 0 < 1 - exp (-(9/(m:ℝ))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-(9/(m:ℝ))) ^ j),
    ← mul_le_mul_iff_left₀ hq, geom_sum_mul_neg]
  refine (sub_le_self _ (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (9/(m:ℝ))) hm'.le
  rw [mul_add, mul_div_cancel₀ _ hm'.ne'] at h
  rw [exp_neg, ← one_div]
  field_simp
  linarith only [h]

private theorem tilt_bound : exp (99/100) ≤ 27/10 := by
  rw [show (99/100:ℝ) = ((8:ℕ):ℝ) * (99/800) by norm_num, exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le
    (exp_le_two_add_div_two_sub (by norm_num) (by norm_num)) 8).trans ?_
  norm_num

/-- Comparing with both endpoints lets us sum two geometric progressions. -/
private theorem both_sides {m : ℕ} (hm : 0 < m) (j : Fin (m+1)) :
    exp ((9/2:ℝ) * (11/50 - digit m j)) ≤
      27/10 * (exp (-(9/(m:ℝ))) ^ j.val + exp (-(9/(m:ℝ))) ^ (Fin.revPerm j).val) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hj : j.val ≤ m := by omega
  have he : ((Fin.revPerm j).val:ℝ) = m - (j.val:ℝ) := by
    change (j.rev.val:ℝ) = _
    rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub hj]
  rw [← exp_nat_mul, ← exp_nat_mul, he]
  rcases le_total ((j.val:ℝ)/m) (1-(j.val:ℝ)/m) with h|h
  · rw [digit, min_eq_left h, show (9/2:ℝ)*(11/50 - 2*(j.val/m:ℝ)) =
        99/100 + j.val * (-(9/(m:ℝ))) by ring, exp_add]
    exact mul_le_mul tilt_bound (le_add_of_nonneg_right (exp_pos _).le)
      (exp_pos _).le (by norm_num)
  · rw [digit, min_eq_right h, show (9/2:ℝ)*(11/50 - 2*(1-(j.val:ℝ)/m)) =
        99/100 + ((m:ℝ) - j.val) * (-(9/(m:ℝ))) by field_simp; ring, exp_add]
    exact mul_le_mul tilt_bound (le_add_of_nonneg_left (exp_pos _).le)
      (exp_pos _).le (by norm_num)

theorem digit_fine {m : ℕ} (hm : 500 ≤ m) :
    (∑ j : Fin (m+1), exp ((9/2:ℝ) * (11/50 - digit m j))) ≤
      (61/100:ℝ) * ((m:ℝ)+1) := by
  have hp : 0 < m := by omega
  have hm' : (500:ℝ) ≤ m := by exact_mod_cast hm
  refine (sum_le_sum (s := univ) fun j _ => both_sides hp j).trans ?_
  rw [← mul_sum, sum_add_distrib,
    Equiv.sum_comp Fin.revPerm (fun j : Fin (m+1) => exp (-(9/(m:ℝ))) ^ j.val)]
  linarith only [geometric hp, hm']

end
end CubeCrossing

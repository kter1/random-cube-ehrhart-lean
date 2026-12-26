import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two lower bounds for the base in the central Eulerian estimate -/

noncomputable section
namespace CubeCrossing.Eulerian
open Real

/-- The base in the ratio of the nearest odd and even poles, extended at zero. -/
def base (x : ℝ) : ℝ :=
  if x = 0 then 2 / π else (x * (1 + exp (-x)) / (1 - exp (-x))) / √(x ^ 2 + π ^ 2)

private theorem nonneg_of_deriv {f : ℝ → ℝ} (h0 : f 0 = 0) (hd : Differentiable ℝ f)
    (h : ∀ y : ℝ, 0 ≤ y → 0 ≤ deriv f y) : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn
      hd.differentiableOn (fun y hy => h y (interior_subset hy))
  intro t ht
  simpa only [h0] using hm Set.self_mem_Ici (Set.mem_Ici.mpr ht) ht

/-- The difference and its first two derivatives vanish at zero.
Its third derivative is `t * sinh t`. -/
private theorem sinh_bound {t : ℝ} (ht : 0 ≤ t) : 3 * sinh t ≤ t * (2 + cosh t) := by
  have h₂ : ∀ y : ℝ, 0 ≤ y → 0 ≤ y * cosh y - sinh y := by
    refine nonneg_of_deriv (f := fun y => y * cosh y - sinh y) (by simp) (by fun_prop) ?_
    intro y hy
    rw [(((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub (hasDerivAt_sinh y)).deriv]
    linarith only [mul_nonneg hy (sinh_nonneg_iff.mpr hy)]
  have h₁ : ∀ y : ℝ, 0 ≤ y → 0 ≤ y * sinh y - 2 * cosh y + 2 := by
    refine nonneg_of_deriv (f := fun y => y * sinh y - 2 * cosh y + 2)
      (by norm_num) (by fun_prop) ?_
    intro y hy
    rw [((((hasDerivAt_id' y).fun_mul (hasDerivAt_sinh y)).fun_sub
      ((hasDerivAt_cosh y).const_mul 2)).add_const 2).deriv]
    linarith only [h₂ y hy]
  apply sub_nonneg.mp
  refine nonneg_of_deriv (f := fun y => y * (2 + cosh y) - 3 * sinh y)
    (by simp) (by fun_prop) ?_ t ht
  intro y hy
  rw [(((hasDerivAt_id' y).fun_mul ((hasDerivAt_cosh y).const_add 2)).fun_sub
    ((hasDerivAt_sinh y).const_mul 3)).deriv]
  linarith only [h₁ y hy]

/-- Squaring the bound for `sinh` gives the paper's coefficient `2/3`. -/
private theorem numerator_sq {x : ℝ} (hx : 0 < x) :
    4 + 2 * x ^ 2 / 3 ≤ (x * (1 + exp (-x)) / (1 - exp (-x))) ^ 2 := by
  let t := x / 2
  have ht : 0 < t := half_pos hx
  have hs : 0 < sinh t := sinh_pos_iff.mpr ht
  have hd : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hr : x * (1 + exp (-x)) / (1 - exp (-x)) = x * cosh t / sinh t := by
    apply (div_eq_div_iff hd.ne' hs.ne').mpr
    rw [sinh_eq, cosh_eq]
    have he : exp (-x) * exp t = exp (-t) := by
      rw [← exp_add, show -x + t = -t by dsimp [t]; ring]
    linarith only [congrArg (x * ·) he]
  have hm : (2 + cosh t) ^ 2 ≤ 3 * (2 + cosh t ^ 2) := by
    nlinarith only [sq_nonneg (1 - cosh t)]
  have hb := pow_le_pow_left₀ (by positivity) (sinh_bound ht.le) 2
  rw [mul_pow t] at hb
  have h := hb.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg t))
  rw [hr, div_pow, le_div_iff₀ (by positivity), mul_pow, cosh_sq]
  rw [cosh_sq] at h
  dsimp [t] at h ⊢
  linarith only [h]

/-- The central estimate implies the uniform base in (C.1). -/
theorem base_min {x : ℝ} (hx : 0 ≤ x) : 2 / π ≤ base x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, base]
  have hd : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos h))
  rw [base, if_neg h.ne']
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, div_pow, sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hπ : 6 ≤ π ^ 2 := by nlinarith [pi_gt_three]
  linarith only [mul_le_mul_of_nonneg_right (numerator_sq h) (sq_nonneg π),
    mul_le_mul_of_nonneg_right hπ (sq_nonneg x)]

/-- Dropping the hyperbolic cotangent and applying `1 + u ≤ exp u` gives (C.2). -/
theorem base_exp {x : ℝ} (hx : 0 < x) (N : ℕ) :
    exp (-(π ^ 2) * (N : ℝ) / (2 * x ^ 2)) ≤ base x ^ N := by
  rw [show -(π ^ 2) * (N : ℝ) / (2 * x ^ 2) = N * -(π ^ 2 / (2 * x ^ 2)) by ring,
    exp_nat_mul]
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [base, if_neg hx.ne']
  calc
    exp (-(π ^ 2 / (2 * x ^ 2))) ≤ x / √(x ^ 2 + π ^ 2) := by
      apply (sq_le_sq₀ (exp_pos _).le (by positivity)).mp
      rw [sq, ← exp_add, show -(π ^ 2 / (2 * x ^ 2)) + -(π ^ 2 / (2 * x ^ 2)) =
        -(π ^ 2 / x ^ 2) by ring, exp_neg, inv_eq_one_div, div_pow,
        sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (π ^ 2 / x ^ 2)) (sq_nonneg x)
      rw [mul_add, mul_div_cancel₀ _ (by positivity)] at h
      linarith only [h]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      rw [le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx)))]
      exact mul_le_mul_of_nonneg_left (by linarith [exp_pos (-x)]) hx.le

end CubeCrossing.Eulerian

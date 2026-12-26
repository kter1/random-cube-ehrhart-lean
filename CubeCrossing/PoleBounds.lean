import CubeCrossing.Poles
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Central grid estimates for the two pole tails -/

namespace CubeCrossing.Eulerian
noncomputable section
open Real

/-- An integer-power form of Bernoulli, including odd exponents. -/
private theorem bernoulli {y : ℝ} (hy : 1 ≤ y) {N : ℕ} (hn : 2 ≤ N) :
    2 + N * (y^2 - 1) ≤ 2 * y^N := by
  induction N, hn using Nat.le_induction with
  | base => norm_num; linarith
  | succ n hn ih =>
    have h : y ≤ y^n := by simpa using pow_le_pow_right₀ hy (by omega : 1 ≤ n)
    have hh := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy)
    rw [pow_succ y n, Nat.cast_succ]
    nlinarith [sq_nonneg (y-1)]

private theorem series_bound {f : ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i : ℕ, ‖f i‖ ≤ C / ((i+1:ℝ)*(i+2))) :
    Summable f ∧ ‖∑' i, f i‖ ≤ C := by
  have bound (k : ℕ) : ∑ i ∈ Finset.range k, ‖f i‖ ≤ C := by
    have aux (m : ℕ) : ∑ i ∈ Finset.range m, ‖f i‖ ≤ C - C / (m+1:ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        refine (add_le_add ih (hf m)).trans ?_
        have he : (m:ℝ) + 1 + 1 = m+2 := by ring
        rw [he]
        apply le_of_eq
        field_simp
        ring
    exact (aux k).trans (sub_le_self _ (by positivity))
  have summ := summable_of_sum_range_le (fun i => norm_nonneg (f i)) bound
  exact ⟨Summable.of_norm_bounded summ (fun _ => le_rfl),
    (norm_tsum_le_tsum_norm summ).trans (summ.tsum_le_of_sum_range_le bound)⟩

private theorem pole_sq (x t : ℝ) (k : ℤ) :
    ‖(x:ℂ) - ((t:ℂ) + 2*(k:ℂ)) * π * Complex.I‖^2 =
      x^2 + (t + 2*(k:ℝ))^2 * π^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The bound is uniform in the label of a pole beyond the leading term(s). -/
private theorem single {N : ℕ} {x t R c : ℝ} {i : ℕ} {k : ℤ}
    (hn : 2 ≤ N) (hr : 0 < R) (hc : 0 < c)
    (gap : 2*c*((i:ℝ)+1)*(i+2)*R^2 ≤
      N * (x^2 + (t+2*(k:ℝ))^2 * π^2 - R^2)) :
    ‖pole N x t k‖ ≤ (1 / (c*R^N)) / (((i:ℝ)+1)*(i+2)) := by
  let d := ‖(x:ℂ) - ((t:ℂ) + 2*(k:ℂ)) * π * Complex.I‖
  rw [← pole_sq] at gap
  change 2*c*((i:ℝ)+1)*(i+2)*R^2 ≤ N * (d^2 - R^2) at gap
  have h : 0 < (N:ℝ) * (d^2 - R^2) := lt_of_lt_of_le (by positivity) gap
  have hd : R < d := by
    have := pos_of_mul_pos_right h (by positivity)
    have hd0 : 0 ≤ d := norm_nonneg _
    nlinarith
  have hd0 := hr.trans hd
  have hb := bernoulli ((one_le_div hr).mpr hd.le) hn
  have lower : c * ((i:ℝ)+1)*(i+2) ≤ (d/R)^N := by
    have hi : 2*c*((i:ℝ)+1)*(i+2) ≤ (N:ℝ) * ((d/R)^2 - 1) := by
      field_simp
      linarith only [gap]
    linarith
  rw [pole, norm_div, norm_one, norm_pow]
  change 1 / d^N ≤ _
  rw [div_pow, le_div_iff₀ (by positivity)] at lower
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [lower]


/-- Sum estimates on a sequence with its zeroth term removed. -/
private theorem trim {f : ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i : ℕ, ‖f (i+1)‖ ≤ C / ((i+1:ℝ)*(i+2))) :
    Summable f ∧ |(∑' i, f i).re - (f 0).re| ≤ C := by
  obtain ⟨hs, h⟩ := series_bound hc (f := fun i => f (i+1)) hf
  have hs' := (summable_nat_add_iff 1).mp hs
  refine ⟨hs', ?_⟩
  rw [hs'.tsum_eq_zero_add, Complex.add_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans h

/-- Relative error at most one half of the nearest odd pair's amplitude. -/
theorem odd_bound {N : ℕ} {x : ℝ} (hn : 2 ≤ N)
    (hx : x^2 + π^2 ≤ (N:ℝ)*π^2) :
    |(poleSum N x 1).re - (pole N x 1 0 + pole N x 1 (-1)).re| ≤
      1 / (√(x^2 + π^2))^N := by
  let R := √(x^2 + π^2)
  have hr : 0 < R := by unfold R; positivity
  have hr2 : R^2 = x^2 + π^2 := sq_sqrt (by positivity)
  let C := 1 / (2*R^N)
  have hc : 0 ≤ C := by unfold C; positivity
  have bound (i : ℕ) (k : ℤ)
      (hk : (1+2*(k:ℝ))^2 = 1+4*((i:ℝ)+1)*(i+2)) :
      ‖pole N x 1 k‖ ≤ C / ((i+1:ℝ)*(i+2)) := by
    apply single hn hr (by norm_num : (0:ℝ) < 2)
    rw [hr2, hk]
    linarith only [mul_le_mul_of_nonneg_left hx
      (show 0 ≤ ((i:ℝ)+1)*(i+2) by positivity)]
  obtain ⟨s, a⟩ := trim (f := fun i => pole N x 1 i) hc
    (fun i => bound i _ (by push_cast; ring))
  obtain ⟨t, b⟩ := trim (f := fun i => pole N x 1 (-(i+1:ℤ))) hc
    (fun i => bound i _ (by push_cast; ring))
  rw [poleSum, tsum_of_nat_of_neg_add_one (f := pole N x 1) s t, Complex.add_re, Complex.add_re]
  simp only [Nat.cast_zero, zero_add] at a b
  have heq : 1 / R^N = 2*C := by unfold C; ring
  rw [heq, abs_le]
  constructor <;> linarith only [(abs_le.mp a).1, (abs_le.mp a).2,
    (abs_le.mp b).1, (abs_le.mp b).2]

/-- For the even sum a telescoping comparison suffices in place of Basel's sum. -/
theorem even_bound {N : ℕ} {x : ℝ} (hn : 2 ≤ N) (hp : 0 < x)
    (hx : x^2 + π^2 ≤ (N:ℝ)*π^2) :
    (poleSum N x 0).re ≤ 3 / x^N := by
  let C := 1 / (1*x^N)
  have hc : 0 ≤ C := by unfold C; positivity
  have bound (i : ℕ) (k : ℤ) (hk : (k:ℝ)^2 = ((i:ℝ)+1)^2) :
      ‖pole N x 0 k‖ ≤ C / ((i+1:ℝ)*(i+2)) := by
    apply single hn hp (by norm_num : (0:ℝ) < 1)
    rw [zero_add, mul_pow 2 (k:ℝ), hk]
    have h1 : x^2 ≤ (N:ℝ)*π^2 := by linarith [sq_nonneg π]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((i:ℝ)+1)^2 by positivity)
    have h3 : 0 ≤ (i:ℝ)*((i:ℝ)+1)*x^2 := by positivity
    linarith only [h2, h3]
  obtain ⟨s, a⟩ := trim (f := fun i => pole N x 0 i) hc
    (fun i => bound i _ (by push_cast; ring))
  obtain ⟨t, b⟩ := series_bound (f := fun i => pole N x 0 (-(i+1:ℤ))) hc
    (fun i => bound i _ (by push_cast; ring))
  rw [poleSum, tsum_of_nat_of_neg_add_one (f := pole N x 0) s t, Complex.add_re]
  have heq : (pole N x 0 0).re = 1 / x^N := by
    simp [pole, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  rw [Nat.cast_zero, heq] at a
  have bb := (Complex.re_le_norm _).trans b
  unfold C at a bb
  rw [one_mul] at a bb
  simp only [div_eq_mul_inv] at a bb ⊢
  linarith only [(abs_le.mp a).2, bb]

end
end CubeCrossing.Eulerian

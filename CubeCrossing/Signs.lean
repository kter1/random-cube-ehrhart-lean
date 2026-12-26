import CubeCrossing.Central
import CubeCrossing.Descent
import CubeCrossing.QExpansion

/-! # The two Eulerian sign estimates of Part C -/

namespace CubeCrossing.Eulerian
noncomputable section
open Real Polynomial

variable {P : ℝ[X]} {n j : ℕ} {x : ℝ}

theorem descent_formula (hn : 1 ≤ n) : Formula (A n) n :=
  formula_of_series hn (fun _ hz => eval_pos hn hz)
    (fun _ hz => reciprocal hn hz) (fun _ hz => series_eval hn hz)

theorem expansion (hn : 1 ≤ n) : Expansion n :=
  ⟨fun _ hx => qexp_even hn hx, fun _ hx => qexp_odd hn hx⟩

private theorem edge_ratio (hp : Formula P n) (hn : 3 ≤ n)
    (hj : 1 ≤ j) (h : 9*j^2 ≤ n) (lo : (n:ℝ)/j ≤ x) (hi : x ≤ ((n:ℝ)+1)/j) :
    3/5 ≤ ratio P j x := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  have h1 : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 ≤ unsigned n x := tsum_nonneg (fun i => by unfold weight; positivity)
  have h3 : 3/5 * unsigned n x ≤ (-1:ℝ)^(j-1) * signed n x := end_margin hn hj h lo hi
  rw [ratio, le_div_iff₀ (hp.pos _ (exp_pos _)), ← mul_le_mul_iff_right₀ (exp_pos (-x)),
    mul_left_comm, hp.plus x hx, mul_left_comm (exp (-x)), hp.minus x hx,
    mul_left_comm, mul_left_comm ((-1:ℝ)^(j-1))]
  exact mul_le_mul (pow_le_pow_left₀ h1.le (by linarith [exp_pos (-x)]) _) h3
    (by positivity) (by positivity)

private theorem edge_margins (h : 3/5 ≤ ratio P j x) : Margins P n j x := by
  have hπ : 2 / π ≤ 1 := (div_le_one pi_pos).mpr (by linarith [pi_gt_three])
  have h1 : (2/π)^(n+1) ≤ 1 := pow_le_one₀ (by positivity) hπ
  refine ⟨by linarith, fun _ => ?_⟩
  have h2 : exp (-(π^2) * ((n:ℝ)+1) / (2*x^2)) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg π)) (by positivity)) (by positivity)
  linarith

private theorem half_grid (hp : Formula P n) (hn : 3 ≤ n) (hj : 1 ≤ j)
    (hh : 2*j ≤ n+1) : Margins P n j (node n j) := by
  by_cases h : 9*j^2 ≤ n
  · obtain ⟨lo,hi⟩ := end_node hn hj h
    exact edge_margins (edge_ratio hp hn hj h lo hi)
  have hx : 0 ≤ node n j := by
    have ha := node_reflect hj (by omega : j ≤ n)
    by_cases ht : j = n+1-j
    · rw [← ht] at ha
      linarith
    have hb := node_anti (n := n) hj (by omega : j < n+1-j) (by omega)
    linarith
  exact central_margins hp (expansion (by omega)) hn hj (by omega) hx
    (central_node hn hj hh (by omega))

private theorem mirror (hp : Formula P n) (hj : 1 ≤ j) (hjn : j ≤ n) (x : ℝ) :
    ratio P j x = ratio P (n+1-j) (-x) := by
  have hz := (exp_pos (-x)).ne'
  have hs : (-1:ℝ)^(j-1) * (-1:ℝ)^(n-1) = (-1:ℝ)^(n+1-j-1) := by
    rw [← pow_add, show j-1+(n-1) = (n+1-j-1) + 2*(j-1) by omega, pow_add,
      pow_mul]
    norm_num
  have hm : 1 / exp (-x) = exp x := by rw [exp_neg, one_div, inv_inv]
  rw [ratio, ratio, neg_neg, hp.recip _ (neg_ne_zero.mpr hz), hp.recip _ hz,
    one_div_neg_eq_neg_one_div, hm, neg_pow (exp (-x)), ← mul_assoc, ← mul_assoc, hs,
    mul_right_comm _ (exp (-x) ^ (n - 1)), mul_comm (exp (-x) ^ (n-1))]
  exact mul_div_mul_right _ _ (pow_ne_zero _ hz)

/-- The sign lemma for every node, including the midpoint when n is odd. -/
theorem sign_estimates (hn : 3 ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Margins (A n) n j (node n j) := by
  have hp := descent_formula (by omega : 1 ≤ n)
  by_cases hh : 2*j ≤ n+1
  · exact half_grid hp hn hj hh
  have h := half_grid hp hn (by omega : 1 ≤ n+1-j) (by omega)
  rw [node_reflect hj hjn, Margins, ← mirror hp hj hjn, neg_sq] at h
  exact ⟨h.1, fun h0 => h.2 (neg_ne_zero.mpr h0)⟩

/-- Part C, inequality (C.1). -/
theorem sign_uniform (hn : 3 ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    1/4 * (2/π)^(n+1) ≤
      (-1:ℝ)^(j-1) * (A n).eval (-exp (-node n j)) / (A n).eval (exp (-node n j)) :=
  (sign_estimates hn hj hjn).1

/-- Part C, inequality (C.2). -/
theorem sign_local (hn : 3 ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) (hx : node n j ≠ 0) :
    1/4 * exp (-(π^2) * ((n:ℝ)+1) / (2*(node n j)^2)) ≤
      (-1:ℝ)^(j-1) * (A n).eval (-exp (-node n j)) / (A n).eval (exp (-node n j)) :=
  (sign_estimates hn hj hjn).2 hx

end
end CubeCrossing.Eulerian

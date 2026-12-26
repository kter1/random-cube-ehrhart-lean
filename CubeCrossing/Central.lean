import CubeCrossing.PoleBounds
import CubeCrossing.Representation
import CubeCrossing.Hyperbolic
import CubeCrossing.Phase

/-! # Lower bounds on the signed Eulerian ratio in the central region -/

namespace CubeCrossing.Eulerian
noncomputable section
open Real Polynomial Filter Topology

def ratio (P : ℝ[X]) (j : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^(j-1) * P.eval (-exp (-x)) / P.eval (exp (-x))

private theorem odd_lower {n j : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x^2 + π^2 ≤ ((n:ℝ)+1)*π^2)
    (hphase : (7/4) / (√(x^2 + π^2))^(n+1) ≤
      (-1:ℝ)^j * (pole (n+1) x 1 0 + pole (n+1) x 1 (-1)).re) :
    (3/4) / (√(x^2 + π^2))^(n+1) ≤ (-1:ℝ)^j * (poleSum (n+1) x 1).re := by
  have h := odd_bound (N := n+1) (by omega) (x := x) (by push_cast; exact hx)
  obtain ⟨a,b⟩ := abs_le.mp h
  simp only [div_eq_mul_inv] at a b hphase ⊢
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] at hphase ⊢ <;>
    linarith only [a,b,hphase]

private theorem cancel_base {x : ℝ} (hx : 0 < x) (N : ℕ) :
    base x ^ N * (1-exp (-x))^N * (3/x^N) =
      (1+exp (-x))^N * (3/(√(x^2+π^2))^N) := by
  have h : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [base, if_neg hx.ne', div_pow, div_pow, mul_pow]
  field_simp

variable {P : ℝ[X]} {n j : ℕ} {x : ℝ}

private theorem central_pos (hp : Formula P n) (he : Expansion n) (hn : 3 ≤ n)
    (hj : 1 ≤ j) (hx : 0 < x) (hb : x^2 + π^2 ≤ ((n:ℝ)+1)*π^2)
    (hphase : (7/4) / (√(x^2 + π^2))^(n+1) ≤
      (-1:ℝ)^j * (pole (n+1) x 1 0 + pole (n+1) x 1 (-1)).re) :
    1/4 * base x ^ (n+1) ≤ ratio P j x := by
  have ho := odd_lower hn hb hphase
  have hv := even_bound (N := n+1) (by omega) hx (by push_cast; exact hb)
  have h1 : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < base x := lt_of_lt_of_le (by positivity) (base_min hx.le)
  have h3 : (-1:ℝ)^j = (-1:ℝ)^(j-1) * (-1) := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  rw [ratio, le_div_iff₀ (hp.pos _ (exp_pos _)), ← mul_le_mul_iff_right₀ (exp_pos (-x)),
    mul_left_comm, hp.plus x hx, mul_left_comm (exp (-x)), hp.minus x hx, he.even x hx,
    he.odd x hx]
  calc
    _ = (n.factorial:ℝ)/4 * (base x^(n+1) * (1-exp (-x))^(n+1)) *
        (poleSum (n+1) x 0).re := by ring
    _ ≤ (n.factorial:ℝ)/4 * (base x^(n+1) * (1-exp (-x))^(n+1)) * (3/x^(n+1)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = ((1+exp (-x))^(n+1) * n.factorial) * ((3/4) / (√(x^2 + π^2))^(n+1)) := by
      rw [mul_assoc, cancel_base hx]
      ring
    _ ≤ ((1+exp (-x))^(n+1) * n.factorial) * ((-1:ℝ)^j * (poleSum (n+1) x 1).re) :=
      mul_le_mul_of_nonneg_left ho (by positivity)
    _ = _ := by rw [h3]; ring


/-- Both lower bounds, in logarithmic coordinates. -/
def Margins (P : ℝ[X]) (n j : ℕ) (x : ℝ) : Prop :=
  1/4 * (2/π)^(n+1) ≤ ratio P j x ∧
  (x ≠ 0 → 1/4 * exp (-(π^2) * ((n:ℝ)+1) / (2*x^2)) ≤ ratio P j x)

private theorem continuous_ratio (hp : Formula P n) (j : ℕ) :
    Continuous (ratio P j) := by
  have hc : Continuous (fun y => P.eval y) :=
    continuous_iff_continuousAt.mpr (fun y => (P.hasDerivAt y).continuousAt)
  exact (continuous_const.mul (hc.comp (Real.continuous_exp.comp continuous_id.neg).neg)).div
    (hc.comp (Real.continuous_exp.comp continuous_id.neg)) (fun _ => (hp.pos _ (exp_pos _)).ne')

private theorem at_midpoint (hp : Formula P n) (he : Expansion n) (hn : 3 ≤ n)
    (hj : 1 ≤ j) (hb : (0:ℝ)^2 + π^2 < ((n:ℝ)+1)*π^2)
    (hphase : (-1:ℝ)^j * (pole (n+1) 0 1 0 + pole (n+1) 0 1 (-1)).re =
      2 / (√((0:ℝ)^2 + π^2))^(n+1)) :
    1/4 * (2/π)^(n+1) ≤ ratio P j 0 := by
  have hc : ContinuousAt (fun y : ℝ => (7/4) / (√(y^2 + π^2))^(n+1)) 0 := by
    fun_prop (disch := positivity)
  have cp (k : ℤ) (hk : k = 0 ∨ k = -1) :
      ContinuousAt (fun y : ℝ => pole (n+1) y 1 k) 0 := by
    unfold pole
    apply continuousAt_const.div (by fun_prop)
    rcases hk with rfl|rfl <;> norm_num [Complex.I_ne_zero, Real.pi_ne_zero]
  have cq : ContinuousAt (fun y : ℝ =>
      (-1:ℝ)^j * (pole (n+1) y 1 0 + pole (n+1) y 1 (-1)).re) 0 :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      ((cp _ (Or.inl rfl)).add (cp _ (Or.inr rfl))))
  have ha := hc.eventually_lt cq (by
    rw [hphase]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity))
  have hb' : ∀ᶠ y : ℝ in 𝓝 0, y^2 + π^2 < ((n:ℝ)+1)*π^2 :=
    (show ContinuousAt (fun y : ℝ => y^2+π^2) 0 by fun_prop).eventually_lt
      continuousAt_const hb
  have ht : Tendsto (ratio P j) (𝓝[>] 0) (𝓝 (ratio P j 0)) :=
    (continuous_ratio hp j).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds,
    hb'.filter_mono nhdsWithin_le_nhds] with y hy hy' hy''
  change 0 < y at hy
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (base_min hy.le) _) (by norm_num))
    (central_pos hp he hn hj hy hy''.le hy'.le)

theorem central_margins (hp : Formula P n) (he : Expansion n) (hn : 3 ≤ n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hx : 0 ≤ node n j)
    (hb : node n j ^ 2 + π^2 < ((n:ℝ)+1)*π^2) :
    Margins P n j (node n j) := by
  have hphase := phase hj hjn
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx] at hb hphase ⊢
    exact ⟨at_midpoint hp he hn hj hb hphase, fun h => (h rfl).elim⟩
  have h := central_pos hp he hn hj hx hb.le (by
    rw [hphase]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have h' := base_exp hx (n+1)
  rw [Nat.cast_succ] at h'
  exact ⟨le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (base_min hx.le) _) (by norm_num)) h,
    fun _ => le_trans (mul_le_mul_of_nonneg_left h' (by norm_num)) h⟩

end
end CubeCrossing.Eulerian

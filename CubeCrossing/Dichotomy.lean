import CubeCrossing.Grid
import CubeCrossing.Arithmetic
import CubeCrossing.ThreePoint

/-!
# The two missing roots

We use the three evaluations at u = 0, 1, 3 in place of Laguerre's inequality
at a critical point. A zero in the interior requires a separate argument,
handled by the integer minimal polynomial.
-/

namespace CubeCrossing
open Polynomial Set

variable {n : ℕ} {P : ℤ[X]} {S ε : ℝ}

/-- When the dip test fails, the value at 3 exceeds the cube of the value
at 1. In particular the endpoint 3 cannot be a zero. -/
theorem endpoint_gap (he : ε ≤ 1/20) (h : AtRank P n S ε) (hd : ¬ Dip P S) :
    0 ≤ (realPoly P).eval (-1/S) ∧
    ((realPoly P).eval (-1/S))^3 < (realPoly P).eval (-3/S) := by
  have h0 : 0 ≤ (realPoly P).eval (-1/S) :=
    le_of_not_gt (fun hneg => hd ⟨1, by norm_num, by norm_num, hneg⟩)
  have h1 := abs_le.mp (h.small 1 (by norm_num) (by norm_num))
  have h3 := abs_le.mp (h.small 3 (by norm_num) le_rfl)
  have hb := abs_le.mp h.quadratic
  have e1 := expand_eval P S (by norm_num : (0:ℝ) < 1)
  have e3 := expand_eval P S (by norm_num : (0:ℝ) < 3)
  set v := (realPoly P).eval (-1/S)
  have hv : v ≤ 21/10 := by linarith only [e1, he, hb.2, h1.2, h.linear]
  have hv2 := pow_le_pow_left₀ h0 hv 2
  have hv3 := mul_le_mul_of_nonneg_right hv2 h0
  refine ⟨h0, ?_⟩
  linarith only [hv, hv3, e1, e3, hb.1, h3.1, h1.2, he]

private theorem nonnegative_on (hs : 0 < S) (hd : ¬ Dip P S) (x : ℝ)
    (hx : x ∈ Ioo (-3/S) 0) : 0 ≤ (realPoly P).eval x := by
  have hu := mul_pos (neg_pos.mpr hx.2) hs
  have h3 : -x * S ≤ 3 := by linarith only [(div_lt_iff₀ hs).mp hx.1]
  apply le_of_not_gt
  intro neg
  refine hd ⟨-x*S, hu, h3, ?_⟩
  rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hs.ne']
  exact neg

private theorem positive_inside (hS : 3 < S) (h : AtRank P n S ε) (hd : ¬ Dip P S)
    (s : Finset ℝ) (hdeg : P.natDegree = s.card + 2)
    (hr : ∀ y ∈ s, y < -3/S ∧ (realPoly P).eval y = 0)
    (x : ℝ) (hx : x ∈ Ioo (-3/S) 0) : 0 < (realPoly P).eval x := by
  have hs : 0 < S := by linarith
  rcases (nonnegative_on hs hd x hx).eq_or_lt with hz | hpos
  · have hmin : IsMinOn (fun t => (realPoly P).eval t) (Ioo (-3/S) 0) x := by
      intro y hy
      exact hz.symm.le.trans (nonnegative_on hs hd y hy)
    have hlocal := hmin.isLocalMin (Ioo_mem_nhds hx.1 hx.2)
    have hder := hlocal.hasDerivAt_eq_zero ((realPoly P).hasDerivAt x)
    have hsmall : -1 < -3/S := (lt_div_iff₀ hs).mpr (by linarith)
    exact (no_small_double P h.monic x (hsmall.trans hx.1) hx.2 hz.symm hder s
      (fun y hy => ⟨(hr y hy).1.trans hx.1, (hr y hy).2⟩) hdeg).elim
  · exact hpos

/-- Failure of the test forces exactly one conjugate pair and excludes
even a polynomial which splits with repeated real roots. -/
theorem no_dip (hn : 3 ≤ n) (hS : 3 < S) (he : ε ≤ 1/20)
    (h : AtRank P n S ε) (hd : ¬ Dip P S) :
    ¬ (realPoly P).Splits ∧ OnePair (realPoly P) := by
  have hs : 0 < S := by linarith
  obtain ⟨c, hc, _, grid⟩ := h.brackets
  obtain ⟨s, hcard, hr⟩ := grid.roots
  have hdeg : P.natDegree = s.card + 2 := by rw [h.degree, hcard]; omega
  have hi := positive_inside hS h hd s hdeg
    (fun y hy => ⟨(hr y hy).1.trans hc, (hr y hy).2⟩)
  obtain ⟨h1, h3⟩ := endpoint_gap he h hd
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → 0 < (realPoly P).eval (-u/S) := by
    intro u hu hu3
    rcases hu.eq_or_lt with rfl | hu
    · simp [at_zero h]
    rcases hu3.eq_or_lt with rfl | hu3
    · exact lt_of_le_of_lt (pow_nonneg h1 3) h3
    exact hi _ ⟨div_lt_div_of_pos_right (neg_lt_neg hu3) hs,
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) hs⟩
  have hnsp : ¬ (realPoly P).Splits := by
    intro hsp
    have ht := three_point _ hsp S hs hpos
    rw [at_zero h, one_pow, one_mul] at ht
    exact h3.not_ge ht
  have hneg : -3/S < 0 := div_neg_of_neg_of_pos (by norm_num) hs
  exact ⟨hnsp, one_pair _ s
    (fun y hy => ⟨(hr y hy).1.trans (hc.trans hneg), (hr y hy).2⟩)
    ((realPoly_degree P).trans hdeg) hnsp⟩

theorem simple_iff_dip (hn : 3 ≤ n) (hS : 3 < S) (he : ε ≤ 1/20) (h : AtRank P n S ε) :
    SimpleNegative (realPoly P) ↔ Dip P S := by
  refine ⟨fun hr => ?_, dip_simple hn (by linarith) h⟩
  by_contra hd
  exact (no_dip hn hS he h hd).1 (simple_splits hr)

end CubeCrossing

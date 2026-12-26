import CubeCrossing.Setup

/-! # Persistence and location of the two tests
A negative value at a single witness u suffices. Keeping that same witness
at the next rank avoids differentiating, or even choosing, the minimizer.
-/

namespace CubeCrossing
open Polynomial

variable {n : ℕ} {P Q : ℤ[X]} {S ε : ℝ}

theorem lc_lower (hn : 3 ≤ n) (hs : 0 < S) (h : AtRank P n S ε)
    (hl : StrictLC P) : 1 - ε < a P S := by
  have hb := (lc_iff hn hs h).mp hl
  have he := (abs_le.mp h.quadratic).1
  have hε := (abs_nonneg _).trans h.quadratic
  by_contra! ha
  have h1 : a P S ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h.linear.le]

theorem lc_upper (hn : 3 ≤ n) (hs : 0 < S) (h : AtRank P n S ε)
    (ha : 1 + ε < a P S) : StrictLC P := by
  apply (lc_iff hn hs h).mpr
  have he := (abs_le.mp h.quadratic).2
  have hε := (abs_nonneg _).trans h.quadratic
  nlinarith [sq_nonneg (a P S - 1)]

theorem lc_persists (hn : 3 ≤ n) (hs : 0 < S) (he : ε ≤ 1/20)
    (hp : AtRank P n S ε) (hq : AtRank Q n S ε) (step : Insertion P Q S)
    (hl : StrictLC P) : StrictLC Q := by
  have ha := lc_lower hn hs hp hl
  have hb := (lc_iff hn hs hp).mp hl
  apply (lc_iff hn hs hq).mpr
  rw [step.linear]
  have hδ : 0 < 1 / S := by positivity
  have hbig : 1/2 < a P S := by linarith
  nlinarith only [hb, (abs_le.mp step.quadratic).2, mul_lt_mul_of_pos_right hbig hδ,
    sq_nonneg (1 / S), hδ]

theorem dip_lower (h : AtRank P n S ε) (hd : Dip P S) : 2 - 4*ε < a P S := by
  obtain ⟨u, hu, h3, hneg⟩ := hd
  rw [expand_eval P S hu] at hneg
  have hε := (abs_nonneg _).trans h.quadratic
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp h.quadratic).1 (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp (h.small u hu h3)).1 hu.le
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε hu.le)
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [h1, h2, h4, hneg, sq_nonneg (u-1)]

theorem dip_upper (h : AtRank P n S ε) (ha : 2 + 2*ε < a P S) : Dip P S := by
  have hi : (0 : ℝ) < 1 := by norm_num
  have hj : (1 : ℝ) ≤ 3 := by norm_num
  refine ⟨1, hi, hj, ?_⟩
  rw [expand_eval P S hi]
  linarith only [ha, (abs_le.mp h.quadratic).2, (abs_le.mp (h.small 1 hi hj)).2]

/-- Quantitative insertion bound on the interval, including the endpoint 3. -/
theorem eval_step (hs : 0 < S) (step : Insertion P Q S) {u : ℝ}
    (hu : 0 < u) (h3 : u ≤ 3) :
    (realPoly Q).eval (-u/S) ≤ (realPoly P).eval (-u/S) - (1/S) * u / 5 := by
  rw [expand_eval P S hu, expand_eval Q S hu, step.linear]
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp step.quadratic).2 (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp (step.remainder u hu h3)).2 hu.le
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1/S)*u by positivity)
  linarith only [h1, h2, h4]

theorem dip_persists (hs : 0 < S) (step : Insertion P Q S) (hd : Dip P S) : Dip Q S := by
  obtain ⟨u, hu, h3, hv⟩ := hd
  refine ⟨u, hu, h3, (eval_step hs step hu h3).trans_lt ?_⟩
  exact (sub_lt_self _ (by positivity)).trans hv

end CubeCrossing

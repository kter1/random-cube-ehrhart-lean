import CubeCrossing.Grid
import CubeCrossing.Angles

/-! # From alternating signs on the cotangent grid to ordered root brackets -/

namespace CubeCrossing.Eulerian
open Polynomial

/-- Positive magnitude of the j-th evaluation point. -/
noncomputable def z (n j : ℕ) : ℝ := Real.exp (-node n j)

theorem z_strict {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    z n i < z n j :=
  Real.exp_lt_exp.mpr (neg_lt_neg (node_anti hi hij hj))

private theorem adjacent_negative {a b : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (ha : 0 < (-1 : ℝ) ^ j * a) (hb : 0 < (-1 : ℝ) ^ (j - 1) * b) : a * b < 0 := by
  have hs : (-1 : ℝ) ^ j = -1 * (-1 : ℝ) ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have h := mul_pos ha hb
  rw [mul_mul_mul_comm, hs, mul_assoc (-1 : ℝ), ← mul_pow] at h
  simpa using h

/-- Enumerate the brackets from left to right, starting at the largest index. -/
theorem alternating_grid {P : ℝ[X]} {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    (h : ∀ j, k ≤ j → j ≤ n → 0 < (-1 : ℝ) ^ (j - 1) * P.eval (-z n j)) :
    Grid P (n - k) (-z n k) := by
  have hz {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : z n i ≤ z n j := by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (z_strict hi hij hj).le
  refine ⟨fun i => -z n (n - i.val), fun i => -z n (n - i.val - 1), ?_, ?_⟩
  · intro i
    have hi : i.val + k < n := (Nat.add_lt_add_right i.isLt k).trans_eq (Nat.sub_add_cancel hn)
    refine ⟨neg_lt_neg (z_strict (by omega) (by omega) (by omega)),
      neg_le_neg (hz hk (by omega) (by omega)), ?_⟩
    exact adjacent_negative (j := n - i.val - 1) (by omega)
      (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
  · intro i j hij
    exact neg_le_neg (hz (by omega) (by omega) (by omega))

/-- At the third node the polynomial is positive, as required by the two-root dip test. -/
theorem third_grid {P : ℝ[X]} {n : ℕ} (hn : 3 ≤ n)
    (h : ∀ j, 3 ≤ j → j ≤ n → 0 < (-1 : ℝ) ^ (j - 1) * P.eval (-z n j)) :
    0 < P.eval (-z n 3) ∧ Grid P (n - 3) (-z n 3) := by
  refine ⟨?_, alternating_grid (by decide) hn h⟩
  simpa using h 3 le_rfl hn

/-- Alternation on the whole grid gives as many distinct negative roots as the degree. -/
theorem full_grid {P : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hd : P.natDegree = n - 1)
    (h : ∀ j, 1 ≤ j → j ≤ n → 0 < (-1 : ℝ) ^ (j - 1) * P.eval (-z n j)) :
    SimpleNegative P := by
  obtain ⟨s, hs, hr⟩ := (alternating_grid le_rfl hn h).roots
  refine ⟨s, hs.trans hd.symm, fun y hy => ?_⟩
  exact ⟨(hr y hy).1.trans (neg_lt_zero.mpr (Real.exp_pos _)), (hr y hy).2⟩

end CubeCrossing.Eulerian

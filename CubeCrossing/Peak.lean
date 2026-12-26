import CubeCrossing.Descent
import Mathlib.Tactic.Linarith

/-! # Symmetry and quantitative log-concavity of the Eulerian rows

The Eulerian recurrence preserves a relative log-concavity margin of at least
the reciprocal of the row length. This supplies a choice of evaluation point
at which any given term in the lower half is maximal.
-/

namespace CubeCrossing.Eulerian
open Polynomial Finset

private theorem coeff_step (n i : ℕ) (hi : 1 ≤ i) :
    (A (n+1)).coeff i =
      ((i:ℝ)+1) * (A n).coeff i + ((n:ℝ)+1-i) * (A n).coeff (i-1) := by
  have h := A_coeff_succ n (i-1)
  rw [Nat.sub_add_cancel hi, Nat.cast_sub hi] at h
  push_cast at h
  rw [h]
  ring

theorem coeff_mirror {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i < n) :
    (A n).coeff (n-1-i) = (A n).coeff i := by
  induction n, hn using Nat.le_induction generalizing i with
  | base => rw [show i = 0 by omega]
  | succ n hn ih =>
    have edge : (A (n+1)).coeff n = 1 := by
      have h := A_coeff_succ n (n-1)
      have hs := ih (i := 0) hn
      rw [Nat.sub_zero, A_coeff_zero] at hs
      rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, A_coeff_vanish hn _ le_rfl, hs] at h
      simpa using h
    rw [Nat.add_sub_cancel]
    by_cases hz : i = 0
    · simp [hz, edge]
    by_cases he : i = n
    · simp [he, edge]
    have il : 1 ≤ i := by omega
    have ir : i < n := by omega
    have ha := ih ir
    have hb := ih (i := i-1) (by omega)
    rw [show n-1-(i-1) = n-i by omega] at hb
    rw [coeff_step n (n-i) (by omega), coeff_step n i il, hb,
      show n-i-1 = n-1-i by omega, ha, Nat.cast_sub ir.le]
    ring

/-- The cross terms in the recurrence are controlled by the two adjacent comparisons. -/
private theorem recurrence_bound {n p q a b c d : ℝ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : p ≤ n) (hv : q ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : n * (c*a) ≤ (n-1)*b^2) (h₂ : n * (b*d) ≤ (n-1)*a^2) :
    n * (((p-1)*b + (q+1)*c) * ((p+1)*d + (q-1)*a)) ≤
      (n-1) * (p*a+q*b)^2 := by
  have hn' : 0 < n := by linarith
  have h₃ : n^2 * (c*d) ≤ (n-1)^2 * (a*b) := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    have h := mul_le_mul h₁ h₂ (by positivity) (by exact (by positivity : 0 ≤ n * (c*a)).trans h₁)
    linarith only [h]
  have h₄ : 0 ≤ 2*n*(p+q) - (p+1)*(q+1) := by
    have h₅ := mul_le_mul (show p+1 ≤ 2*p by linarith) (show q+1 ≤ 2*q by linarith)
      (by positivity) (by positivity)
    linarith only [h₅, mul_le_mul_of_nonneg_right hu (show 0 ≤ q by positivity),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ p by positivity)]
  apply le_of_mul_le_mul_left _ hn'
  have m₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ n*(q-1)*(q+1) by
    exact mul_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hq)) (by positivity))
  have m₂ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ n*(p-1)*(p+1) by
    exact mul_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hp)) (by positivity))
  have m₃ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (p+1)*(q+1) by positivity)
  have m₄ := mul_nonneg h₄ (mul_pos ha hb).le
  have m₅ := mul_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hn)) (sq_nonneg (a-b))
  linarith only [m₁, m₂, m₃, m₄, m₅]

/-- A quantitative log-concavity margin of at least 1/n at every interior index. -/
theorem row_margin {n i : ℕ} (hn : 1 ≤ n) (il : 1 ≤ i) (ir : i+1 < n) :
    (n:ℝ) * ((A n).coeff (i-1) * (A n).coeff (i+1)) ≤
      ((n:ℝ)-1) * (A n).coeff i ^ 2 := by
  induction n, hn using Nat.le_induction generalizing i with
  | base => omega
  | succ n hn ih =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have il' : (1:ℝ) ≤ i := by exact_mod_cast il
    have ir' : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.le_of_lt_succ ir
    have ha := A_coeff_pos hn i (by omega)
    have hb := A_coeff_pos hn (i-1) (by omega)
    let c : ℝ := if i = 1 then 0 else (A n).coeff (i-2)
    have hc : 0 ≤ c := by
      unfold c
      split
      · exact le_rfl
      · exact (A_coeff_pos hn _ (by omega)).le
    have hd : 0 ≤ (A n).coeff (i+1) := by
      rcases lt_or_ge (i+1) n with h | h
      · exact (A_coeff_pos hn _ h).le
      · exact (A_coeff_vanish hn _ h).ge
    have h₁ : (n:ℝ) * (c*(A n).coeff i) ≤ ((n:ℝ)-1) * (A n).coeff (i-1)^2 := by
      by_cases hi : i = 1
      · simp only [c, if_pos hi, zero_mul, mul_zero]
        exact mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg _)
      have hh := ih (i := i-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel il] at hh
      simpa only [c, if_neg hi, Nat.sub_sub] using hh
    have h₂ : (n:ℝ) * ((A n).coeff (i-1)*(A n).coeff (i+1)) ≤
        ((n:ℝ)-1)*(A n).coeff i ^ 2 := by
      rcases lt_or_ge (i+1) n with h | h
      · exact ih il h
      · rw [A_coeff_vanish hn _ h, mul_zero, mul_zero]
        exact mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg _)
    have hm : (A (n+1)).coeff (i-1) =
        ((i:ℝ)+1-1)*(A n).coeff (i-1) + ((n:ℝ)+1-i+1)*c := by
      by_cases hi : i = 1
      · simp [c, hi]
      · rw [coeff_step n (i-1) (by omega), Nat.cast_sub il]
        simp only [c, if_neg hi, Nat.sub_sub, Nat.cast_one]
        ring
    have hp : (A (n+1)).coeff (i+1) =
        ((i:ℝ)+1+1)*(A n).coeff (i+1) + ((n:ℝ)+1-i-1)*(A n).coeff i := by
      rw [A_coeff_succ]; ring
    have h : (n:ℝ)*((A (n+1)).coeff (i-1)*(A (n+1)).coeff (i+1)) ≤
        ((n:ℝ)-1)*(A (n+1)).coeff i ^ 2 := by
      rw [hm, hp, coeff_step n i il]
      exact recurrence_bound hn' (by linarith) (by linarith) ir' (by linarith)
        ha hb hc hd h₁ h₂
    have h' : (A (n+1)).coeff (i-1)*(A (n+1)).coeff (i+1) ≤ (A (n+1)).coeff i ^ 2 := by
      apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < n)
      linarith only [h, sq_nonneg ((A (n+1)).coeff i)]
    rw [Nat.cast_succ]
    linarith only [h, h']

theorem row_concavity {n i : ℕ} (hn : 1 ≤ n) (il : 1 ≤ i) (ir : i+1 < n) :
    (A n).coeff (i-1) * (A n).coeff (i+1) ≤ (A n).coeff i ^ 2 := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [row_margin hn il ir, sq_nonneg ((A n).coeff i)]

private theorem ratio_mono {n i j : ℕ} (hn : 1 ≤ n) (il : 1 ≤ i) (ij : i ≤ j) (jr : j < n) :
    (A n).coeff (i-1) / (A n).coeff i ≤ (A n).coeff (j-1) / (A n).coeff j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    apply le_trans (ih (by omega))
    rw [Nat.add_sub_cancel, div_le_div_iff₀ (A_coeff_pos hn _ (by omega)) (A_coeff_pos hn _ jr)]
    rw [← sq]
    exact row_concavity hn (by omega) jr

private theorem ratio_le_one {n i : ℕ} (hn : 1 ≤ n) (il : 1 ≤ i) (half : 2*i ≤ n-1) :
    (A n).coeff (i-1) / (A n).coeff i ≤ 1 := by
  have hi := A_coeff_pos hn i (by omega)
  have hm := A_coeff_pos hn (i-1) (by omega)
  have hs := ratio_mono (j := n-i) hn il (by omega) (by omega)
  have hs' := coeff_mirror hn (i := i-1) (by omega)
  rw [show n-1-(i-1) = n-i by omega] at hs'
  rw [show n-i-1 = n-1-i by omega, coeff_mirror hn (by omega : i < n), hs',
    div_le_div_iff₀ hi hm] at hs
  rw [div_le_one hi]
  nlinarith only [hs, hi, hm]

private theorem peak_ratio {n i : ℕ} (hn : 2 ≤ n) (half : 2*i ≤ n-1) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ i → (A n).coeff (j-1) / (A n).coeff j ≤ z) ∧
      (∀ j : ℕ, i < j → j < n → z ≤ (A n).coeff (j-1) / (A n).coeff j) := by
  have hn' : 1 ≤ n := by omega
  by_cases hi : i = 0
  · refine ⟨min 1 ((A n).coeff 0 / (A n).coeff 1), lt_min zero_lt_one
      (div_pos (A_coeff_pos hn' _ (by omega)) (A_coeff_pos hn' _ (by omega))),
      min_le_left _ _, fun j _ _ => by omega, ?_⟩
    intro j ij jr
    exact (min_le_right _ _).trans (ratio_mono hn' le_rfl (by omega) jr)
  · have il : 1 ≤ i := by omega
    exact ⟨_, div_pos (A_coeff_pos hn' _ (by omega)) (A_coeff_pos hn' _ (by omega)),
      ratio_le_one hn' il half, fun j jl ji => ratio_mono hn' jl ji (by omega),
      fun j ij jr => ratio_mono hn' il ij.le jr⟩

/-- At a suitable z ≤ 1 the ith weighted coefficient is a largest term of Aₙ(z).
The endpoint i = 0 is included. -/
theorem peak {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) (half : 2*i ≤ n-1) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ (A n).eval z ≤ (n:ℝ) * ((A n).coeff i * z^i) := by
  by_cases he : n = 1
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [show i = 0 by omega, he]
    simp
  obtain ⟨z, hz, h1, hleft, hright⟩ := peak_ratio (n := n) (by omega) half
  refine ⟨z, hz, h1, ?_⟩
  let f := fun j : ℕ => (A n).coeff j * z^j
  have left (j : ℕ) (ji : j < i) : f j ≤ f (j+1) := by
    have h := hleft (j+1) (by omega) ji
    rw [Nat.add_sub_cancel, div_le_iff₀ (A_coeff_pos hn _ (by omega))] at h
    unfold f
    rw [pow_succ', ← mul_assoc, mul_comm ((A n).coeff (j+1))]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have right (j : ℕ) (ij : i ≤ j) (jr : j+1 < n) : f (j+1) ≤ f j := by
    have h := hright (j+1) (by omega) jr
    rw [Nat.add_sub_cancel, le_div_iff₀ (A_coeff_pos hn _ jr)] at h
    unfold f
    rw [pow_succ', ← mul_assoc, mul_comm ((A n).coeff (j+1))]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have peakAt (j : ℕ) (jr : j < n) : f j ≤ f i := by
    rcases le_total i j with h | h
    · induction j, h using Nat.le_induction with
      | base => exact le_rfl
      | succ j ij ih => exact (right j ij jr).trans (ih (by omega))
    · have aux (k : ℕ) (jk : j ≤ k) (ki : k ≤ i) : f j ≤ f k := by
        induction k, jk using Nat.le_induction with
        | base => exact le_rfl
        | succ k jk ih => exact (ih (by omega)).trans (left k ki)
      exact aux i h le_rfl
  have hdeg : (A n).natDegree < n := by rw [A_natDegree hn]; omega
  rw [eval_eq_sum_range' hdeg]
  calc
    _ ≤ ∑ _j ∈ range n, f i := sum_le_sum (fun j hj => peakAt j (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end CubeCrossing.Eulerian

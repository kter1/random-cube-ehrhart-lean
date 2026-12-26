import CubeCrossing.Digit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! # Counting mesh points below the coverage threshold -/

namespace CubeCrossing
noncomputable section
open Real Finset

/-- Words in the dilation mesh whose tent sum is below the worst allowed cutoff. -/
def bad (n m : ℕ) : Finset (Fin n → Fin (m+1)) :=
  univ.filter (fun y => ∑ i, digit m (y i) < 11/50 * (n:ℝ))

/-- Each bad word has weight at least one. The full weighted sum factors
over the coordinates of the word. -/
private theorem tilted (n : ℕ) {m : ℕ} {t c : ℝ} (ht : 0 ≤ t)
    (h : (∑ j : Fin (m+1), exp (t * (11/50 - digit m j))) ≤ c * ((m:ℝ)+1)) :
    ((bad n m).card : ℝ) ≤ c^n * ((m:ℝ)+1)^n := by
  let w (j : Fin (m+1)) := exp (t * (11/50 - digit m j))
  have hw (y : Fin n → Fin (m+1)) (hy : y ∈ bad n m) : 1 ≤ ∏ i, w (y i) := by
    have hy' := (mem_filter.mp hy).2
    unfold w
    rw [← exp_sum, one_le_exp_iff, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_nonneg ht (by linarith only [hy'])
  calc
    _ = ∑ _y ∈ bad n m, (1:ℝ) := by simp
    _ ≤ ∑ y ∈ bad n m, ∏ i, w (y i) := sum_le_sum hw
    _ ≤ ∑ y : Fin n → Fin (m+1), ∏ i, w (y i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        prod_nonneg (fun _ _ => (exp_pos _).le))
    _ = (∑ j : Fin (m+1), w j)^n := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin (m+1)) => w j)]
      simp
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => (exp_pos _).le)) h n

theorem bad_coarse (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ((bad n m).card : ℝ) ≤ (98/100:ℝ)^n * ((m:ℝ)+1)^n :=
  tilted n (by norm_num : (0:ℝ) ≤ 1/2) (digit_coarse hm)

theorem bad_fine (n : ℕ) {m : ℕ} (hm : 500 ≤ m) :
    ((bad n m).card : ℝ) ≤ (61/100:ℝ)^n * ((m:ℝ)+1)^n :=
  tilted n (by norm_num : (0:ℝ) ≤ 9/2) (digit_fine hm)

end
end CubeCrossing

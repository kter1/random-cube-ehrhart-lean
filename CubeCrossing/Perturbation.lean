import CubeCrossing.Coefficients
import CubeCrossing.Signs
import CubeCrossing.Transfer

/-! # A coefficientwise perturbation theorem on the whole Eulerian grid -/

namespace CubeCrossing.Eulerian
open Polynomial Real

variable {P : ℝ[X]} {n j : ℕ}

theorem transfer_sign {δ : ℝ} (hn : 1 ≤ n)
    (bound : δ ≤ ratio (A n) j (node n j))
    (err : |P.eval (-z n j) - (A n).eval (-z n j)| < δ * (A n).eval (z n j)) :
    0 < (-1:ℝ)^(j-1) * P.eval (-z n j) := by
  have h := err.trans_le ((le_div_iff₀ (eval_pos hn (exp_pos (-node n j)))).mp bound)
  change |P.eval (-z n j) - (A n).eval (-z n j)| <
    (-1:ℝ)^(j-1) * (A n).eval (-z n j) at h
  rcases neg_one_pow_eq_or ℝ (j-1) with he | he <;> rw [he] at h ⊢ <;>
    linarith only [(abs_lt.mp h).1, (abs_lt.mp h).2]

/-- Part C's sufficient radius. The strict coefficient condition is used at all indices. -/
theorem perturbation (hn : 3 ≤ n) (hd : P.natDegree = n-1)
    (h : ∀ i : ℕ, i < n → |P.coeff i / (A n).coeff i - 1| < 1/4 * (2/π)^(n+1)) :
    Grid P (n-1) (-z n 1) ∧ SimpleNegative P := by
  have hn' : 1 ≤ n := by omega
  have signs (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      0 < (-1:ℝ)^(j-1) * P.eval (-z n j) :=
    transfer_sign hn' (sign_uniform hn hj hjn) (eval_close hn' hd.le (exp_pos _) h)
  exact ⟨alternating_grid le_rfl hn' signs, full_grid hn' hd signs⟩

theorem descent_simple (hn : 3 ≤ n) : SimpleNegative (A n) := by
  have hn' : 1 ≤ n := by omega
  apply (perturbation hn (A_natDegree hn') ?_).2
  intro i hi
  rw [div_self (A_coeff_pos hn' i hi).ne', sub_self, abs_zero]
  positivity

end CubeCrossing.Eulerian

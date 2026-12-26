import CubeCrossing.Packaging
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # The geometric factor for a finite family of shifted cones -/

namespace CubeCrossing.Cone
open Polynomial Finset

private theorem product_sum {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {s t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (s*t) := by
  exact hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    hf.summable.norm hg.summable.norm)

private theorem shift_series (k : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun s : Fin k → ℕ => z ^ (∑ i, s i)) ((1-z)⁻¹ ^ k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hg := hasSum_geometric_of_lt_one hz.le hz'
    have prod := product_sum hg ih
    rw [pow_succ', ← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).hasSum_iff]
    apply prod.congr_fun
    intro p
    simp [Function.comp_apply, Fin.sum_univ_succ, pow_add]

/-- Each atom contributes the product of n+1 independent geometric series,
shifted up by its degree. Group their union by total height. -/
theorem enumerator_hasSum (n : ℕ) {ι : Type} [Finite ι] (d : ι → ℕ)
    {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    HasSum (fun m : ℕ => losses n d m * z^m) ((enumerator d).eval z / (1-z)^(n+1)) := by
  letI := Fintype.ofFinite ι
  let ht : ι × Shifts n → ℕ := fun p => d p.1 + ∑ i, p.2 i
  have hs := shift_series (n+1) hz hz'
  have ha := hasSum_fintype (fun a => z ^ d a)
  have hp := product_sum ha hs
  have h : HasSum (fun p : ι × Shifts n => z ^ ht p)
      ((enumerator d).eval z / (1-z)^(n+1)) := by
    rw [enumerator_eval, div_eq_mul_inv, ← inv_pow]
    exact hp.congr_fun (fun p => pow_add _ _ _)
  apply (h.tsum_fiberwise ht).congr_fun
  intro m
  change losses n d m * z^m = ∑' p : Fibre n d m, z ^ ht p.val
  rw [tsum_congr (g := fun _ : Fibre n d m => z^m) (fun p => congrArg (z ^ ·) p.property),
    tsum_const, nsmul_eq_mul]
  rfl

theorem enumerator_series (n : ℕ) {ι : Type} [Finite ι] (d : ι → ℕ)
    {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    (enumerator d).eval z = (1-z)^(n+1) * (∑' m, losses n d m * z^m) := by
  rw [(enumerator_hasSum n d hz hz').tsum_eq,
    mul_div_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr hz').ne')]

end CubeCrossing.Cone

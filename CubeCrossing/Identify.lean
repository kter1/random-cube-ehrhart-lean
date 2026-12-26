import CubeCrossing.EnumSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Identifying the cone enumerator with the Eulerian deficit

Subtract the losses from the cube series, multiply by the binomial factor,
and recover coefficients by uniqueness on the interval immediately right
of zero. This also verifies the truncation at degree n in the definition
of the numerator.
-/

namespace CubeCrossing.Cone
open Polynomial Finset Filter Topology

private theorem zero_constant {f : ℕ → ℝ}
    (hs : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun i => f i * z^i) 0) : f 0 = 0 := by
  have hhalf := hs (1/2) (by norm_num) (by norm_num)
  have hc : ContinuousOn (fun z : ℝ => ∑' i, f i * z^i) (Set.Icc 0 (1/2)) := by
    refine continuousOn_tsum (f := fun i z => f i * z^i) (fun i => by fun_prop)
      hhalf.summable.norm ?_
    intro i z hz
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hz.1, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 _) (abs_nonneg _)
  have ht : Tendsto (fun z : ℝ => ∑' i, f i * z^i) (𝓝[>] 0) (𝓝 (∑' i, f i * 0^i)) :=
    (hc 0 (show (0:ℝ) ∈ Set.Icc 0 (1/2) by constructor <;> norm_num)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT (by norm_num)))
  have h₀ : Tendsto (fun z : ℝ => ∑' i, f i * z^i) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with z hz hz'
    exact (hs z hz (hz'.2.trans_lt (by norm_num))).tsum_eq.symm
  have h := tendsto_nhds_unique ht h₀
  rw [tsum_eq_single 0 (fun j hj => by rw [zero_pow hj, mul_zero]), pow_zero, mul_one] at h
  exact h

private theorem zero_coeff {f : ℕ → ℝ}
    (hs : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun i => f i * z^i) 0) (k : ℕ) : f k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    suffices hh : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun i => f (i+k) * z^i) 0 by
      simpa using zero_constant (f := fun i => f (i+k)) hh
    intro z hz hz'
    have s := ((hasSum_nat_add_iff' k).mpr (hs z hz hz')).div_const (z^k)
    have hsum : ∑ j ∈ range k, f j * z^j = 0 :=
      sum_eq_zero (fun j hj => by rw [ih j (mem_range.mp hj), zero_mul])
    rw [hsum, sub_zero, zero_div] at s
    exact s.congr_fun (fun i => by
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')])

private theorem binomial_sum (N : ℕ) (z : ℝ) :
    HasSum (fun j : ℕ => (-1:ℝ)^j * N.choose j * z^j) ((1-z)^N) := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range (N+1))
    (f := fun j => (-1:ℝ)^j * N.choose j * z^j) (fun j hj => by
      rw [mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega : N < j), Nat.cast_zero, mul_zero, zero_mul])
  have hsum : (1-z)^N = ∑ j ∈ range (N+1), (-1:ℝ)^j * N.choose j * z^j := by
    rw [sub_eq_neg_add, add_pow]
    apply sum_congr rfl
    intro j _
    rw [one_pow, neg_pow z]
    ring
  rwa [hsum]

private theorem polynomial_sum (P : ℝ[X]) (z : ℝ) :
    HasSum (fun j => P.coeff j * z^j) (P.eval z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j), zero_mul]

private theorem convolution {f : ℕ → ℝ} {z s : ℝ} (N : ℕ)
    (hs : HasSum (fun m => f m * z^m) s) :
    HasSum (fun i : ℕ => (∑ j ∈ range (i+1), (-1:ℝ)^j * N.choose j * f (i-j)) * z^i)
      ((1-z)^N * s) := by
  have hb := binomial_sum N z
  have h := hasSum_sum_range_mul_of_summable_norm
    (f := fun j => (-1:ℝ)^j * N.choose j * z^j) (g := fun m => f m * z^m)
    hb.summable.norm hs.summable.norm
  rw [hb.tsum_eq, hs.tsum_eq] at h
  apply h.congr_fun
  intro i
  rw [sum_mul]
  apply sum_congr rfl
  intro j hj
  have hp : z^i = z^j * z^(i-j) := by rw [← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.mp hj)]
  rw [hp]
  ring

/-- The finite enumerator is exactly the deficit in the numerator through degree n. -/
theorem identify {n : ℕ} {ι : Type} [Finite ι] (d : ι → ℕ) (hn : 1 ≤ n)
    (hd : ∀ a, d a < n) (B : Finset (Point n))
    (h : ∀ m, losses n d m = ((m:ℝ)+1)^n - (lattice B m : ℝ)) :
    enumerator d = Eulerian.A n - realPoly (numerator B) := by
  let P := Eulerian.A n - enumerator d
  have hs (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
      HasSum (fun m => (lattice B m : ℝ) * z^m) (P.eval z / (1-z)^(n+1)) := by
    have he := (cube_series hn hz hz').sub (enumerator_hasSum n d hz hz')
    rw [← sub_div, ← eval_sub] at he
    apply he.congr_fun
    intro m
    rw [h m]
    ring
  have hh (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
      HasSum (fun i => ((hstar B i : ℝ) - P.coeff i) * z^i) 0 := by
    have H := (convolution (n+1) (hs z hz hz')).sub (polynomial_sum P z)
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr hz').ne'), sub_self] at H
    apply H.congr_fun
    intro i
    rw [sub_mul, hstar]
    push_cast
    rfl
  have heq : P = realPoly (numerator B) := by
    ext i
    rw [realPoly, coeff_map]
    change P.coeff i = ((numerator B).coeff i : ℝ)
    by_cases hi : i ≤ n
    · rw [numerator_coeff B hi]
      exact (sub_eq_zero.mp (zero_coeff (f := fun i => (hstar B i : ℝ) - P.coeff i) hh i)).symm
    · have hn' : n ≤ i := by omega
      unfold P
      rw [coeff_sub, Eulerian.A_coeff_vanish hn i hn',
        enumerator_vanish hd hn', sub_zero]
      simp [numerator, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
        show ¬ i < n+1 by omega]
  rw [← heq]
  exact (sub_sub_cancel _ _).symm

end CubeCrossing.Cone

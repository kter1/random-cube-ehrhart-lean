import CubeCrossing.Missing
import CubeCrossing.Extract
import CubeCrossing.Identify
import CubeCrossing.SeriesLoss

/-! # Estimates (5) and (6) for the forward and reversed enumerators -/

namespace CubeCrossing.Cone
noncomputable section
open Finset Polynomial Eulerian Filter Topology

attribute [instance] Codes.finite

variable {n k : ℕ} {B : Finset (Point n)}

/-- A top-degree atom would supply a reverse code at height two. -/
theorem Codes.no_top (c : Codes B) (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ))
    (hn : 1000000 ≤ n) : (enumerator c.deg).coeff (n-1) = 0 := by
  letI := Fintype.ofFinite c.Atom
  have hz := c.rev_zero hb hc hk (by omega) (by decide : 0 ≤ 1)
  rw [enumerator_coeff]
  apply sum_eq_zero
  intro a _
  apply if_neg
  intro ha
  let p : Fibre n (mirror n c.deg) 0 := ⟨(a,0), by simp [mirror, ha]⟩
  have hp : 0 < losses n (mirror n c.deg) 0 := by
    unfold losses
    exact Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨p⟩, inferInstance⟩)
  exact hp.ne' hz

private theorem linear_loss (c : Codes B) (hb : ∀ w ∈ B, Binary w) (hn : 1 ≤ n) :
    (enumerator c.deg).coeff 1 = losses n c.deg 1 := by
  rw [identify c.deg hn c.lt B (c.count hb), coeff_sub, A_linear, realPoly, coeff_map]
  change (2:ℝ)^n - (n+1) - (((numerator B).coeff 1):ℝ) = _
  rw [numerator_coeff B hn, c.count hb 1]
  norm_num [hstar, sum_range_succ, lattice]
  ring

private theorem losses_nonneg {ι : Type} (d : ι → ℕ) (m : ℕ) : 0 ≤ losses n d m :=
  Nat.cast_nonneg _

/-- Pass to the limit from the left. Only the polynomial evaluations are
continued to z = 1, where the lattice generating series may diverge. -/
private theorem extend_pair {a : ℝ} (ha : a < 1) {f g r : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hr : Continuous r)
    (h : ∀ z : ℝ, a < z → z < 1 → f z ≤ r z ∧ g z ≤ r z) :
    f 1 ≤ r 1 ∧ g 1 ≤ r 1 := by
  have ht (p : ℝ → ℝ) (hp : Continuous p) : Tendsto p (𝓝[<] 1) (𝓝 (p 1)) :=
    hp.continuousWithinAt
  have he : ∀ᶠ z : ℝ in 𝓝[<] 1, f z ≤ r z ∧ g z ≤ r z := by
    filter_upwards [Ioo_mem_nhdsLT ha] with z hz
    exact h z hz.1 hz.2
  exact ⟨le_of_tendsto_of_tendsto (ht f hf) (ht r hr) (he.mono (fun _ hz => hz.1)),
    le_of_tendsto_of_tendsto (ht g hg) (ht r hr) (he.mono (fun _ hz => hz.2))⟩

private theorem upper_fine {ι : Type} [Finite ι] (d : ι → ℕ) (hn : 1000000 ≤ n)
    (hsmall : ∀ m, m ≤ 1 → losses n d m ≤ ((m:ℝ)+1)^n)
    (hbad : ∀ m, 2 ≤ m → losses n d m ≤ ((bad n m).card : ℝ))
    {z : ℝ} (hz : 1/Real.exp ((n:ℝ)/4000) ≤ z) (hz' : z < 1) :
    (enumerator d).eval z ≤ (62/100:ℝ)^n * (A n).eval z := by
  have hmax (m : ℕ) : losses n d m ≤ ((m:ℝ)+1)^n := by
    rcases le_or_gt m 1 with hm | hm
    · exact hsmall m hm
    · have h : (bad n m).card ≤ (m+1)^n := by
        simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
          card_le_card (subset_univ (bad n m))
      exact (hbad m hm).trans (by exact_mod_cast h)
  have hz₀ : 0 < z := lt_of_lt_of_le (by positivity) hz
  rw [enumerator_series n d hz₀ hz']
  exact fine_loss hn hz hz' _ (losses_nonneg d) hmax
    (fun m hm => (hbad m (by omega)).trans (bad_fine n hm))

/-- Estimate (5) allows the exceptional linear term in the forward direction.
Estimate (6) covers the full forward and reversed enumerators. -/
theorem Codes.bounds (c : Codes B) (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : (k:ℝ) ≤ 11/50 * (n:ℝ))
    (hn : 1000000 ≤ n) :
    (∀ z : ℝ, 0 < z → z ≤ 1 →
      (enumerator c.deg).eval z - (enumerator c.deg).coeff 1 * z ≤ (98/100:ℝ)^n * (A n).eval z ∧
      (enumerator (mirror n c.deg)).eval z ≤ (98/100:ℝ)^n * (A n).eval z) ∧
    (∀ z : ℝ, 1/Real.exp ((n:ℝ)/4000) ≤ z → z ≤ 1 →
      (enumerator c.deg).eval z ≤ (62/100:ℝ)^n * (A n).eval z ∧
      (enumerator (mirror n c.deg)).eval z ≤ (62/100:ℝ)^n * (A n).eval z) := by
  have hn' : 1 ≤ n := by omega
  have hzero : losses n c.deg 0 = 0 := by simp [c.count hb, lattice]
  have hr (m : ℕ) (hm : m ≤ 1) : losses n (mirror n c.deg) m = 0 :=
    c.rev_zero hb hc hk hn' hm
  have hf (m : ℕ) (hm : 2 ≤ m) : losses n c.deg m ≤ ((bad n m).card : ℝ) :=
    c.bad_forward hb hc hk hm
  have hb' (m : ℕ) (hm : 2 ≤ m) : losses n (mirror n c.deg) m ≤ ((bad n m).card : ℝ) :=
    c.bad_reverse hb hc hk hn' hm
  constructor
  · have h (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
        (enumerator c.deg).eval z - (enumerator c.deg).coeff 1 * z ≤ (98/100:ℝ)^n * (A n).eval z ∧
        (enumerator (mirror n c.deg)).eval z ≤ (98/100:ℝ)^n * (A n).eval z := by
      rw [enumerator_series n c.deg hz hz', linear_loss c hb hn',
        enumerator_series n (mirror n c.deg) hz hz']
      refine ⟨coarse_loss hn' hz hz' _ (losses_nonneg c.deg) hzero
        (fun m hm => (hf m hm).trans (bad_coarse n hm)), ?_⟩
      have hh := coarse_loss hn' hz hz' _ (losses_nonneg _) (hr 0 (by decide))
        (fun m hm => (hb' m hm).trans (bad_coarse n hm))
      rwa [hr 1 le_rfl, zero_mul, sub_zero] at hh
    intro z hz hz'
    rcases hz'.eq_or_lt with rfl | hlt
    · exact extend_pair zero_lt_one
        ((enumerator c.deg).continuous.sub (continuous_const.mul continuous_id'))
        (enumerator (mirror n c.deg)).continuous
        (continuous_const.mul (A n).continuous) h
    exact h z hz hlt
  · have h (z : ℝ) (hz : 1/Real.exp ((n:ℝ)/4000) ≤ z) (hz' : z < 1) :
        (enumerator c.deg).eval z ≤ (62/100:ℝ)^n * (A n).eval z ∧
        (enumerator (mirror n c.deg)).eval z ≤ (62/100:ℝ)^n * (A n).eval z := by
      refine ⟨upper_fine c.deg hn ?_ hf hz hz', upper_fine (mirror n c.deg) hn ?_ hb' hz hz'⟩
      · intro m _
        rw [c.count hb m]
        apply sub_le_self
        cases m <;> simp [lattice]
      · intro m hm
        rw [hr m hm]
        positivity
    intro z hz hz'
    rcases hz'.eq_or_lt with rfl | hlt
    · have ha : 1/Real.exp ((n:ℝ)/4000) < 1 := (div_lt_one (by positivity)).mpr
        (Real.one_lt_exp_iff.mpr (by positivity))
      exact extend_pair ha (enumerator c.deg).continuous
        (enumerator (mirror n c.deg)).continuous
        (continuous_const.mul (A n).continuous) (fun z hz => h z hz.le)
    exact h z hz hlt

end
end CubeCrossing.Cone

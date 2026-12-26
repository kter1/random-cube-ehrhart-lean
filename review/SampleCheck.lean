import CubeCrossing

/-! A direct reading of the experiment and the endpoints in fixed-size.tex. -/
namespace Referee
noncomputable section
open CubeCrossing CubeCrossing.RandomHull Polynomial

abbrev Drawing (n : ℕ) :=
  Fin (2^n) ≃ {v : Fin n → ℝ // ∀ i, v i = 0 ∨ v i = 1}

def hull {n : ℕ} (σ : Drawing n) (m : ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ i : Fin (2^n), i.val < m ∧ (σ i).val = x}

def start (n : ℕ) : ℕ :=
  ⌈(n:ℝ)^3 * 2^(n - ⌊(0.22:ℝ) * n⌋₊)⌉₊

theorem start_eq (n : ℕ) : start n = firstRank n := by
  have h : ⌊(0.22:ℝ) * n⌋₊ = cutoff n := by
    have h₀ : (cutoff n:ℝ) * 50 ≤ 11*(n:ℝ) := by
      exact_mod_cast (show cutoff n * 50 ≤ 11*n by unfold cutoff; omega)
    have h₁ : 11*(n:ℝ) < ((cutoff n:ℝ) + 1)*50 := by
      exact_mod_cast (show 11*n < (cutoff n+1)*50 by unfold cutoff; omega)
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩
  unfold start
  rw [h, show (n:ℝ)^3 * 2^(n-cutoff n) = (firstRank n:ℝ) by
    unfold firstRank; push_cast; rfl, Nat.ceil_natCast]

theorem hull_eq {n m : ℕ} (σ : Drawing n) :
    hull σ m = convexHull ℝ (prefixSet σ m : Set (Point n)) := by
  unfold hull
  congr 1
  ext x
  exact mem_prefixSet.symm

theorem size_of_space (n : ℕ) :
    Fintype.card (Orderings n) = Nat.factorial (2^n) := by
  obtain ⟨e⟩ := orderNonempty n
  exact (Fintype.card_equiv e).trans (by rw [Fintype.card_fin])

/-- Strict positivity at every coefficient is an extra check on the observed interval.
It is separate from the manuscript's definition of strict log-concavity. -/
theorem positive {n m : ℕ} (hn : 1000000 ≤ n) {σ : Orderings n} (h : Initial σ)
    (hl : firstRank n ≤ m) (hr : m ≤ 2^n) (i : ℕ) (hi : i < n) :
    0 < (numerator (prefixSet σ m)).coeff i := by
  have g := prefix_growth (σ := σ) (firstRank_valid (n := n) (by omega)) h
  obtain ⟨size,hb,hc⟩ := g.prefix m hl hr
  by_cases h1 : i = 1
  · subst i
    have e := (low_of_vertices _ (by omega : 3 ≤ n) (vertices _ hb)).first
    have hpos : 0 < ((numerator (prefixSet σ m)).coeff 1 : ℝ) := by
      rw [e,size]
      exact sub_pos.mpr (by exact_mod_cast (firstRank_large (by omega : 512 ≤ n)).trans_le hl)
    exact_mod_cast hpos
  have d := (covered_single_hull hn (by rwa [size]) hb hc).deficits.coeff i hi h1
  have he := Eulerian.A_coeff_pos (by omega : 1 ≤ n) i hi
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := d.trans_lt (Real.exp_lt_one_iff.mpr (by
    exact mul_neg_of_neg_of_pos (by norm_num) hn'))
  have hq : 0 < (realPoly (numerator (prefixSet σ m))).coeff i /
      (Eulerian.A n).coeff i := by linarith only [(abs_lt.mp ht).1]
  have hp := (lt_div_iff₀ he).mp hq
  rw [zero_mul, realPoly, coeff_map] at hp
  exact_mod_cast (show 0 < ((numerator (prefixSet σ m)).coeff i : ℝ) from hp)

end
end Referee

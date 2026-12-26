import CubeCrossing

namespace Referee
open Polynomial CubeCrossing
open scoped ComplexConjugate
noncomputable section

def AllNegative (n : ℕ) (P : ℝ[X]) : Prop :=
  ∃ s : Finset ℝ, s.card = n-1 ∧ (∀ x ∈ s, x < 0) ∧
    P.aroots ℂ = s.val.map (algebraMap ℝ ℂ)

def Pair (n : ℕ) (P : ℝ[X]) : Prop :=
  ∃ (s : Finset ℝ) (z : ℂ), s.card = n-3 ∧ (∀ x ∈ s, x < 0) ∧ z.im ≠ 0 ∧
    P.aroots ℂ = z ::ₘ conj z ::ₘ s.val.map (algebraMap ℝ ℂ)

theorem all_iff {n : ℕ} {P : ℝ[X]} (hn : 3 ≤ n) (hd : P.natDegree = n-1) :
    SimpleNegative P ↔ AllNegative n P := by
  have hP : P ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  constructor
  · rintro ⟨s, hs, hr⟩
    refine ⟨s, hs.trans hd, fun x hx => (hr x hx).1, ?_⟩
    have hsub : s.val ≤ P.roots :=
      Finset.val_le_iff_val_subset.mpr fun x hx => (mem_roots hP).mpr (hr x hx).2
    apply Eq.symm
    apply Multiset.eq_of_le_of_card_le
    · exact (Multiset.map_le_map hsub).trans
        (P.map_roots_le_of_injective (algebraMap ℝ ℂ).injective)
    · rw [Multiset.card_map, ← Finset.card_def, hs]
      exact P.card_roots_map_le_natDegree
  · rintro ⟨s, hs, hneg, hr⟩
    refine ⟨s, hs.trans hd.symm, fun x hx => ⟨hneg x hx, ?_⟩⟩
    have hm : algebraMap ℝ ℂ x ∈ P.aroots ℂ := by
      rw [hr]
      exact Multiset.mem_map_of_mem _ hx
    have he := isRoot_of_mem_roots hm
    rw [IsRoot, eval_map_apply] at he
    exact (algebraMap ℝ ℂ).injective (he.trans (map_zero _).symm)

theorem pair_count {n : ℕ} {P : ℝ[X]} (hn : 3 ≤ n) (hd : P.natDegree = n-1)
    (hp : OnePair P) : Pair n P := by
  obtain ⟨s, z, hs, hr, him, he⟩ := hp
  exact ⟨s, z, by omega, fun x hx => (hr x hx).1, him, he⟩

end
end Referee

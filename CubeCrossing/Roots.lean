import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Counting distinct negative roots and the remaining complex conjugate pair. -/

namespace CubeCrossing

open Polynomial
open scoped ComplexConjugate

/-- A full set of distinct, strictly negative real roots. -/
def SimpleNegative (P : ℝ[X]) : Prop :=
  ∃ r : Finset ℝ, r.card = P.natDegree ∧ ∀ y ∈ r, y < 0 ∧ P.eval y = 0

private theorem real_roots_le {P : ℝ[X]} {s : Finset ℝ} (hp : P ≠ 0)
    (hr : ∀ y ∈ s, y < 0 ∧ P.eval y = 0) : s.val ≤ P.roots :=
  Finset.val_le_iff_val_subset.mpr fun y hy ↦ (mem_roots hp).mpr (hr y hy).2

theorem simple_splits {P : ℝ[X]} (h : SimpleNegative P) : P.Splits := by
  obtain ⟨s, hs, hr⟩ := h
  by_cases hp : P = 0
  · exact hp.symm ▸ Splits.zero
  apply splits_iff_card_roots.mpr
  refine le_antisymm (card_roots' P) ?_
  rw [← hs]
  exact Multiset.card_le_card (real_roots_le hp hr)

/-- All roots are simple. Exactly one conjugate pair is nonreal and the others are negative. -/
def OnePair (P : ℝ[X]) : Prop :=
  ∃ (s : Finset ℝ) (z : ℂ), s.card + 2 = P.natDegree ∧
    (∀ y ∈ s, y < 0 ∧ P.eval y = 0) ∧ z.im ≠ 0 ∧
    P.aroots ℂ = z ::ₘ conj z ::ₘ s.val.map (algebraMap ℝ ℂ)

theorem one_pair (P : ℝ[X]) (s : Finset ℝ) (hr : ∀ y ∈ s, y < 0 ∧ P.eval y = 0)
    (hd : P.natDegree = s.card + 2) (hn : ¬ P.Splits) : OnePair P := by
  -- If every complex root were real, splitting would descend to ℝ.
  obtain ⟨z, hz, him⟩ : ∃ z ∈ P.aroots ℂ, z.im ≠ 0 := by
    by_contra! h
    apply hn
    apply Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _)
    exact fun w hw ↦ ⟨w.re, Complex.ext rfl (h w hw).symm⟩
  obtain ⟨hp, he⟩ := mem_aroots.mp hz
  have hc : conj z ∈ P.aroots ℂ := by
    apply mem_aroots.mpr
    exact ⟨hp, by rw [aeval_conj, he, map_zero]⟩
  have hnot {w : ℂ} (hw : w.im ≠ 0) : w ∉ s.val.map (algebraMap ℝ ℂ) := by
    intro h
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
    exact hw rfl
  have hz' : z ∉ conj z ::ₘ s.val.map (algebraMap ℝ ℂ) := by
    rw [Multiset.mem_cons]
    exact fun h ↦ h.elim (fun heq ↦ him (Complex.conj_eq_iff_im.mp heq.symm)) (hnot him)
  -- The known roots and the two distinct nonreal roots exhaust the degree.
  refine ⟨s, z, hd.symm, hr, him, Eq.symm (Multiset.eq_of_le_of_card_le ?_ ?_)⟩
  · refine (Multiset.cons_le_of_notMem hz').mpr ⟨hz, ?_⟩
    refine (Multiset.cons_le_of_notMem (hnot (w := conj z) (by simp [him]))).mpr ⟨hc, ?_⟩
    exact (Multiset.map_le_map (real_roots_le hp hr)).trans
      (P.map_roots_le_of_injective (algebraMap ℝ ℂ).injective)
  · rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_map, ← Finset.card_def]
    exact (P.card_roots_map_le_natDegree).trans hd.le

end CubeCrossing

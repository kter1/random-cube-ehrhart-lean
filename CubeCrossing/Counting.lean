import CubeCrossing.Cube
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting mesh points incident to one vertex -/

namespace CubeCrossing
noncomputable section

variable {n r k : ℕ} {v x : Point n}

/-- Pick interior mesh values on the free coordinates and copy the vertex elsewhere. -/
private def fill (v : Point n) (s : Finset (Fin n)) (a : s → Fin r) : Point n :=
  fun i ↦ if hi : i ∈ s then ((a ⟨i, hi⟩).val + 1 : ℝ) / (r + 1 : ℝ) else v i

private theorem exists_fill (hm : OnMesh r x) (hv : Incident v x) :
    ∃ a : ↥(free x) → Fin r, fill v (free x) a = x := by
  have labels (i : ↥(free x)) :
      ∃ j : Fin r, x i = (j.val + 1 : ℝ) / (r + 1 : ℝ) := by
    have hi := (Finset.mem_filter.mp i.property).2
    exact ((hm i).resolve_left hi.1).resolve_left hi.2
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice labels
  refine ⟨a, funext fun i ↦ ?_⟩
  by_cases hi : i ∈ free x
  · rw [fill, dif_pos hi]
    exact (ha ⟨i, hi⟩).symm
  · rw [fill, dif_neg hi]
    by_cases h0 : x i = 0
    · exact ((hv i).1 h0).trans h0.symm
    have h1 : x i = 1 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hn⟩)
    exact ((hv i).2 h1).trans h1.symm

theorem count_incident (t : Finset (Point n))
    (h : ∀ x ∈ t, OnMesh r x ∧ Incident v x ∧ (free x).card < k) :
    t.card ≤ budget n r k := by
  classical
  let points (s : Finset (Fin n)) :=
    (Finset.univ : Finset (s → Fin r)).image (fill v s)
  let layer (j : ℕ) := (Finset.univ.powersetCard j).biUnion points
  have cover : t ⊆ (Finset.range k).biUnion layer := by
    intro x hx
    obtain ⟨hm, hv, hk⟩ := h x hx
    obtain ⟨a, ha⟩ := exists_fill hm hv
    refine Finset.mem_biUnion.mpr ⟨(free x).card, Finset.mem_range.mpr hk, ?_⟩
    refine Finset.mem_biUnion.mpr
      ⟨free x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro j _
  have bound (s : Finset (Fin n)) (hs : s ∈ Finset.univ.powersetCard j) :
      (points s).card ≤ r ^ j := by
    refine Finset.card_image_le.trans ?_
    simp [(Finset.mem_powersetCard.mp hs).2]
  simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul _ points _ bound

end
end CubeCrossing

import CubeCrossing.Faces
import CubeCrossing.Hulls

/-! # Initial segments of a uniform vertex ordering

The sole geometric input needed for growth along an ordering is center
coverage at the starting rank. Every later step inserts one fresh vertex.
-/

namespace CubeCrossing.RandomHull
noncomputable section
open Cone

abbrev Orderings (n : ℕ) := Fin (2^n) ≃ Vertex n

instance orderNonempty (n : ℕ) : Nonempty (Orderings n) :=
  ⟨(Fintype.equivFinOfCardEq (vertex_card n)).symm⟩

variable {n m : ℕ}

def prefixSet (σ : Orderings n) (m : ℕ) : Finset (Point n) :=
  (Finset.univ.filter fun i : Fin (2^n) => i.val < m).image fun i => (σ i).val

theorem mem_prefixSet {σ : Orderings n} {x : Point n} :
    x ∈ prefixSet σ m ↔ ∃ i : Fin (2^n), i.val < m ∧ (σ i).val = x := by
  simp [prefixSet]

theorem prefix_binary (σ : Orderings n) : ∀ v ∈ prefixSet σ m, Binary v := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_prefixSet.mp hv
  exact (σ i).property

private theorem prefix_next (σ : Orderings n) (hm : m < 2^n) :
    ∃ v : Point n, Binary v ∧ v ∉ prefixSet σ m ∧
      prefixSet σ (m+1) = insert v (prefixSet σ m) := by
  let i : Fin (2^n) := ⟨m, hm⟩
  refine ⟨(σ i).val, (σ i).property, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj, he⟩ := mem_prefixSet.mp h
    have : j = i := σ.injective (Subtype.ext he)
    exact (Nat.lt_irrefl m) (this ▸ hj : i.val < m)
  · ext x
    rw [mem_prefixSet, Finset.mem_insert, mem_prefixSet]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
      · exact Or.inl (by rw [show j = i from Fin.ext h])
      · exact Or.inr ⟨j, h, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self m, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

theorem prefix_size (σ : Orderings n) (hm : m ≤ 2^n) : (prefixSet σ m).card = m := by
  induction m with
  | zero => simp [prefixSet]
  | succ m ih =>
    obtain ⟨v, _, hv, he⟩ := prefix_next σ (Nat.lt_of_succ_le hm)
    rw [he, Finset.card_insert_of_notMem hv, ih (Nat.le_of_succ_le hm)]

theorem prefix_growth {lo k : ℕ} {σ : Orderings n} (hlo : lo ≤ 2^n)
    (hc : Centers (prefixSet σ lo : Set (Point n)) k) :
    Growth (prefixSet σ) k lo (2^n) :=
  ⟨hlo, prefix_size σ hlo, prefix_binary σ, hc, fun _ _ hm => prefix_next σ hm⟩

end
end CubeCrossing.RandomHull

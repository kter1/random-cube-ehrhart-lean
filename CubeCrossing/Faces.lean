import CubeCrossing.Lift

/-! # Vertices, face centers and antipodal pairs

A face center has one of three symbols at each coordinate. The free
coordinates of that center index the bits of a vertex of the face.
-/

namespace CubeCrossing.RandomHull
noncomputable section
open Cone

theorem vertex_card (n : ℕ) : Fintype.card (Vertex n) = 2^n := by
  let e : Vertex n ≃ (Fin n → Bool) := {
    toFun := fun v i => decide (v.val i = 1)
    invFun := fun b => ⟨fun i => if b i then 1 else 0, fun i => by cases h : b i <;> simp [h]⟩
    left_inv := by
      intro v
      apply Subtype.ext
      funext i
      rcases v.property i with h | h <;> simp [h]
    right_inv := by
      intro b
      funext i
      cases h : b i <;> simp [h] }
  simpa using Fintype.card_congr e

abbrev Center (n : ℕ) := {o : Point n // OnMesh 1 o}

variable {n : ℕ}

private theorem symbols (o : Center n) (i : Fin n) :
    o.val i = 0 ∨ o.val i = 1 ∨ o.val i = 1 / 2 := by
  rcases o.property i with h | h | ⟨j,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by norm_num [h, show j.val = 0 by omega]))

private def encode (o : Center n) (i : Fin n) : Option Bool :=
  if o.val i = 0 then some false else if o.val i = 1 then some true else none

private theorem encode_injective : Function.Injective (encode (n := n)) := by
  intro o p h
  apply Subtype.ext
  funext i
  have he := congrFun h i
  rcases symbols o i with ho | ho | ho <;>
    rcases symbols p i with hp | hp | hp <;> simp [encode,ho,hp] at he ⊢

instance centerFinite (n : ℕ) : Fintype (Center n) :=
  Fintype.ofInjective encode encode_injective

theorem center_card (n : ℕ) : Fintype.card (Center n) ≤ 3^n := by
  simpa using Fintype.card_le_of_injective (encode (n := n)) encode_injective

private abbrev Bits (o : Center n) := ↥(free o.val) → Bool

private def corner (o : Center n) (x : Bits o) : Vertex n := by
  refine ⟨fun i => if h : i ∈ free o.val then
      (if x ⟨i,h⟩ then 1 else 0) else o.val i, ?_⟩
  intro i
  by_cases h : i ∈ free o.val
  · simp only [dif_pos h]
    split <;> simp
  · simp only [dif_neg h]
    by_contra! h'
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)

private theorem opposite (o : Center n) (x : Bits o) (i : Fin n) :
    (corner o x).val i + (corner o (fun j => !(x j))).val i = 2 * o.val i := by
  by_cases hi : i ∈ free o.val
  · have h := (Finset.mem_filter.mp hi).2
    have he := ((symbols o i).resolve_left h.1).resolve_left h.2
    cases hx : x ⟨i,hi⟩ <;> norm_num [corner,hi,he,hx]
  · simp only [corner, dif_neg hi]
    ring

/-- Each vertex in S accounts for at most two words, its own and its opposite. -/
theorem antipodal_count (o : Center n) (S : Finset (Vertex n))
    (h : ∀ v w : Vertex n, (∀ i, v.val i + w.val i = 2 * o.val i) → v ∈ S ∨ w ∈ S) :
    2^(free o.val).card ≤ 2*S.card := by
  let read : Bool × ↥S → Bits o := fun p j =>
    if p.1 then decide (p.2.val.val j.val = 0) else decide (p.2.val.val j.val = 1)
  have hs : Function.Surjective read := by
    intro x
    rcases h _ _ (opposite o x) with hv | hw
    · refine ⟨(false,⟨_,hv⟩), ?_⟩
      funext j
      cases hj : x j <;> simp [read, corner, j.property, hj]
    · refine ⟨(true,⟨_,hw⟩), ?_⟩
      funext j
      cases hj : x j <;> simp [read, corner, j.property, hj]
  simpa [Bits] using Fintype.card_le_of_surjective read hs

end
end CubeCrossing.RandomHull

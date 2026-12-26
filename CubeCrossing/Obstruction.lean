import CubeCrossing.Faces
import CubeCrossing.Projection

/-! # Obstructions in the free coordinates of a face

Each word specifies at most k+1 vertices of the k-cube. If their hull
contains the center, use the whole cube as a fallback forbidden set.
Every word thus excludes at least half the vertices, and even an empty
sample admits a word whose forbidden set it avoids.
-/

namespace CubeCrossing.RandomHull
noncomputable section
open Cone Finset

abbrev Word (k : ℕ) := Fin (k+1) → Vertex k

variable {k : ℕ}

private def support (w : Word k) : Finset (Point k) :=
  univ.image fun i => (w i).val

def localForbidden (o : Center k) (w : Word k) : Finset (Vertex k) :=
  if nearest o.val (support w) = o.val then univ
  else univ.filter fun v => score o.val (nearest o.val (support w)) v.val < 0

theorem local_size (o : Center k) (hk : (free o.val).card = k) (w : Word k) :
    2^k ≤ 2 * (localForbidden o w).card := by
  conv_lhs => rw [← hk]
  apply antipodal_count o
  intro v u h
  by_cases he : nearest o.val (support w) = o.val
  · simp [localForbidden, he]
  · simpa [localForbidden, he] using (antipode_score (v := v.val) (w := u.val) he h)

/-- Repeated vertices pad small supports without changing the nearest point. -/
private theorem pad {T : Finset (Point k)} (ht : T.Nonempty) (hs : T.card ≤ k+1)
    (hb : ∀ v ∈ T, Binary v) : ∃ w : Word k, support w = T := by
  haveI : Nonempty ↥T := ht.coe_sort
  obtain ⟨e⟩ : Nonempty (↥T ↪ Fin (k+1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  refine ⟨fun i => ⟨(Function.invFun e i).val, hb _ (Function.invFun e i).property⟩, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact (Function.invFun e i).property
  · intro hv
    refine mem_image.mpr ⟨e ⟨v, hv⟩, mem_univ _, ?_⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨v, hv⟩)

/-- The sample in the face may be empty. Otherwise its nearest point
admits a support that one word encodes. -/
theorem local_obstruction {B : Finset (Point k)} (o : Center k)
    (hbin : ∀ v ∈ B, Binary v) (hc : o.val ∉ convexHull ℝ (B : Set (Point k))) :
    ∃ w : Word k, ∀ v ∈ localForbidden o w, v.val ∉ B := by
  rcases B.eq_empty_or_nonempty with rfl | hb
  · exact ⟨fun _ => ⟨fun _ => 0, fun _ => Or.inl rfl⟩, fun _ _ => notMem_empty _⟩
  obtain ⟨T, hT, ht, hs, hne, hscore⟩ := witness hb hc
  obtain ⟨w, hw⟩ := pad ht hs (fun v hv => hbin v (hT hv))
  refine ⟨w, fun v hv h => ?_⟩
  simp [localForbidden, hw, hne] at hv
  exact hv.not_ge (hscore _ h)

end
end CubeCrossing.RandomHull

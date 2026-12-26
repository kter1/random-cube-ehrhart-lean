import CubeCrossing.FaceMap
import CubeCrossing.Obstruction

/-! # Count separating witnesses using only the free coordinates of each face -/

namespace CubeCrossing.RandomHull
noncomputable section
open Cone Finset

abbrev Candidate (n k : ℕ) := {o : Center n // (free o.val).card = k} × Word k

theorem candidate_card (n k : ℕ) :
    Fintype.card (Candidate n k) ≤ 3^n * (2^k)^(k+1) := by
  unfold Candidate Word
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, vertex_card]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (center_card n))

variable {n k : ℕ}

private def middle (k : ℕ) : Center k := ⟨midpoint k, midpoint_mesh k⟩

/-- Each candidate determines a fixed set of vertices, independently of the sample. -/
def forbidden (q : Candidate n k) : Finset (Vertex n) :=
  (localForbidden (middle k) q.2).map (onFace q.1.val q.1.property)

theorem forbidden_size (q : Candidate n k) : 2^k ≤ 2 * (forbidden q).card := by
  rw [forbidden, card_map]
  exact local_size (middle k) (midpoint_free k) q.2

/-- A missing center forces avoidance of one of the listed sets.
This includes the possibility that the sample misses the entire face. -/
theorem obstruction {B : Finset (Point n)} (hc : ¬ Centers (B : Set (Point n)) k) :
    ∃ q : Candidate n k, ∀ v ∈ forbidden q, v.val ∉ B := by
  unfold Centers at hc
  push Not at hc
  obtain ⟨o,ho,hk,hm⟩ := hc
  let c : Center n := ⟨o,ho⟩
  let f := onFace c hk
  let S : Finset (Point k) :=
    (univ.filter (fun v => (f v).val ∈ B)).image Subtype.val
  have hs (x : Point k) : x ∈ S ↔ ∃ v : Vertex k, v.val = x ∧ (f v).val ∈ B := by
    simp [S, and_comm]
  have hb : ∀ x ∈ S, Binary x := by
    intro x hx
    obtain ⟨v,rfl,_⟩ := (hs x).mp hx
    exact v.property
  have miss : midpoint k ∉ convexHull ℝ (S : Set (Point k)) :=
    fun h => hm (lift_midpoint (o := c) hk (fun x => (hs x).mp) h)
  obtain ⟨w,hw⟩ := local_obstruction (middle k) hb miss
  refine ⟨(⟨c,hk⟩,w),fun v hv h => ?_⟩
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  exact hw u hu ((hs u.val).mpr ⟨u,rfl,h⟩)

end
end CubeCrossing.RandomHull

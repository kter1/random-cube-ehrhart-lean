import CubeCrossing.Faces

/-! # Embedding a smaller cube in a face

All choices of the free coordinates identify the same face. We fix one
enumeration and transport convex hull membership through its affine map.
-/

namespace CubeCrossing.RandomHull
noncomputable section
open Cone

def midpoint (k : ℕ) : Point k := fun _ => 1/2

theorem midpoint_free (k : ℕ) : (free (midpoint k)).card = k := by
  norm_num [free, midpoint]

theorem midpoint_mesh (k : ℕ) : OnMesh 1 (midpoint k) := by
  intro i
  exact Or.inr (Or.inr ⟨0, by norm_num [midpoint]⟩)

variable {n k : ℕ}

private def coords (o : Center n) (hk : (free o.val).card = k) :
    ↥(free o.val) ≃ Fin k :=
  Fintype.equivFinOfCardEq (by simpa using hk)

private def fill (o : Center n) (hk : (free o.val).card = k) (x : Point k) : Point n :=
  fun i => if hi : i ∈ free o.val then x (coords o hk ⟨i, hi⟩) else o.val i

private theorem fill_midpoint (o : Center n) (hk : (free o.val).card = k) :
    fill o hk (midpoint k) = o.val := by
  funext i
  by_cases hi : i ∈ free o.val
  · have h := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := ((o.property i).resolve_left h.1).resolve_left h.2
    simp only [fill, dif_pos hi, midpoint]
    norm_num [hj, show j.val = 0 by omega]
  · simp [fill, hi]

/-- Embed the vertices of the k-cube, keeping all fixed coordinates of o. -/
def onFace (o : Center n) (hk : (free o.val).card = k) : Vertex k ↪ Vertex n where
  toFun v := ⟨fill o hk v.val, by
    intro i
    by_cases hi : i ∈ free o.val
    · simp only [fill, dif_pos hi]
      exact v.property _
    · simp only [fill, dif_neg hi]
      by_contra! h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  inj' := by
    intro v w h
    have he : fill o hk v.val = fill o hk w.val := congrArg Subtype.val h
    apply Subtype.ext
    funext j
    obtain ⟨i, rfl⟩ := (coords o hk).surjective j
    simpa only [fill, dif_pos i.property] using congrFun he i.val

theorem lift_midpoint {o : Center n} (hk : (free o.val).card = k)
    {B : Finset (Point n)} {S : Finset (Point k)}
    (hs : ∀ x ∈ S, ∃ v : Vertex k, v.val = x ∧ (onFace o hk v).val ∈ B)
    (hc : midpoint k ∈ convexHull ℝ (S : Set (Point k))) :
    o.val ∈ convexHull ℝ (B : Set (Point n)) := by
  rw [← fill_midpoint o hk]
  apply convexHull_min (t := {x | fill o hk x ∈ convexHull ℝ (B : Set (Point n))}) _ _ hc
  · intro x hx
    obtain ⟨v, rfl, hv⟩ := hs x hx
    exact subset_convexHull ℝ (B : Set (Point n)) hv
  · intro x hx y hy a b ha hb hab
    have he : fill o hk (a • x + b • y) = a • fill o hk x + b • fill o hk y := by
      funext i
      by_cases hi : i ∈ free o.val
      · simp [fill, hi]
      · simp only [fill, dif_neg hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
    change fill o hk (a • x + b • y) ∈ convexHull ℝ (B : Set (Point n))
    rw [he]
    exact convex_convexHull ℝ (B : Set (Point n)) hx hy ha hb hab

end
end CubeCrossing.RandomHull

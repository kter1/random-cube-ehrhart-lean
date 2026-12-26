import CubeCrossing.Frames
import CubeCrossing.Atoms

/-! # A half-open triangulation adapted to the selected vertices

A generic infinitesimal shift into the selected cone assigns each boundary
point to one full support. The opposite shift leaves the selected interior
untouched and gives the injection needed for the reverse deficit.
-/

namespace CubeCrossing.Cone
noncomputable section
open Filter Topology Finset
variable {n : ℕ} {B : Finset (Point n)} {C : Choice B} {u x : Space n}

private theorem add_box (hx : Box x) (hu : OpenBox u) {r : ℝ} (hr : 0 < r) :
    OpenBox (x + r • u) := by
  refine ⟨add_pos_of_nonneg_of_pos hx.1 (mul_pos hr hu.1), fun i =>
    ⟨add_pos_of_nonneg_of_pos (hx.2 i).1 (mul_pos hr (hu.2 i).1), ?_⟩⟩
  exact add_lt_add_of_le_of_lt (hx.2 i).2 (mul_lt_mul_of_pos_left (hu.2 i).2 hr)

private theorem frame_cover (C : Choice B) (hu : OpenBox u) (hg : Generic u)
    (hx : Box x) : ∃ c : Frame C, Side (c.T.symm u) (c.T.symm x) := by
  have freq : ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ s : Finset (Vertex n),
      ∃ a, C.best a ∧ supp a = s ∧ lift n a = x + r • u := by
    apply Eventually.frequently
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    have hp := add_box hx hu (show 0 < r from hr)
    obtain ⟨a, ha, hl⟩ := box_rep (x := x + r • u)
      ⟨hp.1.le, fun i => ⟨(hp.2 i).1.le,(hp.2 i).2.le⟩⟩
    obtain ⟨b, _, he, hb⟩ := C.exists_best a ha
    exact ⟨supp b, b, hb, rfl, he.trans hl⟩
  obtain ⟨s,hs⟩ := frequently_exists.mp freq
  let V := LinearMap.range (chart s)
  have hV : ∃ᶠ r : ℝ in 𝓝[>] 0, x + r • u ∈ V := by
    refine hs.mono ?_
    rintro r ⟨a,_,he,hl⟩
    rw [← hl]
    apply chart_mem
    rw [← he]
    intro v hv
    simpa [supp] using hv
  have hx' := V.closed_of_finiteDimensional.mem_of_frequently_of_tendsto hV (shift_limit x u)
  obtain ⟨r, hr, hp⟩ := (hV.and_eventually eventually_mem_nhdsWithin).exists
  have hne : r ≠ 0 := (show 0 < r from hp).ne'
  have hu' : u ∈ V := by
    simpa [hne] using V.smul_mem r⁻¹ (V.sub_mem hr hx')
  have ha : Active C s := by
    obtain ⟨_,a,ha,he,_⟩ := hs.exists
    exact ⟨a,ha,he⟩
  let c : Frame C := ⟨s,ha,hg _ hu'⟩
  refine ⟨c,side_of_frequent (hs.mono ?_)⟩
  rintro t ⟨b,hb,he,hl⟩ i
  have h := c.positive b (C.nn _ hb) he i
  rwa [hl, map_add, map_smul] at h

namespace Frame

theorem box (c : Frame C) {d a : Axis n → ℝ} (h : Side d a) : Box (c.T a) := by
  rw [← c.rep]
  exact lifted_box (fill_nn (fun v => (h (c.number v)).1))

theorem outside (c : Frame C) (hx : ¬ Good B x)
    (h : Side (c.T.symm u) (c.T.symm x)) : c.Outside := by
  by_contra ho
  apply hx
  refine ⟨c.weights (c.T.symm x), fill_nn (fun v => (h (c.number v)).1),
    (c.rep _).trans (c.T.apply_symm_apply x), ?_⟩
  change (∑ v, if v.val ∈ B then 0 else c.weights (c.T.symm x) v) = 0
  refine sum_eq_zero (fun v _ => ?_)
  split
  · rfl
  · next hv => exact on_fill _ _ v (fun h => ho ⟨v,h,hv⟩)

theorem forward (c : Frame C) (ho : c.Outside) (hu : Good B u)
    {a : Axis n → ℝ} (h : Side (c.T.symm u) a) : ¬ Good B (c.T a) := by
  obtain ⟨r,hr,hr'⟩ := (h.eventual.and eventually_mem_nhdsWithin).exists
  rintro ⟨b,hb,he,hz⟩
  obtain ⟨w,hw,hl,hc⟩ := hu
  apply c.not_good ho hr
  refine ⟨b + r • w, add_nonneg hb (smul_nonneg (show 0 < r from hr').le hw), ?_, ?_⟩
  · rw [map_add, map_smul, he, hl, map_add, map_smul, LinearEquiv.apply_symm_apply]
  · rw [map_add, map_smul, hz, hc, smul_zero, add_zero]

theorem backward (c : Frame C) (ho : c.Outside) (hu : OpenBox u)
    {a : Axis n → ℝ} (h : Side (-c.T.symm u) a) :
    OpenBox (c.T a) ∧ c.T a ∉ interior {y | Good B y} := by
  have hshift : ∀ᶠ r : ℝ in 𝓝[>] 0, Box (c.T a + r • (-u)) ∧ ¬ Good B (c.T a + r • (-u)) := by
    filter_upwards [h.eventual] with r hr
    have he : c.T (a + r • -c.T.symm u) = c.T a + r • (-u) := by
      rw [map_add, map_smul, map_neg, LinearEquiv.apply_symm_apply]
    rw [← he]
    exact ⟨c.box (d := 0) (fun i => ⟨(hr i).le, fun h0 => ((hr i).ne' h0).elim⟩),
      c.not_good ho hr⟩
  constructor
  · obtain ⟨r,⟨hr,_⟩,hp⟩ := (hshift.and eventually_mem_nhdsWithin).exists
    simpa using add_box hr hu (show 0 < r from hp)
  · intro hmem
    have H := (shift_limit (c.T a) (-u)).eventually (mem_interior_iff_mem_nhds.mp hmem)
    obtain ⟨_,⟨_,hn⟩,hg⟩ := (hshift.and H).exists
    exact hn hg

theorem unique {c e : Frame C} {a b : Axis n → ℝ} {t : ℝ}
    (ha : Side (t • c.T.symm u) a) (hb : Side (t • e.T.symm u) b)
    (he : c.T a = e.T b) : c = e ∧ a = b := by
  obtain ⟨r,h1,h2⟩ := (ha.eventual.and hb.eventual).exists
  obtain ⟨hc,sc⟩ := c.chosen h1
  obtain ⟨hd,sd⟩ := e.chosen h2
  have hs : c = e := by
    apply Subtype.ext
    rw [← sc, ← sd]
    apply congrArg supp
    apply C.unique _ _ hc hd
    simp only [rep, map_add, map_smul, LinearEquiv.apply_symm_apply, he]
  subst e
  exact ⟨rfl,c.T.injective he⟩

end Frame

/-- The half-open cells and their reversals, constructed from the vertices. -/
theorem partition_exists {k : ℕ} (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : k < n) : Nonempty (Partition B) := by
  obtain ⟨best,h₁,h₂,h₃,h₄,h₅⟩ := optimal B
  let C : Choice B := ⟨best,h₁,h₂,h₃,h₄,h₅⟩
  obtain ⟨u,hu,ho,hg⟩ := direction hb hc hk
  refine ⟨{ Cell := {c : Frame C // c.Outside}
            T := fun c => c.val.T.toLinearMap
            dir := fun c => c.val.T.symm u
            rays := fun c => c.val.rays
            nz := fun c => c.val.nz hg
            cover := ?_
            forward := fun c _ h => ⟨c.val.box h,c.val.forward c.property hu h⟩
            backward := fun c _ h => c.val.backward c.property ho h
            unique := ?_ }⟩
  · intro x hx hn
    obtain ⟨c,h⟩ := frame_cover C ho hg hx
    exact ⟨⟨c,c.outside hn h⟩,c.T.symm x,h,c.T.apply_symm_apply x⟩
  · intro t _ c e a b ha hb he
    have h := Frame.unique (c := c.val) (e := e.val) (u := u) (t := t) ha hb he
    exact ⟨Subtype.ext h.1, h.2⟩

theorem codes_exist {k : ℕ} (hb : ∀ w ∈ B, Binary w)
    (hc : Covered (B : Set (Point n)) k) (hk : k < n) : Nonempty (Codes B) := by
  obtain ⟨p⟩ := partition_exists hb hc hk
  exact ⟨p.codes (by omega)⟩

end
end CubeCrossing.Cone

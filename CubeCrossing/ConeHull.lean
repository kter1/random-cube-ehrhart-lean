import CubeCrossing.Lift
import CubeCrossing.Containment
import Mathlib.Analysis.Convex.Combination

/-! # Homogeneous hulls and coverage in the cube cone -/

namespace CubeCrossing.Cone
noncomputable section

variable {n k : ℕ} {B : Finset (Point n)} {x : Space n}

private theorem good_ray (v : Vertex n) (hv : v.val ∈ B) : Good B (ray v) := by
  classical
  let a : Vertex n → ℝ := fun w => if w = v then 1 else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro w
    simp only [Pi.zero_apply, a]
    split <;> norm_num
  · simp [lift, a, ite_smul]
  · change (∑ w, if w.val ∈ B then (0:ℝ) else a w) = 0
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w = v
    · simp [hw, hv]
    · simp [a, hw]

private theorem good_unit (hb : ∀ w ∈ B, Binary w) {y : Point n}
    (hy : y ∈ convexHull ℝ (B : Set (Point n))) : Good B (1,y) := by
  apply convexHull_min (t := {z : Point n | Good B (1,z)}) _ _ hy
  · exact fun z hz => good_ray ⟨z,hb z hz⟩ hz
  · intro u hu v hv a b ha hb' hab
    obtain ⟨c,hc,hu',hc'⟩ := hu
    obtain ⟨d,hd,hv',hd'⟩ := hv
    refine ⟨a • c + b • d, ?_, ?_, ?_⟩
    · intro w
      exact add_nonneg (mul_nonneg ha (hc w)) (mul_nonneg hb' (hd w))
    · rw [map_add, map_smul, map_smul, hu', hv']
      exact Prod.ext (by simp [hab]) rfl
    · simp [hc', hd']

/-- At positive height, zero cost is equivalent to normalized hull membership. -/
theorem good_iff (hb : ∀ w ∈ B, Binary w) (hx : 0 < x.1) :
    Good B x ↔ (fun i => x.2 i / x.1) ∈ convexHull ℝ (B : Set (Point n)) := by
  constructor
  · rintro ⟨a,ha,he,hc⟩
    let w : Vertex n → ℝ := fun v => a v / x.1
    have hw (v : Vertex n) : 0 ≤ w v := div_nonneg (ha v) hx.le
    have hsum : ∑ᶠ v, w v = 1 := by
      rw [finsum_eq_sum_of_fintype]
      unfold w
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← height, he, mul_inv_cancel₀ hx.ne']
    have hz (v : Vertex n) (hv : w v ≠ 0) : v.val ∈ convexHull ℝ (B : Set (Point n)) := by
      apply subset_convexHull ℝ _
      change v.val ∈ B
      by_contra hnot
      change (∑ u, if u.val ∈ B then (0:ℝ) else a u) = 0 at hc
      have h0 (u : Vertex n) (_ : u ∈ Finset.univ) :
          0 ≤ if u.val ∈ B then (0:ℝ) else a u := by split; exact le_rfl; exact ha u
      have heq := (Finset.sum_eq_zero_iff_of_nonneg h0).mp hc v (Finset.mem_univ _)
      rw [if_neg hnot] at heq
      exact hv (by simp [w, heq])
    have hmem := (convex_convexHull ℝ (B : Set (Point n))).finsum_mem hw hsum hz
    rw [finsum_eq_sum_of_fintype] at hmem
    have hid : (∑ v, w v • v.val) = fun i => x.2 i / x.1 := by
      funext i
      have he' := coord a i
      rw [he] at he'
      rw [Finset.sum_apply, he', div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      simp only [Pi.smul_apply, smul_eq_mul, w]
      ring
    rwa [hid] at hmem
  · intro h
    obtain ⟨a,ha,he,hc⟩ := good_unit hb h
    refine ⟨x.1 • a, fun v => mul_nonneg hx.le (ha v), ?_, by simp [hc]⟩
    rw [map_smul, he]
    refine Prod.ext (by simp) ?_
    funext i
    exact mul_div_cancel₀ _ hx.ne'

/-- Every point of the cube cone has a nonnegative ray representation,
including its apex. -/
theorem box_rep (hx : Box x) : ∃ a, 0 ≤ a ∧ lift n a = x := by
  classical
  rcases hx.1.eq_or_lt with h0 | hp
  · have he : x = 0 := by
      refine Prod.ext h0.symm ?_
      funext i
      exact le_antisymm ((hx.2 i).2.trans h0.ge) (hx.2 i).1
    exact ⟨0, le_rfl, by rw [he, map_zero]⟩
  let V := Finset.univ.image (fun v : Vertex n => v.val)
  have hv (z : Point n) : z ∈ V ↔ Binary z := by
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      exact v.property
    · intro h
      exact Finset.mem_image.mpr ⟨⟨z,h⟩, Finset.mem_univ _, rfl⟩
  have hc : Centers (V : Set (Point n)) 0 := by
    intro z _ h
    apply subset_convexHull ℝ _
    apply (hv z).mpr
    intro i
    by_contra hi
    have hm : i ∈ free z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_or.mp hi⟩
    rw [Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty i hm
  have hh (i : Fin n) : x.2 i / x.1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hx.2 i).1 hp.le, (div_le_one hp).mpr (hx.2 i).2⟩
  have hs : ((0:ℕ):ℝ) ≤ ∑ i, tent (x.2 i / x.1) := by
    rw [Nat.cast_zero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (by norm_num)
      (le_min (hh i).1 (sub_nonneg.mpr (hh i).2)))
  obtain ⟨a,ha,he,_⟩ := (good_iff (B := V) (fun z hz => (hv z).mp hz) hp).mpr
    (hc.covered.contains hh hs)
  exact ⟨a,ha,he⟩

private theorem good_of_tent (hb : ∀ w ∈ B, Binary w) (hc : Covered (B : Set (Point n)) k)
    (hx : 0 < x.1) (hi : ∀ i, 0 < x.2 i ∧ x.2 i < x.1)
    (hs : (k:ℝ) * x.1 < ∑ i, 2 * min (x.2 i) (x.1 - x.2 i)) : Good B x := by
  apply (good_iff hb hx).mpr
  apply hc.contains
  · intro i
    exact ⟨div_nonneg (hi i).1.le hx.le, (div_le_one hx).mpr (hi i).2.le⟩
  · rw [← mul_le_mul_iff_left₀ hx, Finset.sum_mul]
    refine hs.le.trans (Finset.sum_le_sum (fun i _ => le_of_eq ?_))
    simp only [tent, mul_assoc, min_mul_of_nonneg _ _ hx.le, sub_mul,
      div_mul_cancel₀ _ hx.ne', one_mul]

/-- Strict tent and box inequalities imply interior membership in the cone. -/
theorem tent_interior (hb : ∀ w ∈ B, Binary w) (hc : Covered (B : Set (Point n)) k)
    (hx : 0 < x.1) (hi : ∀ i, 0 < x.2 i ∧ x.2 i < x.1)
    (hs : (k:ℝ) * x.1 < ∑ i, 2 * min (x.2 i) (x.1 - x.2 i)) :
    x ∈ interior {y | Good B y} := by
  let U := ⋂ i : Fin n, {y : Space n | 0 < y.2 i ∧ y.2 i < y.1}
  have hy (i : Fin n) : Continuous (fun y : Space n => y.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hu : IsOpen U := isOpen_iInter_of_finite (fun i =>
    (isOpen_lt continuous_const (hy i)).inter (isOpen_lt (hy i) continuous_fst))
  have ht : Continuous (fun y : Space n => ∑ i, 2 * min (y.2 i) (y.1 - y.2 i)) :=
    continuous_finsetSum _ (fun i _ =>
      continuous_const.mul ((hy i).min (continuous_fst.sub (hy i))))
  have ho : IsOpen ({y : Space n | 0 < y.1} ∩ U ∩
      {y : Space n | (k:ℝ) * y.1 < ∑ i, 2 * min (y.2 i) (y.1 - y.2 i)}) :=
    ((isOpen_lt continuous_const continuous_fst).inter hu).inter
      (isOpen_lt (continuous_const.mul continuous_fst) ht)
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨hx,Set.mem_iInter.mpr hi⟩,hs⟩) ?_
  intro y h
  exact good_of_tent hb hc h.1.1 (Set.mem_iInter.mp h.1.2) h.2

end
end CubeCrossing.Cone

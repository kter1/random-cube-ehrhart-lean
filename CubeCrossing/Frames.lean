import CubeCrossing.Regular

/-! # Coordinates of the full-dimensional cells -/

namespace CubeCrossing.Cone
noncomputable section
open Finset Filter Topology
variable {n : ℕ} {B : Finset (Point n)} {C : Choice B}

abbrev Frame (C : Choice B) :=
  {s : Finset (Vertex n) // Active C s ∧ Function.Surjective (chart s)}

namespace Frame

variable (c : Frame C)

def basis : (c.val → ℝ) ≃ₗ[ℝ] Space n :=
  LinearEquiv.ofBijective (chart c.val) ⟨c.property.1.inj, c.property.2⟩

def number : c.val ≃ Axis n :=
  Fintype.equivFinOfCardEq (by
    have h := c.basis.finrank_eq
    change Module.finrank ℝ (c.val → ℝ) = Module.finrank ℝ (ℝ × (Fin n → ℝ)) at h
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin, add_comm] at h
    exact h)

def T : (Axis n → ℝ) ≃ₗ[ℝ] Space n :=
  (LinearEquiv.funCongrLeft ℝ ℝ c.number).trans c.basis

def weights (a : Axis n → ℝ) := fill c.val (fun v => a (c.number v))

theorem rep (a : Axis n → ℝ) : lift n (c.weights a) = c.T a := rfl

theorem rays : ∃ v : Axis n → Vertex n, ∀ a, c.T a = ∑ i, a i • ray (v i) := by
  refine ⟨fun i => (c.number.symm i).val, ?_⟩
  intro a
  rw [← c.rep]
  change ∑ v, c.weights a v • ray v = _
  rw [← sum_subset (subset_univ c.val) (fun v _ h => by
    rw [weights, on_fill _ _ v h, zero_smul])]
  rw [sum_subtype c.val (fun _ => Iff.rfl), ← c.number.sum_comp
    (fun i => a i • ray (c.number.symm i).val)]
  exact sum_congr rfl (fun v _ => by rw [weights, filled, Equiv.symm_apply_apply])

theorem nz {u : Space n} (hu : Generic u) (i : Axis n) : c.T.symm u i ≠ 0 := by
  have h := hu.nz c.property.1.inj
    (d := fun v => c.T.symm u (c.number v)) (c.T.apply_symm_apply u) (c.number.symm i)
  simpa only [Equiv.apply_symm_apply] using h

theorem chosen {a : Axis n → ℝ} (ha : ∀ i, 0 < a i) :
    C.best (c.weights a) ∧ supp (c.weights a) = c.val :=
  ⟨c.property.1.best (a := fun v => a (c.number v)) (fun v => (ha (c.number v)).le),
    supp_fill (fun v => ha (c.number v))⟩

theorem positive (b : Vertex n → ℝ) (hb : 0 ≤ b) (hs : supp b = c.val) (i : Axis n) :
    0 < c.T.symm (lift n b) i := by
  have h : b = c.weights (fun j => b (c.number.symm j).val) := by
    ext v
    by_cases hv : v ∈ c.val
    · let w : c.val := ⟨v,hv⟩
      change b w.val = fill c.val _ w.val
      simp only [filled, Equiv.symm_apply_apply]
    rw [weights, on_fill _ _ v hv]
    by_contra hne
    exact hv (hs ▸ (show v ∈ supp b from mem_filter.mpr ⟨mem_univ _,hne⟩))
  rw [h, c.rep, LinearEquiv.symm_apply_apply]
  have hm : (c.number.symm i).val ∈ supp b := by
    rw [hs]; exact (c.number.symm i).property
  exact lt_of_le_of_ne (hb _) (mem_filter.mp hm).2.symm

def Outside : Prop := ∃ v ∈ c.val, v.val ∉ B

theorem not_good (ho : c.Outside) {a : Axis n → ℝ} (ha : ∀ i, 0 < a i) :
    ¬ Good B (c.T a) := by
  rintro ⟨b,hb,he,hz⟩
  obtain ⟨hbest, hs⟩ := c.chosen ha
  have hp := C.nn _ hbest
  have h := C.minimal _ _ hbest hb ((c.rep a).trans he.symm)
  obtain ⟨v,hv,hv'⟩ := ho
  have hv0 : 0 < c.weights a v := lt_of_le_of_ne (hp v)
    (mem_filter.mp (show v ∈ supp (c.weights a) by rwa [hs])).2.symm
  have hpos : 0 < cost B (c.weights a) := by
    change 0 < ∑ w, if w.val ∈ B then 0 else c.weights a w
    apply sum_pos' (fun w _ => by split; exact le_rfl; exact hp w)
    exact ⟨v,mem_univ _, by simpa [hv'] using hv0⟩
  exact (hpos.trans_le h).ne hz.symm

end Frame

theorem lifted_box {a : Vertex n → ℝ} (ha : 0 ≤ a) : Box (lift n a) := by
  refine ⟨by rw [height]; exact sum_nonneg (fun v _ => ha v), fun i => ?_⟩
  rw [coord, height]
  constructor
  · refine sum_nonneg (fun v _ => mul_nonneg (ha v) ?_)
    rcases v.property i with h|h <;> simp [h]
  · refine sum_le_sum (fun v _ => mul_le_of_le_one_right (ha v) ?_)
    rcases v.property i with h|h <;> simp [h]

theorem shift_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    Tendsto (fun r : ℝ => a + r • b) (𝓝[>] 0) (𝓝 a) := by
  have h : Continuous (fun r : ℝ => a + r • b) := by fun_prop
  simpa only [zero_smul, add_zero] using
    (h.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto

theorem Side.eventual {a d : Axis n → ℝ} (h : Side d a) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < (a + r • d) i := by
  refine eventually_all.mpr (fun i => ?_)
  rcases (h i).1.eq_or_lt with he|he
  · filter_upwards [eventually_mem_nhdsWithin] with r hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← he, zero_add]
    exact mul_pos hr ((h i).2 he.symm)
  exact ((continuous_apply i).tendsto a |>.comp (shift_limit a d)).eventually
    (eventually_gt_nhds he)

theorem side_of_frequent {a d : Axis n → ℝ}
    (h : ∃ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < (a + r • d) i) : Side d a := by
  intro i
  constructor
  · exact (isClosed_le continuous_const (continuous_apply i)).mem_of_frequently_of_tendsto
      (h.mono (fun _ hr => (hr i).le)) (shift_limit a d)
  · intro ha
    obtain ⟨r,hr,hr'⟩ := (h.and_eventually eventually_mem_nhdsWithin).exists
    have hp := hr i
    simp only [Pi.add_apply, ha, zero_add, Pi.smul_apply, smul_eq_mul] at hp
    exact pos_of_mul_pos_right hp (le_of_lt (show 0 < r from hr'))

end
end CubeCrossing.Cone

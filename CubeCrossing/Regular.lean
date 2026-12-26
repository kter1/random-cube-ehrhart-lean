import CubeCrossing.Optimal
import CubeCrossing.Partition
import CubeCrossing.ConeHull

/-! # A generic interior direction and bases of optimal lifts -/

namespace CubeCrossing.Cone
noncomputable section
open Finset Filter Topology
variable {n : ℕ} {B : Finset (Point n)}

structure Choice (B : Finset (Point n)) where
  best : (Vertex n → ℝ) → Prop
  exists_best : ∀ a, 0 ≤ a → ∃ b, 0 ≤ b ∧ lift n b = lift n a ∧ best b
  unique : ∀ a b, best a → best b → lift n a = lift n b → a = b
  restrict : ∀ a b, best a → 0 ≤ b → On (supp a) b → best b
  minimal : ∀ a b, best a → 0 ≤ b → lift n a = lift n b → cost B a ≤ cost B b
  nn : ∀ a, best a → 0 ≤ a

def fill (s : Finset (Vertex n)) : (s → ℝ) →ₗ[ℝ] (Vertex n → ℝ) where
  toFun a v := if h : v ∈ s then a ⟨v,h⟩ else 0
  map_add' a b := by ext v; by_cases hv : v ∈ s <;> simp [hv]
  map_smul' t a := by ext v; by_cases hv : v ∈ s <;> simp [hv]

def chart (s : Finset (Vertex n)) := (lift n).comp (fill s)

@[simp] theorem filled {s : Finset (Vertex n)} (a : s → ℝ) (v : s) :
    fill s a v.val = a v := by simp [fill, v.property]

theorem on_fill (s : Finset (Vertex n)) (a : s → ℝ) : On s (fill s a) := by
  intro v hv
  simp [fill, hv]

theorem chart_mem (s : Finset (Vertex n)) (a : Vertex n → ℝ) (ha : On s a) :
    lift n a ∈ LinearMap.range (chart s) := by
  refine ⟨fun v => a v, congrArg (lift n) ?_⟩
  ext v
  by_cases hv : v ∈ s <;> simp [fill, hv, show v ∉ s → a v = 0 from ha v]

theorem fill_nn {s : Finset (Vertex n)} {a : s → ℝ} (ha : ∀ v, 0 ≤ a v) :
    0 ≤ fill s a := by
  intro v
  by_cases hv : v ∈ s
  · exact (filled a ⟨v,hv⟩).symm ▸ ha ⟨v,hv⟩
  · rw [on_fill s a v hv]; exact le_rfl

theorem supp_fill {s : Finset (Vertex n)} {a : s → ℝ} (ha : ∀ v, 0 < a v) :
    supp (fill s a) = s := by
  ext v
  simp only [supp, mem_filter, mem_univ, true_and]
  exact ⟨fun h => by_contra fun hv => h (on_fill s a v hv),
    fun hv => (filled a ⟨v,hv⟩).trans_ne (ha ⟨v,hv⟩).ne'⟩

def Active (C : Choice B) (s : Finset (Vertex n)) : Prop :=
  ∃ a, C.best a ∧ supp a = s

theorem Active.best {C : Choice B} {s : Finset (Vertex n)} (h : Active C s)
    {a : s → ℝ} (ha : ∀ v, 0 ≤ a v) : C.best (fill s a) := by
  obtain ⟨b,hb,hs⟩ := h
  exact C.restrict b _ hb (fill_nn ha) (hs.symm ▸ on_fill s a)

theorem Active.inj {C : Choice B} {s : Finset (Vertex n)} (h : Active C s) :
    Function.Injective (chart s) := by
  intro a b he
  let u : s → ℝ := fun v => |a v| + |b v|
  have he' : chart s (a+u) = chart s (b+u) := by rw [map_add, map_add, he]
  have hf := C.unique _ _ (h.best (a := a+u) (fun v => by
    simp only [Pi.add_apply, u]; linarith [neg_le_abs (a v), abs_nonneg (b v)]))
    (h.best (a := b+u) (fun v => by
      simp only [Pi.add_apply, u]; linarith [neg_le_abs (b v), abs_nonneg (a v)])) he'
  ext v
  have hv := congrFun hf v.val
  simpa only [filled, Pi.add_apply, add_left_inj] using hv

def Generic (u : Space n) : Prop :=
  ∀ s : Finset (Vertex n), u ∈ LinearMap.range (chart s) →
    Function.Surjective (chart s)

private theorem avoid (S : Finset (Finset (Vertex n))) (U : Set (Space n))
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, ∀ s ∈ S, u ∈ LinearMap.range (chart s) → Function.Surjective (chart s) := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty => exact ⟨_, hne.choose_spec, by simp⟩
  | @insert s S hs ih =>
    by_cases h : Function.Surjective (chart s)
    · obtain ⟨u, hu, H⟩ := ih U ho hne
      exact ⟨u, hu, by simpa [h] using H⟩
    let V := LinearMap.range (chart s)
    have hn : (U \ (V : Set (Space n))).Nonempty := by
      by_contra! hh
      have sub : U ⊆ (V : Set (Space n)) := by
        intro x hx
        by_contra h'
        exact Set.notMem_empty x (hh ▸ (show x ∈ U \ (V : Set (Space n)) from ⟨hx,h'⟩))
      haveI : (𝓝[{x : ℝ | IsUnit x}] (0:ℝ)).NeBot := by
        rw [show {x : ℝ | IsUnit x} = ({0} : Set ℝ)ᶜ by ext; simp]
        infer_instance
      exact h (LinearMap.range_eq_top.mp
        (V.eq_top_of_nonempty_interior' (hne.mono (interior_maximal sub ho))))
    obtain ⟨u, hu, H⟩ := ih _ (ho.sdiff V.closed_of_finiteDimensional) hn
    refine ⟨u, hu.1, fun t ht ht' => ?_⟩
    rcases mem_insert.mp ht with rfl|h'
    · exact (hu.2 ht').elim
    exact H t h' ht'

theorem direction {k : ℕ} (hb : ∀ w ∈ B, Binary w) (hc : Covered (B : Set (Point n)) k)
    (hk : k < n) : ∃ u : Space n, Good B u ∧ OpenBox u ∧ Generic u := by
  let x : Space n := (2,fun _ => 1)
  have h : x ∈ interior {y | Good B y} := by
    apply tent_interior hb hc (by norm_num [x]) (by intro i; norm_num [x])
    have h' : (k:ℝ) < n := by exact_mod_cast hk
    norm_num [x]
    linarith
  let U := {y : Space n | 0 < y.1} ∩ ⋂ i, {y : Space n | 0 < y.2 i ∧ y.2 i < y.1}
  have ho : IsOpen U := by
    refine (isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite ?_)
    intro i
    exact (isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_snd) continuous_fst)
  have hx : x ∈ U := ⟨by norm_num [x], Set.mem_iInter.mpr (fun _ => by norm_num [x])⟩
  obtain ⟨u,⟨hg,hu⟩,hgen⟩ := avoid univ _ (isOpen_interior.inter ho)
    (show (interior {y | Good B y} ∩ U).Nonempty from ⟨x,h,hx⟩)
  exact ⟨u, (show u ∈ {y | Good B y} from interior_subset hg), ⟨hu.1, fun i => Set.mem_iInter.mp hu.2 i⟩,
    fun s => hgen s (mem_univ _)⟩

theorem Generic.nz {s : Finset (Vertex n)} {u : Space n} (hu : Generic u)
    (hi : Function.Injective (chart s)) {d : s → ℝ} (hd : chart s d = u) (v : s) :
    d v ≠ 0 := by
  intro hv
  have h : u ∈ LinearMap.range (chart (s.erase v.val)) := by
    rw [← hd]
    apply chart_mem
    intro w hw
    by_cases h : w = v.val
    · rw [h, filled, hv]
    exact on_fill s d w (fun hm => hw (mem_erase.mpr ⟨h,hm⟩))
  obtain ⟨b, hb⟩ := hu _ h (chart s (fun _ => 1))
  let c := fill (s.erase v.val) b
  let a : s → ℝ := fun w => c w.val
  have hf : fill s a = c := by
    ext w
    by_cases hw : w ∈ s
    · exact filled a ⟨w,hw⟩
    exact (on_fill _ _ w hw).trans (on_fill _ b w (fun h' => hw (mem_of_mem_erase h'))).symm
  have ht := hi (show chart s a = chart s (fun _ => 1) from
    (congrArg (lift n) hf).trans hb)
  have hh := congrFun hf v.val
  rw [filled, ht] at hh
  exact one_ne_zero (hh.trans (on_fill _ b _ (notMem_erase _ _)))

end
end CubeCrossing.Cone

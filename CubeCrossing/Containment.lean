import CubeCrossing.Coverage
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

/-! # Containment from face-center coverage

On each box nearest a cube corner the distance coordinates are affine.
In these coordinates, transfer mass between any two fractional entries
up to the first endpoint, and interpolate. A final fractional entry may
be rounded either way because the sum threshold is an integer.
-/

namespace CubeCrossing
noncomputable section

variable {n k : ℕ} {A : Set (Point n)} {x : Point n}

def tent (t : ℝ) : ℝ := 2 * min t (1-t)

private theorem fractional (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    {i : Fin n} (hi : i ∈ free x) : 0 < x i ∧ x i < 1 := by
  obtain ⟨hne,hne'⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨lt_of_le_of_ne (hx i).1 hne.symm, lt_of_le_of_ne (hx i).2 hne'⟩

private def shift (x : Point n) (i j : Fin n) (a : ℝ) : Point n :=
  fun l => x l - (if l = i then a else 0) + (if l = j then a else 0)

private theorem shift_endpoint (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    {i j : Fin n} (hi : i ∈ free x) (hj : j ∈ free x) (hij : i ≠ j) :
    let a := min (x i) (1-x j)
    let y := shift x i j a
    0 < a ∧ (∀ l, y l ∈ Set.Icc (0:ℝ) 1) ∧ ∑ l, y l = ∑ l, x l ∧
      (free y).card < (free x).card := by
  intro a y
  obtain ⟨hi0,hi1⟩ := fractional hx hi
  obtain ⟨hj0,hj1⟩ := fractional hx hj
  have ha : 0 < a := lt_min hi0 (sub_pos.mpr hj1)
  have ha' : a ≤ x i := min_le_left _ _
  have ha'' : a ≤ 1 - x j := min_le_right _ _
  have yi : y i = x i - a := by simp [y, shift, hij]
  have yj : y j = x j + a := by simp [y, shift, hij.symm]
  have yo (l : Fin n) (hli : l ≠ i) (hlj : l ≠ j) : y l = x l := by
    simp [y, shift, hli, hlj]
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro l
    by_cases hli : l = i
    · rw [hli, yi]; constructor <;> linarith
    by_cases hlj : l = j
    · rw [hlj, yj]; constructor <;> linarith
    rw [yo l hli hlj]
    exact hx l
  · simp [y, shift, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · apply Finset.card_lt_card
    constructor
    · intro l hl
      by_cases hli : l = i
      · exact hli.symm ▸ hi
      by_cases hlj : l = j
      · exact hlj.symm ▸ hj
      simpa only [free, Finset.mem_filter, yo l hli hlj] using hl
    intro h
    rcases min_choice (x i) (1-x j) with he | he
    · exact (Finset.mem_filter.mp (h hi)).2.1 (by rw [yi]; exact sub_eq_zero.mpr he.symm)
    · exact (Finset.mem_filter.mp (h hj)).2.2 (by rw [yj]; unfold a; rw [he]; ring)

private theorem binary_sum (hx : Binary x) :
    ∑ i, x i = ((Finset.univ.filter fun i => x i = 1).card : ℝ) := by
  calc
    _ = ∑ i, (if x i = 1 then (1:ℝ) else 0) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases hx i with h | h <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- For a convex target, it suffices to check the binary points satisfying the constraint. -/
private theorem binary_lift {C : Set (Point n)} (hc : Convex ℝ C)
    (hb : ∀ y : Point n, Binary y → (k:ℝ) ≤ ∑ l, y l → y ∈ C)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hs : (k:ℝ) ≤ ∑ l, x l) : x ∈ C := by
  generalize hd : (free x).card = d
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases hbin : Binary x
    · exact hb x hbin hs
    unfold Binary at hbin
    push Not at hbin
    obtain ⟨i, hi⟩ := hbin
    have him : i ∈ free x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    by_cases hpair : ∃ j ∈ free x, i ≠ j
    · obtain ⟨j, hj, hij⟩ := hpair
      let a := min (x i) (1 - x j)
      let b := min (x j) (1 - x i)
      obtain ⟨ha,hy,hy',hy''⟩ := shift_endpoint hx him hj hij
      obtain ⟨hb',hz,hz',hz''⟩ := shift_endpoint hx hj him hij.symm
      have h : 0 < a+b := add_pos ha hb'
      have yy := ih _ (hy''.trans_eq hd) hy (hs.trans_eq hy'.symm) rfl
      have zz := ih _ (hz''.trans_eq hd) hz (hs.trans_eq hz'.symm) rfl
      have hid : (b/(a+b)) • shift x i j a + (a/(a+b)) • shift x j i b = x := by
        funext l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift]
        split_ifs <;> field_simp <;> ring
      rw [← hid]
      exact hc yy zz (div_nonneg hb'.le h.le) (div_nonneg ha.le h.le)
        (by rw [← add_div, add_comm b, div_self h.ne'])
    let y (t : ℝ) : Point n := fun j => if j = i then t else x j
    have bin (t : ℝ) (ht : t = 0 ∨ t = 1) : Binary (y t) := by
      intro j
      by_cases he : j = i
      · simpa [y, he] using ht
      simp only [y, if_neg he]
      by_contra hj
      exact hpair ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_or.mp hj⟩, Ne.symm he⟩
    have hsum (t : ℝ) : ∑ l, y t l = ∑ l, y 0 l + t := by
      have he (l : Fin n) : y t l = y 0 l + if l = i then t else 0 := by
        by_cases hli : l = i <;> simp [y, hli]
      simp_rw [he, Finset.sum_add_distrib]
      simp
    have h0 := bin 0 (.inl rfl)
    have hl : (k : ℝ) ≤ ∑ l, y 0 l := by
      have hh : ∑ l, x l = ∑ l, y 0 l + x i := by
        rw [← hsum]
        have he : y (x i) = x := by funext j; by_cases hji : j = i <;> simp [y, hji]
        rw [he]
      have hlt : (k:ℝ) < ∑ l, y 0 l + 1 := by
        rw [hh] at hs
        exact hs.trans_lt (add_lt_add_right (fractional hx him).2 _)
      rw [binary_sum h0] at hlt ⊢
      exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hlt :
        k < (Finset.univ.filter fun l => y 0 l = 1).card + 1)
    have h1 := bin 1 (.inr rfl)
    have hu : (k : ℝ) ≤ ∑ l, y 1 l := by rw [hsum]; linarith
    have hid : (1-x i) • y 0 + x i • y 1 = x := by
      funext l
      by_cases he : l = i <;> simp [y, he]
      ring
    rw [← hid]
    exact hc (hb _ h0 hl) (hb _ h1 hu) (sub_nonneg.mpr (hx i).2) (hx i).1 (by ring)

/-- Every point of the thick central region in (2) lies in the covered hull. -/
theorem Covered.contains (h : Covered A k) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hs : (k:ℝ) ≤ ∑ i, tent (x i)) : x ∈ convexHull ℝ A := by
  let f (y : Point n) : Point n := fun i =>
    if x i ≤ 1/2 then y i/2 else 1 - y i/2
  let C := {y : Point n | f y ∈ convexHull ℝ A}
  have hc : Convex ℝ C := by
    intro y hy z hz a b ha hb hab
    have hf : f (a • y + b • z) = a • f y + b • f z := by
      funext i
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> linarith
    change f _ ∈ convexHull ℝ A
    rw [hf]
    exact convex_convexHull ℝ A hy hz ha hb hab
  have hb (y : Point n) (hy : Binary y) (hys : (k:ℝ) ≤ ∑ i, y i) : y ∈ C := by
    apply h
    · intro i
      rcases hy i with he | he
      · unfold f
        split_ifs <;> simp [he]
      · right; right
        exact ⟨0, by unfold f; split_ifs <;> norm_num [he]⟩
    · have he : free (f y) = Finset.univ.filter (fun i => y i = 1) := by
        ext i
        rw [free, Finset.mem_filter, Finset.mem_filter]
        unfold f
        rcases hy i with hi | hi <;> split_ifs <;> norm_num [hi]
      rw [he]
      rw [binary_sum hy] at hys
      exact_mod_cast hys
  let y : Point n := fun i => tent (x i)
  have hy (i : Fin n) : y i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hi,hi'⟩ := hx i
    unfold y tent
    rcases min_choice (x i) (1-x i) with hmin | hmin <;>
      constructor <;> linarith [min_le_left (x i) (1-x i), min_le_right (x i) (1-x i)]
  have he : f y = x := by
    funext i
    unfold f y tent
    split_ifs with hi
    · rw [min_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith)]
      ring
  have hmem : y ∈ C := binary_lift hc hb hy hs
  change f y ∈ convexHull ℝ A at hmem
  rwa [he] at hmem

/-- Strict inequalities in the open cube give interior membership. -/
theorem Covered.contains_interior (h : Covered A k) (hx : ∀ i, x i ∈ Set.Ioo (0:ℝ) 1)
    (hs : (k:ℝ) < ∑ i, tent (x i)) : x ∈ interior (convexHull ℝ A) := by
  let U := ⋂ i : Fin n, {v : Point n | v i ∈ Set.Ioo (0:ℝ) 1}
  have hu : IsOpen U := isOpen_iInter_of_finite
    (fun i => isOpen_Ioo.preimage (continuous_apply i))
  have ht : Continuous (fun v : Point n => ∑ i, tent (v i)) := by
    unfold tent
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_apply i).min (continuous_const.sub (continuous_apply i)))
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((hu.inter (isOpen_lt continuous_const ht)).mem_nhds
    (show x ∈ U ∩ {v : Point n | (k:ℝ) < ∑ i, tent (v i)} from
      ⟨Set.mem_iInter.mpr hx, hs⟩)) ?_
  intro v hv
  exact h.contains (fun i => Set.Ioo_subset_Icc_self (Set.mem_iInter.mp hv.1 i))
    (le_of_lt hv.2)

end
end CubeCrossing

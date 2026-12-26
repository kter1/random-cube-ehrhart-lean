import CubeCrossing.Setup
import CubeCrossing.Roots

/-! Distinct negative roots from the ordered brackets and a negative value near zero. -/

namespace CubeCrossing

open Polynomial

private theorem bracket_root {P : ℝ[X]} {l r : ℝ} (hlr : l < r)
    (h : P.eval l * P.eval r < 0) : ∃ x ∈ Set.Ioo l r, P.eval x = 0 := by
  have hc : Continuous (fun x => P.eval x) :=
    continuous_iff_continuousAt.mpr (fun x => (P.hasDerivAt x).continuousAt)
  rcases mul_neg_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact intermediate_value_Ioo' hlr.le hc.continuousOn ⟨hr, hl⟩
  · exact intermediate_value_Ioo hlr.le hc.continuousOn ⟨hl, hr⟩

/-- Each bracket contributes a distinct root strictly below the cutoff. -/
theorem Grid.roots {P : ℝ[X]} {d : ℕ} {c : ℝ} (h : Grid P d c) :
    ∃ s : Finset ℝ, s.card = d ∧ ∀ y ∈ s, y < c ∧ P.eval y = 0 := by
  obtain ⟨l, r, hbr, hsep⟩ := h
  have hroot (i : Fin d) := bracket_root (hbr i).1 (hbr i).2.2
  choose z hz heval using hroot
  have hmono : StrictMono z := by
    intro i j hij
    exact ((hz i).2.trans_le (hsep i j hij)).trans (hz j).1
  refine ⟨Finset.univ.image z, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(hz i).2.trans_le (hbr i).2.1, heval i⟩

/-- A dip gives two further roots between the cutoff and zero, exhausting the degree. -/
theorem dip_simple {P : ℤ[X]} {S ε : ℝ} {n : ℕ} (hn : 3 ≤ n) (hs : 0 < S)
    (h : AtRank P n S ε) (hd : Dip P S) : SimpleNegative (realPoly P) := by
  obtain ⟨c, hc, hpc, grid⟩ := h.brackets
  obtain ⟨s, hcard, hroots⟩ := grid.roots
  obtain ⟨u, hu, hu₃, hpu⟩ := hd
  have hleft : c < -u / S :=
    hc.trans_le (div_le_div_of_nonneg_right (neg_le_neg hu₃) hs.le)
  have hright : -u / S < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) hs
  have hp₀ : 0 < (realPoly P).eval 0 := by rw [at_zero h]; exact zero_lt_one
  obtain ⟨y, ⟨hcy, hyu⟩, hpy⟩ := bracket_root hleft (mul_neg_of_pos_of_neg hpc hpu)
  obtain ⟨z, ⟨huz, hz⟩, hpz⟩ := bracket_root hright (mul_neg_of_neg_of_pos hpu hp₀)
  have hyz := hyu.trans huz
  have hy : y ∉ s := fun hm => hcy.asymm (hroots y hm).1
  have hz' : z ∉ insert y s := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact hyz.ne' heq
    · exact (hcy.trans hyz).asymm (hroots z hm).1
  refine ⟨insert z (insert y s), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hz', Finset.card_insert_of_notMem hy, hcard,
      realPoly_degree, h.degree]
    omega
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hz, hpz⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hyz.trans hz, hpy⟩
    exact ⟨(hroots w hw).1.trans (hleft.trans hright), (hroots w hw).2⟩

end CubeCrossing

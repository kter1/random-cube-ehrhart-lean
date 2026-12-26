import Manuscript
import Mathlib.Algebra.Polynomial.Reverse

/-! Attempts to break the statement by dropping degree, shifting the crossing,
or confusing reversal at an index with the degree of the reversed polynomial. -/
namespace Referee
noncomputable section
open Polynomial CubeCrossing CubeCrossing.RandomHull

/-- The packaged root predicate alone permits a vacuous witness. -/
theorem degree_needed : SimpleNegative 0 ∧ ¬ AllNegative 3 0 := by
  constructor
  · exact ⟨∅,by simp,by simp⟩
  · rintro ⟨s,hs,_,he⟩
    have h := congrArg Multiset.card he
    simp [Polynomial.aroots, hs] at h

variable {n : ℕ}

/-- Both observation endpoints matter. The last failure and first success
of each test refer to adjacent ranks of the very same ordering. -/
theorem adjacent {σ : Orderings n} (hn : 3 ≤ n) (h : Success σ) :
    ∃ i j, firstRank n < i ∧ i < j ∧ j ≤ 2^n ∧
      ¬ StrictLC (prefixNumerator (prefixSet σ) (i-1)) ∧
      StrictLC (prefixNumerator (prefixSet σ) i) ∧
      Pair n (realPoly (prefixNumerator (prefixSet σ) (j-1))) ∧
      AllNegative n (realPoly (prefixNumerator (prefixSet σ) j)) := by
  obtain ⟨⟨i,j⟩,⟨c,_⟩,_⟩ := h.ranks
  have hi : firstRank n < i := c.start
  have hij : i < j := c.ordered
  have hj : j ≤ 2^n := c.finish
  refine ⟨i,j,hi,hij,hj,?_,?_,?_,?_⟩
  · intro e
    have : i ≤ i-1 := (c.lc (i-1) (by omega) (by omega)).mp e
    omega
  · exact (c.lc i hi.le (by omega)).mpr le_rfl
  · exact pair_count hn (h.prefixes (j-1) (by omega) (by omega)).degree c.last_step.1
  · exact (all_iff hn (h.prefixes j (by omega) hj).degree).mp c.last_step.2

/-- The reversed deficit has zero coefficient at index n−1, for every sample. -/
theorem top_vanish (B : Finset (Point n)) :
    ((deficit B).reflect (n-1)).coeff (n-1) = 0 := by
  have hr : revAt (n-1) (n-1) = 0 := by simp [revAt]
  rw [coeff_reflect,hr,deficit,coeff_sub,Eulerian.A_coeff_zero,realPoly,
      coeff_map,numerator_constant,map_one,sub_self]

/-- The reversal exponent is n−1. The reversed deficit has degree at most n−2
under the degree hypothesis on the numerator. -/
theorem reversal_degree {B : Finset (Point n)} (hn : 2 ≤ n)
    (hd : (numerator B).natDegree = n-1) :
    ((deficit B).reflect (n-1)).natDegree ≤ n-2 := by
  have hd' : (deficit B).natDegree ≤ n-1 := by
    refine natDegree_sub_le _ _ |>.trans ?_
    rw [Eulerian.A_natDegree (by omega : 1 ≤ n), realPoly_degree, hd, max_self]
  have hle := (natDegree_reflect_le (N := n-1) (p := deficit B)).trans
    (max_le le_rfl hd')
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show n-1 ≤ i by omega).eq_or_lt with rfl | hlt
  · exact top_vanish B
  exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt hlt)

end
end Referee

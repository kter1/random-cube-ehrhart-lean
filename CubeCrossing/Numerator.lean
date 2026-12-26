import CubeCrossing.Hulls

/-! # Finite Ehrhart numerator in the ambient dimension

A grid point with denominator r is counted in the original hull, equivalently
its multiple by r is a lattice point in the dilated hull. We use the
degree-through-n convolution definition and need only the first four terms.
-/

namespace CubeCrossing
open Polynomial
noncomputable section
variable {n : ℕ}

/-- L(0) = 1 by convention. The mesh with r interior choices has denominator r+1. -/
def lattice (B : Finset (Point n)) : ℕ → ℤ
  | 0 => 1
  | r+1 => (points (B : Set (Point n)) r).card

/-- Coefficient of degree i in (1-X)^(n+1) times the counting series. -/
def hstar (B : Finset (Point n)) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i+1), (-1 : ℤ)^j * (n+1).choose j * lattice B (i-j)

def numerator (B : Finset (Point n)) : ℤ[X] :=
  ∑ i ∈ Finset.range (n+1), monomial i (hstar B i)

theorem numerator_coeff (B : Finset (Point n)) {i : ℕ} (hi : i ≤ n) :
    (numerator B).coeff i = hstar B i := by
  simp [numerator, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    show i < n+1 by omega]

theorem numerator_constant (B : Finset (Point n)) : (numerator B).coeff 0 = 1 := by
  rw [numerator_coeff B (Nat.zero_le n)]
  simp [hstar, lattice]

theorem low_of_vertices (B : Finset (Point n)) (hn : 3 ≤ n)
    (hv : points (B : Set (Point n)) 0 = B) :
    LowCoeffs (numerator B) (B : Set (Point n)) B.card := by
  constructor
  · rw [numerator_coeff B (by omega : 1 ≤ n)]
    norm_num [hstar, Finset.sum_range_succ, lattice, hv]
    ring
  · rw [numerator_coeff B (by omega : 2 ≤ n)]
    norm_num [hstar, Finset.sum_range_succ, lattice, hv, count]
    ring
  · rw [numerator_coeff B hn]
    norm_num [hstar, Finset.sum_range_succ, lattice, hv, count]
    ring

end
end CubeCrossing

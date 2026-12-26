import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Geometry of the two meshes in the unit cube -/

namespace CubeCrossing
noncomputable section

abbrev Point (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def Binary (v : Point n) : Prop := ∀ i, v i = 0 ∨ v i = 1

/-- r interior choices in each coordinate, for dilation r + 1. -/
def OnMesh (r : ℕ) (x : Point n) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1 ∨ ∃ j : Fin r, x i = ((j.val : ℝ) + 1) / ((r : ℝ) + 1)

def free (x : Point n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0 ∧ x i ≠ 1

def Incident (v x : Point n) : Prop :=
  ∀ i, (x i = 0 → v i = 0) ∧ (x i = 1 → v i = 1)

def Covered (A : Set (Point n)) (k : ℕ) : Prop :=
  ∀ x, OnMesh 1 x → k ≤ (free x).card → x ∈ convexHull ℝ A

def budget (n r k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, n.choose j * r ^ j

end
end CubeCrossing

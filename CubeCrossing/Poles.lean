import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic

namespace CubeCrossing.Eulerian
noncomputable section
open Real

/-- Even poles for t = 0, odd poles for t = 1. We index down the imaginary axis. -/
def pole (N : ℕ) (x t : ℝ) (k : ℤ) : ℂ :=
  1 / ((x : ℂ) - ((t : ℂ) + 2*(k : ℂ)) * π * Complex.I)^N

def poleSum (N : ℕ) (x t : ℝ) : ℂ := ∑' k : ℤ, pole N x t k

end
end CubeCrossing.Eulerian

/-
# LinearAlgebraBook.Chapter7.MatrixExponentials

The matrix exponential of a diagonal matrix (Section 3 of Chapter 7).
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace LinearAlgebraBook.Chapter7

open scoped Matrix

/-- The exponential of a diagonal matrix is diagonal, with the exponentials
of the diagonal entries. (Section 3, the diagonal case.) -/
theorem matrix_exp_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    NormedSpace.exp (Matrix.diagonal d) =
      Matrix.diagonal (fun i => Real.exp (d i)) := by
  -- Use the lemma for the exponential of a diagonal matrix.
  rw [Matrix.exp_diagonal]
  -- It remains to compare the diagonal functions.
  congr 1
  funext i
  -- Exponentials of functions act pointwise.
  rw [Pi.coe_exp]
  -- Match Real.exp with the exponential of the real numbers.
  exact (congrFun Real.exp_eq_exp_ℝ (d i)).symm

end LinearAlgebraBook.Chapter7

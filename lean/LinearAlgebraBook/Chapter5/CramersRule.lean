import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear Algebra: A Geometric Approach - Chapter 5, Lean companion

Each declaration here matches a Lean tag in the LaTeX chapter: the
properties of determinants, cofactor expansion, Cramer's rule, the inverse
formula, and the volume scaling result.

This file holds Cramer's rule and the inverse formula.
-/

open Matrix

namespace LinearAlgebraBook.Chapter5

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Proposition 5.23 (Cramer's rule): if `A *ᵥ x = b` and `det A` is
nonzero, then `x i` is the determinant of `A` with column `i` replaced by
`b`, divided by `det A`. -/
theorem cramer_rule (A : Matrix n n ℝ) (b x : n → ℝ) (hx : A *ᵥ x = b)
    (hdet : A.det ≠ 0) (i : n) :
    x i = (A.updateCol i b).det / A.det := by
  -- Rewrite the system as `det A • x = adjugate A *ᵥ b`.
  have hmul : A.det • x = Matrix.cramer A b := by
    calc
      A.det • x = (A.det • (1 : Matrix n n ℝ)) *ᵥ x := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (A.adjugate * A) *ᵥ x := by rw [Matrix.adjugate_mul]
      _ = A.adjugate *ᵥ (A *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = A.adjugate *ᵥ b := by rw [hx]
      _ = Matrix.cramer A b := (Matrix.cramer_eq_adjugate_mulVec A b).symm
  -- Read entry `i` of the vector equation.
  have hi : A.det * x i = (A.updateCol i b).det := by
    have := congrFun hmul i
    simpa [Matrix.cramer_apply] using this
  exact eq_div_of_mul_eq hdet (by rw [mul_comm]; exact hi)

/-- Proposition 5.25: the inverse of a nonsingular matrix is the transpose
of its cofactor matrix, divided by the determinant. -/
theorem inv_eq_adjugate_smul {A : Matrix n n ℝ} (_h : A.det ≠ 0) :
    A⁻¹ = A.det⁻¹ • A.adjugate := by
  -- The inverse definition and the ring inverse give the scalar factor.
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

end LinearAlgebraBook.Chapter5

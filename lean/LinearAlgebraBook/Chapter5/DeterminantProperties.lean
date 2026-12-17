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

This file holds the basic properties of the determinant.
-/

open Matrix

namespace LinearAlgebraBook.Chapter5

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Theorem 5.4: a square matrix is nonsingular exactly when its determinant
is nonzero. -/
theorem nonsingular_iff_det_ne_zero {A : Matrix n n ℝ} :
    IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Proposition 5.10: the determinant equals the determinant of the
transpose. -/
theorem det_transpose_eq (A : Matrix n n ℝ) : Aᵀ.det = A.det :=
  Matrix.det_transpose A

/-- Theorem 5.8: the determinant is multiplicative. -/
theorem det_mul_eq (A B : Matrix n n ℝ) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-- Corollary 5.9: the inverse of a nonsingular matrix has inverse
determinant. -/
theorem det_inv_eq {A : Matrix n n ℝ} (_h : A.det ≠ 0) :
    A⁻¹.det = (A.det)⁻¹ := by
  -- Use the nonsingular inverse formula and rewrite the ring inverse.
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

/-- Exercise 5.1.5: scaling every entry multiplies the determinant by the
n-th power of the scalar. -/
theorem det_smul_eq (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).det = c ^ Fintype.card n * A.det :=
  Matrix.det_smul A c

/-- Proposition 5.5: the determinant of an upper triangular matrix is the
product of its diagonal entries. -/
theorem det_upperTriangular_eq_prod [LinearOrder n] (A : Matrix n n ℝ)
    (h : A.IsUpperTriangular) : A.det = ∏ i, A i i :=
  Matrix.det_of_isUpperTriangular h

end LinearAlgebraBook.Chapter5

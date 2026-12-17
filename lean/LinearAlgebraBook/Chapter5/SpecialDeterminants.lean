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

This file holds determinants of special matrix families.
-/

open Matrix

namespace LinearAlgebraBook.Chapter5

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Exercise 5.1.10: an orthogonal matrix has determinant `1` or `-1`. -/
theorem det_orthogonal_eq_pm_one (A : Matrix n n ℝ) (h : Aᵀ * A = 1) :
    A.det = 1 ∨ A.det = -1 := by
  -- The transpose has the same determinant, so the square is `1`.
  have hsq : A.det * A.det = 1 := by
    calc
      A.det * A.det = Aᵀ.det * A.det := by rw [Matrix.det_transpose]
      _ = (Aᵀ * A).det := (Matrix.det_mul Aᵀ A).symm
      _ = 1 := by rw [h, Matrix.det_one]
  exact mul_self_eq_one_iff.mp hsq

/-- Exercise 5.1.11: a skew-symmetric matrix of odd size has determinant
zero. -/
theorem det_skewSymmetric_odd_eq_zero {k : ℕ}
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (hA : Aᵀ = -A) :
    A.det = 0 := by
  -- Transposing and negating both leave the determinant unchanged.
  have h : A.det = -A.det := by
    calc
      A.det = Aᵀ.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [hA]
      _ = (-1 : ℝ) ^ Fintype.card (Fin (2 * k + 1)) * A.det := Matrix.det_neg A
      _ = -A.det := by
        rw [Fintype.card_fin]
        have hodd : Odd (2 * k + 1) := ⟨k, by ring⟩
        rw [hodd.neg_one_pow]
        ring
  -- A real number equal to its own negation is zero.
  linarith

/-- Exercise 5.1.9(a): the determinant of a block upper triangular matrix
is the product of the determinants of the diagonal blocks. -/
theorem det_fromBlocks_zero21_eq {m : Type u} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B (0 : Matrix n m ℝ) D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

end LinearAlgebraBook.Chapter5

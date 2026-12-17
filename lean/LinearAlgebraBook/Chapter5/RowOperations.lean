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

This file holds the effects of row operations on the determinant.
-/

open Matrix

namespace LinearAlgebraBook.Chapter5

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Proposition 5.1 (3): adding a multiple of one row to another row leaves
the determinant unchanged. -/
theorem det_row_add_mul_eq (A : Matrix n n ℝ) {i j : n} (hij : i ≠ j) (c : ℝ) :
    (A.updateRow i (A i + c • A j)).det = A.det :=
  Matrix.det_updateRow_add_smul_self A hij c

/-- Proposition 5.1 (2): multiplying one row by a scalar multiplies the
determinant by that scalar. -/
theorem det_row_smul_eq (A : Matrix n n ℝ) (j : n) (c : ℝ) :
    (A.updateRow j (c • A j)).det = c * A.det := by
  -- The updated row still equals row `j` of the original matrix.
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- Proposition 5.1 (1): exchanging two rows changes the sign of the
determinant. -/
theorem det_swap_rows_eq (A : Matrix n n ℝ) {i j : n} (hij : i ≠ j) :
    (A.submatrix (Equiv.swap i j) id).det = -A.det := by
  -- A swap has sign `-1`, and the cast from units keeps it negative.
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul]

end LinearAlgebraBook.Chapter5

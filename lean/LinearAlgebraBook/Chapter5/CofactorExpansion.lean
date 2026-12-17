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

This file holds cofactor expansion along a row or a column.
-/

open Matrix

namespace LinearAlgebraBook.Chapter5

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Proposition 5.20: cofactor expansion along row `i`. -/
theorem cofactor_expansion_row {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (i : Fin n.succ) :
    A.det = ∑ j : Fin n.succ, (-1) ^ (i + j : ℕ) * A i j *
      (A.submatrix i.succAbove j.succAbove).det :=
  Matrix.det_succ_row A i

/-- Proposition 5.21: cofactor expansion along column `j`. -/
theorem cofactor_expansion_column {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (j : Fin n.succ) :
    A.det = ∑ i : Fin n.succ, (-1) ^ (i + j : ℕ) * A i j *
      (A.submatrix i.succAbove j.succAbove).det :=
  Matrix.det_succ_column A j

end LinearAlgebraBook.Chapter5

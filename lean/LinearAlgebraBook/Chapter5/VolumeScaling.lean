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

This file holds the volume scaling result for a linear map.
-/

open Matrix

namespace LinearAlgebraBook.Chapter5

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- Proposition 5.34: applying a linear transformation to the columns of a
matrix multiplies its determinant by the determinant of the map. -/
theorem det_volume_scale {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (V : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j => f (fun k => V k j) i).det =
      LinearMap.det f * V.det := by
  -- The image matrix is the matrix of `f` times `V`.
  have hmat :
      Matrix.of (fun i j => f (fun k => V k j) i) =
        LinearMap.toMatrix' f * V := by
    ext i j
    rw [Matrix.mul_apply]
    -- Entry `i` of the matrix-vector product gives the same value.
    have h := congrFun (LinearMap.toMatrix'_mulVec f (fun k => V k j)) i
    simpa [Matrix.mulVec, dotProduct] using h.symm
  rw [hmat, Matrix.det_mul, LinearMap.det_toMatrix']

end LinearAlgebraBook.Chapter5

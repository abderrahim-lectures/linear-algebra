/-
# LinearAlgebraBook.Chapter1.RowOperations

Lean 4 companion for Chapter 1: row operations and the solution set of a
linear system.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter1

/-- Theorem 4.1 for the row operation that adds `c` times row `j` to row `i`. -/
theorem transvection_solution_set {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i j : m)
    (hij : i ≠ j) (c : ℝ) :
    (Matrix.transvection i j c * A).mulVec x =
        (Matrix.transvection i j c).mulVec b ↔ A.mulVec x = b := by
  constructor
  · intro h
    -- Apply the inverse row operation to both sides.
    have h' := congrArg (Matrix.transvection i j (-c)).mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h'
    simp only [← Matrix.mul_assoc,
      Matrix.transvection_mul_transvection_same (i := i) (j := j) hij (-c) c,
      neg_add_cancel, Matrix.transvection_zero, Matrix.one_mul,
      Matrix.one_mulVec] at h'
    exact h'
  · intro h
    rw [← Matrix.mulVec_mulVec, h]

/-- Theorem 4.1 for swapping two rows. -/
theorem swap_solution_set {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i j : m) :
    (Matrix.swap ℝ i j * A).mulVec x =
        (Matrix.swap ℝ i j).mulVec b ↔ A.mulVec x = b := by
  constructor
  · intro h
    -- A row swap is its own inverse.
    have h' := congrArg (Matrix.swap ℝ i j).mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h'
    simp only [← Matrix.mul_assoc, Matrix.swap_mul_self, Matrix.one_mul,
      Matrix.one_mulVec] at h'
    exact h'
  · intro h
    rw [← Matrix.mulVec_mulVec, h]

/-- Theorem 4.1 for scaling a row by a nonzero scalar. -/
theorem rowScale_solution_set {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m)
    (c : ℝ) (hc : c ≠ 0) :
    (Matrix.rowScale i c * A).mulVec x =
        (Matrix.rowScale i c).mulVec b ↔ A.mulVec x = b := by
  constructor
  · intro h
    -- Scale back by the inverse of the nonzero scalar.
    have h' := congrArg (Matrix.rowScale i c⁻¹).mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h'
    simp only [← Matrix.mul_assoc, Matrix.rowScale_mul_rowScale,
      inv_mul_cancel₀ hc, Matrix.rowScale_one, Matrix.one_mul,
      Matrix.one_mulVec] at h'
    exact h'
  · intro h
    rw [← Matrix.mulVec_mulVec, h]

end LinearAlgebraBook.Chapter1

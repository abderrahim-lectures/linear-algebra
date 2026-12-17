/-
# LinearAlgebraBook.Chapter2.Transpose

Lean 4 companion for Chapter 2: the transpose and the dot product.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter2

/-- Proposition 5.1(4): the transpose reverses the order of a product. -/
theorem transpose_mul {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).transpose = B.transpose * A.transpose :=
  Matrix.transpose_mul A B

/-- Proposition 5.1(5): the transpose of an inverse is the inverse of the
transpose. -/
theorem transpose_inv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : (A⁻¹).transpose = A.transpose⁻¹ :=
  Matrix.transpose_nonsing_inv A

/-- Proposition 5.2: the matrix moves across the dot product by a transpose. -/
theorem dot_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A.mulVec x) ⬝ᵥ y = x ⬝ᵥ A.transpose.mulVec y := by
  rw [dotProduct_comm]
  exact (Matrix.dotProduct_transpose_mulVec A x y).symm

/-- Exercise 2.5.19(a): the columns of an orthogonal matrix are orthonormal. -/
theorem orthogonal_columns {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.transpose * A = 1) (i j : n) :
    A.col i ⬝ᵥ A.col j = if i = j then 1 else 0 := by
  -- Entry `(i, j)` of `Aᵀ * A` is the dot product of columns `i` and `j`.
  have hij := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Matrix.col, dotProduct, Matrix.transpose_apply,
    Matrix.one_apply] using hij

end LinearAlgebraBook.Chapter2

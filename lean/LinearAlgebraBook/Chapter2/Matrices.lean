/-
# LinearAlgebraBook.Chapter2.Matrices

Lean 4 companion for Chapter 2: matrix multiplication.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter2

/-- Proposition 1.2(4): matrix multiplication is associative. -/
theorem matrix_mul_assoc {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    (A * B) * C = A * (B * C) :=
  Matrix.mul_assoc A B C

/-- Proposition 1.2(1): the identity matrix acts trivially on both sides. -/
theorem matrix_mul_identity {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    A * (1 : Matrix n n ℝ) = A ∧ (1 : Matrix m m ℝ) * A = A :=
  ⟨Matrix.mul_one A, Matrix.one_mul A⟩

/-- Proposition 1.2(2): matrix multiplication distributes over addition. -/
theorem matrix_mul_distrib {l m n : Type*} [Fintype m] [Fintype n]
    (A A' : Matrix l m ℝ) (B B' : Matrix m n ℝ) :
    (A + A') * B = A * B + A' * B ∧ A * (B + B') = A * B + A * B' :=
  ⟨Matrix.add_mul A A' B, Matrix.mul_add A B B'⟩

end LinearAlgebraBook.Chapter2

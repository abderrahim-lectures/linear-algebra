/-
# LinearAlgebraBook.Chapter1.InnerProduct

Lean 4 companion for Chapter 1: the dot product and its main identities.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter1

/-- Proposition 2.1: the four algebraic properties of the dot product. -/
theorem dot_properties {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (inner ℝ x y = inner ℝ y x) ∧
    (0 ≤ inner ℝ x x ∧ (inner ℝ x x = 0 ↔ x = 0)) ∧
    (inner ℝ (c • x) y = c * inner ℝ x y) ∧
    (inner ℝ x (y + z) = inner ℝ x y + inner ℝ x z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (real_inner_comm x y).symm
  · exact ⟨by rw [real_inner_self_eq_norm_sq]; positivity,
      by rw [inner_self_eq_zero]⟩
  · simp [inner_smul_left]
  · simp [inner_add_right]

/-- Corollary 2.2: the expansion of the squared length of a sum. -/
theorem norm_add_sq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 :=
  norm_add_sq_real x y

/-- Proposition 2.3: the inequality part of Cauchy-Schwarz. -/
theorem cauchy_schwarz {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    |inner ℝ x y| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y

/-- The Pythagorean identity for orthogonal vectors. -/
theorem pythagorean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring

/-- Exercise 1.2.13: the parallelogram law. -/
theorem parallelogram_law {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Exercise 1.2.18: the triangle inequality. -/
theorem triangle_inequality {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_add_le x y

end LinearAlgebraBook.Chapter1

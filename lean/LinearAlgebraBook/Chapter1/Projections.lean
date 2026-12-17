/-
# LinearAlgebraBook.Chapter1.Projections

Lean 4 companion for Chapter 1: projections onto a vector and hyperplanes.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter1

/-- The projection of `x` onto a nonzero vector `y` in `ℝⁿ`. -/
noncomputable def project {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (inner ℝ x y / inner ℝ y y) • y

/-- The projection formula: `x = x-parallel + x-perpendicular`. -/
theorem projection_decomposition {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (hy : y ≠ 0) :
    project x y + (x - project x y) = x ∧
      inner ℝ (x - project x y) y = 0 := by
  -- The denominator is nonzero because `y` is nonzero.
  have hyy : inner ℝ y y ≠ 0 := by
    intro h0
    exact hy (inner_self_eq_zero.mp h0)
  constructor
  · simp only [project, add_sub_cancel]
  · unfold project
    -- Pull the scalar out and cancel the nonzero denominator.
    have h1 : inner ℝ ((inner ℝ x y / inner ℝ y y) • y) y = inner ℝ x y := by
      rw [inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
      exact div_mul_cancel₀ (inner ℝ x y) hyy
    rw [inner_sub_left, h1, sub_self]

/-- Uniqueness of the projection coefficient. -/
theorem projection_unique {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (hy : y ≠ 0) (c : ℝ) (h : inner ℝ (x - c • y) y = 0) :
    c = inner ℝ x y / inner ℝ y y := by
  have hyy : inner ℝ y y ≠ 0 := by
    intro h0
    exact hy (inner_self_eq_zero.mp h0)
  rw [inner_sub_left, inner_smul_left] at h
  simp only [starRingEnd_apply, star_trivial] at h
  rw [eq_div_iff hyy]
  linarith

/-- Equation of a hyperplane through a given point. -/
theorem hyperplane_equation_iff {n : ℕ} (a x x₀ : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (hx₀ : inner ℝ a x₀ = c) :
    inner ℝ a x = c ↔ inner ℝ a (x - x₀) = 0 := by
  rw [inner_sub_right, hx₀]
  constructor <;> intro h <;> linarith

end LinearAlgebraBook.Chapter1

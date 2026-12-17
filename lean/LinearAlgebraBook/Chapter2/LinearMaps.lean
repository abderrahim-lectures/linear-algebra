/-
# LinearAlgebraBook.Chapter2.LinearMaps

Lean 4 companion for Chapter 2: linear maps between coordinate spaces.
-/
import Mathlib

open scoped BigOperators

namespace LinearAlgebraBook.Chapter2

/-- A function between coordinate spaces is linear when it preserves sums
and scalar multiplication. -/
def IsLinear {n m : Type*} (T : (n → ℝ) → (m → ℝ)) : Prop :=
  (∀ x y, T (x + y) = T x + T y) ∧
    (∀ (c : ℝ) (x : n → ℝ), T (c • x) = c • T x)

/-- Example 1(d): multiplication by a matrix is a linear map. -/
theorem mulVec_linear {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    IsLinear (fun x : n → ℝ => A.mulVec x) :=
  ⟨Matrix.mulVec_add A, Matrix.mulVec_smul A⟩

/-- Exercise 2.2.11(c): a composition of linear maps is linear. -/
theorem comp_linear {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (T : (n → ℝ) → (m → ℝ)) (S : (m → ℝ) → (p → ℝ))
    (hT : IsLinear T) (hS : IsLinear S) : IsLinear (S ∘ T) := by
  rcases hT with ⟨hTa, hTs⟩
  rcases hS with ⟨hSa, hSs⟩
  constructor
  · intro x y
    simp only [Function.comp_apply, hTa, hSa]
  · intro c x
    simp only [Function.comp_apply, hTs, hSs]

/-- Section 2.1: a linear map is determined by its values on the standard
basis vectors. -/
theorem linear_map_eq_standard_matrix {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (T : (n → ℝ) → (m → ℝ)) (hT : IsLinear T) (x : n → ℝ) :
    T x = (Matrix.of (fun i j => T (Pi.single j (1 : ℝ)) i)).mulVec x := by
  rcases hT with ⟨hadd, hsmul⟩
  -- Extend additivity to finite sums by induction.
  have hsum : ∀ (s : Finset n) (f : n → n → ℝ),
      T (∑ j ∈ s, f j) = ∑ j ∈ s, T (f j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f
      have h0 : T 0 = 0 := by
        have h := hsmul 0 (0 : n → ℝ)
        simpa using h
      simp only [Finset.sum_empty, h0]
    | insert a s ha ih =>
      intro f
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  -- Expand `x` in the standard basis.
  have hx : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hji
      simp only [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hji), smul_eq_mul,
        mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    T x = T (∑ j, x j • Pi.single j (1 : ℝ)) := congrArg T hx
    _ = ∑ j, T (x j • Pi.single j (1 : ℝ)) := hsum Finset.univ _
    _ = ∑ j, x j • T (Pi.single j (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hsmul (x j) (Pi.single j (1 : ℝ))
    _ = (Matrix.of (fun i j => T (Pi.single j (1 : ℝ)) i)).mulVec x := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _

/-- Example 3: projection onto a fixed vector is a linear map. -/
theorem project_linear {n : Type*} [Fintype n] (a : n → ℝ) :
    IsLinear (fun x : n → ℝ => ((x ⬝ᵥ a) / (a ⬝ᵥ a)) • a) := by
  constructor
  · intro x y
    simp [add_dotProduct, add_div, add_smul]
  · intro c x
    -- Pull the scalar out of the dot product.
    have h1 : (c • x) ⬝ᵥ a = c * (x ⬝ᵥ a) := by
      rw [dotProduct_comm, dotProduct_smul, dotProduct_comm]
      rfl
    simp only [h1, smul_smul]
    congr 1
    ring

/-- Example 3: the outer product aa^T acts as the projection onto a. -/
theorem vecMulVec_mulVec_eq {n : Type*} [Fintype n] (a x : n → ℝ) :
    (Matrix.vecMulVec a a).mulVec x = (a ⬝ᵥ x) • a := by
  rw [Matrix.vecMulVec_mulVec]
  exact IsCentralScalar.op_smul_eq_smul (a ⬝ᵥ x) a

end LinearAlgebraBook.Chapter2

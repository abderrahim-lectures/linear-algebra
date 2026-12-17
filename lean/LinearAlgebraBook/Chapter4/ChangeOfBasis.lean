import Mathlib
import LinearAlgebraBook.Chapter4.Projections

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter4

noncomputable section

/-! ## Matrix of a linear transformation -/

/-- Proposition 4.23: a linear map is given by its standard matrix. -/
theorem linearMap_apply_eq_toMatrix_mulVec {m n : ℕ}
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (x : Fin n → ℝ) :
    T x = (LinearMap.toMatrix' T) *ᵥ x := by
  calc T x = Matrix.toLin' (LinearMap.toMatrix' T) x := by
        rw [Matrix.toLin'_toMatrix' T]
    _ = (LinearMap.toMatrix' T) *ᵥ x := Matrix.toLin'_apply _ _

/-- Proposition 4.32 (change-of-basis formula, first form):
[T]_E P = P [T]_B. -/
theorem change_of_basis_formula {n : ℕ} (T : Vec n →ₗ[ℝ] Vec n)
    (B : Module.Basis (Fin n) ℝ (Vec n)) :
    let E := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    LinearMap.toMatrix E E T * LinearMap.toMatrix B E LinearMap.id =
      LinearMap.toMatrix B E LinearMap.id * LinearMap.toMatrix B B T := by
  intro E
  rw [← LinearMap.toMatrix_comp B E E T LinearMap.id,
    ← LinearMap.toMatrix_comp B B E LinearMap.id T]
  rfl

/-- Theorem 4.51 (change-of-basis formula, second form):
Q A' = A P. -/
theorem change_of_basis_formula_abstract {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (v v' : Module.Basis n ℝ V) (w w' : Module.Basis m ℝ W) (T : V →ₗ[ℝ] W) :
    LinearMap.toMatrix w' w LinearMap.id * LinearMap.toMatrix v' w' T =
      LinearMap.toMatrix v w T * LinearMap.toMatrix v' v LinearMap.id := by
  rw [← LinearMap.toMatrix_comp v' w' w LinearMap.id T]
  rw [← LinearMap.toMatrix_comp v' v w T LinearMap.id]
  rfl

/-- Definition 4.36: two square matrices are similar when they represent
the same linear map in two bases. -/
def Similar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧ B = P⁻¹ * A * P

/-- Definition of the matrix of a linear map with respect to two bases. -/
theorem toMatrix_apply_entry {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (v : Module.Basis n ℝ V) (w : Module.Basis m ℝ W)
    (T : V →ₗ[ℝ] W) (i : m) (j : n) :
    LinearMap.toMatrix v w T i j = w.repr (T (v j)) i :=
  LinearMap.toMatrix_apply v w T i j

/-- Example 4.44: coordinates give an isomorphism from V to ℝⁿ. -/
theorem basis_equivFun_isLinearEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V) :
    ∃ e : V ≃ₗ[ℝ] (Fin n → ℝ), ∀ v, e v = b.repr v := by
  refine ⟨b.equivFun, ?_⟩
  intro v
  exact Module.Basis.equivFun_apply b v

end

end LinearAlgebraBook.Chapter4

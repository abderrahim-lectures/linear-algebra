import Mathlib
import LinearAlgebraBook.Chapter4.Projections

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter4

noncomputable section

/-! ## Least squares and the normal equations -/

/-- The normal equations (Aᵀ A) x = Aᵀ b have a unique solution when the
columns of A are linearly independent. -/
theorem normal_equations_existsUnique {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec)
    (b : Fin m → ℝ) :
    ∃! x : Fin n → ℝ, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b := by
  have hker : (Aᵀ * A).mulVecLin.ker = ⊥ := by
    rw [ker_mulVecLin_transpose_mul_self A]
    exact LinearMap.ker_eq_bot_of_injective hA
  have hinj : Function.Injective (Aᵀ * A).mulVecLin :=
    LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective (Aᵀ * A).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x, hx⟩ := hsurj (Aᵀ *ᵥ b)
  have hx' : (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b := by
    simpa only [Matrix.mulVecLin_apply] using hx
  refine ⟨x, hx', ?_⟩
  intro y hy
  apply hinj
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hy, hx']

/-- A linear map L satisfies the normal equations at x₀ when
L†(L x₀ - b) = 0; this is the linear-map form of Aᵀ A x₀ = Aᵀ b. -/
theorem least_squares_minimizes {n m : ℕ} (L : Vec n →ₗ[ℝ] Vec m)
    (x₀ : Vec n) (b : Vec m)
    (hnormal : L.adjoint (L x₀ - b) = 0) (x : Vec n) :
    ‖L x₀ - b‖ ≤ ‖L x - b‖ := by
  have hdecomp : L x - b = (L x₀ - b) + L (x - x₀) := by
    rw [map_sub]
    abel
  have hinner : ⟪L x₀ - b, L (x - x₀)⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_left L (x - x₀) (L x₀ - b), hnormal,
      inner_zero_left]
  have hsq : ‖L x - b‖ ^ 2 = ‖L x₀ - b‖ ^ 2 + ‖L (x - x₀)‖ ^ 2 := by
    rw [hdecomp]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
  have hle_sq : ‖L x₀ - b‖ ^ 2 ≤ ‖L x - b‖ ^ 2 := by
    rw [hsq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have habs : |‖L x₀ - b‖| ≤ |‖L x - b‖| := sq_le_sq.mp hle_sq
  simpa only [abs_of_nonneg (norm_nonneg _)] using habs

/-- The transpose of A gives the adjoint of the map x ↦ Ax. -/
theorem toEuclideanLin_transpose_eq_adjoint {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.toEuclideanLin Aᵀ = (Matrix.toEuclideanLin A).adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

/-- Matrix form of the least squares characterization: a solution of
Aᵀ(Ax₀ - b) = 0 minimizes ‖Ax - b‖. -/
theorem least_squares_minimizes_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ : Vec n) (b : Vec m)
    (hnormal : Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x₀ - b) = 0)
    (x : Vec n) :
    ‖Matrix.toEuclideanLin A x₀ - b‖ ≤ ‖Matrix.toEuclideanLin A x - b‖ := by
  exact least_squares_minimizes (Matrix.toEuclideanLin A) x₀ b
    (by rwa [toEuclideanLin_transpose_eq_adjoint] at hnormal) x

end

end LinearAlgebraBook.Chapter4

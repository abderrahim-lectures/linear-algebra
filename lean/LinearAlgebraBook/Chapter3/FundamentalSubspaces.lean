import Mathlib
import LinearAlgebraBook.Chapter3.Subspaces

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter3

noncomputable section

/-! ## The four fundamental subspaces -/

/-- Definition 3.17: the nullspace of a matrix. -/
def nullspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Vec n) :=
  (Matrix.toEuclideanLin A).ker

/-- Definition 3.18: the column space of a matrix. -/
def columnSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Vec m) :=
  (Matrix.toEuclideanLin A).range

/-- Definition 3.22: the row space of a matrix. -/
def rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Vec n) :=
  (Matrix.toEuclideanLin Aᵀ).range

/-- Definition 3.23: the left nullspace of a matrix. -/
def leftNullspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Vec m) :=
  (Matrix.toEuclideanLin Aᵀ).ker

/-- Proposition 3.19: b lies in the column space of A exactly when the
system Ax = b has a solution. -/
theorem mem_columnSpace_iff_exists {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    b ∈ columnSpace A ↔ ∃ x : Vec n, Matrix.toEuclideanLin A x = b :=
  Iff.rfl

/-- The linear map induced by the transpose of A is the adjoint of the
linear map induced by A. -/
theorem toEuclideanLin_transpose_eq_adjoint {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.toEuclideanLin Aᵀ = (Matrix.toEuclideanLin A).adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

/-- Proposition 3.24: the nullspace of A is the orthogonal complement of
the row space of A. -/
theorem nullspace_eq_orthogonal_rowSpace {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    nullspace A = (rowSpace A)ᗮ := by
  rw [nullspace, rowSpace, toEuclideanLin_transpose_eq_adjoint]
  rw [← LinearMap.orthogonal_ker (Matrix.toEuclideanLin A)]
  exact (Submodule.orthogonal_orthogonal (Matrix.toEuclideanLin A).ker).symm

/-- Proposition 3.25: the left nullspace of A is the orthogonal
complement of the column space of A. -/
theorem nullspace_transpose_eq_orthogonal_columnSpace {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    nullspace Aᵀ = (columnSpace A)ᗮ := by
  rw [nullspace, columnSpace, toEuclideanLin_transpose_eq_adjoint]
  exact (LinearMap.orthogonal_range (Matrix.toEuclideanLin A)).symm

/-- Proposition 3.27: the column space of A is the orthogonal complement
of the left nullspace of A. -/
theorem columnSpace_eq_orthogonal_nullspace_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    columnSpace A = (nullspace Aᵀ)ᗮ := by
  rw [nullspace_transpose_eq_orthogonal_columnSpace, Submodule.orthogonal_orthogonal]

/-- Theorem 3.28: the orthogonality relations among the four fundamental
subspaces of a matrix. -/
theorem four_fundamental_subspaces_orthogonal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (rowSpace A)ᗮ = nullspace A ∧
    (nullspace A)ᗮ = rowSpace A ∧
    (columnSpace A)ᗮ = nullspace Aᵀ ∧
    (nullspace Aᵀ)ᗮ = columnSpace A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (nullspace_eq_orthogonal_rowSpace A).symm
  · rw [nullspace_eq_orthogonal_rowSpace, Submodule.orthogonal_orthogonal]
  · exact (nullspace_transpose_eq_orthogonal_columnSpace A).symm
  · rw [nullspace_transpose_eq_orthogonal_columnSpace, Submodule.orthogonal_orthogonal]

end

end LinearAlgebraBook.Chapter3

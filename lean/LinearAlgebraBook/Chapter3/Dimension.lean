import Mathlib
import LinearAlgebraBook.Chapter3.Subspaces
import LinearAlgebraBook.Chapter3.FundamentalSubspaces

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter3

noncomputable section

/-! ## Dimension -/

/-- Proposition 3.50: a linearly independent family in a finite-dimensional
space has at most as many vectors as the dimension. -/
theorem linearIndependent_card_le_finrank {n : ℕ} {ι : Type*} [Fintype ι]
    {V : Submodule ℝ (Vec n)} (v : ι → V) (hli : LinearIndependent ℝ v) :
    Fintype.card ι ≤ Module.finrank ℝ V :=
  LinearIndependent.fintype_card_le_finrank hli

/-- Theorem 3.51: any two bases of a subspace have the same number of
vectors. -/
theorem basis_card_eq {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b₁ : Module.Basis ι ℝ (Vec n)) (b₂ : Module.Basis κ ℝ (Vec n)) :
    Fintype.card ι = Fintype.card κ := by
  rw [← Module.finrank_eq_card_basis b₁, ← Module.finrank_eq_card_basis b₂]

/-- Proposition 3.54: a subspace of a finite-dimensional space with the
same dimension is the whole space. -/
theorem eq_of_le_of_finrank_eq {n : ℕ} {W V : Submodule ℝ (Vec n)}
    (hle : W ≤ V) (hdim : Module.finrank ℝ W = Module.finrank ℝ V) :
    W = V :=
  Submodule.eq_of_le_of_finrank_eq hle hdim

/-- The rank-nullity theorem for the matrix map x ↦ Ax. -/
theorem finrank_nullspace_add_finrank_columnSpace {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (nullspace A) + Module.finrank ℝ (columnSpace A) = n := by
  change Module.finrank ℝ (Matrix.toEuclideanLin A).ker +
    Module.finrank ℝ (Matrix.toEuclideanLin A).range = n
  rw [add_comm]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- Proposition 3.62: the orthogonal complement of a k-dimensional
subspace of ℝⁿ has dimension n - k. -/
theorem finrank_orthogonal_eq_sub {n k : ℕ} (V : Submodule ℝ (Vec n))
    (hk : Module.finrank ℝ V = k) :
    Module.finrank ℝ Vᗮ = n - k := by
  have hn : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin
  have h' : k + Module.finrank ℝ Vᗮ = n := by
    calc k + Module.finrank ℝ Vᗮ
        = Module.finrank ℝ V + Module.finrank ℝ Vᗮ := by rw [hk]
      _ = Module.finrank ℝ (Vec n) := Submodule.finrank_add_finrank_orthogonal V
      _ = n := hn
  exact (Nat.add_sub_cancel_left k (Module.finrank ℝ Vᗮ)).symm.trans
    (congrArg (fun m => m - k) h')

/-- Theorem 3.63: every vector is a unique sum of a vector in V and a
vector in Vᗮ. -/
theorem existsUnique_add_orthogonal {n : ℕ} (V : Submodule ℝ (Vec n))
    (x : Vec n) :
    ∃ (u : V) (v : Vᗮ), (u : Vec n) + v = x ∧
      ∀ (r : V) (s : Vᗮ), (r : Vec n) + s = x → r = u ∧ s = v :=
  Submodule.existsUnique_add_of_isCompl (Submodule.isCompl_orthogonal V) x

end

end LinearAlgebraBook.Chapter3

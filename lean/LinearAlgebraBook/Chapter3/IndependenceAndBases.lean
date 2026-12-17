import Mathlib
import LinearAlgebraBook.Chapter3.Subspaces

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter3

noncomputable section

/-! ## Linear independence and bases -/

/-- Proposition 3.31: if the zero vector has only the trivial expression as
a linear combination of a finite family, then every vector in the span has
a unique expression. -/
theorem eq_of_linearIndependent {n : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Vec n) (hli : LinearIndependent ℝ v) (x : Vec n)
    {c d : ι → ℝ} (hc : ∑ i, c i • v i = x) (hd : ∑ i, d i • v i = x) :
    c = d := by
  funext i
  have h0 : ∑ j, (c j - d j) • v j = 0 := by
    calc ∑ j, (c j - d j) • v j
        = ∑ j, (c j • v j - d j • v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sub_smul]
      _ = (∑ j, c j • v j) - ∑ j, d j • v j :=
          Finset.sum_sub_distrib (fun j => c j • v j) (fun j => d j • v j)
      _ = x - x := by rw [hc, hd]
      _ = 0 := sub_self x
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 i)

/-- Proposition 3.38: adding a vector to a linearly independent family
keeps it linearly independent exactly when the vector is outside its span. -/
theorem linearIndependent_option_iff_not_mem_span {n : ℕ} {ι : Type*}
    (v : ι → Vec n) (x : Vec n) (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun o : Option ι => Option.casesOn' o x v) ↔
      x ∉ Submodule.span ℝ (Set.range v) := by
  rw [linearIndependent_option']
  exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩

/-- Corollary 3.42: in a basis, coordinates are unique and are given by
the basis representation. -/
theorem basis_coordinates_unique {n : ℕ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Vec n)) (x : Vec n) (c : ι → ℝ)
    (hx : ∑ i, c i • b i = x) :
    c = fun i => b.repr x i := by
  have hsum : ∑ i, (b.repr x) i • b i = x := b.sum_repr x
  exact eq_of_linearIndependent (fun i => b i) b.linearIndependent x hx hsum

/-- Proposition 3.45: an n × n matrix is nonsingular exactly when its
column vectors are linearly independent. -/
theorem det_ne_zero_iff_columns_linearIndependent {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ≠ 0 ↔ LinearIndependent ℝ A.col := by
  rw [Matrix.linearIndependent_col_iff]
  exact (Matrix.nonsingular_iff_det_ne_zero).symm

/-- The columns of a nonsingular n × n matrix form a basis of ℝⁿ. -/
theorem exists_basis_columns_of_det_ne_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ), ⇑b = A.col := by
  have hli : LinearIndependent ℝ A.col :=
    (det_ne_zero_iff_columns_linearIndependent A).mp hA
  classical
  refine ⟨basisOfPiSpaceOfLinearIndependent hli, ?_⟩
  exact coe_basisOfPiSpaceOfLinearIndependent hli

/-- Theorem 3.47: every subspace of ℝⁿ has a finite basis. -/
theorem exists_basis_subspace {n : ℕ} (V : Submodule ℝ (Vec n)) :
    Nonempty (Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) :=
  ⟨Module.finBasis ℝ V⟩

/-- Proposition 3.48: the double orthogonal complement of a subspace is
the subspace itself. -/
theorem orthogonal_orthogonal_eq {n : ℕ} (V : Submodule ℝ (Vec n)) :
    Vᗮᗮ = V :=
  Submodule.orthogonal_orthogonal V

end

end LinearAlgebraBook.Chapter3

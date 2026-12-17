import Mathlib

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter3

noncomputable section

/-- The space ℝⁿ of column vectors, used throughout Chapter 3. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## Subspaces of ℝⁿ -/

/-- Definition 3.2: a subset V of ℝⁿ is a subspace when it contains the
zero vector and is closed under scalar multiplication and addition. -/
def IsSubspace {n : ℕ} (S : Set (Vec n)) : Prop :=
  (0 : Vec n) ∈ S ∧
    (∀ (c : ℝ) (v : Vec n), v ∈ S → c • v ∈ S) ∧
    (∀ v ∈ S, ∀ w ∈ S, v + w ∈ S)

/-- A subset of ℝⁿ is a subspace if and only if it is a submodule. -/
theorem isSubspace_iff_exists_submodule {n : ℕ} (S : Set (Vec n)) :
    IsSubspace S ↔ ∃ W : Submodule ℝ (Vec n), (W : Set (Vec n)) = S := by
  constructor
  · rintro ⟨h0, hsmul, hadd⟩
    refine ⟨{ carrier := S
              add_mem' := fun hv hw => hadd _ hv _ hw
              zero_mem' := h0
              smul_mem' := fun c _ hv => hsmul c _ hv }, rfl⟩
  · rintro ⟨W, rfl⟩
    exact ⟨W.zero_mem, fun c v hv => W.smul_mem c hv,
      fun v hv w hw => W.add_mem hv hw⟩

/-- The nullspace of a matrix A as a subset of ℝⁿ. -/
def nullspaceSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Vec n) :=
  {x | Matrix.toEuclideanLin A x = 0}

/-- Proposition 3.5: the solution set of a homogeneous system is a
subspace of ℝⁿ. -/
theorem isSubspace_nullspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsSubspace (nullspaceSet A) := by
  refine ⟨?_, ?_, ?_⟩
  · exact LinearMap.map_zero (Matrix.toEuclideanLin A)
  · intro c v hv
    change Matrix.toEuclideanLin A (c • v) = 0
    rw [map_smul, hv, smul_zero]
  · intro v hv w hw
    change Matrix.toEuclideanLin A (v + w) = 0
    rw [map_add, hv, hw, add_zero]

/-- Proposition 3.7: the span of any set of vectors is a subspace. -/
theorem isSubspace_span {n : ℕ} (S : Set (Vec n)) :
    IsSubspace ((Submodule.span ℝ S : Submodule ℝ (Vec n)) : Set (Vec n)) :=
  (isSubspace_iff_exists_submodule _).2 ⟨Submodule.span ℝ S, rfl⟩

/-- Definition 3.12: the orthogonal complement of a subset of ℝⁿ. -/
def orthCompl {n : ℕ} (S : Set (Vec n)) : Set (Vec n) :=
  {x | ∀ v ∈ S, ⟪v, x⟫_ℝ = 0}

/-- Proposition 3.13: the orthogonal complement of a set is a subspace. -/
theorem isSubspace_orthCompl {n : ℕ} (S : Set (Vec n)) :
    IsSubspace (orthCompl S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact inner_zero_right v
  · intro c x hx v hv
    rw [inner_smul_right, hx v hv, mul_zero]
  · intro x hx y hy v hv
    rw [inner_add_right, hx v hv, hy v hv, add_zero]

/-- A vector lies in the orthogonal complement of S when it is orthogonal
to every vector of S. -/
theorem mem_orthCompl {n : ℕ} {S : Set (Vec n)} {x : Vec n} :
    x ∈ orthCompl S ↔ ∀ v ∈ S, ⟪v, x⟫_ℝ = 0 := Iff.rfl

end

end LinearAlgebraBook.Chapter3

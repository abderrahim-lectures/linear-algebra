import Mathlib

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter4

noncomputable section

/-- The space ℝⁿ of column vectors, used throughout Chapter 4. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## Projection onto a subspace -/

/-- Lemma 4.1: if p lies in V and b - p is orthogonal to V, then p is
closer to b than every other point of V. -/
theorem norm_sub_lt_norm_sub_of_orthogonal {m : ℕ} {V : Submodule ℝ (Vec m)}
    {b p q : Vec m} (hp : p ∈ V) (horth : b - p ∈ Vᗮ) (hq : q ∈ V) (hne : q ≠ p) :
    ‖b - p‖ < ‖b - q‖ := by
  have hpq : p - q ∈ V := V.sub_mem hp hq
  have hinner : ⟪b - p, p - q⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' (K := V) (b - p)).mp horth (p - q) hpq
  have hbq : b - q = (b - p) + (p - q) := by abel
  have hsq : ‖b - q‖ ^ 2 = ‖b - p‖ ^ 2 + ‖p - q‖ ^ 2 := by
    rw [hbq]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
  have hpos : 0 < ‖p - q‖ ^ 2 := by
    have hne' : p - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne')
  have hsq_lt : ‖b - p‖ ^ 2 < ‖b - q‖ ^ 2 := by
    rw [hsq]
    exact lt_add_of_pos_right _ hpos
  have habs : |‖b - p‖| < |‖b - q‖| := sq_lt_sq.mp hsq_lt
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- The orthogonal projection is the unique closest point in V. -/
theorem norm_sub_starProjection_le {m : ℕ} (V : Submodule ℝ (Vec m)) (b : Vec m)
    {q : Vec m} (hq : q ∈ V) :
    ‖b - V.starProjection b‖ ≤ ‖b - q‖ := by
  by_cases h : q = V.starProjection b
  · rw [h]
  · exact le_of_lt (norm_sub_lt_norm_sub_of_orthogonal
      (V.starProjection_apply_mem b) (V.sub_starProjection_mem_orthogonal b) hq h)

/-- Definition 4.2: the projection of b onto V is the unique vector p in V
with b - p in Vᗮ. -/
theorem existsUnique_projection {m : ℕ} (V : Submodule ℝ (Vec m)) (b : Vec m) :
    ∃! p : Vec m, p ∈ V ∧ b - p ∈ Vᗮ := by
  refine ⟨V.starProjection b,
    ⟨V.starProjection_apply_mem b, V.sub_starProjection_mem_orthogonal b⟩, ?_⟩
  intro p hp
  exact (V.eq_starProjection_of_mem_orthogonal hp.1 hp.2).symm

/-- A projection is idempotent. -/
theorem starProjection_idempotent {m : ℕ} (V : Submodule ℝ (Vec m)) (x : Vec m) :
    V.starProjection (V.starProjection x) = V.starProjection x := by
  have h := Submodule.isIdempotentElem_starProjection V
  exact congrFun (congrArg (fun f : Vec m →L[ℝ] Vec m => (f : Vec m → Vec m)) h) x

/-- A projection is symmetric: its matrix is equal to its transpose. -/
theorem inner_starProjection_comm {m : ℕ} (V : Submodule ℝ (Vec m)) (x y : Vec m) :
    ⟪V.starProjection x, y⟫_ℝ = ⟪x, V.starProjection y⟫_ℝ :=
  (Submodule.starProjection_isSymmetric V) x y

/-- A vector of V is fixed by the projection onto V. -/
theorem starProjection_apply_mem_eq_self {m : ℕ} (V : Submodule ℝ (Vec m)) {b : Vec m}
    (hb : b ∈ V) : V.starProjection b = b :=
  Submodule.eq_starProjection_of_mem_orthogonal (K := V) (u := b) (v := b) hb (by
    rw [sub_self]
    exact (Vᗮ).zero_mem)

/-- The projection of a vector of Vᗮ is zero. -/
theorem starProjection_apply_orthogonal_eq_zero {m : ℕ} (V : Submodule ℝ (Vec m))
    {b : Vec m} (hb : b ∈ Vᗮ) : V.starProjection b = 0 :=
  Submodule.eq_starProjection_of_mem_orthogonal (K := V) (u := b) (v := 0) V.zero_mem
    (by simpa only [sub_zero] using hb)

end

end LinearAlgebraBook.Chapter4

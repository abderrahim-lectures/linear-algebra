import Mathlib

open scoped Matrix RealInnerProductSpace InnerProductSpace
open Matrix

namespace LinearAlgebraBook.Chapter3

noncomputable section

/-! ## A graphic example -/

/-- The incidence matrix of a directed graph whose edges are indexed by
`Fin m` and whose nodes are indexed by `Fin n`. -/
def incidenceMatrix {m n : ℕ} (src dst : Fin m → Fin n) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun e j => (if j = dst e then (1 : ℝ) else 0) -
    (if j = src e then (1 : ℝ) else 0)

/-- For the incidence matrix, (A x) at an edge is the potential difference
between its end and its start. -/
theorem incidenceMatrix_mulVec_apply {m n : ℕ} (src dst : Fin m → Fin n)
    (x : Fin n → ℝ) (e : Fin m) :
    (incidenceMatrix src dst *ᵥ x) e = x (dst e) - x (src e) := by
  simp only [incidenceMatrix, Matrix.mulVec, dotProduct, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The kernel of the incidence matrix consists of the potentials that
have equal values at the ends of every edge. -/
theorem incidenceMatrix_mulVec_eq_zero_iff {m n : ℕ} (src dst : Fin m → Fin n)
    (x : Fin n → ℝ) :
    incidenceMatrix src dst *ᵥ x = 0 ↔ ∀ e : Fin m, x (dst e) = x (src e) := by
  constructor
  · intro h e
    have he := congrFun h e
    rw [incidenceMatrix_mulVec_apply] at he
    exact sub_eq_zero.mp he
  · intro h
    funext e
    rw [incidenceMatrix_mulVec_apply, h e, sub_self]
    rfl

/-- The constant potential has zero difference on every edge. -/
theorem incidenceMatrix_mulVec_one {m n : ℕ} (src dst : Fin m → Fin n) :
    incidenceMatrix src dst *ᵥ (fun _ : Fin n => (1 : ℝ)) = 0 :=
  (incidenceMatrix_mulVec_eq_zero_iff src dst _).2 (fun _ => rfl)

end

end LinearAlgebraBook.Chapter3

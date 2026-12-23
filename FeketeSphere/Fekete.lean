/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Separated

/-!
# Fekete points and Lagrange polynomials (M04)

Existence of Fekete points, independence of the basis, the Lagrange polynomials `ℓ_i`, `|ℓ_i| ≤ 1`,
and the bound `π_L` for the norm of the Lagrange interpolation operator (p. 516 of the paper).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module

namespace FeketeSphere

variable {d L n : ℕ}

/-- A set of Fekete points of degree `L` has `π_L` points. -/
theorem IsFekete.card_eq {z : Fin n → Sph d} (h : IsFekete L z) : n = dimPoly d L := by
  sorry

/-- For another basis, `Δ` is multiplied by a constant different from `0`. -/
theorem exists_vandermonde_eq (b b' : Basis (Fin n) ℂ (polySpace d L)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, vandermonde b' x = c * vandermonde b x := by
  sorry

/-- The property of being Fekete points does not depend on the basis. -/
theorem isFekete_iff {z : Fin n → Sph d} (b : Basis (Fin n) ℂ (polySpace d L)) :
    IsFekete L z ↔ ∀ x, ‖vandermonde b x‖ ≤ ‖vandermonde b z‖ := by
  sorry

/-- There are points where `Δ` is not zero. -/
theorem exists_vandermonde_ne_zero (b : Basis (Fin n) ℂ (polySpace d L)) :
    ∃ x, vandermonde b x ≠ 0 := by
  sorry

/-- `Δ` is not zero at Fekete points. -/
theorem IsFekete.vandermonde_ne_zero {z : Fin n → Sph d} (h : IsFekete L z)
    (b : Basis (Fin n) ℂ (polySpace d L)) : vandermonde b z ≠ 0 := by
  sorry

/-- Fekete points exist, for all degrees. -/
theorem exists_isFekete (d L : ℕ) : ∃ z : Fin (dimPoly d L) → Sph d, IsFekete L z := by
  sorry

/-- There are arrays of Fekete points, if `d ≥ 1`. -/
theorem exists_isFeketeArray (hd : 1 ≤ d) : ∃ Z : TriangularArray d, IsFeketeArray Z := by
  sorry

/-- The image of a set of Fekete points by an isometry is a set of Fekete points. -/
theorem IsFekete.comp_sphMap {z : Fin n → Sph d} (h : IsFekete L z)
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    IsFekete L fun j ↦ sphMap T (z j) := by
  sorry

/-- The Lagrange function `ℓ_i(u) = Δ(z₁, …, u, …, z_n) / Δ(z₁, …, z_n)`, with `u` in the place
`i`. -/
def lagrange (b : Basis (Fin n) ℂ (polySpace d L)) (z : Fin n → Sph d) (i : Fin n) (u : Sph d) :
    ℂ :=
  vandermonde b (Function.update z i u) / vandermonde b z

theorem exists_mem_polySpace_lagrange (b : Basis (Fin n) ℂ (polySpace d L)) (z : Fin n → Sph d)
    (i : Fin n) : ∃ Q ∈ polySpace d L, ∀ u, Q u = lagrange b z i u := by
  sorry

theorem lagrange_apply (b : Basis (Fin n) ℂ (polySpace d L)) {z : Fin n → Sph d}
    (hz : vandermonde b z ≠ 0) (i j : Fin n) :
    lagrange b z i (z j) = if i = j then 1 else 0 := by
  sorry

/-- The Lagrange interpolation formula. -/
theorem eq_sum_lagrange (b : Basis (Fin n) ℂ (polySpace d L)) {z : Fin n → Sph d}
    (hz : vandermonde b z ≠ 0) {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) (u : Sph d) :
    Q u = ∑ j, Q (z j) * lagrange b z j u := by
  sorry

/-- For Fekete points `|ℓ_i| ≤ 1` on the sphere. -/
theorem IsFekete.norm_lagrange_le {z : Fin n → Sph d} (h : IsFekete L z)
    (b : Basis (Fin n) ℂ (polySpace d L)) (i : Fin n) (u : Sph d) : ‖lagrange b z i u‖ ≤ 1 := by
  sorry

/-- The Lagrange interpolation operator at Fekete points has norm at most `π_L`. -/
theorem IsFekete.norm_sum_lagrange_le {z : Fin n → Sph d} (h : IsFekete L z)
    (b : Basis (Fin n) ℂ (polySpace d L)) (f : C(Sph d, ℂ)) (u : Sph d) :
    ‖∑ j, f (z j) * lagrange b z j u‖ ≤ dimPoly d L * ‖f‖ := by
  sorry

/-- The Lagrange polynomials of a set of Fekete points. -/
theorem IsFekete.exists_lagrange {z : Fin n → Sph d} (h : IsFekete L z) :
    ∃ l : Fin n → C(Sph d, ℂ), (∀ i, l i ∈ polySpace d L) ∧
      (∀ i j, l i (z j) = if i = j then 1 else 0) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
      ∀ Q ∈ polySpace d L, ∀ u, Q u = ∑ j, Q (z j) * l j u := by
  sorry

end FeketeSphere

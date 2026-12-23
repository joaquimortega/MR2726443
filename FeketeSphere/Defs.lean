/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Definitions for "Equidistribution of Fekete points on the sphere"

J. Marzo, J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*, Constr. Approx. 32
(2010), 513–521.

`Sph d` is the unit sphere `𝕊^d` of `ℝ^{d+1}`, `geoDist` its geodesic distance, `cap z R` the
spherical cap `B(z, R)`, `surface d` the surface measure `σ`, `normSurface d` the normalized measure
`σ̃`, and `polySpace d L` the space `Π_L` of the spherical harmonics of degree at most `L`, with
complex coefficients; its dimension is `π_L = dimPoly d L`. The first definitions are those of the
formalization of J. Marzo, J. Ortega-Cerdà, *Equivalent norms for polynomials on the sphere*.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace FeketeSphere

/-! ### The sphere -/

/-- The unit sphere `𝕊^d` of `ℝ^{d+1}`. -/
abbrev Sph (d : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

variable {d : ℕ}

/-- The geodesic distance `d(u, v) = arccos ⟨u, v⟩`. -/
def geoDist (u v : Sph d) : ℝ :=
  Real.arccos (inner ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))))

/-- The spherical cap `B(z, R) = {w | d(z, w) < R}`. -/
def cap (z : Sph d) (R : ℝ) : Set (Sph d) := {w | geoDist z w < R}

/-- The surface measure `σ` of `𝕊^d` (not normalized). -/
abbrev surface (d : ℕ) : Measure (Sph d) :=
  (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- The normalized surface measure `σ̃ = σ / σ(𝕊^d)`. -/
def normSurface (d : ℕ) : Measure (Sph d) := (surface d univ)⁻¹ • surface d

/-! ### Polynomials on the sphere -/

/-- The coordinate `u ↦ u_i` as a continuous complex function on the sphere. -/
def coord (d : ℕ) (i : Fin (d + 1)) : C(Sph d, ℂ) :=
  ⟨fun u ↦ (((u : EuclideanSpace ℝ (Fin (d + 1))) i : ℝ) : ℂ), by fun_prop⟩

/-- Restriction to the sphere of polynomials in `d + 1` variables with complex coefficients. -/
def evalSph (d : ℕ) : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] C(Sph d, ℂ) :=
  MvPolynomial.aeval (coord d)

/-- The space `Π_L` of the restrictions to `𝕊^d` of the polynomials of degree at most `L`. It is
the span of the spherical harmonics of degree at most `L`, see
`FeketeSphere.polySpace_eq_iSup`. -/
def polySpace (d L : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.restrictTotalDegree (Fin (d + 1)) ℂ L).map (evalSph d).toLinearMap

/-- The space `ℋ_ℓ` of the spherical harmonics of degree `ℓ`: restrictions to the sphere of the
homogeneous polynomials `p` of degree `ℓ` that are harmonic, `∑ᵢ ∂²p/∂Xᵢ² = 0`. -/
def harmonicSpace (d l : ℕ) : Submodule ℂ C(Sph d, ℂ) :=
  (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ l ⊓
    LinearMap.ker (∑ i, (MvPolynomial.pderiv i).toLinearMap ∘ₗ
      (MvPolynomial.pderiv i).toLinearMap)).map (evalSph d).toLinearMap

/-- The dimension `π_L` of `Π_L`. -/
def dimPoly (d L : ℕ) : ℕ := Module.finrank ℂ (polySpace d L)

/-! ### Triangular arrays -/

/-- A triangular array `𝒵 = {𝒵(L)}` of points `z_{L,j}`, `j < m_L`, of `𝕊^d`, with `m_L → ∞`. -/
structure TriangularArray (d : ℕ) where
  /-- The number `m_L` of points of the generation `L`. -/
  card : ℕ → ℕ
  /-- The points `z_{L,j}`. -/
  pt : (L : ℕ) → Fin (card L) → Sph d
  /-- `m_L → ∞`. -/
  tendsto_card : Tendsto card atTop atTop

/-- The array `{𝒵(m(L))}_L`, for a sequence of degrees `m(L) → ∞`. -/
def TriangularArray.comp (Z : TriangularArray d) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    TriangularArray d where
  card L := Z.card (m L)
  pt L := Z.pt (m L)
  tendsto_card := Z.tendsto_card.comp hm

/-- The array `{𝒵([tL])}_L`, `t > 0`. The arrays `𝒵_ε` and `𝒵_{-ε}` of the paper are
`𝒵.perturb (1 + ε)` and `𝒵.perturb (1 - ε)`. -/
def TriangularArray.perturb (Z : TriangularArray d) (t : ℝ) (ht : 0 < t) : TriangularArray d :=
  Z.comp (fun L ↦ ⌊t * L⌋₊)
    (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht))

/-- **Definition 1.1.** `𝒵` is an `L^p`-Marcinkiewicz–Zygmund array. The paper has `1 ≤ p ≤ ∞`; here
this is a hypothesis of the theorems. -/
def IsMZ (p : ℝ≥0∞) (Z : TriangularArray d) : Prop :=
  (∀ L, dimPoly d L ≤ Z.card L) ∧ ∃ C : ℝ, 0 < C ∧ ∀ L, ∀ Q ∈ polySpace d L,
    if p = ∞ then ‖Q‖ ≤ C * ⨆ j, ‖Q (Z.pt L j)‖
    else
      C⁻¹ / dimPoly d L * ∑ j, ‖Q (Z.pt L j)‖ ^ p.toReal ≤
          ∫ u, ‖Q u‖ ^ p.toReal ∂(surface d) ∧
        ∫ u, ‖Q u‖ ^ p.toReal ∂(surface d) ≤
          C / dimPoly d L * ∑ j, ‖Q (Z.pt L j)‖ ^ p.toReal

/-- **Definition 1.2.** `𝒵` is `L^p`-interpolating. The paper has `1 ≤ p ≤ ∞`; here this is a
hypothesis of the theorems. The case `p = ∞`, with bounded values and bounded polynomials, is not
defined in the paper, although it is used there. -/
def IsInterpolating (p : ℝ≥0∞) (Z : TriangularArray d) : Prop :=
  (∀ L, Z.card L ≤ dimPoly d L) ∧ ∀ c : (L : ℕ) → Fin (Z.card L) → ℂ,
    (∃ B : ℝ, ∀ L, if p = ∞ then ∀ j, ‖c L j‖ ≤ B
      else 1 / (dimPoly d L : ℝ) * ∑ j, ‖c L j‖ ^ p.toReal ≤ B) →
    ∃ Q : ℕ → C(Sph d, ℂ), (∀ L, Q L ∈ polySpace d L) ∧
      (∃ B : ℝ, ∀ L, if p = ∞ then ‖Q L‖ ≤ B
        else ∫ u, ‖Q L u‖ ^ p.toReal ∂(surface d) ≤ B) ∧
      ∀ L j, Q L (Z.pt L j) = c L j

/-- **Definition 2.2.** `𝒵` is uniformly separated: `d(z_{L,j}, z_{L,k}) ≥ ε / (L + 1)` for
`j ≠ k`. -/
def UniformlySeparated (Z : TriangularArray d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ L, ∀ j k, j ≠ k → ε / (L + 1) ≤ geoDist (Z.pt L j) (Z.pt L k)

/-- The number `#(𝒵(L) ∩ B(z, R))` of points of the generation `L` in a cap, counted with
multiplicity. -/
def TriangularArray.count (Z : TriangularArray d) (L : ℕ) (z : Sph d) (R : ℝ) : ℕ :=
  Nat.card {j // Z.pt L j ∈ cap z R}

/-- The quotient of Definition 3.1: `(#(𝒵(L) ∩ B(z, α/L)) / π_L) / σ̃(B(z, α/L))`. -/
def densityQuotient (Z : TriangularArray d) (α : ℝ) (L : ℕ) (z : Sph d) : ℝ≥0∞ :=
  ((Z.count L z (α / L) : ℝ≥0∞) / (dimPoly d L : ℝ≥0∞)) / normSurface d (cap z (α / L))

/-- **Definition 3.1.** The lower density `D⁻(𝒵)`. -/
def lowerDensity (Z : TriangularArray d) : ℝ≥0∞ :=
  liminf (fun α : ℝ ↦ liminf (fun L : ℕ ↦ ⨅ z, densityQuotient Z α L z) atTop) atTop

/-- **Definition 3.1.** The upper density `D⁺(𝒵)`, with the supremum over the centres of the caps
(the paper prints a minimum, a misprint). -/
def upperDensity (Z : TriangularArray d) : ℝ≥0∞ :=
  limsup (fun α : ℝ ↦ limsup (fun L : ℕ ↦ ⨆ z, densityQuotient Z α L z) atTop) atTop

/-! ### Fekete points -/

/-- The determinant `Δ(x₁, …, x_n) = det (Q_i(x_j))` of a basis `Q₁, …, Q_n` of `Π_L`. -/
def vandermonde {L n : ℕ} (b : Module.Basis (Fin n) ℂ (polySpace d L)) (x : Fin n → Sph d) : ℂ :=
  (Matrix.of fun i j ↦ (b i : C(Sph d, ℂ)) (x j)).det

/-- `z₁, …, z_n` are **Fekete points** of degree `L`: `n = π_L`, and for a basis of `Π_L` they
maximize `|Δ|`. The property does not depend on the basis, see `FeketeSphere.isFekete_iff`. -/
def IsFekete (L : ℕ) {n : ℕ} (z : Fin n → Sph d) : Prop :=
  ∃ b : Module.Basis (Fin n) ℂ (polySpace d L), ∀ x, ‖vandermonde b x‖ ≤ ‖vandermonde b z‖

/-- An array of Fekete points: `𝒵(L)` is a set of Fekete points of degree `L`, for all `L`. -/
def IsFeketeArray (Z : TriangularArray d) : Prop := ∀ L, IsFekete L (Z.pt L)

/-- The measure `μ_L = π_L⁻¹ ∑_j δ_{z_{L,j}}`. -/
def TriangularArray.empirical (Z : TriangularArray d) (L : ℕ) : Measure (Sph d) :=
  (dimPoly d L : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (Z.pt L j)

end FeketeSphere

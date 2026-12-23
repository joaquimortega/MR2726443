/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.FeketeArrays

/-!
# Comparison of sampling and interpolating sets (M09)

The tools for the density theorem (Theorem 3.2 of the paper, quoted there from J. Marzo, J. Funct.
Anal. 250 (2007), Theorem 1.6). The proof here is not the one of Marzo, with concentration
operators. It compares the number of points of two sets in concentric caps (`exists_card_le`): if
`w` has Lagrange functions in `Π_M` that decay away from the nodes, and the values at the points `z`
control the supremum norm of `Π_M`, then `#(w ∩ B(u, r)) ≤ #(z ∩ B(u, r + s/L))` with `s` uniform.
One of the two sets is a set of Fekete points, which has both properties up to a small change of the
degree, moved by an isometry.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace FeketeSphere

variable {d : ℕ}

/-- The values at the points `z_j` control the supremum norm of `Π_M`. -/
def IsSupSampling (C : ℝ) (M : ℕ) {n : ℕ} (z : Fin n → Sph d) : Prop :=
  ∀ f ∈ polySpace d M, ‖f‖ ≤ C * ⨆ j, ‖f (z j)‖

/-- The points `w_i` have Lagrange functions in `Π_M` with decay of order `m` at the scale `1/L`. -/
def HasLocalizedLagrange (C : ℝ) (m L M : ℕ) {n : ℕ} (w : Fin n → Sph d) : Prop :=
  ∃ F : Fin n → C(Sph d, ℂ), (∀ i, F i ∈ polySpace d M) ∧
    (∀ i j, F i (w j) = if i = j then 1 else 0) ∧
    ∀ i u, ‖F i u‖ * (1 + L * dist u (w i)) ^ m ≤ C

/-- **Comparison.** -/
theorem exists_card_le (hd : 1 ≤ d) : ∃ m₀ : ℕ, ∀ C₁ C₂ δ : ℝ, 0 < δ → ∃ s : ℝ, 0 < s ∧
    ∀ L M : ℕ, 1 ≤ L → ∀ (n n' : ℕ) (w : Fin n → Sph d) (z : Fin n' → Sph d), IsSepAt δ L w →
      HasLocalizedLagrange C₁ m₀ L M w → IsSupSampling C₂ M z → ∀ (u : Sph d) (r : ℝ),
        Nat.card {j // w j ∈ cap u r} ≤ Nat.card {j // z j ∈ cap u (r + s / L)} := by
  sorry

/-- Fekete points of degree `N` have localized Lagrange functions of degree `N + k`. -/
theorem exists_hasLocalizedLagrange_of_isFekete (hd : 1 ≤ d) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L N k : ℕ, η * L ≤ k + 1 → ∀ (n : ℕ) (w : Fin n → Sph d), IsFekete N w →
      HasLocalizedLagrange C m L (N + k) w := by
  sorry

/-- The values at Fekete points of degree `N` control the supremum norm of `Π_M`, `M + k ≤ N`. -/
theorem exists_isSupSampling_of_isFekete (hd : 1 ≤ d) (K : ℝ) :
    ∃ C : ℝ, ∀ N k M : ℕ, (N : ℝ) ≤ K * (k + 1) → M + k ≤ N →
      ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z → IsSupSampling C M z := by
  sorry

/-- The points of the generation `L` of an `L^p`-MZ array control the supremum norm of `Π_M`,
`M + k ≤ L`. -/
theorem IsMZ.exists_isSupSampling (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hZ : IsMZ p Z) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L M k : ℕ, η * L ≤ k + 1 → M + k ≤ L → IsSupSampling C M (Z.pt L) := by
  sorry

/-- An `L^p`-interpolating array has Lagrange functions in `Π_L` that are uniformly bounded. -/
theorem IsInterpolating.exists_lagrange (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hZ : IsInterpolating p Z) : ∃ C : ℝ, ∀ L (j : Fin (Z.card L)),
      ∃ f ∈ polySpace d L, (∀ k, f (Z.pt L k) = if j = k then 1 else 0) ∧ ‖f‖ ≤ C := by
  sorry

/-- An `L^p`-interpolating array is uniformly separated. -/
theorem IsInterpolating.uniformlySeparated (hd : 1 ≤ d) {Z : TriangularArray d} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hZ : IsInterpolating p Z) : UniformlySeparated Z := by
  sorry

/-- The points of the generation `L` of an `L^p`-interpolating array have localized Lagrange
functions of degree `L + k`. -/
theorem IsInterpolating.exists_hasLocalizedLagrange (hd : 1 ≤ d) {Z : TriangularArray d}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hZ : IsInterpolating p Z) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ L k : ℕ, η * L ≤ k + 1 → HasLocalizedLagrange C m L (L + k) (Z.pt L) := by
  sorry

/-- A set that controls the supremum norm of `Π_{L-[ηL]}` has at least `(1 - ε) π_L σ̃(B)` points in
every cap `B` of radius at least `A/L`. -/
theorem exists_le_count (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ C : ℝ, ∃ A : ℝ, 0 < A ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (n : ℕ) (z : Fin n → Sph d), IsSupSampling C (L - ⌊η * L⌋₊) z →
        ∀ (u : Sph d) (r : ℝ), A / L ≤ r →
          (1 - ε) * dimPoly d L * (normSurface d).real (cap u r) ≤
            Nat.card {j // z j ∈ cap u r} := by
  sorry

/-- A separated set with localized Lagrange functions in `Π_{L+[ηL]}` has at most
`(1 + ε) π_L σ̃(B)` points in every cap `B` of radius at least `A/L`. -/
theorem exists_count_le (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ C δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∃ L₀ : ℕ, ∀ L : ℕ,
      L₀ ≤ L → ∀ (n : ℕ) (z : Fin n → Sph d), IsSepAt δ L z →
        HasLocalizedLagrange C m₀ L (L + ⌊η * L⌋₊) z → ∀ (u : Sph d) (r : ℝ), A / L ≤ r →
          (Nat.card {j // z j ∈ cap u r} : ℝ) ≤
            (1 + ε) * dimPoly d L * (normSurface d).real (cap u r) := by
  sorry

end FeketeSphere

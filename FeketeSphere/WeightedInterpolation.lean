/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Reimer
public import FeketeSphere.JacobiSquare
public import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# The weighted interpolation operator (M07)

For Fekete points `z_1, …, z_n` of degree `N` and `p = peakPoly d ⌊k/2⌋`, a polynomial of degree at
most `k`, the operator of the proof of Theorem 2.1 is `Q[v](u) = ∑_j v_j p(⟨u, z_j⟩) ℓ_j(u)`. It
interpolates the values `v`, it reproduces `Π_M` if `M + k ≤ N`, and it is bounded from `ℓ^q`, with
the weight `1/π_N`, to `L^q(σ)`: inequality (2) of the paper. The bounds for `q = 1` and `q = ∞` are
direct, and the others follow from the Riesz–Thorin theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ENNReal

namespace FeketeSphere

variable {d n : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- The function `Q[v](u) = ∑_j v_j p(⟨u, z_j⟩) ℓ_j(u)`, with `p = peakPoly d ⌊k/2⌋`. -/
def weightedSum {N : ℕ} (b : Basis (Fin n) ℂ (polySpace d N)) (z : Fin n → Sph d) (k : ℕ)
    (v : Fin n → ℂ) (u : Sph d) : ℂ :=
  ∑ j, v j * (((peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d)) : ℝ) : ℂ) *
    lagrange b z j u

/-- `Q[v] ∈ Π_{N+k}`. -/
theorem exists_mem_polySpace_weightedSum {N : ℕ} (b : Basis (Fin n) ℂ (polySpace d N))
    (z : Fin n → Sph d) (k : ℕ) (v : Fin n → ℂ) :
    ∃ Q ∈ polySpace d (N + k), ∀ u, Q u = weightedSum b z k v u := by
  sorry

/-- `Q[v](z_j) = v_j`. -/
theorem weightedSum_apply {N : ℕ} (b : Basis (Fin n) ℂ (polySpace d N)) {z : Fin n → Sph d}
    (hz : vandermonde b z ≠ 0) (k : ℕ) (v : Fin n → ℂ) (j : Fin n) :
    weightedSum b z k v (z j) = v j := by
  sorry

/-- The weighted representation formula: `Q(u) = ∑_j p(⟨u, z_j⟩) Q(z_j) ℓ_j(u)` for `Q ∈ Π_M`,
`M + k ≤ N`. -/
theorem eq_weightedSum {N M k : ℕ} (hMk : M + k ≤ N) (b : Basis (Fin n) ℂ (polySpace d N))
    {z : Fin n → Sph d} (hz : vandermonde b z ≠ 0) {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d M)
    (u : Sph d) : Q u = weightedSum b z k (fun j ↦ Q (z j)) u := by
  sorry

/-- The bound for `q = 1`. -/
theorem exists_integral_weightedSum_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ),
        ∫ u, ‖weightedSum b z k v u‖ ∂(surface d) ≤ C / dimPoly d N * ∑ j, ‖v j‖ := by
  sorry

/-- `∑_j p(⟨u, z_j⟩) ≤ C` for Fekete points, by the Plancherel–Pólya inequality. -/
theorem exists_sum_peakPoly_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ u : Sph d, ∑ j, (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d)) ≤ C := by
  sorry

/-- The bound for `q = ∞`. -/
theorem exists_norm_weightedSum_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ) (u : Sph d),
        ‖weightedSum b z k v u‖ ≤ C * ⨆ j, ‖v j‖ := by
  sorry

/-- **Inequality (2)**, for `1 ≤ q < ∞`. -/
theorem exists_integral_rpow_weightedSum_le (hd : 1 ≤ d) (K : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N →
      ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
        ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ),
          ∫ u, ‖weightedSum b z k v u‖ ^ q ∂(surface d) ≤
            C / dimPoly d N * ∑ j, ‖v j‖ ^ q := by
  sorry

end FeketeSphere

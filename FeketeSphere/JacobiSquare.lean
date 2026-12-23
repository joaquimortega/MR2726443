/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.Separated

/-!
# The square of the Jacobi polynomial (M06)

Estimate (3) of the paper, `∫ |P_n^{(d/2, d/2-1)}(⟨u, v⟩)|² dσ(u) ≃ 1`, and the auxiliary polynomial
`p = (P_n / P_n(1))²`, which has `p(1) = 1` and `∫ p(⟨u, v⟩) dσ(u) ≤ C / (n + 1)^d`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped Polynomial

namespace FeketeSphere

variable {d : ℕ}

/-- Points of `ℝ^{d+1}`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin (d + 1))

/-- **Estimate (3).** -/
theorem exists_integral_sq_jacobiPoly (hd : 1 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) (v : Sph d),
      c ≤ ∫ u : Sph d, (jacobiPoly d n).eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) ^ 2 ∂(surface d) ∧
      ∫ u : Sph d, (jacobiPoly d n).eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) ^ 2 ∂(surface d) ≤ C := by
  sorry

/-- The auxiliary polynomial `p = (P_n / P_n(1))²` of the proof of Theorem 2.1, normalized with
`p(1) = 1`. -/
def peakPoly (d n : ℕ) : ℝ[X] :=
  (Polynomial.C ((jacobiPoly d n).eval 1)⁻¹ * jacobiPoly d n) ^ 2

theorem natDegree_peakPoly_le (d n : ℕ) : (peakPoly d n).natDegree ≤ 2 * n := by
  sorry

theorem eval_one_peakPoly (d n : ℕ) : (peakPoly d n).eval 1 = 1 := by
  sorry

theorem eval_peakPoly_nonneg (d n : ℕ) (x : ℝ) : 0 ≤ (peakPoly d n).eval x := by
  sorry

theorem eval_peakPoly_le_one (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (peakPoly d n).eval x ≤ 1 := by
  sorry

/-- `∫ p(⟨u, v⟩) dσ(u) ≲ n^{-d}`. -/
theorem exists_integral_peakPoly_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (v : Sph d),
    ∫ u : Sph d, (peakPoly d n).eval (inner ℝ (u : 𝔼 d) (v : 𝔼 d)) ∂(surface d) ≤
      C / ((n : ℝ) + 1) ^ d := by
  sorry

end FeketeSphere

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

## Implementation notes

The proof follows the blueprint M07. The bound `∫ p(⟨u, w⟩) dσ(u) ≤ C / π_N` and the pointwise bound
`|Q[v](u)| ≤ ∑_j |v_j| p(⟨u, z_j⟩)` are private lemmas, used for both endpoints. Riesz–Thorin is
applied on `Fin n` with the counting measure multiplied by `π_N⁻¹`; the proof is that of the referee
of the statements.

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
  choose l hl hlu using fun j ↦ exists_mem_polySpace_lagrange b z j
  have hdeg : (peakPoly d (k / 2)).natDegree ≤ k :=
    (natDegree_peakPoly_le d (k / 2)).trans (by omega)
  choose P hP hPu using fun j ↦ exists_zonal_mem_polySpace (z j) hdeg
  refine ⟨∑ j, v j • (P j * l j), Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_,
    fun u ↦ ?_⟩
  · exact polySpace_mono (Nat.add_comm k N).le (mul_mem_polySpace (hP j) (hl j))
  · simp [weightedSum, hPu, hlu, mul_assoc]

/-- `Q[v](z_j) = v_j`. -/
theorem weightedSum_apply {N : ℕ} (b : Basis (Fin n) ℂ (polySpace d N)) {z : Fin n → Sph d}
    (hz : vandermonde b z ≠ 0) (k : ℕ) (v : Fin n → ℂ) (j : Fin n) :
    weightedSum b z k v (z j) = v j := by
  have h1 : inner ℝ (z j : 𝔼 d) (z j : 𝔼 d) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  rw [weightedSum, Finset.sum_eq_single j]
  · rw [lagrange_apply b hz, ite_eq_left rfl, h1, eval_one_peakPoly]
    simp
  · intro i _ hij
    rw [lagrange_apply b hz, ite_eq_right hij, mul_zero]
  · simp

/-- The weighted representation formula: `Q(u) = ∑_j p(⟨u, z_j⟩) Q(z_j) ℓ_j(u)` for `Q ∈ Π_M`,
`M + k ≤ N`. -/
theorem eq_weightedSum {N M k : ℕ} (hMk : M + k ≤ N) (b : Basis (Fin n) ℂ (polySpace d N))
    {z : Fin n → Sph d} (hz : vandermonde b z ≠ 0) {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d M)
    (u : Sph d) : Q u = weightedSum b z k (fun j ↦ Q (z j)) u := by
  have hdeg : (peakPoly d (k / 2)).natDegree ≤ k :=
    (natDegree_peakPoly_le d (k / 2)).trans (by omega)
  obtain ⟨P, hP, hPu⟩ := exists_zonal_mem_polySpace u hdeg
  have hR : Q * P ∈ polySpace d N := polySpace_mono hMk (mul_mem_polySpace hQ hP)
  have h1 : inner ℝ (u : 𝔼 d) (u : 𝔼 d) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  have h := eq_sum_lagrange b hz hR u
  rw [mul_apply, hPu, h1, eval_one_peakPoly, Complex.ofReal_one, mul_one] at h
  rw [h, weightedSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply, hPu, real_inner_comm]

/-- `u ↦ p(⟨u, w⟩)` is continuous. -/
private theorem continuous_peakPoly_inner (m : ℕ) (w : Sph d) :
    Continuous fun u : Sph d ↦ (peakPoly d m).eval (inner ℝ (u : 𝔼 d) (w : 𝔼 d)) :=
  (peakPoly d m).continuous.comp (by fun_prop)

/-- `∫ p(⟨u, w⟩) dσ(u) ≤ C / π_N` if `N ≤ K(k + 1)` and `p = peakPoly d ⌊k/2⌋`. -/
private theorem exists_integral_peakPoly_inner_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → ∀ w : Sph d,
      ∫ u : Sph d, (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (w : 𝔼 d)) ∂(surface d) ≤
        C / dimPoly d N := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_peakPoly_le hd
  obtain ⟨_, C₂, _, hC₂, h₂⟩ := exists_dimPoly_bounds hd
  set A : ℝ := 2 * (|K| + 1) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨C₁ * (C₂ * A ^ d), mul_pos hC₁ (mul_pos hC₂ (pow_pos hA0 d)), fun N k hN w ↦ ?_⟩
  have hπ : (0 : ℝ) < dimPoly d N := by exact_mod_cast dimPoly_pos d N
  set m := k / 2
  have hkm : (k : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
    have : k + 1 ≤ 2 * (m + 1) := by omega
    exact_mod_cast this
  have hNm : (N : ℝ) + 1 ≤ A * ((m : ℝ) + 1) := by
    have h3 : (N : ℝ) ≤ |K| * (k + 1) :=
      hN.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    have : (1 : ℝ) ≤ k + 1 := by simp
    calc (N : ℝ) + 1 ≤ (|K| + 1) * (k + 1) := by linarith
      _ ≤ (|K| + 1) * (2 * ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hkm (by positivity)
      _ = A * ((m : ℝ) + 1) := by rw [hA]; ring
  have hdim : (dimPoly d N : ℝ) ≤ C₂ * A ^ d * ((m : ℝ) + 1) ^ d := by
    refine (h₂ N).2.trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNm d) hC₂.le
  refine (h₁ m w).trans ?_
  rw [div_le_div_iff₀ (by positivity) hπ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdim hC₁.le

/-- `|Q[v](u)| ≤ ∑_j |v_j| p(⟨u, z_j⟩)` for Fekete points. -/
private theorem norm_weightedSum_le {N : ℕ} {z : Fin n → Sph d} (hz : IsFekete N z)
    (b : Basis (Fin n) ℂ (polySpace d N)) (k : ℕ) (v : Fin n → ℂ) (u : Sph d) :
    ‖weightedSum b z k v u‖ ≤
      ∑ j, ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d)) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (eval_peakPoly_nonneg _ _ _)]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (eval_peakPoly_nonneg _ _ _))
    (hz.norm_lagrange_le b j u)

/-- `Q[v]` is continuous. -/
private theorem continuous_weightedSum {N : ℕ} (b : Basis (Fin n) ℂ (polySpace d N))
    (z : Fin n → Sph d) (k : ℕ) (v : Fin n → ℂ) : Continuous (weightedSum b z k v) := by
  obtain ⟨Q, -, hQ⟩ := exists_mem_polySpace_weightedSum b z k v
  exact (show ⇑Q = weightedSum b z k v from funext hQ) ▸ Q.continuous

/-- The bound for `q = 1`. -/
theorem exists_integral_weightedSum_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ),
        ∫ u, ‖weightedSum b z k v u‖ ∂(surface d) ≤ C / dimPoly d N * ∑ j, ‖v j‖ := by
  obtain ⟨C, hC, h⟩ := exists_integral_peakPoly_inner_le hd K
  refine ⟨C, hC, fun N k hN n z hz b v ↦ ?_⟩
  have hint (j : Fin n) : Integrable (fun u : Sph d ↦
      ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d))) (surface d) :=
    ((continuous_peakPoly_inner _ (z j)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ u, ‖weightedSum b z k v u‖ ∂(surface d)
      ≤ ∫ u, ∑ j, ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d))
          ∂(surface d) :=
        integral_mono ((continuous_weightedSum b z k v).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_finsetSum _ fun j _ ↦ hint j)
          fun u ↦ norm_weightedSum_le hz b k v u
    _ = ∑ j, ‖v j‖ * ∫ u : Sph d,
          (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d)) ∂(surface d) := by
        rw [integral_finsetSum _ fun j _ ↦ hint j]
        simp_rw [integral_const_mul]
    _ ≤ ∑ j, ‖v j‖ * (C / dimPoly d N) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h N k hN (z j)) (norm_nonneg _)
    _ = C / dimPoly d N * ∑ j, ‖v j‖ := by rw [← Finset.sum_mul, mul_comm]

/-- `∑_j p(⟨u, z_j⟩) ≤ C` for Fekete points, by the Plancherel–Pólya inequality. -/
theorem exists_sum_peakPoly_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ u : Sph d, ∑ j, (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d)) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_integral_peakPoly_inner_le hd K
  obtain ⟨A, hA, hPP⟩ := exists_plancherelPolya hd one_pos one_pos
  refine ⟨A * C, mul_pos hA hC, fun N k hN hk n z hz u ↦ ?_⟩
  have hdeg : (peakPoly d (k / 2)).natDegree ≤ N :=
    (natDegree_peakPoly_le d (k / 2)).trans (by omega)
  obtain ⟨P, hP, hPu⟩ := exists_zonal_mem_polySpace u hdeg
  have hnorm (w : Sph d) :
      ‖P w‖ = (peakPoly d (k / 2)).eval (inner ℝ (w : 𝔼 d) (u : 𝔼 d)) := by
    rw [hPu, Complex.norm_of_nonneg (eval_peakPoly_nonneg _ _ _)]
  have h1 := hPP N n z (hz.isSepAt hd) P hP
  simp only [Real.rpow_one, hnorm] at h1
  have hπ : (0 : ℝ) < dimPoly d N := by exact_mod_cast dimPoly_pos d N
  calc ∑ j, (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d))
      = ∑ j, (peakPoly d (k / 2)).eval (inner ℝ (z j : 𝔼 d) (u : 𝔼 d)) := by
        simp_rw [real_inner_comm]
    _ ≤ A * dimPoly d N * (C / dimPoly d N) :=
        h1.trans (mul_le_mul_of_nonneg_left (h N k hN u) (by positivity))
    _ = A * C := by field_simp

/-- The bound for `q = ∞`. -/
theorem exists_norm_weightedSum_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ) (u : Sph d),
        ‖weightedSum b z k v u‖ ≤ C * ⨆ j, ‖v j‖ := by
  obtain ⟨C, hC, h⟩ := exists_sum_peakPoly_le hd K
  refine ⟨C, hC, fun N k hN hk n z hz b v u ↦ ?_⟩
  have hsup : 0 ≤ ⨆ j, ‖v j‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  calc ‖weightedSum b z k v u‖
      ≤ ∑ j, ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d)) :=
        norm_weightedSum_le hz b k v u
    _ ≤ ∑ j, (⨆ i, ‖v i‖) * (peakPoly d (k / 2)).eval (inner ℝ (u : 𝔼 d) (z j : 𝔼 d)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (le_ciSup (Set.finite_range fun i ↦ ‖v i‖).bddAbove j) (eval_peakPoly_nonneg _ _ _)
    _ ≤ (⨆ i, ‖v i‖) * C := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h N k hN hk n z hz u) hsup
    _ = C * ⨆ j, ‖v j‖ := mul_comm _ _

/-- **Inequality (2)**, for `1 ≤ q < ∞`. -/
theorem exists_integral_rpow_weightedSum_le (hd : 1 ≤ d) (K : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N →
      ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
        ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ),
          ∫ u, ‖weightedSum b z k v u‖ ^ q ∂(surface d) ≤
            C / dimPoly d N * ∑ j, ‖v j‖ ^ q := by
  obtain ⟨C₃, hC₃, h₃⟩ := exists_integral_weightedSum_le hd K
  obtain ⟨C₅, hC₅, h₅⟩ := exists_norm_weightedSum_le hd K
  rcases hq.eq_or_lt with rfl | hq1
  · exact ⟨C₃, hC₃, fun N k h1 _ n z hz b v ↦ by simpa using h₃ N k h1 n z hz b v⟩
  have hq0 : 0 < q := by linarith
  refine ⟨(C₃ ^ (1 / q) * C₅ ^ (1 - 1 / q)) ^ q, by positivity, fun N k h1 h2 n z hz b v ↦ ?_⟩
  have hn : n = dimPoly d N := hz.card_eq
  have hπ : (0 : ℝ) < dimPoly d N := by exact_mod_cast dimPoly_pos d N
  have hn0 : 0 < n := hn ▸ dimPoly_pos d N
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hcont (w : Fin n → ℂ) : Continuous (weightedSum b z k w) :=
    continuous_weightedSum b z k w
  have hint (w : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
      Integrable (fun u ↦ ‖weightedSum b z k w u‖ ^ r) (surface d) :=
    ((hcont w).norm.rpow_const fun _ ↦ Or.inr hr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set c : ℝ≥0∞ := (dimPoly d N : ℝ≥0∞)⁻¹
  have hc : c ≠ 0 := by simp [c]
  have hc' : c = ENNReal.ofReal (dimPoly d N : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hπ, ENNReal.ofReal_natCast]
  let μ : Measure (Fin n) := c • Measure.count
  let T : SimpleFunc (Fin n) ℂ →ₗ[ℂ] (Sph d →ₘ[surface d] ℂ) :=
    { toFun := fun w ↦ AEEqFun.mk (weightedSum b z k w) (hcont w).aestronglyMeasurable
      map_add' := fun w w' ↦ by
        rw [AEEqFun.mk_add_mk]
        congr 1; ext u; simp [weightedSum, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a w ↦ by
        rw [RingHom.id_apply]
        refine Eq.trans ?_ (AEEqFun.smul_mk a (weightedSum b z k w) (hcont w).aestronglyMeasurable)
        congr 1; ext u; simp [weightedSum, mul_assoc, Finset.mul_sum] }
  have hT (w : SimpleFunc (Fin n) ℂ) (r : ℝ≥0∞) :
      eLpNorm (T w) r (surface d) = eLpNorm (weightedSum b z k w) r (surface d) :=
    eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
  -- finite exponents
  have hsrc (w : SimpleFunc (Fin n) ℂ) {r : ℝ} (hr : 0 < r) :
      eLpNorm w (ENNReal.ofReal r) μ =
        ENNReal.ofReal (((dimPoly d N : ℝ)⁻¹ * ∑ j, ‖w j‖ ^ r) ^ r⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
      w.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, lintegral_smul_measure, hc', smul_eq_mul,
      lintegral_count, tsum_fintype, one_div,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    congr 2
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  have htgt (w : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
      eLpNorm (weightedSum b z k w) (ENNReal.ofReal r) (surface d) =
        ENNReal.ofReal ((∫ u, ‖weightedSum b z k w u‖ ^ r ∂(surface d)) ^ r⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
      (hcont w).aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, one_div,
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
      ofReal_integral_eq_lintegral_ofReal (hint w hr.le)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    congr 2
    ext u
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]
  have hθ : 1 - 1 / q ∈ Ioo (0 : ℝ) 1 := by
    have : 1 / q < 1 := (div_lt_one hq0).2 hq1
    exact ⟨by linarith, by linarith [one_div_pos.2 hq0]⟩
  have hexp : (ENNReal.ofReal q)⁻¹ = ENNReal.ofReal (1 - (1 - 1 / q)) * (1 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (1 - 1 / q) * (∞ : ℝ≥0∞)⁻¹ := by
    rw [sub_sub_cancel, one_div, ENNReal.ofReal_inv_of_pos hq0]; simp
  have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T) (μ := μ)
    (p₀ := 1) (p₁ := ∞) (q₀ := 1) (q₁ := ∞) le_rfl le_top hθ hexp hexp ENNReal.ofReal_ne_top
    (M₀ := C₃.toNNReal) (M₁ := C₅.toNNReal) (fun w ↦ ?_) (fun w ↦ ?_) (SimpleFunc.ofFinite v)
  · rw [hT, show ((SimpleFunc.ofFinite v : SimpleFunc (Fin n) ℂ) : Fin n → ℂ) = v from rfl,
      htgt v hq0,
      show v = ((SimpleFunc.ofFinite v : SimpleFunc (Fin n) ℂ) : Fin n → ℂ) from rfl, hsrc _ hq0,
      ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by linarith [hθ.2]),
      ENNReal.coe_rpow_of_nonneg _ hθ.1.le] at key
    change _ ≤ ENNReal.ofReal C₃ ^ _ * ENNReal.ofReal C₅ ^ _ * _ at key
    rw [ENNReal.ofReal_rpow_of_pos hC₃, ENNReal.ofReal_rpow_of_pos hC₅,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), sub_sub_cancel] at key
    have h0 : 0 ≤ ∫ u, ‖weightedSum b z k v u‖ ^ q ∂(surface d) :=
      integral_nonneg fun _ ↦ by positivity
    have := Real.rpow_le_rpow (by positivity) key hq0.le
    change ((∫ u, ‖weightedSum b z k v u‖ ^ q ∂(surface d)) ^ q⁻¹) ^ q ≤
      (C₃ ^ (1 / q) * C₅ ^ (1 - 1 / q) * ((dimPoly d N : ℝ)⁻¹ * ∑ j, ‖v j‖ ^ q) ^ q⁻¹) ^ q at this
    rw [Real.rpow_inv_rpow h0 hq0.ne', Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_inv_rpow (by positivity) hq0.ne'] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  · have h := h₃ N k h1 n z hz b w
    have e1 := hsrc w one_pos
    have e2 := htgt w one_pos
    simp only [ENNReal.ofReal_one, Real.rpow_one, inv_one] at e1 e2
    rw [hT, e1, e2]
    change _ ≤ ENNReal.ofReal C₃ * _
    rw [← ENNReal.ofReal_mul hC₃.le]
    exact ENNReal.ofReal_le_ofReal (h.trans_eq (by ring))
  · rw [hT, eLpNorm_smul_measure_of_ne_zero hc, eLpNorm_exponent_top (hcont w).aestronglyMeasurable,
      eLpNorm_exponent_top w.aestronglyMeasurable, eLpNormEssSup_count]
    simp only [ENNReal.div_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_smul]
    change _ ≤ ENNReal.ofReal C₅ * _
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun u ↦ ?_)
    obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ ‖w j‖
    have hs : ⨆ i, ‖w i‖ ≤ ‖w j‖ := ciSup_le hj
    calc ‖weightedSum b z k w u‖ₑ = ENNReal.ofReal ‖weightedSum b z k w u‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (C₅ * ‖w j‖) := ENNReal.ofReal_le_ofReal
          ((h₅ N k h1 h2 n z hz b w u).trans (by gcongr))
      _ = ENNReal.ofReal C₅ * ‖w j‖ₑ := by rw [ENNReal.ofReal_mul hC₅.le, ofReal_norm]
      _ ≤ _ := by gcongr; exact le_iSup (fun i ↦ ‖w i‖ₑ) j

end FeketeSphere

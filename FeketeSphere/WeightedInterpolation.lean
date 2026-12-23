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
most `k`, the operator of the proof of Theorem 2.1 of J. Marzo and J. Ortega-Cerdà,
*Equidistribution of Fekete points on the sphere*, is `Q[v](u) = ∑_j v_j p(⟨u, z_j⟩) ℓ_j(u)`. It
interpolates the values `v`, it reproduces `Π_M` if `M + k ≤ N`, and it is bounded from `ℓ^q`, with
the weight `1/π_N`, to `L^q(σ)`: inequality (2) of the paper. The bounds for `q = 1` and `q = ∞` are
direct, and the others follow from the Riesz–Thorin theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module
open scoped ENNReal

namespace FeketeSphere

variable {d n : ℕ}

/-- The function `Q[v](u) = ∑_j v_j p(⟨u, z_j⟩) ℓ_j(u)`, with `p = peakPoly d ⌊k/2⌋`. -/
def weightedSum {N : ℕ} (b : Basis (Fin n) ℂ (polySpace d N)) (z : Fin n → Sph d) (k : ℕ)
    (v : Fin n → ℂ) (u : Sph d) : ℂ :=
  ∑ j, v j * (((peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val) : ℝ) : ℂ) *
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
  have h1 : inner ℝ (z j).val (z j).val = (1 : ℝ) :=
    inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere _)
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
  have h1 : inner ℝ u.val u.val = (1 : ℝ) :=
    inner_self_eq_one_of_norm_eq_one (norm_eq_of_mem_sphere _)
  have h := eq_sum_lagrange b hz hR u
  rw [mul_apply, hPu, h1, eval_one_peakPoly, Complex.ofReal_one, mul_one] at h
  rw [h, weightedSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply, hPu, real_inner_comm]

/-- `u ↦ p(⟨u, w⟩)` is continuous. -/
private theorem continuous_peakPoly_inner (m : ℕ) (w : Sph d) :
    Continuous fun u : Sph d ↦ (peakPoly d m).eval (inner ℝ u.val w.val) :=
  (peakPoly d m).continuous.comp (by fun_prop)

/-- `π_N ≤ C (m + 1)^d` if `N + 1 ≤ A (m + 1)`. -/
theorem exists_dimPoly_le_mul_pow (hd : 1 ≤ d) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ N m : ℕ, (N : ℝ) + 1 ≤ A * (m + 1) → (dimPoly d N : ℝ) ≤ C * ((m : ℝ) + 1) ^ d := by
  obtain ⟨_, C, _, hC, h⟩ := exists_dimPoly_bounds hd
  refine ⟨C * A ^ d, mul_pos hC (pow_pos hA d), fun N m hNm ↦ (h N).2.trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNm d) hC.le

/-- `∫ p(⟨u, w⟩) dσ(u) ≤ C / π_N` if `N ≤ K(k + 1)` and `p = peakPoly d ⌊k/2⌋`. -/
theorem exists_integral_peakPoly_inner_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → ∀ w : Sph d,
      ∫ u : Sph d, (peakPoly d (k / 2)).eval (inner ℝ u.val w.val) ∂(surface d) ≤
        C / dimPoly d N := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_peakPoly_le hd
  set A : ℝ := 2 * (|K| + 1) with hA
  obtain ⟨C₂, hC₂, h₂⟩ := exists_dimPoly_le_mul_pow hd (show 0 < A by positivity)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun N k hN w ↦ ?_⟩
  have hπ : (0 : ℝ) < dimPoly d N := by exact_mod_cast dimPoly_pos d N
  have hkm : (k : ℝ) + 1 ≤ 2 * (((k / 2 : ℕ) : ℝ) + 1) := by
    have : k + 1 ≤ 2 * (k / 2 + 1) := by omega
    exact_mod_cast this
  have hNm : (N : ℝ) + 1 ≤ A * (((k / 2 : ℕ) : ℝ) + 1) := by
    have h3 : (N : ℝ) ≤ |K| * (k + 1) :=
      hN.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    have : (1 : ℝ) ≤ k + 1 := by simp
    calc (N : ℝ) + 1 ≤ (|K| + 1) * (k + 1) := by linarith
      _ ≤ (|K| + 1) * (2 * (((k / 2 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hkm (by positivity)
      _ = A * (((k / 2 : ℕ) : ℝ) + 1) := by rw [hA]; ring
  refine (h₁ (k / 2) w).trans ?_
  rw [div_le_div_iff₀ (by positivity) hπ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂ N (k / 2) hNm) hC₁.le

/-- `|Q[v](u)| ≤ ∑_j |v_j| p(⟨u, z_j⟩)` for Fekete points. -/
private theorem norm_weightedSum_le {N : ℕ} {z : Fin n → Sph d} (hz : IsFekete N z)
    (b : Basis (Fin n) ℂ (polySpace d N)) (k : ℕ) (v : Fin n → ℂ) (u : Sph d) :
    ‖weightedSum b z k v u‖ ≤
      ∑ j, ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (eval_peakPoly_nonneg _ _ _)]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (eval_peakPoly_nonneg _ _ _))
    (hz.norm_lagrange_le b j u)

/-- `Q[v]` is continuous. -/
private theorem continuous_weightedSum {N : ℕ} (b : Basis (Fin n) ℂ (polySpace d N))
    (z : Fin n → Sph d) (k : ℕ) (v : Fin n → ℂ) : Continuous (weightedSum b z k v) := by
  obtain ⟨Q, -, hQ⟩ := exists_mem_polySpace_weightedSum b z k v
  exact (show ⇑Q = weightedSum b z k v from funext hQ) ▸ Q.continuous

/-- `∫ |Q[v]| dσ ≤ (C / π_N) ∑_j |v_j|`: inequality (2) for `q = 1`. -/
theorem exists_integral_weightedSum_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ),
        ∫ u, ‖weightedSum b z k v u‖ ∂(surface d) ≤ C / dimPoly d N * ∑ j, ‖v j‖ := by
  obtain ⟨C, hC, h⟩ := exists_integral_peakPoly_inner_le hd K
  refine ⟨C, hC, fun N k hN n z hz b v ↦ ?_⟩
  have hint (j : Fin n) : Integrable (fun u : Sph d ↦
      ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val)) (surface d) :=
    Continuous.integrable_of_compactSpace ((continuous_peakPoly_inner _ (z j)).const_mul _)
  calc ∫ u, ‖weightedSum b z k v u‖ ∂(surface d)
      ≤ ∫ u, ∑ j, ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val)
          ∂(surface d) :=
        integral_mono (Continuous.integrable_of_compactSpace (continuous_weightedSum b z k v).norm)
          (integrable_finsetSum _ fun j _ ↦ hint j)
          fun u ↦ norm_weightedSum_le hz b k v u
    _ = ∑ j, ‖v j‖ * ∫ u : Sph d,
          (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val) ∂(surface d) := by
        rw [integral_finsetSum _ fun j _ ↦ hint j]
        simp_rw [integral_const_mul]
    _ ≤ ∑ j, ‖v j‖ * (C / dimPoly d N) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h N k hN (z j)) (norm_nonneg _)
    _ = C / dimPoly d N * ∑ j, ‖v j‖ := by rw [← Finset.sum_mul, mul_comm]

/-- `∑_j p(⟨u, z_j⟩) ≤ C` for Fekete points, by the Plancherel–Pólya inequality. -/
theorem exists_sum_peakPoly_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ u : Sph d, ∑ j, (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_integral_peakPoly_inner_le hd K
  obtain ⟨A, hA, hPP⟩ := exists_plancherelPolya hd one_pos one_pos
  refine ⟨A * C, mul_pos hA hC, fun N k hN hk n z hz u ↦ ?_⟩
  have hdeg : (peakPoly d (k / 2)).natDegree ≤ N :=
    (natDegree_peakPoly_le d (k / 2)).trans (by omega)
  obtain ⟨P, hP, hPu⟩ := exists_zonal_mem_polySpace u hdeg
  have hnorm (w : Sph d) :
      ‖P w‖ = (peakPoly d (k / 2)).eval (inner ℝ w.val u.val) := by
    rw [hPu, Complex.norm_of_nonneg (eval_peakPoly_nonneg _ _ _)]
  have h1 := hPP N n z (hz.isSepAt hd) P hP
  simp only [Real.rpow_one, hnorm] at h1
  have hπ : (0 : ℝ) < dimPoly d N := by exact_mod_cast dimPoly_pos d N
  calc ∑ j, (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val)
      = ∑ j, (peakPoly d (k / 2)).eval (inner ℝ (z j).val u.val) := by
        simp_rw [real_inner_comm]
    _ ≤ A * dimPoly d N * (C / dimPoly d N) :=
        h1.trans (mul_le_mul_of_nonneg_left (h N k hN u) (by positivity))
    _ = A * C := by field_simp

/-- `|Q[v](u)| ≤ C max_j |v_j|`: inequality (2) for `q = ∞`. -/
theorem exists_norm_weightedSum_le (hd : 1 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ N k : ℕ, (N : ℝ) ≤ K * (k + 1) → k ≤ N → ∀ (n : ℕ) (z : Fin n → Sph d), IsFekete N z →
      ∀ (b : Basis (Fin n) ℂ (polySpace d N)) (v : Fin n → ℂ) (u : Sph d),
        ‖weightedSum b z k v u‖ ≤ C * ⨆ j, ‖v j‖ := by
  obtain ⟨C, hC, h⟩ := exists_sum_peakPoly_le hd K
  refine ⟨C, hC, fun N k hN hk n z hz b v u ↦ ?_⟩
  have hsup : 0 ≤ ⨆ j, ‖v j‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  calc ‖weightedSum b z k v u‖
      ≤ ∑ j, ‖v j‖ * (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val) :=
        norm_weightedSum_le hz b k v u
    _ ≤ ∑ j, (⨆ i, ‖v i‖) * (peakPoly d (k / 2)).eval (inner ℝ u.val (z j).val) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (le_ciSup (Set.finite_range fun i ↦ ‖v i‖).bddAbove j) (eval_peakPoly_nonneg _ _ _)
    _ ≤ (⨆ i, ‖v i‖) * C := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h N k hN hk n z hz u) hsup
    _ = C * ⨆ j, ‖v j‖ := mul_comm _ _

/-- The `L^r` norm of a function on `Fin n` for the counting measure multiplied by `M⁻¹`. -/
private theorem eLpNorm_inv_smul_count {M : ℕ} (hM : M ≠ 0) (w : Fin n → ℂ) {r : ℝ}
    (hr : 0 < r) :
    eLpNorm w (ENNReal.ofReal r) ((M : ℝ≥0∞)⁻¹ • Measure.count) =
      ENNReal.ofReal (((M : ℝ)⁻¹ * ∑ j, ‖w j‖ ^ r) ^ r⁻¹) := by
  have : IsFiniteMeasure ((M : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin n)) :=
    Measure.smul_finite _ (by simpa using hM)
  rw [(MemLp.of_discrete).eLpNorm_eq_integral_rpow_norm (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- The `L^r` norm of a continuous function on the sphere. -/
private theorem eLpNorm_surface_of_continuous {f : Sph d → ℂ} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) : eLpNorm f (ENNReal.ofReal r) (surface d) =
      ENNReal.ofReal ((∫ u, ‖f u‖ ^ r ∂(surface d)) ^ r⁻¹) := by
  have h : MemLp f (ENNReal.ofReal r) (surface d) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [h.eLpNorm_eq_integral_rpow_norm (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]

/-- The bound for the exponent `∞` of the operator `v ↦ Q[v]`, as an inequality of norms. -/
private theorem eLpNorm_top_weightedSum_le {N : ℕ} (hn0 : 0 < n) {c : ℝ≥0∞} (hc : c ≠ 0)
    {b : Basis (Fin n) ℂ (polySpace d N)} {z : Fin n → Sph d} {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (w : Fin n → ℂ) (h : ∀ u, ‖weightedSum b z k w u‖ ≤ C * ⨆ j, ‖w j‖) :
    eLpNorm (weightedSum b z k w) ∞ (surface d) ≤
      ENNReal.ofReal C * eLpNorm w ∞ (c • Measure.count) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  rw [eLpNorm_smul_measure_of_ne_zero hc,
    eLpNorm_exponent_top (continuous_weightedSum b z k w).aestronglyMeasurable,
    eLpNorm_exponent_top (by exact .of_discrete), eLpNormEssSup_count]
  simp only [ENNReal.div_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_smul]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun u ↦ ?_)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ ‖w j‖
  have hs : ⨆ i, ‖w i‖ ≤ ‖w j‖ := ciSup_le hj
  calc ‖weightedSum b z k w u‖ₑ = ENNReal.ofReal ‖weightedSum b z k w u‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (C * ‖w j‖) := ENNReal.ofReal_le_ofReal ((h u).trans (by gcongr))
    _ = ENNReal.ofReal C * ‖w j‖ₑ := by rw [ENNReal.ofReal_mul hC, ofReal_norm]
    _ ≤ _ := by gcongr; exact le_iSup (fun i ↦ ‖w i‖ₑ) j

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
  have hn0 : 0 < n := hz.card_eq ▸ dimPoly_pos d N
  have hπ : (0 : ℝ) < dimPoly d N := by exact_mod_cast dimPoly_pos d N
  have hcont (w : Fin n → ℂ) : Continuous (weightedSum b z k w) :=
    continuous_weightedSum b z k w
  set c : ℝ≥0∞ := (dimPoly d N : ℝ≥0∞)⁻¹
  have hc : c ≠ 0 := by simp [c]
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
  have hsrc (w : Fin n → ℂ) {r : ℝ} (hr : 0 < r) : eLpNorm w (ENNReal.ofReal r) μ =
      ENNReal.ofReal (((dimPoly d N : ℝ)⁻¹ * ∑ j, ‖w j‖ ^ r) ^ r⁻¹) :=
    eLpNorm_inv_smul_count (dimPoly_pos d N).ne' w hr
  have htgt (w : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :=
    eLpNorm_surface_of_continuous (hcont w) hr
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
  · rw [hT]
    exact eLpNorm_top_weightedSum_le hn0 hc hC₅.le w fun u ↦ h₅ N k h1 h2 n z hz b w u

end FeketeSphere

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FeketeSphere.WeightedInterpolation

/-!
# Fekete arrays, Marcinkiewicz–Zygmund arrays and interpolating arrays (M08)

Theorems 2.1 and 2.3 of the paper. Theorem 2.1 is proved for the arrays `𝒵(m(L))` with any degrees
`L + [εL] ≤ m(L) ≤ K(L + 1)`: in the proof of Theorem 3.3 the degrees `[(1 + ε)L]` are not enough,
because they skip some integers.

## Implementation notes

The proof follows the blueprint M08, except that the bound `π_N ≤ C π_L` mentioned there for
Theorem 2.1 is not needed: `π_L ≤ π_N` suffices for the right inequality, and the left one uses the
Plancherel–Pólya inequality at the degree `L`.

-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace FeketeSphere

variable {d : ℕ}

/-- **Theorem 2.1**, for general degrees. -/
theorem IsFeketeArray.isMZ_comp (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z)
    {ε K : ℝ} (hε : 0 < ε) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hm₁ : ∀ L : ℕ, L + ⌊ε * L⌋₊ ≤ m L) (hm₂ : ∀ L : ℕ, (m L : ℝ) ≤ K * (L + 1)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : IsMZ p (Z.comp m hm) := by
  set K' : ℝ := |K| * (1 / ε + 1) with hK'
  set δ : ℝ := 1 / (|K| + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hLm (L : ℕ) : L ≤ m L := le_trans (Nat.le_add_right _ _) (hm₁ L)
  have hmK (L : ℕ) : (m L : ℝ) ≤ |K| * (L + 1) :=
    (hm₂ L).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  -- the degree `N = m L` is at most `K' (k + 1)`, where `k = N - L`
  have hNk (L : ℕ) : (m L : ℝ) ≤ K' * ((m L - L : ℕ) + 1) := by
    have h1 : ⌊ε * L⌋₊ ≤ m L - L := by have := hm₁ L; omega
    have h2 : ε * L ≤ (m L - L : ℕ) + 1 :=
      (Nat.lt_floor_add_one (ε * L)).le.trans (by exact_mod_cast Nat.add_le_add_right h1 1)
    have h3 : (L : ℝ) ≤ 1 / ε * ((m L - L : ℕ) + 1) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hε, mul_comm]
      exact h2
    have : (1 : ℝ) ≤ (m L - L : ℕ) + 1 := by simp
    refine (hmK L).trans ?_
    rw [hK', mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K)
  have hsep (L : ℕ) : IsSepAt δ L (Z.pt (m L)) := by
    refine IsSepAt.mono_degree ?_ ((hZ (m L)).isSepAt hd)
    rw [hδ, one_div_mul_eq_div, one_mul, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    calc (m L : ℝ) + 1 ≤ |K| * (L + 1) + (L + 1) := by linarith [hmK L]
      _ = (L + 1) * (|K| + 1) := by ring
  have hrep (L : ℕ) (b : Module.Basis (Fin (Z.card (m L))) ℂ (polySpace d (m L)))
      (Q : C(Sph d, ℂ)) (hQ : Q ∈ polySpace d L) :
      ⇑Q = weightedSum b (Z.pt (m L)) (m L - L) fun j ↦ Q (Z.pt (m L) j) :=
    funext fun u ↦ eq_weightedSum (by have := hLm L; omega) b
      ((hZ (m L)).vandermonde_ne_zero b) hQ u
  refine ⟨fun L ↦ (dimPoly_mono d (hLm L)).trans (hZ (m L)).card_eq.ge, ?_⟩
  by_cases htop : p = ∞
  · obtain ⟨C, hC, h⟩ := exists_norm_weightedSum_le hd K'
    refine ⟨C, hC, fun L Q hQ ↦ ?_⟩
    rw [ite_eq_left htop]
    obtain ⟨b, -⟩ := hZ (m L)
    refine (Q.norm_le (mul_nonneg hC.le (Real.iSup_nonneg fun _ ↦ norm_nonneg _))).2 fun u ↦ ?_
    rw [congrFun (hrep L b Q hQ) u]
    exact h (m L) (m L - L) (hNk L) (Nat.sub_le _ _) _ _ (hZ (m L)) b _ u
  · have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    obtain ⟨C₁, hC₁, h₁⟩ := exists_plancherelPolya hd (zero_lt_one.trans_le hr) hδ0
    obtain ⟨C₂, _, h₂⟩ := exists_integral_rpow_weightedSum_le hd K' hr
    set C := max C₁ C₂ with hCdef
    have hC : 0 < C := lt_max_of_lt_left hC₁
    refine ⟨C, hC, fun L Q hQ ↦ ?_⟩
    rw [ite_eq_right htop]
    have hπ : (0 : ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
    have hS : 0 ≤ ∑ j, ‖Q (Z.pt (m L) j)‖ ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hI : 0 ≤ ∫ u, ‖Q u‖ ^ p.toReal ∂(surface d) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    change C⁻¹ / dimPoly d L * ∑ j, ‖Q (Z.pt (m L) j)‖ ^ p.toReal ≤ _ ∧
      _ ≤ C / dimPoly d L * ∑ j, ‖Q (Z.pt (m L) j)‖ ^ p.toReal
    constructor
    · have h := (h₁ L _ _ (hsep L) Q hQ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hπ.le) hI)
      rw [← hCdef] at h
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      field_simp
    · obtain ⟨b, -⟩ := hZ (m L)
      have h := h₂ (m L) (m L - L) (hNk L) (Nat.sub_le _ _) _ _ (hZ (m L)) b
        (fun j ↦ Q (Z.pt (m L) j))
      rw [← hrep L b Q hQ] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hS)
      exact div_le_div₀ hC.le (le_max_right _ _) hπ (by exact_mod_cast dimPoly_mono d (hLm L))

/-- **Theorem 2.1.** If `𝒵` is an array of Fekete points and `ε > 0`, then
`𝒵_ε = {𝒵([(1 + ε)L])}` is an `L^p`-Marcinkiewicz–Zygmund array for `1 ≤ p ≤ ∞`. -/
theorem theorem2_1 (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsMZ p (Z.perturb (1 + ε) (add_pos one_pos hε)) := by
  refine hZ.isMZ_comp hd hε (K := 1 + ε) _ (fun L ↦ ?_) (fun L ↦ ?_) hp
  · have h : (1 + ε) * (L : ℝ) = ε * L + L := by ring
    rw [h, Nat.floor_add_natCast (by positivity), add_comm]
  · exact (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **Theorem 2.3.** If `𝒵` is an array of Fekete points and `0 < ε < 1`, then
`𝒵_{-ε} = {𝒵([(1 - ε)L])}` is an `L^p`-interpolating array for `1 ≤ p ≤ ∞`. -/
theorem theorem2_3 (hd : 1 ≤ d) {Z : TriangularArray d} (hZ : IsFeketeArray Z) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsInterpolating p (Z.perturb (1 - ε) (sub_pos.2 hε1)) := by
  have h1ε : 0 < 1 - ε := by linarith
  set m : ℕ → ℕ := fun L ↦ ⌊(1 - ε) * L⌋₊
  have hmL (L : ℕ) : (m L : ℝ) ≤ (1 - ε) * L := Nat.floor_le (mul_nonneg h1ε.le (Nat.cast_nonneg L))
  have hLm (L : ℕ) : m L ≤ L := by
    have h : (m L : ℝ) ≤ L :=
      (hmL L).trans (mul_le_of_le_one_left (Nat.cast_nonneg L) (by linarith))
    exact_mod_cast h
  set k : ℕ → ℕ := fun L ↦ min (L - m L) (m L) with hk
  set K : ℝ := 1 / ε + 1 with hK
  have hNk (L : ℕ) : (m L : ℝ) ≤ K * ((k L : ℝ) + 1) := by
    have hε' : 0 ≤ 1 / ε := by positivity
    rcases min_choice (L - m L) (m L) with h | h
    · have e : (k L : ℝ) = L - m L := by
        simp only [hk, h, Nat.cast_sub (hLm L)]
      have h2 : ε * L ≤ (k L : ℝ) + 1 := by
        have := hmL L
        rw [e]
        linarith
      have h3 : (L : ℝ) ≤ 1 / ε * ((k L : ℝ) + 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hε, mul_comm]
        exact h2
      have : (m L : ℝ) ≤ L := by exact_mod_cast hLm L
      have : (0 : ℝ) ≤ (k L : ℝ) + 1 := by positivity
      rw [hK, add_mul, one_mul]
      linarith
    · have e : k L = m L := h
      rw [e, hK, add_mul, one_mul]
      have : 0 ≤ 1 / ε * ((m L : ℝ) + 1) := mul_nonneg hε' (by positivity)
      linarith
  -- the dimensions of the degrees `L` and `m L` are comparable
  obtain ⟨M, hM, hdim⟩ : ∃ M : ℝ, 0 < M ∧ ∀ L, (dimPoly d L : ℝ) ≤ M * dimPoly d (m L) := by
    obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_dimPoly_bounds hd
    set A : ℝ := 1 / (1 - ε) + 1 with hA
    have hA0 : 0 < A := add_pos (div_pos one_pos h1ε) one_pos
    refine ⟨c₂ * A ^ d / c₁, div_pos (mul_pos hc₂ (pow_pos hA0 d)) hc₁, fun L ↦ ?_⟩
    have h2 : (L : ℝ) + 1 ≤ A * ((m L : ℝ) + 1) := by
      have h3 : (1 - ε) * L ≤ (m L : ℝ) + 1 := (Nat.lt_floor_add_one ((1 - ε) * L)).le
      have h4 : (L : ℝ) ≤ 1 / (1 - ε) * ((m L : ℝ) + 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ h1ε, mul_comm]
        exact h3
      have : (0 : ℝ) ≤ m L := Nat.cast_nonneg _
      rw [hA, add_mul, one_mul]
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
    calc c₁ * (dimPoly d L : ℝ) ≤ c₁ * (c₂ * ((L : ℝ) + 1) ^ d) :=
          mul_le_mul_of_nonneg_left (h L).2 hc₁.le
      _ ≤ c₁ * (c₂ * (A * ((m L : ℝ) + 1)) ^ d) := by gcongr
      _ = c₂ * A ^ d * (c₁ * ((m L : ℝ) + 1) ^ d) := by rw [mul_pow]; ring
      _ ≤ c₂ * A ^ d * dimPoly d (m L) :=
          mul_le_mul_of_nonneg_left (h (m L)).1 (mul_pos hc₂ (pow_pos hA0 d)).le
  -- the interpolating polynomials
  have hQ (b : (L : ℕ) → Module.Basis (Fin (Z.card (m L))) ℂ (polySpace d (m L))) (L : ℕ)
      (v : Fin (Z.card (m L)) → ℂ) : ∃ Q ∈ polySpace d L,
      ⇑Q = weightedSum (b L) (Z.pt (m L)) (k L) v ∧ ∀ j, Q (Z.pt (m L) j) = v j := by
    obtain ⟨Q, hQmem, hQu⟩ := exists_mem_polySpace_weightedSum (b L) (Z.pt (m L)) (k L) v
    have hle : m L + k L ≤ L := by
      have := hLm L
      simp only [hk]
      omega
    refine ⟨Q, polySpace_mono hle hQmem, funext hQu, fun j ↦ ?_⟩
    rw [hQu, weightedSum_apply (b L) ((hZ (m L)).vandermonde_ne_zero (b L))]
  have hb (L : ℕ) : Nonempty (Module.Basis (Fin (Z.card (m L))) ℂ (polySpace d (m L))) :=
    let ⟨b, _⟩ := hZ (m L)
    ⟨b⟩
  let b L := (hb L).some
  refine ⟨fun L ↦ (hZ (m L)).card_eq.le.trans (dimPoly_mono d (hLm L)), fun c ⟨B, hB⟩ ↦ ?_⟩
  by_cases htop : p = ∞
  · obtain ⟨C, hC, h⟩ := exists_norm_weightedSum_le hd K
    choose Q hQmem hQu hQc using fun L ↦ hQ b L (c L)
    refine ⟨Q, hQmem, ⟨C * |B|, fun L ↦ ?_⟩, hQc⟩
    rw [ite_eq_left htop]
    refine ((Q L).norm_le (mul_nonneg hC.le (abs_nonneg B))).2 fun u ↦ ?_
    have hBL := hB L
    rw [ite_eq_left htop] at hBL
    rw [hQu L]
    refine (h (m L) (k L) (hNk L) (min_le_right _ _) _ _ (hZ (m L)) (b L) (c L) u).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun j ↦ (hBL j).trans (le_abs_self B)) (abs_nonneg B)) hC.le
  · have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    obtain ⟨C, hC, h⟩ := exists_integral_rpow_weightedSum_le hd K hr
    choose Q hQmem hQu hQc using fun L ↦ hQ b L (c L)
    refine ⟨Q, hQmem, ⟨C * M * B, fun L ↦ ?_⟩, hQc⟩
    rw [ite_eq_right htop, hQu L]
    have hBL := hB L
    rw [ite_eq_right htop] at hBL
    change 1 / (dimPoly d L : ℝ) * ∑ j : Fin (Z.card (m L)), ‖c L j‖ ^ p.toReal ≤ B at hBL
    have hπ : (0 : ℝ) < dimPoly d L := by exact_mod_cast dimPoly_pos d L
    have hπN : (0 : ℝ) < dimPoly d (m L) := by exact_mod_cast dimPoly_pos d (m L)
    have hS : 0 ≤ ∑ j, ‖c L j‖ ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    refine (h (m L) (k L) (hNk L) (min_le_right _ _) _ _ (hZ (m L)) (b L) (c L)).trans ?_
    have h2 : C / dimPoly d (m L) ≤ C * M * (1 / dimPoly d L) := by
      rw [mul_one_div, div_le_div_iff₀ hπN hπ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdim L) hC.le
    refine (mul_le_mul_of_nonneg_right h2 hS).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hBL (mul_pos hC hM).le

/-- The array `𝒵(m(L))` is uniformly separated if `𝒵` is and `m(L) ≤ K(L + 1)`. -/
theorem UniformlySeparated.comp {Z : TriangularArray d} (hZ : UniformlySeparated Z) {K : ℝ}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hm₂ : ∀ L : ℕ, (m L : ℝ) ≤ K * (L + 1)) :
    UniformlySeparated (Z.comp m hm) := by
  obtain ⟨ε, hε, h⟩ := hZ
  refine ⟨ε / (|K| + 1), by positivity, fun L j k hjk ↦ le_trans ?_ (h (m L) j k hjk)⟩
  have h1 : (m L : ℝ) + 1 ≤ (|K| + 1) * (L + 1) := by
    have h2 := (hm₂ L).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
      (by positivity : (0 : ℝ) ≤ L + 1))
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  rw [div_div]
  exact div_le_div_of_nonneg_left hε.le (by positivity) h1

end FeketeSphere

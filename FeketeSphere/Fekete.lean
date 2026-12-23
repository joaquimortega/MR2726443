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

## Implementation notes

* The determinant of the values of any `n` elements of `Π_L` is a constant multiple of `Δ`. This
  one fact gives the change of basis and the invariance by isometries.
* SIMPLIFICATION: in `IsFekete.comp_sphMap` no transported basis is built, and it is not needed that
  the constant `a` in `Δ(T x) = a Δ(x)` is different from `0`.
* The points where `Δ ≠ 0` are found among the vectors `(b_i(u))_i` of `ℂⁿ`, which span `ℂⁿ`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Module

namespace FeketeSphere

variable {d L n : ℕ}

/-- A set of Fekete points of degree `L` has `π_L` points. -/
theorem IsFekete.card_eq {z : Fin n → Sph d} (h : IsFekete L z) : n = dimPoly d L := by
  obtain ⟨b, -⟩ := h
  rw [dimPoly, finrank_eq_card_basis b, Fintype.card_fin]

/-- The value at a point of a linear combination of elements of `Π_L`. -/
private theorem coe_sum_smul_apply (c : Fin n → ℂ) (q : Fin n → polySpace d L) (u : Sph d) :
    ((∑ i, c i • q i : polySpace d L) : C(Sph d, ℂ)) u = ∑ i, c i * (q i : C(Sph d, ℂ)) u := by
  rw [Submodule.coe_sum, sum_apply]
  rfl

/-- The determinant of the values of any family of `n` elements of `Π_L` is a constant multiple
of `Δ`. -/
private theorem exists_det_eq_mul_vandermonde (b : Basis (Fin n) ℂ (polySpace d L))
    (q : Fin n → polySpace d L) : ∃ a : ℂ, ∀ x : Fin n → Sph d,
      (Matrix.of fun i j ↦ (q i : C(Sph d, ℂ)) (x j)).det = a * vandermonde b x := by
  refine ⟨(Matrix.of fun i k ↦ b.repr (q i) k).det, fun x ↦ ?_⟩
  rw [vandermonde, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_repr (q i)]
  exact coe_sum_smul_apply _ _ _

/-- There are points where `Δ` is not zero: the vectors `(b_i(u))_i`, `u ∈ 𝕊^d`, span `ℂⁿ`. -/
private theorem exists_det_ne_zero (b : Basis (Fin n) ℂ (polySpace d L)) :
    ∃ x, vandermonde b x ≠ 0 := by
  set e : Sph d → (Fin n → ℂ) := fun u i ↦ (b i : C(Sph d, ℂ)) u
  have htop : Submodule.span ℂ (range e) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set c : Fin n → ℂ := fun i ↦ φ (Pi.single i 1) with hc
    have hφc : ∀ v : Fin n → ℂ, φ v = ∑ i, v i * c i := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [hc]
    have h0 : ∑ i, c i • b i = 0 := by
      refine Subtype.ext (ContinuousMap.ext fun u ↦ ?_)
      have h1 : φ (e u) = 0 := hker (Submodule.subset_span (mem_range_self u))
      rw [hφc] at h1
      rw [coe_sum_smul_apply]
      simp only [mul_comm (c _)]
      exact h1
    have h2 : c = 0 := funext (Fintype.linearIndependent_iffₛ.1 b.linearIndependent c 0
      (h0.trans (Finset.sum_eq_zero fun i _ ↦ zero_smul ℂ (b i)).symm))
    refine hφ (LinearMap.ext fun v ↦ ?_)
    simp [hφc, h2]
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range e)
  have hn : finrank ℂ (Submodule.span ℂ (range e)) = n := by
    rw [htop, finrank_top, finrank_fin_fun]
  choose x hx using hf
  set y : Fin n → Sph d := fun j ↦ x (Fin.cast hn.symm j)
  refine ⟨y, ?_⟩
  have hcol : LinearIndependent ℂ (Matrix.of fun i j ↦ (b i : C(Sph d, ℂ)) (y j)).col := by
    have h1 : (Matrix.of fun i j ↦ (b i : C(Sph d, ℂ)) (y j)).col =
        f ∘ Fin.cast hn.symm := by
      funext j
      exact hx (Fin.cast hn.symm j)
    rw [h1]
    exact hli.comp _ (Fin.cast_injective _)
  rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hcol
  exact hcol.ne_zero

/-- For another basis, `Δ` is multiplied by a constant different from `0`. -/
theorem exists_vandermonde_eq (b b' : Basis (Fin n) ℂ (polySpace d L)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, vandermonde b' x = c * vandermonde b x := by
  obtain ⟨c, hc⟩ := exists_det_eq_mul_vandermonde b b'
  refine ⟨c, fun h0 ↦ ?_, hc⟩
  obtain ⟨x, hx⟩ := exists_det_ne_zero b'
  refine hx ?_
  rw [vandermonde, hc x, h0, zero_mul]

/-- The property of being Fekete points does not depend on the basis. -/
theorem isFekete_iff {z : Fin n → Sph d} (b : Basis (Fin n) ℂ (polySpace d L)) :
    IsFekete L z ↔ ∀ x, ‖vandermonde b x‖ ≤ ‖vandermonde b z‖ := by
  refine ⟨fun ⟨b₀, h⟩ x ↦ ?_, fun h ↦ ⟨b, h⟩⟩
  obtain ⟨c, -, hc⟩ := exists_vandermonde_eq b₀ b
  rw [hc, hc, norm_mul, norm_mul]
  gcongr
  exact h x

/-- There are points where `Δ` is not zero. -/
theorem exists_vandermonde_ne_zero (b : Basis (Fin n) ℂ (polySpace d L)) :
    ∃ x, vandermonde b x ≠ 0 := by
  exact exists_det_ne_zero b

/-- `Δ` is not zero at Fekete points. -/
theorem IsFekete.vandermonde_ne_zero {z : Fin n → Sph d} (h : IsFekete L z)
    (b : Basis (Fin n) ℂ (polySpace d L)) : vandermonde b z ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_vandermonde_ne_zero b
  intro h0
  have := (isFekete_iff b).1 h x
  rw [h0, norm_zero] at this
  exact hx (norm_le_zero_iff.1 this)

/-- Fekete points exist, for all degrees. -/
theorem exists_isFekete (d L : ℕ) : ∃ z : Fin (dimPoly d L) → Sph d, IsFekete L z := by
  have : Module.Free ℂ (polySpace d L) := Module.Free.of_divisionRing ℂ (polySpace d L)
  set b : Basis (Fin (dimPoly d L)) ℂ (polySpace d L) := finBasisOfFinrankEq ℂ (polySpace d L) rfl
  have hcont : Continuous fun x : Fin (dimPoly d L) → Sph d ↦ ‖vandermonde b x‖ :=
    (Continuous.matrix_det (continuous_matrix fun i j ↦
      (map_continuous (b i : C(Sph d, ℂ))).comp (continuous_apply j))).norm
  have := nonempty_sph d
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  exact ⟨z, b, fun x ↦ hz (mem_univ x)⟩

/-- There are arrays of Fekete points, if `d ≥ 1`. -/
theorem exists_isFeketeArray (hd : 1 ≤ d) : ∃ Z : TriangularArray d, IsFeketeArray Z := by
  choose z hz using exists_isFekete d
  have htend : Filter.Tendsto (dimPoly d) Filter.atTop Filter.atTop := by
    obtain ⟨c, C, hc, -, h⟩ := exists_dimPoly_bounds hd
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine Filter.tendsto_atTop_mono (fun L ↦ le_trans ?_ (h L).1)
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    gcongr
    calc (L : ℝ) ≤ L + 1 := by linarith
      _ ≤ (L + 1) ^ d := le_self_pow₀ (le_add_of_nonneg_left L.cast_nonneg) (by omega)
  exact ⟨⟨dimPoly d, z, htend⟩, hz⟩

/-- The image of a set of Fekete points by an isometry is a set of Fekete points. -/
theorem IsFekete.comp_sphMap {z : Fin n → Sph d} (h : IsFekete L z)
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    IsFekete L fun j ↦ sphMap T (z j) := by
  obtain ⟨b, hb⟩ := h
  choose q hq hqv using fun i ↦ exists_mem_polySpace_sphMap T (b i).property
  obtain ⟨a, ha⟩ := exists_det_eq_mul_vandermonde b fun i ↦ ⟨q i, hq i⟩
  have hT : ∀ x : Fin n → Sph d,
      vandermonde b (fun j ↦ sphMap T (x j)) = a * vandermonde b x := by
    intro x
    rw [← ha x, vandermonde]
    simp only [hqv]
  refine ⟨b, fun x ↦ ?_⟩
  have hx : (fun j ↦ sphMap T (sphMap T.symm (x j))) = x := by
    funext j
    simpa using sphMap_symm_sphMap T.symm (x j)
  have h1 := hT fun j ↦ sphMap T.symm (x j)
  rw [hx] at h1
  rw [h1, hT z, norm_mul, norm_mul]
  gcongr
  exact hb _

/-- The Lagrange function `ℓ_i(u) = Δ(z₁, …, u, …, z_n) / Δ(z₁, …, z_n)`, with `u` in the place
`i`. -/
def lagrange (b : Basis (Fin n) ℂ (polySpace d L)) (z : Fin n → Sph d) (i : Fin n) (u : Sph d) :
    ℂ :=
  vandermonde b (Function.update z i u) / vandermonde b z

/-- Replacing the point `z_i` by `u` replaces the column `i` of the matrix. -/
private theorem vandermonde_update (b : Basis (Fin n) ℂ (polySpace d L)) (z : Fin n → Sph d)
    (i : Fin n) (u : Sph d) : vandermonde b (Function.update z i u) =
      (Matrix.of fun k j ↦ (b k : C(Sph d, ℂ)) (z j)).cramer
        (fun k ↦ (b k : C(Sph d, ℂ)) u) i := by
  rw [Matrix.cramer_apply, vandermonde]
  congr 1
  ext k j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

theorem exists_mem_polySpace_lagrange (b : Basis (Fin n) ℂ (polySpace d L)) (z : Fin n → Sph d)
    (i : Fin n) : ∃ Q ∈ polySpace d L, ∀ u, Q u = lagrange b z i u := by
  set M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j ↦ (b k : C(Sph d, ℂ)) (z j) with hM
  set Q : polySpace d L := (vandermonde b z)⁻¹ • ∑ k, M.adjugate i k • b k with hQ
  refine ⟨Q, Q.property, fun u ↦ ?_⟩
  rw [lagrange, vandermonde_update, ← hM, Matrix.cramer_eq_adjugate_mulVec, div_eq_inv_mul]
  rw [hQ, Submodule.coe_smul, smul_apply, coe_sum_smul_apply, smul_eq_mul]
  rfl

theorem lagrange_apply (b : Basis (Fin n) ℂ (polySpace d L)) {z : Fin n → Sph d}
    (hz : vandermonde b z ≠ 0) (i j : Fin n) :
    lagrange b z i (z j) = if i = j then 1 else 0 := by
  rw [lagrange]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self, div_self hz]
  · rw [div_eq_zero_iff]
    left
    refine Matrix.det_zero_of_column_eq hij fun k ↦ ?_
    simp [Ne.symm hij]

/-- The Lagrange interpolation formula. -/
theorem eq_sum_lagrange (b : Basis (Fin n) ℂ (polySpace d L)) {z : Fin n → Sph d}
    (hz : vandermonde b z ≠ 0) {Q : C(Sph d, ℂ)} (hQ : Q ∈ polySpace d L) (u : Sph d) :
    Q u = ∑ j, Q (z j) * lagrange b z j u := by
  choose l hl hlv using exists_mem_polySpace_lagrange b z
  set R : polySpace d L := ⟨Q, hQ⟩ - ∑ j, Q (z j) • ⟨l j, hl j⟩ with hR
  have hRv : ∀ v, (R : C(Sph d, ℂ)) v = Q v - ∑ j, Q (z j) * lagrange b z j v := by
    intro v
    simp [hR, hlv]
  have hRz : ∀ k, (R : C(Sph d, ℂ)) (z k) = 0 := by
    intro k
    simp [hRv, lagrange_apply b hz]
  have hc : ⇑(b.repr R) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hz (funext fun k ↦ ?_)
    rw [Pi.zero_apply, ← hRz k]
    conv_rhs => rw [← b.sum_repr R]
    exact (coe_sum_smul_apply _ _ _).symm
  have hR0 : R = 0 := by
    rw [← b.sum_repr R]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [congrFun hc i]
    exact zero_smul ℂ (b i)
  have h := hRv u
  rw [hR0] at h
  exact sub_eq_zero.1 h.symm

/-- For Fekete points `|ℓ_i| ≤ 1` on the sphere. -/
theorem IsFekete.norm_lagrange_le {z : Fin n → Sph d} (h : IsFekete L z)
    (b : Basis (Fin n) ℂ (polySpace d L)) (i : Fin n) (u : Sph d) : ‖lagrange b z i u‖ ≤ 1 := by
  rw [lagrange, norm_div, div_le_one (norm_pos_iff.2 (h.vandermonde_ne_zero b))]
  exact (isFekete_iff b).1 h _

/-- The Lagrange interpolation operator at Fekete points has norm at most `π_L`. -/
theorem IsFekete.norm_sum_lagrange_le {z : Fin n → Sph d} (h : IsFekete L z)
    (b : Basis (Fin n) ℂ (polySpace d L)) (f : C(Sph d, ℂ)) (u : Sph d) :
    ‖∑ j, f (z j) * lagrange b z j u‖ ≤ dimPoly d L * ‖f‖ := by
  calc ‖∑ j, f (z j) * lagrange b z j u‖ ≤ ∑ _j : Fin n, ‖f‖ := by
        refine norm_sum_le_of_le _ fun j _ ↦ ?_
        rw [norm_mul, ← mul_one ‖f‖]
        exact mul_le_mul (f.norm_coe_le_norm _) (h.norm_lagrange_le b j u) (norm_nonneg _)
          (norm_nonneg _)
    _ = dimPoly d L * ‖f‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.card_eq]

/-- The Lagrange polynomials of a set of Fekete points. -/
theorem IsFekete.exists_lagrange {z : Fin n → Sph d} (h : IsFekete L z) :
    ∃ l : Fin n → C(Sph d, ℂ), (∀ i, l i ∈ polySpace d L) ∧
      (∀ i j, l i (z j) = if i = j then 1 else 0) ∧ (∀ i, ‖l i‖ ≤ 1) ∧
      ∀ Q ∈ polySpace d L, ∀ u, Q u = ∑ j, Q (z j) * l j u := by
  have h' := h
  obtain ⟨b, -⟩ := h'
  have hz := h.vandermonde_ne_zero b
  choose l hl hlv using exists_mem_polySpace_lagrange b z
  refine ⟨l, hl, fun i j ↦ ?_, fun i ↦ ?_, fun Q hQ u ↦ ?_⟩
  · rw [hlv, lagrange_apply b hz]
  · refine ((l i).norm_le zero_le_one).2 fun u ↦ ?_
    rw [hlv]
    exact h.norm_lagrange_le b i u
  · simp only [hlv]
    exact eq_sum_lagrange b hz hQ u

end FeketeSphere

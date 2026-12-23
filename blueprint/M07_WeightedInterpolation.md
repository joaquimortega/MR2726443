# M07 The operator `Q[v]` and inequality (2)
`p = peakPoly d ⌊k/2⌋`, degree ≤ `k`, `p(1)=1`, `0 ≤ p ≤ 1` on `[-1,1]`.
1. **In `Π_{N+k}`**: `u ↦ p(⟨u,z_j⟩)` is in `Π_k` (`exists_zonal_mem_polySpace`), `ℓ_j ∈ Π_N`, `mul_mem_polySpace`. **Interpolation**: `ℓ_j(z_i)=δ_{ij}`, `p(⟨z_j,z_j⟩)=p(1)=1`.
2. **Representation formula**: fix `u`; `R(w) = Q(w)p(⟨u,w⟩) ∈ Π_{M+k} ⊆ Π_N`; Lagrange's formula for `R` at the point `u`, `R(u)=Q(u)`.
3. **q = 1**: `|ℓ_j| ≤ 1`, so `∫|Q[v]| ≤ ∑_j|v_j|∫p(⟨u,z_j⟩)dσ(u) ≤ ∑_j|v_j| C/(⌊k/2⌋+1)^d`, and `N+1 ≤ (|K|+1)(k+1) ≤ 2(|K|+1)(⌊k/2⌋+1)`, `π_N ≤ C(N+1)^d`: the factor is at most `C'/π_N`.
4. **`exists_sum_peakPoly_le`**: `w ↦ p(⟨u,w⟩)` is in `Π_k ⊆ Π_N`; the points are separated with constant 1 (`IsFekete.isSepAt`); Plancherel–Pólya with exponent 1 at the degree `N`: the sum is at most `Cπ_N∫p(⟨u,w⟩)dσ(w) ≤ C'`, as in 3.
5. **q = ∞**: `|Q[v](u)| ≤ max|v_j| ∑_jp(⟨u,z_j⟩)`. (`le_ciSup` with `Set.finite_range`; `n = π_N ≥ 1`.)
6. **1 < q < ∞**: Riesz–Thorin, `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top` (`TauCeti/MeasureTheory/Integral/RieszThorin.lean`). Complete Lean proof from the two endpoint bounds: `ineq2` in `scratch/rv2_c.lean`. `α = Fin n` with `μ = π_N⁻¹ • count` (a finite measure with `eLpNorm v q μ = (π_N⁻¹∑|v_j|^q)^{1/q}`), `X=Y=ℂ`, `β = 𝕊^d`, `ν = σ`,
   `T v =` class of `Q[v]`, linear. `p₀=q₀=1`, `p₁=q₁=∞`, `θ = 1-1/q`. `M₀ = C₃`, `M₁ = C₅`: `eLpNorm(T v) 1 ≤ C₃ eLpNorm v 1 μ`, `eLpNorm (T v) ∞ ≤ C₅ eLpNorm v ∞ μ` (`eLpNormEssSup` on `Fin n` for a multiple of the counting measure is the maximum: all points have positive mass).
   Every function on `Fin n` is a simple function (`SimpleFunc.ofFinite`). Conclusion raised to the power `q`. For `q = 1` it is 3. (`eLpNormEssSup_ennreal_smul_measure`, `eLpNormEssSup_count` for `q=∞`.)

## Implementation notes
- The bound `∫p(⟨u,w⟩)dσ(u) ≤ C/π_N` is the public lemma `exists_integral_peakPoly_inner_le` (used by the two endpoint
  estimates and by M09.4); the pointwise bound `|Q[v](u)| ≤ ∑_j|v_j|p(⟨u,z_j⟩)` is private.
- `π_N ≤ C(m+1)^d` if `N+1 ≤ A(m+1)` is `exists_dimPoly_le_mul_pow`, also used in M08 (Theorem 2.3).
- Inequality (2) is ported from the referee's `ineq2` (`scratch/rv2_c.lean`). Riesz–Thorin is applied on `Fin n` with the
  counting measure multiplied by `π_N⁻¹`. The two `L^r` norms and the bound for `q = ∞` are private lemmas; the norms follow
  from Mathlib's `MemLp.eLpNorm_eq_integral_rpow_norm`.

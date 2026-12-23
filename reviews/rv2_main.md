# Report of referee rv2: M07–M11

Files: `WeightedInterpolation`, `FeketeArrays`, `Comparison`, `Densities`, `Equidistribution`, with `blueprint/M07..M11`. Source: the PDF.
"Lean" = proved in `scratch/rv2_*.lean` from the *statements* of the other modules (which are still `sorry`); "by hand" = checked on paper only.

## Verdicts

| Module | Verdict |
|---|---|
| M07 WeightedInterpolation | accept; two corrections in the blueprint (4, 5) |
| M08 FeketeArrays | accept; the interface lemma of finding 2 is recommended |
| M09 Comparison | accept; `hs` of `IsMZ.exists_isSupSampling` is not needed (3) |
| M10 Densities | accept after the change of finding 1 (unused `hd`) |
| M11 Equidistribution | accept |

No false statement was found, and no blocker. The order of the quantifiers is right everywhere.

## Findings

1. **`le_lowerDensity_iff`, `upperDensity_le_iff` — major (unused hypothesis in a frozen statement).** `hd : 1 ≤ d` is not used: the proofs need only `normSurface_cap_pos`, `dimPoly_pos`, `isProbabilityMeasure_normSurface` and `nonempty_sph`, and none of them has `hd`. `sorry` hides this now, but the linter will complain and `GUIDE_impl` tells the implementer to stop.
   In `le_lowerDensity_iff` also `ha : 0 ≤ a` is superfluous: if `a ≤ ε` the inequality on the right is trivial, and `a > ε` gives `a > 0`. Lean: `lower_iff` in `scratch/rv2_a.lean`, without `hd` and `ha`, and `upper_iff` in `scratch/rv2_g.lean`, without `hd`; both complete.
   *Fix*: remove `hd` from both and `ha` from `le_lowerDensity_iff`. **Keep `ha` in `upperDensity_le_iff`**: it is false for `a < 0` if `D⁺(𝒵) = 0`.
   *To be applied together with it, before the freeze*: remove `ha` from `le_lowerDensity_comp` and `le_lowerDensity_of_comp`. Once `le_lowerDensity_iff` has no `ha`, nothing uses it there: for `a ≤ 0` the left side is `0`, and the case `a = 0` must be treated apart in any case because the proof needs `ε₁ < a`. (Lean for `of_comp`: `lower_of_comp`, `scratch/rv2_f.lean`; by hand for `comp`.) In the two upper versions keep `ha`: they pass it to `upperDensity_le_iff`.

2. **`IsFekete.vandermonde_ne_zero` is missing in `Fekete.lean` — minor (interface), recommended before the freeze.** `eq_weightedSum` and `weightedSum_apply` have the hypothesis `vandermonde b z ≠ 0`. M08 and M09.3 apply them to Fekete points with an arbitrary basis `b`. M04.6 says "put this as a lemma", but the scaffold does not have it, so M08 and M09 would each prove a private copy. It follows from `isFekete_iff` and `exists_vandermonde_ne_zero` in two lines (Lean: `fek_ne`, `scratch/rv2_g.lean`).
   *Fix*: add to `Fekete.lean`
   ```lean
   theorem IsFekete.vandermonde_ne_zero {z : Fin n → Sph d} (h : IsFekete L z)
       (b : Basis (Fin n) ℂ (polySpace d L)) : vandermonde b z ≠ 0
   ```

3. **Separation in Theorem 3.2 is not needed — minor (minimality; decision for the author).**
   - *MZ.* In `IsMZ.exists_isSupSampling`, `hs` is used only to bound `∑_j |J(z_j)|^p`. The **left** MZ inequality for `J` itself gives it: `∑_j|J(z_j)|^p ≤ Cπ_L∫|J|^p ≤ Cπ_L∫J ≤ C'`, with `J(v) = p(⟨v,u⟩)`, `p = peakPoly d ⌊k/2⌋`, and `exists_integral_peakPoly_le`. For `p = ∞` it was never used. Lean: `mz_sampling` in `scratch/rv2_b.lean`, complete, without `hs`. The proof is also shorter: no `exists_peak`, no `exists_sum_kernel_le`.
   - *Interpolating.* The array is automatically separated: `exists_lagrange` and `norm_sub_le_of_mem_polySpace` give `1 ≤ 18 L C |z_j - z_k|`. Lean: `interp_sep`, same file.
   *Recommendation*: remove `hs` from `IsMZ.exists_isSupSampling`, `theorem3_2_mz` and `theorem3_2_interpolating`, use the proof above in M09.4, add `IsInterpolating.uniformlySeparated` to M09 for the second part, and say in the docstrings that the paper assumes the separation. The changes for MZ go together: with the shorter proof of M09.4, `hs` would be an unused binder in `theorem3_2_mz`.
   *Alternative*: change nothing. The present statements are the printed ones, they are true, and the present proofs are correct. This is a decision of the author, not a defect; in both cases it deserves an entry in the notebook.

4. **M07.6, the lemma for `q = ∞` — minor (blueprint).** The blueprint says that the essential supremum is the maximum but names no lemma. The natural candidate `eLpNormEssSup_smul_measure` does not apply with a scalar in `ℝ≥0∞` (it asks for `IsDomain ℝ≥0∞`). Use `eLpNormEssSup_ennreal_smul_measure`, or `eLpNorm_smul_measure_of_ne_zero` with `eLpNormEssSup_count`. Lemmas such as `eLpNorm_exponent_top` and `eLpNorm_eq_lintegral_rpow_eNorm_toReal` take an `AEStronglyMeasurable` argument in this Mathlib.

5. **M07.6, reference to "the restatements at the end of the Tau Ceti file" — minor (blueprint).** They are for the pairs `L¹→L^∞` and `L²→L²` with conjugate exponents and do not apply. *Fix*: delete the sentence and name `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top` (no σ-finiteness; `q < ∞` here).

6. **Joint continuity of the distance — minor (interface).** The Fubini arguments of M11.2 and M11.5 need that `(v,w) ↦ geoDist v w` is continuous on the product; the library has only `continuous_geoDist (u)`. It is one line (`unfold geoDist; fun_prop`, Lean: `cont_geo` in `scratch/rv2_e.lean`). *Fix*: say so in M11, or add the lemma to the scaffold.

7. **Change of degree for `IsSepAt` — minor (duplication).** "Separated at `N` with `δ` implies separated at `L` with `δ'`" is used in M08 (twice) and M09.7. *Fix*: one lemma in `Separated.lean`: `δ' * (N + 1) ≤ δ * (L + 1) → IsSepAt δ N z → IsSepAt δ' L z`.

8. **`k ≤ N` in `exists_isSupSampling_of_isFekete` — minor.** It follows from `M + k ≤ N`. *Fix*: remove it.

9. **`exists_count_le`, the hypothesis `IsSepAt δ L z` — minor.** It follows from the localized Lagrange functions, because the degree is at most `2L` (as in 3), so `δ` could be removed. In `exists_card_le` it is needed, since `M` is arbitrary there. No change is necessary.

10. **M09.7, M09.8: `L₀ ≥ 1` — minor (blueprint).** Say that `L₀ ≥ 1` is taken: for `L = 0`, `A/L = 0` in Lean and `exists_card_le` needs `1 ≤ L`. In 8 the constant is `(1+ε/4)³ ≤ 1+ε` for `ε ≤ 1`; or choose `(1+2η)^d < 1+ε/4` and use only two factors, as in `scratch/rv2_f.lean`.

11. **Linter remark for the implementers — minor.** The linter reports a hypothesis that is used only through `positivity` or `gcongr` ("not explicitly referenced"). It is not an unused hypothesis; pass it explicitly.

12. **`hd` in the theorems on arrays — no change.** For `d = 0`, `π_L ≤ 2` and `m_L → ∞`, so Fekete and interpolating arrays do not exist; `hd` could be deduced there. The convention `d ≥ 1` is harmless.

13. **M09.1, names of the library — minor (blueprint).** Of the three suggestions for the kernel only `LinearMap.ker_ne_bot_of_finrank_lt` fits (used in `card_le`). `Matrix.exists_mulVec_eq_zero_iff` is about square matrices, and I found no `LinearMap.exists_ne_zero…`. *Fix*: name only the first.

## Points of special attention

**M07.** `K ≤ 0` is harmless (`|K|`). `exists_integral_weightedSum_le` does not need `k ≤ N`. The order of the arguments of `inner` changes between `weightedSum`, `exists_zonal_mem_polySpace` and M07.2 (`real_inner_comm`). Riesz–Thorin: `p₀=q₀=1`, `p₁=q₁=∞`, `θ=1-1/q ∈ (0,1)` only for `q > 1`; `q = 1` separately, as written. **Inequality (2) is completely proved in Lean from the two endpoint bounds** (`ineq2`, `scratch/rv2_c.lean`), with `μ = π_N⁻¹ • count` and constant `(C₃^{1/q}C₅^{1-1/q})^q`, which does not depend on `N`.

**M08 (by hand).** `N+1 ≤ (|K|+1)(L+1)`, `k+1 ≥ εL`, `L+1 ≤ (1/ε+1)(k+1)`, `π_L ≤ π_N`: correct, also for `L = 0`. Right inequality: `C/π_N ≤ C/π_L`. Left: Plancherel–Pólya at the degree `L`. For 2.3 both cases of `k = min(L-N,N)` are correct, and `p = ∞` uses `n ≥ 1`. The constants of Definition 1.1 can be enlarged.

**`exists_card_le`. Lean: `card_le` in `scratch/rv2_b.lean`, complete.** `s` depends only on `C₁, C₂, δ`; no restriction on `r` (for `r ≤ 0` the first cap is empty), `n' = 0` and all `z_j` in the big cap are harmless (`⨆` over an empty type is `0`, and `f ≠ 0`), constants `≤ 0` are replaced by `max(·,1)`.

**`exists_le_count`, `exists_count_le`. Lean: `le_count` (`scratch/rv2_d.lean`), `count_le` (`scratch/rv2_f.lean`), complete.** `η` is chosen before `C`; `A`, `L₀` depend on `ε, C` (and `δ`), not on `z, u, r`. Degrees: `N = L-2k`, `M = L-k = N+k`, `ηL < k+1`, and the separation of `w` goes from `N` to `L` because `N ≤ L`; in the other one `N = L+2k`, `M = L+k`, `M+k = N`, `N ≤ (1/η+2)(k+1)`, and `w` need not be separated. The scale is `L` in all the kernels.

**M09.5. Lean: `interp_lagrange` (`scratch/rv2_d.lean`), complete.** The argument with the worst `j(L)` in each generation is correct: Definition 1.2 is applied once, to one array of data. Generations with `m_L = 0` get no data; `a(L,j)` may a priori be `∞`, hence the infimum in `ℝ≥0∞` as written. It is shorter to take the infimum of `‖f‖` and apply Nikolskii before comparing.

**`IsMZ`, `IsInterpolating`.** Checked with the coercions displayed: all the quotients are in `ℝ` (or `ℂ`), none in `ℕ`; the same for `exists_count_bounds` and `theorem3_3_sum`. `1 ≤ p`, `p ≠ ∞` gives `p.toReal ≥ 1`. For `p = ∞` the definitions are those of the paper (MZ) and the natural one (interpolating, notebook).

**Densities.** `α ≤ 0` and `L = 0` are irrelevant for `atTop`. M10.3, by hand: `α''/N → (1-τ/2)α/L` lies between `(1-τ)α/L` and `α/L` for large `L`, `α''` does not depend on `L`; upper version with `1+τ/4`, `(1-τ)(1+τ/4) < 1`. M10.4: Lean, `lower_of_comp` (`scratch/rv2_f.lean`), complete, also without `ha`; empty `ι` is excluded by `hcov`; the upper version by hand. "Large `N` comes from large `L`" is right because finitely many `L` give finitely many `N`.

**M10.5.** Coverage: Lean, `cover` for `[(1+ε)L]`, `[(1+ε)L]+1`, `0 < ε ≤ 1`, and `cover'` for `[(1-ε)L]`, for *all* integers. `m₁ = m₀+1` satisfies `isMZ_comp`: `(1+ε)L+1 ≤ (1+ε)(L+1)`. **M10.6** by hand: `α ≥ 4L₀` gives `α/L > 4 > π` for `1 ≤ L < L₀`, and there both sides are `1∓ε` and `1`. **M10.7** by hand: correct; `(1±ε)^{1/d}` uses `d ≥ 1`.

**M11.** `mul_cap_le_of_forall_cap`: Lean, `conv_lower` (`scratch/rv2_e.lean`), for every real `a`, `r`; the upper bound by hand (`a ≥ 0` follows from the hypothesis and is not needed). Annuli: `h ≤ ρ` and `h ≤ 4` for large `L`; `r-2ρ > 0`; uniform in `z` by `normSurface_cap_eq`; correct for `r ≥ π`. M11.4: take `ε` and then `α`; `α/L ≤ ρ` for large `L`; correct. M11.5: Fubini with a bounded measurable function and finite measures, dominated convergence with bound `‖f‖`; correct, and it does not need `d ≥ 1`.

**The other declarations, checked by hand, no finding.** M07.1–M07.5; M09.2 (`Lx ≤ (k+1)x/η ≤ (kx+2)/η` for `0 ≤ x ≤ 2`); M09.3 (`K < 0` is vacuous); M09.6; `lowerDensity_le_upperDensity`; `UniformlySeparated.comp`; M10.2; M11.1. 

## Faithfulness

- `theorem2_1`, `theorem2_3`: as printed, for all `1 ≤ p ≤ ∞`; `ε < 1` added in 2.3 (necessary for `[(1-ε)L] → ∞`).
- `theorem3_2_*`: as printed, with the supremum in `D⁺`. See 3 for `hs`.
- `theorem3_3`: every continuous complex function, so it contains the weak-* convergence; `theorem3_3_sum` is the last formula of the proof (p. 520).
- `corollary3_4_*`: as printed and stronger (the arrays are also uniformly separated, as Definition 3.1 requires; one array for all `p`). `ε < 1` for the second.

## For NOTEBOOK.md

- Theorem 3.2 (p. 519): the separation is superfluous for the counting densities used here. For MZ arrays the left inequality of (1) replaces it; interpolating arrays are always separated.
- p. 518: `D⁻`, `D⁺` are defined for uniformly separated arrays; the definitions here make sense for all arrays.
- p. 517: `[εL]` and `P_{[εL/2]}²`: the degree is `2[εL/2] ≤ [εL]`; correct.
- p. 520, "for any large z and L": it is "for any `z` and large `L`".
- p. 520, "`μ_L(B(z,r+α/L) \ B(z,r-α/L)) → 0` since `𝒵` is uniformly separated": it also needs `σ̃` of the annulus to tend to `0`; it is true, and M11.3 gives the proof.
- Simplification: `density_eq_one` follows at once from `exists_count_bounds`, whose proof does not use Theorems 2.1, 2.3 and 3.2 (already in the notebook, 4.2).

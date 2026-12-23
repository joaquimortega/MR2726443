# Referee rv1: foundations (Defs, M01–M06)

Scope: `Defs.lean`, `Dimension.lean`, `CapMeasure.lean`, `Separated.lean`, `Fekete.lean`, `Reimer.lean`, `JacobiSquare.lean`, `blueprint/M01..M06`; the use of `Sphere/*` by them. Source: the printed PDF (pp. 513–518, read as page images).

## Verdicts

| Module | Statements | Written proof | Verdict |
|---|---|---|---|
| M00 Defs | faithful, no junk-value problem | – | accept (F9: docstrings) |
| M01 Dimension | true | correct | accept after F1 (drop an unused hypothesis before the tag) |
| M02 CapMeasure | true | correct | accept (F5, F6: names) |
| M03 Separated | true | correct | accept |
| M04 Fekete | true | correct | accept after F2, F3 (interface and name, before the tag) |
| M05 Reimer | true | correct, every step | accept (F5, F6) |
| M06 JacobiSquare | true | main route correct; one alternative route is false | accept after F4 (text only) |

**No blocker. One major (F1), only because of the project rule on unused hypotheses; no statement is false.**

## How it was checked
- *Lean, without `sorry` in my own proofs* (`scratch/rv1_b, c, d, e, f, h2.lean`; they use other scaffold statements as black boxes where indicated):
  M01.2 without `1 ≤ d`; M01.4 (from `dimPoly_eq_sum`); M02 `exists_normSurface_cap_le_mul` (from `normSurface_real_eq`, `surface_real_univ_pos`); M03 `IsSepAt δ 0 → IsSepAt δ 1`;
  M04 `vandermonde_ne_zero` (from `exists_vandermonde_ne_zero`, `isFekete_iff`); **M05.1 complete, by the written proof, axioms propext/choice/Quot.sound only**; M05.2 from M05.1; M05.3 from M05.2; M05.4 from M05.3 and `exists_lagrange`; M05.5; the kernel bound of F4; `dimPoly_zero`; the name problem of F3. All these files elaborate.
  They can be copied by the implementers.
- *Lean, printed with types and coercions*: `dimPoly_eq`, `exists_sum_kernel_le`, `exists_norm_rpow_le_integral`, M05 (first, second and fourth), M06 (both integrals), `IsMZ`, `IsInterpolating`, `densityQuotient`, `IsSepAt`, `UniformlySeparated`, `empirical`, `perturb`, `peakPoly`, and the remaining quantitative statements of M01–M05 (`2 / d.factorial` is in `ℝ`). No division or subtraction in `ℕ` except `d + L - 1` in `choose`, which is right for `d ≥ 1`.
- *Numerically*: M05.1 on 400 random polynomials (max of LHS/(NM) = 1.000002, grid error); the binomials for `d ≤ 6, L ≤ 11`; `dim Π_L` as a matrix rank for `d ≤ 3, L ≤ 4`; `∫P_n²` for `d ≤ 5, n ≤ 200` (bounded above and below, and equal to `P_n(1)² σ(𝕊^d)/π_n` with relative error `1e-7`); `|P_n| ≤ P_n(1)`; `G ≥ 1/2` at distance `1/(72n)`; the pointwise bound of F4 for `d ≤ 6, n ≤ 300`.
- *By hand only*: the rest of M02, M03, M04 and the measure estimates of M06.

## Status after the revision `a8205b9` (made while this report was being finished)
The findings below refer to the scaffold `ca40c98`. I compared the revised files of my modules: F1, F2, F3, F4, F5, F6, F7, F8, F9 and F10 are applied, correctly. New statements in my modules, all true:
`dimPoly_zero`, `IsFekete.vandermonde_ne_zero`, `IsFekete.comp_sphMap` (renamed), `IsSepAt.mono_degree` (any sign of `δ`, `δ'`, because the denominators are positive) and `continuous_geoDist_prod`; all except `comp_sphMap` (only the name changed) are proved in `scratch/rv1_c, h2.lean`.
My Lean files were run again on the revised scaffold and pass. **Open: nothing that blocks the tag.** `scratch/` is ignored by git, so the worktrees of the implementers do not contain the proofs `rv1_*.lean`: give them the absolute path.

## Findings

**F1 (major, before the tag). `finrank_harmonicSpace (hd : 1 ≤ d)`, Dimension.lean: `hd` is not used.** The proof of M01.2 never uses it, and the statement is true for `d = 0`. An implementer must stop on it (`GUIDE_impl`), and the linter complains. Proved in Lean without `hd`.
*Fix*: `theorem finrank_harmonicSpace (d l : ℕ) : finrank ℂ (harmonicSpace d l) = finrank ℂ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℂ l)`.
*Simpler proof for M01.2*: Tau Ceti already has it. `evalSph d = MvPolynomial.sphereEval` (`MvPolynomial.algHom_ext`), so `harmonicSpace d l = LinearMap.range (harmonicSphereRestriction (Fin (d+1)) l)`, and `MvPolynomial.finrank_range_harmonicSphereRestriction` finishes
(`public import TauCeti.Analysis.MvPolynomial.Sphere`, compiled in the store). See `rv_finrank_harmonicSpace`.
The other hypotheses `1 ≤ d` and `1 ≤ L` of my files are used by the written proofs (some, as in `exists_dimPoly_bounds`, `dimPoly_eq_sum`, `pi_div_le_geoDist`, are not necessary for the truth), or are necessary (`dimPoly_eq`, `exists_normSurface_cap_le_mul`, `continuousAt_normSurface_cap`, `exists_isFeketeArray`).

**F2 (minor, before the tag). Missing public lemma `IsFekete.vandermonde_ne_zero`.** M04.6 asks for it only in a parenthesis, but `weightedSum_apply` and `eq_weightedSum` have the hypothesis `vandermonde b z ≠ 0` and M07, M08, M09 apply them to Fekete points. Without it in the scaffold, three implementers prove it.
*Fix*, in `Fekete.lean` after `exists_vandermonde_ne_zero` (or after `isFekete_iff`):
`theorem IsFekete.vandermonde_ne_zero {z : Fin n → Sph d} (h : IsFekete L z) (b : Basis (Fin n) ℂ (polySpace d L)) : vandermonde b z ≠ 0`. Five-line proof in `scratch/rv1_c.lean`.

**F3 (minor, before the tag). Name `IsFekete.sphMap`.** Inside the proof of a theorem `IsFekete.sphMap` the identifier `sphMap` means the theorem itself, not the map (tested on a small example); the statement compiles but the proof gives confusing type errors.
*Fix*: rename to `IsFekete.comp_sphMap` (also in M09.7), or tell the implementer to write `FeketeSphere.sphMap`.

**F4 (minor, blueprint M06, upper bound). The last sentence is wrong, and there is a shorter route.** "or the kernel lemma `exists_lintegral_kernel_le` … for the first one" cannot work: that lemma needs an exponent `m ≥ m₀(D)`, where its proof takes `2^{m₀} > 2D` and the doubling constant is `D ≥ 2^d`, so `m₀ ≥ d + 2`, and here the exponent is `d + 1`.
The lemma of the toolkit `AnalysisToolkit.lintegral_one_add_dist_div_rpow_le` does work, with `ρ = 1/n`, `m = d + 1`, `q = 2^d`, `B = K n^{-d}` (`exists_surface_ball_le`, no restriction on the radius): `∫ (1 + n|v-u|)^{-(d+1)} dσ(u) ≤ C n^{-d}` (Lean: `rv_kernel`).
*Fix*: replace the upper bound by the following. For `n ≥ 1`, `θ = d(u,v)`, `θ' = π - θ = d(u,-v)` (`Real.arccos_neg`), with `c` of `exists_abs_eval_cos_jacobiPoly_le`,
`P_n(cos θ)² ≤ C n^d [(1+nθ)^{-(d+1)} + (1+nθ')^{-(d+1)}]`:
 - `θ ≤ c/n` or `θ' ≤ c/n`: `P_n² ≤ P_n(1)² ≤ Cn^d` and `1+nθ ≤ 1+c` (resp. `θ'`);
 - `c/n ≤ θ ≤ π/2`: `P_n² ≤ Cn^{-1}θ^{-(d+1)}`, and `1+nθ ≤ (1+1/c)nθ`;
 - `θ ≥ π/2`, `θ' ≥ c/n`: `P_n² ≤ Cn^{-1}θ'^{-(d-1)} ≤ Cπ²n^{-1}θ'^{-(d+1)}`, as `θ' ≤ π`; then as before.

 As `|u∓v| ≤ θ, θ'`, the kernel bound at `v` and at `-v` gives `∫P_n² ≤ C`. No dyadic sums, no `n₀(d)`, no discussion of `-1/d`, no special case `d = 1`.
 If the present text is kept: the threshold `n₀` is not needed (the three regions cover the sphere for every `n ≥ 1`, also if `c/n > π/2`); the closed regions `θ ≤ c/n`, `θ' ≤ c/n` must be put in open caps of radius `2c/n`, with `exists_surface_ball_le`, because the bounds of M02 need `r ≤ 4`.

**F5 (minor, blueprint). Names that do not exist** (checked with `#check`):
 - M01.2 `LinearMap.finrank_map_eq'`: does not exist, and `finrank_map_eq` is for equivalences. Use F1, or `(Submodule.equivMapOfInjective f hf p).finrank_eq`.
 - M01.3 `Submodule.finrank_iSup…`: Mathlib has none; Tau Ceti's `finrank_iSup_eq_sum_finrank_of_iSupIndep` is in a file that is not compiled in the read-only store (`LinearAlgebra/Dimension/DirectSum`). Recommend only the induction, with `Nat.iSup_le_succ` and `Submodule.finrank_sup_add_finrank_inf_eq`.
 - M02 `totalDegree_finsetProd_le`: it is `MvPolynomial.totalDegree_finsetProd`. Better `MvPolynomial.totalDegree_aeval_le` (`TauCeti.Algebra.MvPolynomial.Degrees`), directly with `D = 1`, or `totalDegree_linearSubst_le`; both files are compiled.
 - M02 reflection: `Submodule.reflection_sub`, `(ℝ ∙ (v - w))ᗮ.reflection v = w`; `EuclideanGeometry.reflection` is the affine one.
 - M05.1 `Polynomial.eval_derivative_div_eval_of_ne_zero_of_splits`: now `Polynomial.Splits.eval_derivative_div_eval_of_ne_zero`, with `IsAlgClosed.splits`.
 - M04.2 `Submodule.exists_fun_fin…`: `Submodule.exists_fun_fin_finrank_span_eq` (exists).

 *General warning for `GUIDE_impl`*: only about 4500 of the 72000 files of Tau Ceti have an `.olean`, and the packages are read-only. After a `grep`, check that the `.olean` exists before using a lemma.

**F6 (minor, blueprint). Private vendored lemmas used without saying so.** `hasDerivAt_exp_mul_eval` (TrigPoly, M05.2) and `evalSph_map_conj` (Harmonics, M01.3 and the second route of M05.4) are private. `measurePreserving_sphereMap` and `norm_eval_le_of_norm_le_one` are correctly marked.
*Fix*: remove `private` from the four now, on the main branch, so that parallel worktrees do not edit `Sphere/*`. Alternative for the maximum principle: the public `AnalysisToolkit.norm_eval_le_of_forall_circle` (hypothesis over `w : Circle`).

**F7 (minor). M01.4 shorter.** `MvPolynomial.finrank_harmonicSubmodule_mul` for `Fin (d+2)` (`card = d+2 ≥ 3` by `d ≥ 1`) gives in one step `π_L · d! L! = (2L+d)(L+d-1)!`, which is the formula, also for `L = 0`; no sum of binomials. See `rv_dimPoly_eq`.

**F8 (minor, before the tag if adopted). `dimPoly d 0 = 1`** is used in M05.5 (`n = π_0 = 1`) and has no statement. *Fix*: add to Dimension.lean `theorem dimPoly_zero (d : ℕ) : dimPoly d 0 = 1` (no hypothesis on `d`; proof in `scratch/rv1_h2.lean` from `exists_eq_const_of_mem_polySpace_zero`), or say in M05.5 that it is `dimPoly_eq` with `L = 0`.

**F9 (minor). Docstrings in Defs.** (a) `IsInterpolating`: say that the paper does not define the case `p = ∞` and that this is the natural reading (now only in the notebook). (b) `IsMZ`, `IsInterpolating`: `1 ≤ p` is not part of the definition, the theorems assume it. (c) `TriangularArray.count`: points are counted with multiplicity; for a uniformly separated array, the only case of Definition 3.1, it is the number of points of the set.

**F10 (minor). `NOTEBOOK.md` §2**: "`A ≲ B` to denote `A ≲ CB`" is on p. **515**, not p. 513.

## Definitions against the print
- **Fekete points (p. 514)**: `|Δ| = |det(Q_i(x_j))|`, any basis. `IsFekete` says "for some basis", equivalent by `isFekete_iff`; `n = π_L` is forced by the type of the basis. Complex coefficients give the same points as a real basis. Correct.
- **1.1**: `m_L ≥ π_L`, one constant for all `L ≥ 0`, `σ` not normalized, factor `C^{±1}/π_L`; sup norm for `p = ∞`. `⨆ j` is over a nonempty finite type because `m_L ≥ π_L ≥ 1`. The `∧` is inside the `else` branch (printed term). Correct.
- **1.2**: `m_L ≤ π_L`, `sup_L` finite is `∃ B, ∀ L`. `m_L = 0` is harmless. Correct.
- **2.2**: `ε/(L+1)`, all `L ≥ 0`, `d = arccos⟨·,·⟩`. Correct.
- **3.1**: iterated `liminf`/`limsup` in `ℝ≥0∞`, `L → ∞` first; `⨅ z` is the printed minimum; `⨆ z` in `D⁺` corrects the misprint (the print has "min" in both lines). `L = 0` (`α/0 = 0`, quotient `0/0 = 0`), `α ≤ 0` and `α/L > π` do not affect the limits. The hypothesis "uniformly separated" is in the theorems. Correct.
- `surface d` is `toSphere` of Lebesgue measure, mass `(d+1)|B^{d+1}|`: the non-normalized area. `μ_L` correct.

## Extreme cases
- **`L = 0`**. M01: the formula gives 1. M03: `exists_sum_kernel_le` bounds `n` by `IsSepAt δ 0 → IsSepAt δ 1` and `1+|u-z_j| ≤ 3`; in `far_le` the condition `s ≤ 0` makes `J` empty; `exists_norm_rpow_le_integral` has constants and weight 1. M05: `N = 0`, `M ≥ 0`, both sides 0; `pi_div_two_le_of_eq_zero` is vacuous (`f` constant). `isSepAt`: one point. `n = 0` in M06: `P_0 = 1` (`Polynomial.jacobi_zero`), the integral is `σ(𝕊^d)`.
- **`d = 1`**. M01: `2L+1`. M06: exponent `d-1 = 0` at the south pole; numerically `∫P_n²` decreases from `2π` to about `4`.
- **Radii**. `r ≤ 0`: empty caps, both sides of the averaging lemmas are 0. `r > π`: whole sphere. `exists_normSurface_cap_le_mul`: `r` and `r'` without upper limit, since `exists_surface_cap_diff_le` has none. `exists_normSurface_cap_bounds`: for `2 < r ≤ 4` the comparison with `cap u 2` and with total mass 1 is right. Continuity at `r = π` holds because `σ({-u}) = 0` for `d ≥ 1`; for `d = 0` it fails.

## M05 step by step
1. `|q| ≤ M` in the closed disc; `P = q - αM`, `|α| > 1`, `M > 0`, has no zero there, so `P ≠ 0`, `P(z) ≠ 0`, all roots have `|a| > 1`, and there are at most `deg P ≤ N` of them. `2Re(z conj(z-a)) ≤ |z-a|²` is `2 - 2Re(z ā) ≤ 1 - 2Re(z ā) + |a|²`. Correct.
2. `w = zP'/P`: `|N-w|² - |w|² = N(N - 2Re w) ≥ 0`; valid also for `N = 0`. `NP - zP' = X - NαM`. Correct.
3. Choice of `α`: `|X| ≤ NM` gives `|q'| ≤ NM - |X|` (for `X = 0` any `α`); `|X| > NM` gives `q'(z) = 0`, `|X| = N|q(z)| ≤ NM`, contradiction. `N = 0`, `M = 0` treated; `M < 0` is impossible.
   *Shorter in Lean*: put `β = αM`, `|β| > M`; then `M = 0` is not a separate case, and `M + ε`, `ε → 0`, replaces the limit in `α`.
4. Signs in M05.2: `e^{-iLt}zq' = Lf - if'`, `e^{-iLt}(2Lq - zq') = Lf + if'`. Correct; equal moduli because `f`, `f'` are real.
5. M05.3 and M05.4 correct. The reflection route for `Re F` works as written (`rv_isTrig_re`).

## Use of `Sphere/*`
Hypotheses and constants are used correctly: `exists_surface_ball_bounds` (`0 < δ ≤ 2`; `c > 0`, but `C` may be 0, take a maximum), `exists_surface_cap_diff_le` (`η : ℝ≥0`, `0 < η`), `half_le_eval_zonal` (`1/(36L)` with `L = 2n`: `1/(72n)`; needs `n ≥ 1`), `exists_peak_mul_le` (`L ≥ 1`; bounds `‖QJ‖`),
`exists_abs_eval_cos_jacobiPoly_le` (`n ≥ 1`; the sign of `C` is not stated, use `|C|`), `exists_eval_one_jacobiPoly_bounds` (`n ≥ 1`), `isTrig_evalSph_rot`, `coe_rot_of_eq`, `exists_isONPair`, `integral_mul_eq_zero` (bilinear, so conjugate one factor, as M01.3 does). The exception is F4.

## Interfaces and duplicates
Statements needed by M07–M14 from these modules exist with the right form, except F2. No duplicates among my files.

## Candidates for NOTEBOOK.md
- p. 513: `π_L ≃ L^d` is for `L ≥ 1`; with `L = 0` allowed one needs `(L+1)^d`.
- p. 516: the bound `π/(2L)` is for `L ≥ 1`; for `L = 0` there is one point.
- p. 517, (3): true also for `L = 0`. SIMPLIFICATION: it follows from the sentence before it. The reproducing kernel of `Π_n` is `K_n(u,v) = (π_n/σ(𝕊^d)) P_n(⟨u,v⟩)/P_n(1)`, and `∫|K_n(·,v)|² = K_n(v,v)` gives the exact value
  `∫ P_n(⟨u,v⟩)² dσ(u) = P_n(1)² σ(𝕊^d)/π_n`, which is `≃ 1` because `P_n(1) ≃ n^{d/2}`, `π_n ≃ n^d`; no estimate of Szegő is needed (checked numerically for `d ≤ 5`, `n ≤ 200`). The kernel formula is not among the vendored statements, so F4 is the recommended route in Lean.
- p. 518: caps are defined only for `0 < R < 1`, but are used with arbitrary radius (`α/L`, "an arbitrary spherical cap").
- Alternative for (3), with the bounds of Szegő: estimate (3) by a single kernel bound with exponent `d+1` at the two poles (F4).

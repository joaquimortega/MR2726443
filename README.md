# Formalization of Marzo–Ortega-Cerdà, *Equidistribution of Fekete points on the sphere* (2010)

A Lean 4 / Mathlib formalization of

> J. Marzo, J. Ortega-Cerdà, *Equidistribution of Fekete points on the sphere*, Constr. Approx. 32 (2010), 513–521. DOI 10.1007/s00365-009-9051-5. MR2726443.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Let `Π_L` be the space of the spherical harmonics of degree at most `L` on `𝕊^d`, `d ≥ 1`, and `π_L` its dimension. The Fekete points of degree `L` are the points `z_{L,1}, …, z_{L,π_L}` that maximize the determinant `|det(Q_i(x_j))|`, where `Q_i` is a basis of `Π_L`.

**Theorem 3.3.** The measures `μ_L = π_L⁻¹ ∑_j δ_{z_{L,j}}` converge in the weak-* topology to the normalized surface measure.

| Paper | Lean (namespace `FeketeSphere`) |
|---|---|
| Dimension of `Π_L`, p. 513 | `dimPoly_eq` |
| Fekete points: existence, independence of the basis, Lagrange polynomials | `exists_isFeketeArray`, `isFekete_iff`, `IsFekete.exists_lagrange` |
| **Theorem 2.1**: the arrays `𝒵_ε` of Fekete points are `L^p`-Marcinkiewicz–Zygmund, `1 ≤ p ≤ ∞` | `theorem2_1`; for general degrees, `IsFeketeArray.isMZ_comp` |
| **Theorem 2.3**: the arrays `𝒵_{-ε}` are `L^p`-interpolating, `1 ≤ p ≤ ∞` | `theorem2_3` |
| Inequality (2), estimate (3) | `exists_integral_rpow_weightedSum_le`, `exists_integral_sq_jacobiPoly` |
| **Theorem 3.2** (J. Marzo), quoted in the paper | `theorem3_2_mz`, `theorem3_2_interpolating`, `IsInterpolating.uniformlySeparated` |
| **Theorem 3.3** | `theorem3_3`, `theorem3_3_sum`; on caps, `IsFeketeArray.tendsto_empirical_cap` |
| Densities of the Fekete arrays and of their perturbations | `IsFeketeArray.density_eq_one`, `IsFeketeArray.exists_count_bounds`, `IsFeketeArray.density_perturb` |
| **Corollary 3.4** | `corollary3_4_mz`, `corollary3_4_interpolating` |
| Fekete points of `𝕊²` (p. 520–521): `min d(z_i, z_j) ≤ κ/L`, `κ = 3.80925…`, and the uniform version in caps of radius `α/L` | `IsFekete.exists_geoDist_le`, `IsFeketeArray.exists_geoDist_le`, `kappa_bounds`, `mul_fejesTothBound_le`, `mul_fejesTothBound_le_succ`, `tendsto_mul_fejesTothBound` |

The definitions of the paper are in [`FeketeSphere/Defs.lean`](FeketeSphere/Defs.lean), which imports only Mathlib.

**No hypotheses from the literature.** These results are quoted in the paper and proved here:

| Quoted result | Lean |
|---|---|
| M. Reimer: the Fekete points are separated by `π/(2L)` | `IsFekete.pi_div_le_geoDist`, with the inequality of Bernstein and Szegő, `IsTrig.deriv_sq_add_le` |
| The Plancherel–Pólya inequality for separated points | `exists_plancherelPolya` |
| J. Marzo: the density theorem (Theorem 3.2) | `theorem3_2_mz`, `theorem3_2_interpolating`, with a different proof |
| M. Blümlinger: convergence on the caps implies weak-* convergence | `tendsto_integral_of_tendsto_cap` |
| L. Fejes Tóth: the bound for the minimal distance of `n` points of `𝕊²` | `fejesToth` |

The Riesz–Thorin theorem is in Tau Ceti. The inequality of J. Molnár is not used: a bound for the area of Voronoi cells (`IsEquilateral.le_surface_cell`) replaces it.

**Not formalized**: the comparison with elliptic Fekete points, with sections of line bundles and with the roots of unity, the theorem on complete interpolating arrays quoted on p. 515, and the numerical value of the limit of the minimal distance. No proof uses them.

## What the formalization found

The theorems are correct, with `ε < 1` for the interpolating arrays. [`NOTEBOOK.md`](NOTEBOOK.md) lists the errors and gaps, all of them repaired; the main ones:

- **Definition of `D⁺`** (1): printed with a minimum instead of a maximum.
- **Proof of Theorem 3.3** (2, 3): the degrees `[(1+ε)L]` skip some integers, so the density of the perturbed array says nothing about those generations. It is repaired by applying Theorem 2.1 also to the degrees `[(1+ε)L]+1`. The density inequalities follow only for large `L`; they are true for all `L`, with another proof.
- **Corollary 3.4** (5): the arrays with density `1 ± ε` are `𝒵([tL])` with `t^d = 1 ± ε`.
- **Theorem 3.2** does not need the hypothesis that the array is uniformly separated, and it has a short proof without concentration operators.

A corrected version of the paper is [`fixed/fekete_sphere_fixed.pdf`](fixed/fekete_sphere_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 30 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`FeketeSphereChallenge.lean`](FeketeSphereChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (9579 lines, 28 files) builds without warnings with the Mathlib standard linter set; see
[`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (dimensions of harmonic polynomials, Jacobi polynomials, Riesz–Thorin theorem), and the library `AnalysisToolkit` `v0.3.0` (private repository `joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build FeketeSphere
```

## Repository

| Path | Content |
|---|---|
| `FeketeSphere/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `FeketeSphere/Sphere/` | polynomials, caps and Jacobi polynomials, from the formalization of MR2418285 (`VENDORED.md`) |
| `FeketeSphereChallenge.lean`, `FeketeSphereSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.

# Blueprint: equidistribution of Fekete points on the sphere
Paper: J. Marzo, J. Ortega-Cerdà, Constr. Approx. 32 (2010), 513-521. The files `scratch/rv*` that some documents mention are proofs written by the referees; they are not in the repository, and the final proofs are in `FeketeSphere/`. The `.lean` files of `FeketeSphere/` are the source of the statements; the documents `Mxx_*.md` contain the proofs, in the
detail needed to formalize them. Numbers of theorems and pages are those of the printed paper. `d ≥ 1` always.

| Module | Lean file | Paper | Depends on |
|---|---|---|---|
| M00 | `Defs` | §1, Definitions 1.1, 1.2, 2.2, 3.1, Fekete points | Mathlib |
| S | `Sphere/*` | polynomials, caps, Jacobi polynomials, peak polynomials (from MR2418285, see `VENDORED.md`) | M00, AnalysisToolkit, Tau Ceti |
| M01 | `Dimension` | dim Π_L (p. 513) | S/Harmonics |
| M02 | `CapMeasure` | isometries, measure of caps | S/Annulus |
| M03 | `Separated` | Plancherel–Pólya ([7, Cor. 4.6], quoted) | S/LocalBound, M01, M02 |
| M04 | `Fekete` | Fekete points, Lagrange polynomials (p. 514, 516) | M01, M02 |
| M05 | `Reimer` | separation π/(2L) ([9], M. Riesz, quoted) | M03, M04, AnalysisToolkit |
| M06 | `JacobiSquare` | estimate (3), polynomial p (p. 517) | S/LocalBound, M02, AnalysisToolkit |
| M07 | `WeightedInterpolation` | operator Q_L, inequality (2) | M05, M06, Riesz–Thorin (Tau Ceti) |
| M08 | `FeketeArrays` | Theorems 2.1, 2.3 | M07 |
| M09 | `Comparison` | tools for Theorem 3.2 ([7, Thm 1.6], quoted) | M08, S/Peak |
| M10 | `Densities` | Theorem 3.2, density of Fekete arrays, Corollary 3.4 | M09 |
| M11 | `Equidistribution` | Theorem 3.3, Blümlinger's theorem | M10 |
| M12 | `SphereTwo/Coordinates` | spherical coordinates of 𝕊² | M02 |
| M13 | `SphereTwo/EquilateralTriangle`, `SphereTwo/Cell` | equilateral triangles, area of truncated Voronoi cells | M12 |
| M14 | `SphereTwo/MinimalDistance` | Fejes Tóth's bound, κ, the two estimates of p. 520–521 | M10, M13 |

**What is quoted in the paper and proved here**: Plancherel–Pólya, Reimer's separation, Szegő's bound for the Jacobi polynomials, Riesz–Thorin (Tau Ceti), the density theorem of Marzo (with another proof, M09),
Blümlinger's theorem, Fejes Tóth's bound. No result of the literature is a hypothesis.

**Conventions.** `σ = surface d`, `σ̃ = normSurface d`, `π_L = dimPoly d L`, `B(z,r) = cap z r`; `|u-v| = dist u v` is the chordal distance, `|u-v| ≤ d(u,v) ≤ 2|u-v|` (`dist_le_geoDist`, `geoDist_le_two_mul_dist`).
`C` is a constant that depends only on the parameters quantified before it. `[x]` is the integer part. Real integrals of continuous functions on the compact sphere always exist: `Continuous.integrable_of_compactSpace` (Tau Ceti).
Many vendored estimates are for `∫⁻`; pass to real integrals with `ofReal_integral_eq_lintegral_ofReal`.

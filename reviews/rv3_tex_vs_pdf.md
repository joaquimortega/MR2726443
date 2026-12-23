# Referee rv3, job B: `fekete2.tex` against the printed paper, mistakes of the paper, NOTEBOOK

Method: the nine pages were read as images (170 dpi; p. 516-519 also at 300 dpi) and every formula was compared with the TeX; the prose was also compared with a word diff of the PDF and the compiled TeX.
Lines are those of `literature/fekete2.tex`. **(PDF wrong)** marks places where the TeX is better than the print.

## 1. Mathematical differences between the TeX and the PDF

Only two; all the other formulas agree, including the misprints of section 4.

| # | Page | TeX line | PDF | TeX |
|---|---|---|---|---|
| M1 | 516 | 197-198 | "to prove the left-hand side inequality in (1)." | "to prove the first inequality of \eqref{def-MZ}." This label is Definition 1.1, so it prints "(1.1)". Write `the left-hand side inequality in \eqref{ineq-def-MZ}` |
| M2 | 520 | 434 | "for any large z and L" **(PDF wrong)** | "for any $z$ and $L$ big". The meaning of the TeX is right |

Same mathematics, other notation: p. 517 (l. 247) PDF `[εL]`, TeX `$[L \varepsilon]$`.

## 2. Differences of wording and order

| Page | TeX line | PDF | TeX |
|---|---|---|---|
| 513 | 41 | equidistribution of Fekete points **on** the sphere (abstract) | in the sphere |
| 514 | 81 | on the sphere **have** been the subject | has been the subject |
| 514 | 81-82 | see for instance [4], [9] or [10] (Bos et al. first) | `\cite{Reimer90}, \cite{BosLevWal08} or \cite{SloWom04}` |
| 514 | 85 | If we **set** μ_L = … | If we denote by |
| 514 | 86 | it has been known **for a long time** that | it has been known long ago that |
| 514 | 91 | In the papers [1, 2] **those** authors | the authors |
| 514 | 93-95 | from theirs, but **their techniques are** very different from ours. **They** rely | from theirs but the techniques there are very different from ours, they rely |
| 515 | 150 | a sufficiently **large** number | big |
| 515 | 169 | we will **present** some geometric/metric consequences | draw |
| 515 / 521 | 177-181 | The acknowledgement is after Corollary 3.4 and its last sentence, under the heading "Acknowledgements"; "the **institute**" | at the end of Section 1, `\textbf{Acknowledgment}`; "the Institute" |
| 516 | 191 | of degree L**. Then** Z_ε | `, then` |
| 516 | 235-236 | formula ends with a period; "**Then** sup…" | no period; "then" |
| 517 | 247 | of degree [εL] **such that** p(1)=1 | and such that |
| 517 | 291-292 | formula ends with a period; "**Then** p(1) ≃ 1" | comma; "then" |
| 518 | 322 | of degree L**. Then** the array | `, then` |
| 518 | 343 | We will **present** some geometric information | draw |
| 518 | 348 | We **first need** information | We need first |
| 519 | 376-377 | δ_{z_{L,j}}**. Then** μ_L converges | `, then` |
| 519 | 384, 393, 412 | a **large** α (three times) | a big |
| 519 | 424 | with a very **large** L, and this proves | big |

## 3. Typographical differences

**Front matter (p. 513).** Title "Equidistribution of Fekete **P**oints on the Sphere" (TeX: points). Dates: "Received: 14 August 2008 / Accepted: 3 December 2008 / Published online: 7 April 2009" (TeX l. 36: "Received August 14, 2008. Accepted December, 3 2008."). Only in the PDF: "Communicated by Edward B. Saff.", DOI 10.1007/s00365-009-9051-5, "Constr Approx (2010) 32: 513-521".
Addresses: "7491 Trondheim", "08007 Barcelona" (TeX: N-7491, 08007-Barcelona). l. 30: "Matemàtica Aplicada" (TeX: `Matem\` atica Applicada`, with a double p and a space after the accent; write `Matem\`atica Aplicada`). "well-suited" (TeX l. 39-40: well suited).

**Headings.** 1.1 "Marcinkiewicz-Zygmund **I**nequalities and **I**nterpolation"; 2 "Fekete **P**oints, MZ-arrays, Interpolating **A**rrays"; 3 "Geometric **P**roperties of Fekete **P**oints".

**Hyphens and names.** En dash in Marcinkiewicz-Zygmund, Riesz-Thorin, Plancherel-Pólya, Mittag-Leffler. p. 514 "better-suited" (l. 76). p. 516 "The right-hand side inequality" (l. 228: right hand side). p. 516 "Plancherel-**Pólya-**type" (l. 221: "Plancherel-Polya type"). p. 516 (l. 215) `circles.Thus` needs a space. "weak*-topology" (l. 87, 377, 441: weak$-*$ topology). "L^p-norm", "L^p-interpolating" with the hyphen outside the formula (l. 134, 135, 140, 149: `$L^{p}-$`). p. 517 "Sect. 7.34" (l. 281: Section 7.34).

**Punctuation.** The PDF has a comma, absent in the TeX, at:
- p. 514: "systems of points, as in [10]" (73); "Σ_j δ_{x_j}, it has" (86); "from theirs, but" (93); "i.e.," (109, also 347 and 441).
- p. 515: "is L^p-interpolating if, for all arrays" (140; TeX: "interpolating, if for all arrays"); "Roughly speaking, in order" (149); "in Z(L), we need" (150); "sequences, and" (162); "Given ε > 0, let" (186).
- p. 516: "≤ 1, and the Lagrange" (236).
- p. 517: "for a fixed z ∈ S^d," (248); "for any v ∈ S^d," (282); "p(1) ≃ 1, and" (292); "≤ 1, one has" (299).
- p. 518: "for any fixed z ∈ S^d," (305); "Given ε > 0, let L_{-ε} = [(1-ε)L], and let" (317); "→ Π_L, and" (335); "σ̃(B(z,R)), where" (346); "of the array, respectively, as" (352).
- p. 519: "array, then D⁻" (365); "On the other hand, if" (366); "array, then D⁺" (367); commas before the two density displays (385, 394); "Similarly, since" (392); "ε > 0, and we" (422); "large L, and" (424).
- p. 520: "as L → ∞, and since" (434); "separated, that means" (435); "Thus," (436); "However," (466); "radius η/L, to be found" (473); "radius α/L, we use" (474); "density condition, one gets" (480).
- p. 521: "than κ/L, but" (485); "Thus, the necessary" (506).

- At the end of a displayed formula: `R(w) = … ∈ Π_{L_ε},` p. 517 (250); `…∑|v_j|,` p. 517, last display (303); `…#(Z(L) ∩ B(z,α/L)),` p. 519 (404); `…(μ_L * χ_{B(N,r+α/L)})(z),` p. 519, last display (427).

The TeX has a comma, absent in the PDF, at: "=c_{L,j}, for" (146), "It has been proved, [7]" (158), "L^p-MZ array, for any" (192), "uniformly separated, [9, p. 199]" (210), "interpolating, for any" (324).
The PDF has a colon where the TeX has nothing, a period or a comma: "1 ≤ p < ∞:" (221), "polynomials in Π_L:" (329), "notation):" (363), "Molnár:" (474), "corollary:" (497). Semicolon in "is more delicate; we need" (228).

**Layout.** p. 518: D⁻ and D⁺ are the two aligned lines of one display (l. 353-360: two displays). p. 519: equation (4) is on one line.

**References (p. 521).** The PDF orders them by name, so three numbers change: **[4] Bos-Levenberg-Waldron, [5] Fejes Tóth, [6] Hardin-Saff**; the TeX gives [6], [4], [5]. To agree, move `\bibitem{BosLevWal08}` before `\bibitem{Toth49}`. Style "Name, I.: Title. Journal **vol**(no), pages (year)" without MR numbers. Contents:
- [4]: "Indag. Math. **19**(2), 163-176 (2008)"; TeX: "To appear in Indag. Math."
- [2]: author "Nyström, D.W."; TeX "D. W. NYSTRÖM".
- [9]: subtitle "With an Application to Tomography" in the title; TeX puts it after the publisher.
- [10]: "**Wowersley**" and "**21**(12)" **(PDF wrong)**; TeX has the right WOMERSLEY and "no. 1-2". Do not copy the print.
- [11]: "Szegö" in both (it is Szegő); the TeX repeats "American Mathematical Society".

## 4. Mistakes, misprints, gaps and imprecisions of the printed paper

### Already in NOTEBOOK.md
| Item | True? | Page |
|---|---|---|
| Head: the theorems are correct, with ε < 1 for the interpolating arrays | yes, reading D⁺ with a maximum | - |
| 1.1 D⁺ with a minimum | yes. [7] has a maximum (arXiv math/0611503v1, as extracted by a web tool) | 518, right |
| 1.2 skipped degrees | yes, and the fix is right: the increments of [(1+ε)L] are ≤ 2 for ε ≤ 1, those of [(1-ε)L] are 0 or 1 | add p. 519 |
| 1.3 "for all L" | yes; the statement for all L ≥ 1 is true with α ≥ 4L₀ | add p. 519, and (4) |
| 1.4 ε < 1 | yes | add p. 518 (Thm 2.3), p. 521 (Cor. 3.4) |
| 1.5 densities (1±ε)^d | yes (for d = 1 there is no difference) | add p. 521 |
| 2, `A ≲ CB` | yes | **wrong: it is on p. 515, not p. 513** |
| 2, Definition 1.2 for p = ∞ | yes | add p. 515 |
| 2, p(1) ≃ 1 | yes | 517, right |
| 2, Molnár | yes, both parts | 520, right |
| 3 quoted results | yes: p. 516, 517, 518-519, 520; the Riesz-Thorin theorem p. 518 | - |
| 4.1-4.6 | I agree with 4.3 (Hölder: `|Q[v]|^q ≤ (∑|v_j|^q p)(∑p)^{q-1}`), 4.5 and 4.6; 4.1, 4.2 and 4.4 are the subject of other referees, I only read them | - |
| 5 not formalized | add the monotonicity in `↗ κ` (p. 520) and [7, Theorem 1.7] (p. 515) | - |

### Missing in NOTEBOOK.md
Mathematical, worth adding:
1. **p. 521, uniform estimate.** `inf_{z_{L,i}, z_{L,j} ∈ B(z,α/L)} d(z_{L,i}, z_{L,j})` needs `i ≠ j`; as printed the infimum is 0.
2. **p. 515, quotation of [7, Theorem 1.7].** "when d > 2 and p ≠ 2" should be **d > 1**: the arXiv version of [7] (math/0611503v1) states the theorem "for d > 1". It also agrees with the preceding sentence ("In higher dimension"). I read it through a web tool, not in the journal version; confirm with [7].
3. **p. 518, first display.** In `∫_{S^d} π_L |p(⟨z, z_{L_ε,j}⟩)| dσ(z)` the point z is fixed and is also the variable of integration, and j is free. It must be `π_L ∫ |p(⟨z,w⟩)| dσ(w)`. The step is the Plancherel-Pólya inequality with exponent 1 for `w ↦ p(⟨z,w⟩)`, which is not said.
4. **p. 520, "for any large z and L"**: for any z and L large.
5. **p. 520, Molnár.** Even with radius η/(2L) the inequality is false for few caps: for 𝒩 = 1 and α = η/2 it says 1 ≤ π/√12 = 0.907. It needs at least two caps, or an error term for α/η large (I did not see [8], so I cannot say which hypothesis Molnár has). Only the limit α → ∞ is used, so κ is right. Correspondingly `η ≤ κ` holds only in the limit; for a fixed α one gets κ + ε.
6. **p. 520, annuli.** `μ_L(B(z,r+α/L)∖B(z,r-α/L)) → 0` is stated without proof. It is the packing argument: separation gives ≲ L^{d-1} points in the annulus, and π_L ≃ L^d.
7. **p. 519, change of scale.** To pass from `Z_ε` to `Z` the degree, the radius and π_L change (α/L is not α/L_ε), and D⁻(Z_ε) ≥ 1 gives (1+ε)^{-d}, not 1-ε with the same ε. "Unwind the definitions" hides this; it goes with item 1.2.

Small:
8. p. 518, Definition 3.1: "the upper and lower density, respectively" but D⁻, the lower one, is displayed first.
9. p. 518: caps are defined for 0 < R < 1, and used with radius α/L for all L ≥ 1 and for arbitrary r.
10. p. 518, proof of Theorem 2.3: `v_{L_{-ε}j}` lacks a comma. The values should be indexed by L, `c_{L,j}`: different L can have the same L_{-ε}.
11. p. 519: `μ_L(νN) dν` treats the measure μ_L as a function on SO(d+1).
12. p. 516, Theorem 2.1: "**the** set of Fekete points"; it is not unique (Theorems 2.3 and 3.3 say "a set").
13. p. 514: `μ_L = π_L^{-1} ∑ δ_{x_j}` should have z_{L,j}, as in Theorem 3.3.
14. L = 0 must be excluded in π_L ≃ L^d (513), π/(2L) (516), P_L(1) ≃ L^α and L^{-d} (517), and α/L (518).
15. p. 517: the polynomial has degree 2[εL/2], which can be [εL]-1; "degree at most [εL]" is what is needed.
16. p. 521, Corollary 3.4: ϵ and ε are mixed, and Z_{±ε} has not the meaning of Theorems 2.1 and 2.3 (notebook 1.5).
17. p. 516: Definition 2.2 is inside the proof of Theorem 2.1, and is used in Definition 3.1 and Theorem 3.2.
18. Language: "there are not arrays" (515), "slight different notation" (518), "a MZ-array" (521).
19. References: "Wowersley" → Womersley; 21(12) → 21(1-2); Szegö → Szegő.

**Not a mistake**: "Q_L from C^{π_{L_ε}} → Π_{L_{2ε}}" (p. 517). The degree is L + 2[εL] ≤ L + [2εL].

### New simplification for the notebook (§4)
**Estimate (3), p. 517, is an identity** and needs no asymptotics of Szegő:
`∫ |P_L^{(d/2,d/2-1)}(⟨u,v⟩)|² dσ(u) = P_L(1)² σ(S^d)/π_L ≃ 1`.
Proof: `K(u,v) = (π_L/σ(S^d)) P_L(⟨u,v⟩)/P_L(1)` is the reproducing kernel of Π_L, as the paper says on the same page, so `∫|K(u,v)|²dσ(u) = K(v,v) = π_L/σ(S^d)`. Checked numerically for d = 1,…,5, L = 1, 3, 10, 40 (relative error < 1e-12); for d = 2 the integral is exactly 4π.
It could shorten M06, but the reproducing property is only mentioned in the comments of the vendored files, not proved there.

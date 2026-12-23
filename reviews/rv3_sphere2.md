# Referee rv3, job A: `SphereTwo/Coordinates` (M12), `Cell` (M13), `MinimalDistance` (M14)

## Verdicts
| Module | Verdict |
|---|---|
| M12 Coordinates | accept (statements true, proof complete; minor remarks) |
| M13 Cell | accept after one change: delete the unused hypothesis `hS` of `card_mul_le` (finding 1) |
| M14 MinimalDistance | accept (statements true, proof complete; finding 2 is about coverage) |

No statement is false. No blocker. One major (finding 1), the rest minor.

How it was checked: *hand* = I redid the written proof line by line; *num* = `scratch/rv3_num1.py`, `rv3_num2.py`, `rv3_num3.py`; *Lean* = `scratch/rv3_names.lean`, which elaborates without errors.
The three files themselves were read, not rebuilt; `rv3_names.lean` imports their existing oleans.

## Findings

1. **`IsEquilateral.card_mul_le` - major (unused hypothesis, must go before the freeze).** `hS : MeasurableSet S` is not needed: the cells are open and disjoint, and monotonicity of a measure needs no measurability of the larger set. An implementer would get an unused-variable warning on a frozen statement.
   *Lean*: `rv3_card` in `scratch/rv3_names.lean` proves the statement without `hS` from `le_surface_cell` (the only unproved lemma of the project that it invokes). **Fix**: delete `(hS : MeasurableSet S)`. The proof there can be copied. The uses in M14.2 (`S = univ`) and M14.7 (`S = cap …`) only get simpler.

2. **`L arccos(…) ↗ κ`, p. 520 - minor (coverage).** The arrow of the paper also says that the sequence is increasing. Lean has `≤ κ` and the limit, which is all that is used. It is true (*num*: strictly increasing for 1 ≤ L < 3000, and at 10⁴, 10⁵, 10⁶).
   **Fix**: either say in NOTEBOOK §5 that the monotonicity is not formalized, or add
   `theorem mul_fejesTothBound_le_succ {L : ℕ} (hL : 1 ≤ L) : L * fejesTothBound ((L+1)^2) ≤ (L+1 : ℕ) * fejesTothBound ((L+2)^2)`.
   Proof: `L²δ_L² = 2π · L²/(L²+2L-1) · (h(δ_L)/δ_L²)⁻¹`. The factor `L²/(L²+2L-1)` increases for L ≥ 1. `h(δ)/δ²` increases in δ, since `h(0)=0` and `h'(δ)/δ = 3 tan(δ/2)/(δ(4cos²(δ/2)-1)^{1/2})` increases, and `δ_L` decreases.

3. **M14.4, M14.5, M14.7 - minor (interface).** All three use `(√3/4)δ² ≤ 3A - π`, proved inside 4 for `δ = δ_n` only, while 7 needs it for `δ = (κ+ε)/L`. **Fix**: state it once, in `Cell.lean` or as a private lemma: `theorem IsEquilateral.sq_le (h : IsEquilateral δ A R) : √3/4 * δ^2 ≤ 3*A - Real.pi`.
   *num*: minimum of the quotient over 4000 values of δ in (0, 2π/3) is 1.0000001, reached as δ → 0.

4. **M14.5 - minor (simplification).** L'Hôpital is not needed. From `cos δ = cos A/(1-cos A)` one has `1-cos δ = (1-2cos A)/(1-cos A)`. With `A = π/3+E/3`, `(1-2cos A)/E → 1/√3` (derivative of `cos` at π/3) and `1-cos A → 1/2`, so `(1-cos δ_n)/E → 2/√3`; and `(1-cos δ)/δ² → 1/2`. Hence `δ_n²/E → 4/√3`.

5. **M13.4 - minor (detail for a literal implementer).** The passage from `lintegral_surface_two` to real integrals of slices is not written. **Suggested helper** (private in `Cell.lean`, or in `Coordinates.lean`): if `s` is measurable, `ρ : ℝ → ℝ` is measurable with values in `[0, π]`, and `sphPt φ θ ∈ s` for all `φ ∈ (-π, π)`, `θ ∈ (0, ρ φ)`, then `∫ φ in -π..π, (1 - cos (ρ φ)) ≤ (surface 2).real s`. Use it with `ρ φ = θ_w(φ)` on `S_w` and `ρ φ = R` elsewhere.
   For the sum, use the periodic functions `f_w = 1_{cos(φ-φ_w) > cos ψ_w}`: `∑_w f_w ≤ 1` pointwise, `∫_{-π}^{π} f_w = ∫_{φ_w-π}^{φ_w+π} f_w = 2ψ_w`. Then no discussion of intervals that cross ±π is needed. "For almost every φ" can be "for every φ".

6. **M13.2 - minor (simplification).** The case distinction `a_i = 0` is not needed. `exists_isONPair` gives a unit vector `t_i` for every pair of points, also equal or antipodal ones, and the inequality `cos²R - ½sin²R < cos a cos b + c sin a sin b` for `0 ≤ a < R`, `0 ≤ b ≤ R`, `c ≥ -1/2` holds with `a = 0` or `b = 0`. *Lean*: last `example` of `rv3_names.lean`.

7. **Docstring of `integral_segment_le` - minor.** It speaks of `h`, the variable is `t` (`h` is the hypothesis). **Fix**: "a point at distance `2t`, for `δ/2 ≤ t < R`", "`t = δ/2`", "`cos ψ = tan t / tan R`".

8. **`IsFekete.exists_geoDist_le` - remark, no change needed.** p. 520 prints `≤ κ/L`, as in Lean; p. 521 says "smaller than κ/L". The strict inequality is also true (`(L+1)²-2 > L²` for L ≥ 1).

9. **`mul_fejesTothBound_le` - remark.** `hL` is not necessary for the truth (for L = 0 the left side is 0), but the natural proof uses it. Keep it.

## Points asked for

- **`integral_segment_le`.** True, hypotheses right. `htR` is needed: without it `t` may be replaced by `t+π`, with the same tangent, and `ht` says nothing. The monotonicity argument is correct: `T = tan R cos ψ`, `ψ ↦ cos(ψx)/cos ψ` increases for |x| ≤ 1, `ψ ≤ A/2`, and the extreme value is `2 arcsin(1/2) = π/3`.
  Sign of the right side: `π/(3A) - cos R ≥ 0`, positive on the whole range (*num*: minimum 2.9e-8, as δ → 0). *num*: 200 × 60 values of (δ, t), smallest value of (right - left)/(2ψ) is -1.5e-15, that is, rounding; equality at t = δ/2 up to 5e-15.
- **`le_surface_cell`.** True. Hand: `d(v,w) ≥ 2R` gives no restriction; antipodal points are in this case, because R < π/2; `W` empty reduces to `cos R ≤ π/(3A)`; the sets `S_w` are disjoint by `not_three` applied at `u = sphPt φ R`, where `d(u,v) = R` and the other two distances are < R.
  *num*: equality for the tetrahedron, octahedron and icosahedron (A = 2π/3, π/2, 2π/5; area 4π/n; differences below 2e-8, from the discretization); W empty, antipodal point, d(v,w) = 2R; 1500 random separated sets with δ in (0.05, 2.09) and longitudes in (-π, π): no violation, smallest relative margin 0.028, never two sets `S_w` at the same longitude.
- **`not_three`.** True; `≤ R` for one point and `< R` for the other two is the right form. *num*: 200000 near-extremal triples, no violation, sup of (minimal distance - δ) = -1.5e-5.
- **`fejesToth`.** n = 3: ω = π/2, cot = 0, bound 2π/3 (*Lean*: `fejesTothBound 3 = 2π/3`). n = 4: arccos(-1/3). *num*: optimized configurations for n = 3,…,9, 12 never exceed the bound; equality for n = 3, 4, 6, 12. `hn` is necessary: for n = 2 the junk values give 2π/3, and two antipodal points are a counterexample.
- **Junk values.** `fejesTothAngle n ∈ (π/6, π/2]` for n ≥ 3, so `sin ω ≠ 0`; the argument of arccos is in [-1/2, 1). In `integral_segment_le`, `cos φ > 0` on the interval. The division `n/(n-2)` is in ℝ.
- **`mul_fejesTothBound_le`.** L = 1: 1.91063 ≤ 3.80925. *num*: true for L < 3000 and 10⁴, 10⁵, 10⁶.
- **`kappa_bounds`.** κ = 3.8092512274…, so the lower margin is 1.2e-6. `pi_gt_d6`, `pi_lt_d6` and `3.4641016 < √12 < 3.4641017` are enough: κ² ∈ (14.5103915, 14.5103966), needed (14.5103856, 14.5104617).
- **M14.7.** The order of choices is right: ε, then ε₁, then α ≥ α₀(ε₁) from `le_lowerDensity_iff`, then L → ∞ uniformly in z. The final inequality `(1-ε₁)(1+ε/κ)² ≤ (1+(κ+ε)/α)²` is correct and false for the chosen α (*num*: ε = 1, 0.1, 0.01, L = 10³…10⁶). For L < L₁ the cap has radius ≥ 4 > π and is the sphere.
- **Coordinates.** `lintegral_surface_two` tested with x², x²y², z⁴, e^z (agreement to 1e-13). `surface_two_real_cap` is right at r = 0 and r = π.
- **Library names** cited in M12-M14 exist: `Measure.measurePreserving_homeomorphUnitSphereProd`, `lintegral_comp_polarCoord_symm`, `lintegral_eq_lintegral_toSphere_lintegral_Ioi` (Tau Ceti), `Function.Periodic.intervalIntegral_add_eq`, `Real.pi_gt_d6`, `Real.pi_lt_d6`, `exists_isONPair` (public), `measurePreserving_sphMap`, `exists_sphMap_eq`, `normSurface_cap_eq`.
  The elided name `volume_preserving_…` of M12 can be `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` or `PiLp.volume_preserving_toLp`, and `volume_preserving_piFinSuccAbove` separates one coordinate.

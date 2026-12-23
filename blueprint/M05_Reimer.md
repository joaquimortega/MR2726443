# M05 Separation of Fekete points
1. **`norm_eval_derivative_add_le`.** `N ≥ 0`, `|q| ≤ M` on the unit circle, so also on the closed disc (`norm_eval_le_of_norm_le_one` in `Sphere/TrigPoly.lean`). Let `|α| > 1` and suppose first `M > 0`. `P = q - αM` has no zeros in the closed disc, since `|q| ≤ M < |α|M`.
   On `|z| = 1`: `zP'(z)/P(z) = ∑_a z/(z-a)`, sum over the roots with multiplicity (`Polynomial.Splits.eval_derivative_div_eval_of_ne_zero`, `IsAlgClosed.splits`), and `Re z/(z-a) ≤ 1/2` for `|a| > 1 = |z|`
   (`2Re(z conj(z-a)) ≤ |z-a|²` is `1 ≤ |a|²`). So `Re(zP'/P) ≤ N/2`, which is `|zP'| ≤ |N P - zP'|`. As `P' = q'`, `|q'(z)| ≤ |X - NαM|`, `X = N q(z) - zq'(z)`. By continuity this holds for `|α| ≥ 1`.
   If `|X| ≤ NM`, choose `|α| = 1` with `αNM` in the direction of `X`: `|q'(z)| ≤ NM - |X|`. If `|X| > NM` and `N ≥ 1`, choose `α = X/(NM)`, `|α| > 1`: `q'(z) = 0`, so `|X| = N|q(z)| ≤ NM`, impossible. `N = 0`: `q` is constant.
   `M = 0`: `q = 0` (or apply the case `M+η`, `η → 0`, which avoids the separate case).
2. **Bernstein–Szegő.** `f(t) = e^{-iLt}q(e^{it})`, `N = 2L`. With `z = e^{it}`: `f'(t) = -iLf(t) + ie^{-iLt}zq'(z)`, so `e^{-iLt}zq'(z) = Lf(t) - if'(t)` and `e^{-iLt}(2Lq(z) - zq'(z)) = Lf(t) + if'(t)`. As `f` is real, both have
   modulus `(L²f²+f'²)^{1/2}`, and 1 gives `2(L²f²+f'²)^{1/2} ≤ 2LM`. (`hasDerivAt_exp_mul_eval` in `TrigPoly.lean`; `|q| ≤ M` on the circle because every `z` is `e^{it}`.) `deriv f` is the real derivative; its cast to ℂ is the derivative of `t ↦ (f t : ℂ)` (`HasDerivAt.ofReal_comp`, `HasDerivAt.real_of_complex` or `Complex.reCLM`).
3. **`pi_div_two_le_of_eq_zero`.** For `0<c<1` let `g(s) = arcsin(c f(s))`. `|cf| < 1`, so `g' = cf'/(1-c²f²)^{1/2}` and `|f'| ≤ L(1-f²)^{1/2} ≤ L(1-c²f²)^{1/2}`; hence `|g'| ≤ L`, `arcsin c = |g(0)-g(t)| ≤ Lt`. Let `c → 1`.
4. **Reimer.** `ℓ = ℓ_i` with `|ℓ| ≤ 1`, `ℓ(z_i) = 1`, `ℓ(z_j) = 0` (`IsFekete.exists_lagrange`). Take the great circle through `z_i, z_j`: `exists_isONPair` gives `b` with `z_j = cos θ z_i + sin θ b`, `θ = d(z_i,z_j)`; `rot h θ z_i = z_j` (`coe_rot_of_eq`).
   `F(t) = ℓ(rot h t z_i)` is a trigonometric polynomial of degree ≤ `L` (`isTrig_evalSph_rot`), and so is `f = Re F`: the conjugate of `e^{-iLt}q(e^{it})` is `e^{-iLt}q*(e^{it})`, `q* = ` the reflected polynomial `z^{2L}conj q(1/conj z)`
   (`Polynomial.reflect (2*L) (q.map (starRingEnd ℂ))`); alternatively `Re ℓ ∈ Π_L` (conjugate the coefficients of the polynomial). `f(0)=1`, `|f| ≤ 1`, `f(θ)=0`; by 3, `π/2 ≤ Lθ`.
5. `isSepAt`: `L ≥ 1`: `π/(2L) ≥ 1/(L+1)`; `L = 0`: `n = π_0 = 1` (`dimPoly_zero`), there are no pairs. `uniformlySeparated` with `ε = 1`.

## Implementation notes

* The inequality for algebraic polynomials is proved with `β = αM`, `‖β‖ > M`, and `M + ε`,
  `ε → 0`, so the case `M = 0` is not separate and no continuity in `α` at `|α| = 1` is used.
* The maximum principle and the derivative of `e^{-iLt} q(e^{it})` are
  `norm_eval_le_of_norm_le_one` and `hasDerivAt_exp_mul_eval` of `Sphere/TrigPoly.lean`.
* `Re f` is shown to be a trigonometric polynomial by the reflected polynomial (private lemma
  `isTrig_re`).

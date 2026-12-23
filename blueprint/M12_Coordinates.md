# M12 Spherical coordinates
`sphPt φ θ = (sin θ cos φ, sin θ sin φ, cos θ)`. Inner product: `cos(φ-φ')`. Distance to the pole: `arccos(cos θ) = θ`. `exists_sphPt_eq`: `u=(x,y,h)`, `θ = arccos h`, `sin θ = (x²+y²)^{1/2}`, `φ = Complex.arg(x+iy)`.
**`lintegral_surface_two`.** Let `F(x) = g(x/|x|)1_{0<|x|<1}` on `ℝ³`. By polar coordinates (`Measure.toSphere`, Mathlib `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`, or Tau Ceti `lintegral_eq_lintegral_toSphere_lintegral_Ioi`) `∫F = ∫g dσ · ∫_0^1R²dR = (1/3)∫g dσ`.
On the other hand `ℝ³ ≅ ℝ²×ℝ` (`EuclideanSpace` with its volume-preserving equivalence to `Fin 3 → ℝ`, `MeasureTheory.volume_preserving_…`), `x=(s cos φ, s sin φ, h)`: with `polarCoord` in `(x₀,x₁)` (`lintegral_comp_polarCoord_symm`) `∫F = ∫_{φ∈(-π,π)}∫_{s>0}∫_h F s dh ds dφ`; with `polarCoord` in the plane `(h,s)`, `h = R cos θ`,
`s = R sin θ`, `θ∈(-π,π)`, `s>0 ↔ θ∈(0,π)`: `= ∫_φ∫_{θ∈(0,π)}∫_{R∈(0,1)} g(sphPt φ θ) R sin θ · R dR dθ dφ = (1/3)∫_φ∫_θ g(sphPt φ θ) sin θ`. The points with `s = 0` are a null set. All functions are measurable and nonnegative, so Tonelli applies.
**Areas.** `g=1`: `2π·∫_0^π sin θ = 4π`. Cap: by `normSurface_cap_eq` (or `measurePreserving_sphMap`) `z` is the pole; `g = ` indicator of `θ<r`: `2π(1-cos r)`.

## Implementation notes
- The integral over `ℝ³` in spherical coordinates is a separate private lemma (`lintegral_eq_lintegral_sphPt`), for any measurable `F ≥ 0`: `∫F = ∫_φ∫_θ(∫_{R>0}R²F(R·sphPt φ θ)dR) sin θ`.
  `lintegral_surface_two` applies it to `F` and compares with polar coordinates.
- The common factor `∫_0^1R²dR` is cancelled without being evaluated (the document writes it as `1/3`).
- `g` is extended to `ℝ³` with `Function.extend`.
- `lintegral_Ioo_sin` is public because `SphereTwo/Cell` uses it.

- `continuous_sphPt` was not used and is removed.

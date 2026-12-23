# Vendored files

The files `FeketeSphere/Sphere/*.lean` were taken from the project `EquivalentNorms`, the formalization of J. Marzo and J. Ortega-Cerdà,
*Equivalent norms for polynomials on the sphere* (Int. Math. Res. Not. 2008; MR2418285), repository `joaquimortega/MR2418285`, Apache-2.0,
by the same author. The namespace `ENS` was renamed to `FeketeSphere`, the declarations that are not used here were removed, and some
private lemmas were made public. Imports, docstrings and a few names of arguments were adapted, and `Harmonics` uses the definition of `harmonicSpace` of this project and one more lemma of Tau Ceti.

| File here | File there |
|---|---|
| `Doubling`, `Geodesic`, `TrigPoly`, `SpherePoly`, `Jacobi`, `Jacobi/Basic`, `Jacobi/Sonin`, `Peak`, `Surface`, `Harmonics` | the same name |
| `Annulus` | `Slicing` (only the measure of thin annuli) |
| `LocalBound` | `Regularization` (only the pointwise bounds with a decaying kernel) |

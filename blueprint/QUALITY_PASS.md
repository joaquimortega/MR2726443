# Quality pass (Tau Ceti filters)

Final pass (23 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: three agents on disjoint groups of modules (M01–M05, M06–M11, M12–M14), and a last pass over the whole project and the vendored files.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `FeketeSphere/`.
* The 30 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in FeketeSphere` (14 linters): 0 errors in 505 declarations, plus 394 automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py FeketeSphere`: 0 numerals or variables of doubtful type. `NatBinders` on the 30 theorems: the only variables in `ℕ` are dimensions, degrees, numbers of points and indices.
* `scripts/check_statements.py scaffold-reviewed .`: the main theorems are the reviewed ones. In five statements (`theorem2_1`, `theorem2_3`, `exists_integral_sq_jacobiPoly`, `exists_integral_peakPoly_le`, `exists_sum_peakPoly_le`) only the notation changed: a proof term instead of `by linarith`,
  `u.val` instead of a coercion. Three auxiliary statements changed: `mul_cap_le_of_forall_cap` and `cap_le_mul_of_forall_cap` hold for finite measures, and `exists_count_le` does not say `η < 1`, which was not used. Unused auxiliary lemmas were removed.
* `lake comparator` accepts the 30 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the integrability of continuous functions on the sphere and `arccos (-1/2)` (Tau Ceti), the reflected polynomial on the circle (AnalysisToolkit), norms of vectors of the sphere, `L^r` norms as integrals, monotonicity of counting,
  the instance of probability measure (Mathlib). `exact?` was tried on about 30 statements, with three timeouts. It searches only the imported modules; the rest of Tau Ceti and the toolkit was searched by name, not for every statement, so other duplicates cannot be excluded.
  `one_sub_cos_eq` is in Tau Ceti in a module that is not compiled in the shared store: our short proof stays.
- **Q2, project duplicates.** One lemma each for: the derivative of the excess of an equilateral triangle (`hasDerivAt_triangleExcess`), three unit vectors with small inner products, the properties of `peakPoly`, the bound `π_m ≤ C L^d` (`exists_dimPoly_le_mul_pow`), the limit of `[tL]/L`,
  two lemmas on trigonometric polynomials (used from `Sphere/TrigPoly`), the chordal diameter. Two steps of `Sphere/TrigPoly` (vendored) are still repeated in `Reimer`.
- **Q3, hypotheses and imports.** Some hypotheses of auxiliary lemmas were dropped or weakened; unused `open`s and imports were removed. Whether each hypothesis can be weakened was not tested systematically. `mul_fejesTothBound_le` and `mul_fejesTothBound_le_succ` keep `1 ≤ L`: for `L = 0` there is
  one point and the angle `ω_L` is not defined, so the statement would only be about junk values.
- **Q4, proofs.** Long proofs were divided into lemmas that state a step of the blueprint. The longest declarations are now `exists_geoDist_le_of_large` (85 lines) and `exists_card_le` (83), each a single argument.
- **Q5, names and docstrings.** Missing docstrings were added; the module docstrings say what is proved, how, and where it is in the paper. Equilateral triangles are in their own file.
- **Q6, blueprint.** Implementation notes in the documents, with the differences between the final proofs and the plan.
- **Vendored files.** 19 declarations that are not used here were removed. In the whole project the only unused declaration that is not a main result is `IsFekete.norm_sum_lagrange_le`, which is stated in the paper.

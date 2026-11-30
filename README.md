# The additive Hall–Ho conjecture and deterministic limits for polynomial zeros

Paper: *The additive Hall–Ho conjecture and deterministic limits for polynomial zeros* ([doi:10.5281/zenodo.24700018](https://doi.org/10.5281/zenodo.24700018)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs of the paper's main results: Theorems 1 and 2 and the characteristic law of §5. Every preparation of a probability measure singular to all boundary harmonic measures has the same weak limits under macroscopic differentiation and fixed-time complex heat flow. For compact input with globally Lipschitz Cauchy transform the heat limit is the characteristic push-forward conjectured by Hall and Ho. The uniform law on a circle determines its heat law exactly at time zero and from the return time on.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. To replay the proofs in the Lean kernel after the build, run `lake env leanchecker -v ZeroEvolution`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

All declarations are in the namespace `ZeroEvolution`. `macDerivative k P` is the divided derivative D_k P = P^(k)/k! of the paper.

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| §1, zero measures, preparations, divided derivative, heat operator | `zeroMeasure`, `Prepares`, `macDerivative`, `heat` | `ZeroEvolution/Measures.lean`, `ZeroEvolution/Heat.lean` |
| Theorem 1, hypothesis (singular to boundary harmonic measure) | `IsHarmonicMeasure`, `SingularToHarmonicMeasure` | `ZeroEvolution/HarmonicMeasure.lean` |
| Theorem 1, differentiation at a fraction 0 < t < 1 | `deterministic_derivative_law` | `ZeroEvolution/EvolutionTheorems.lean` |
| Theorem 1, sublinear order | `Prepares.sublinear_derivative_limit` | `ZeroEvolution/EvolutionTheorems.lean` |
| Theorem 1, limiting fraction one | `derivative_terminal` | `ZeroEvolution/Measures.lean` |
| Theorem 1, heat flow at each fixed complex time | `deterministic_heat_law` | `ZeroEvolution/EvolutionTheorems.lean` |
| Theorem 1, heat flow at time zero | `heat_zero_limit` | `ZeroEvolution/Heat.lean` |
| Theorem 1, heat barrier at τ = −h and rotation | `heat_riesz_law_at_rotation`, `rotated_heat_riesz_law` | `ZeroEvolution/EvolutionTheorems.lean` |
| Theorem 1, support bounds for compact input (§4) | `compact_derivative_law`, `compact_heat_law` | `ZeroEvolution/EvolutionTheorems.lean` |
| §3, existence of harmonic measure | `exists_harmonicMeasure` | `ZeroEvolution/ContactHarmonicExistence.lean` |
| §3, atoms and area density satisfy the hypothesis | `IsHarmonicMeasure.singleton`, `IsHarmonicMeasure.mutuallySingular_volume`, `density_add_atomic_singularToHarmonicMeasure` | `ZeroEvolution/HarmonicMeasure.lean`, `ZeroEvolution/HarmonicGreenDensity.lean` |
| §5, characteristic law (additive Hall–Ho conjecture) | `hallHo_characteristic_law` | `ZeroEvolution/HallHoTheorem.lean` |
| Theorem 2, the return root y* in (1, e) | `circle_return_time`, `circle_return_lt_exp` | `ZeroEvolution/ReturnTime.lean` |
| Theorem 2, two differentiation limits at each fraction | `circle_derivative_nonuniqueness` | `ZeroEvolution/CircleWitness.lean` |
| Theorem 2, two heat limits below the return time | `circle_subcritical_heat` | `ZeroEvolution/CircleHeatSubcritical.lean` |
| Theorem 2, determination iff τ = 0 or \|τ\| ≥ y*R² | `circle_heat_determined_iff` | `ZeroEvolution/CircleClassification.lean` |
| Theorem 2, ordinary potential and semicircle from \|τ\| = eR² | `circle_heat_ordinary_output` | `ZeroEvolution/CircleClassification.lean` |

The circle example in §6 of the paper uses the phase e^{2πi√2}. The Lean witnesses in `CircleWitness.lean` use a degree-dependent root of unity instead (`gridPhase`). The theorems are existence statements and do not depend on this choice.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.

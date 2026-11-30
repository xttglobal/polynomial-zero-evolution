# Verification record

Checked on 30 November 2026 with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, starting from a checkout with no project build files.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `fe8809e48a3cf4c1b44dee6c59163aa2a08f366f29194770de3eea4c247bd704`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (4181 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 26 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'ZeroEvolution.zeroMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.Prepares' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.macDerivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.heat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.IsHarmonicMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.SingularToHarmonicMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.deterministic_derivative_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.Prepares.sublinear_derivative_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.derivative_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.deterministic_heat_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.heat_zero_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.heat_riesz_law_at_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.rotated_heat_riesz_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.compact_derivative_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.compact_heat_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.exists_harmonicMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.IsHarmonicMeasure.singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.IsHarmonicMeasure.mutuallySingular_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.density_add_atomic_singularToHarmonicMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.hallHo_characteristic_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.circle_return_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.circle_return_lt_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.circle_derivative_nonuniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.circle_subcritical_heat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.circle_heat_determined_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZeroEvolution.circle_heat_ordinary_output' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v ZeroEvolution` replayed all 230 project modules in the Lean kernel, exit code 0.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.

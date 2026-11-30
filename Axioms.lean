/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution

/-! Axiom report for the declarations behind the paper's main results.
Run with `lake env lean Axioms.lean` after `lake build`. -/

-- Definitions used in the statements (§1 and the hypothesis of Theorem 1).
#print axioms ZeroEvolution.zeroMeasure
#print axioms ZeroEvolution.Prepares
#print axioms ZeroEvolution.macDerivative
#print axioms ZeroEvolution.heat
#print axioms ZeroEvolution.IsHarmonicMeasure
#print axioms ZeroEvolution.SingularToHarmonicMeasure

-- Theorem 1, differentiation.
#print axioms ZeroEvolution.deterministic_derivative_law
#print axioms ZeroEvolution.Prepares.sublinear_derivative_limit
#print axioms ZeroEvolution.derivative_terminal

-- Theorem 1, heat flow.
#print axioms ZeroEvolution.deterministic_heat_law
#print axioms ZeroEvolution.heat_zero_limit
#print axioms ZeroEvolution.heat_riesz_law_at_rotation
#print axioms ZeroEvolution.rotated_heat_riesz_law

-- Theorem 1, compact input (support bounds, §4).
#print axioms ZeroEvolution.compact_derivative_law
#print axioms ZeroEvolution.compact_heat_law

-- §3, the harmonic-measure hypothesis.
#print axioms ZeroEvolution.exists_harmonicMeasure
#print axioms ZeroEvolution.IsHarmonicMeasure.singleton
#print axioms ZeroEvolution.IsHarmonicMeasure.mutuallySingular_volume
#print axioms ZeroEvolution.density_add_atomic_singularToHarmonicMeasure

-- §5, the characteristic law (additive Hall–Ho conjecture).
#print axioms ZeroEvolution.hallHo_characteristic_law

-- Theorem 2, the uniform law on a circle.
#print axioms ZeroEvolution.circle_return_time
#print axioms ZeroEvolution.circle_return_lt_exp
#print axioms ZeroEvolution.circle_derivative_nonuniqueness
#print axioms ZeroEvolution.circle_subcritical_heat
#print axioms ZeroEvolution.circle_heat_determined_iff
#print axioms ZeroEvolution.circle_heat_ordinary_output

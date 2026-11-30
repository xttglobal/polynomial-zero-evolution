/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
noncomputable section
open scoped NNReal
namespace ZeroEvolution

def characteristic (m : ℂ → ℂ) (τ p : ℂ) : ℂ := p - τ * m p

private theorem perturb_bound {L : ℝ≥0} {m : ℂ → ℂ} (hm : LipschitzWith L m) (τ p q : ℂ) :
    ‖τ * m p - τ * m q‖ ≤ (‖τ‖ * L) * ‖p-q‖ := by
  rw [← mul_sub, norm_mul, mul_assoc]
  simpa [dist_eq_norm] using mul_le_mul_of_nonneg_left (hm.dist_le_mul p q) (norm_nonneg τ)

/-- Two-sided metric bounds for the Hall–Ho transport map. -/
theorem characteristic_dist {L : ℝ≥0} {m : ℂ → ℂ} (hm : LipschitzWith L m) (τ p q : ℂ) :
    (1 - ‖τ‖*L) * dist p q ≤ dist (characteristic m τ p) (characteristic m τ q) ∧
    dist (characteristic m τ p) (characteristic m τ q) ≤ (1 + ‖τ‖*L) * dist p q := by
  simp only [dist_eq_norm, characteristic, sub_sub_sub_comm p _ q]
  have h := perturb_bound hm τ p q
  constructor
  · linarith [norm_sub_norm_le (p-q) (τ*m p-τ*m q)]
  · linarith [norm_sub_le (p-q) (τ*m p-τ*m q)]

/-- Existence and uniqueness of the input label, in the full complex short-time disk. -/
theorem characteristic_bijective {L : ℝ≥0} {m : ℂ → ℂ} (hm : LipschitzWith L m) {τ : ℂ}
    (hτ : ‖τ‖ * L < 1) : Function.Bijective (characteristic m τ) := by
  constructor
  · intro p q he
    have h := (characteristic_dist hm τ p q).1
    rw [he, dist_self] at h
    by_contra hne
    exact (mul_pos (sub_pos.mpr hτ) (dist_pos.mpr hne)).not_ge h
  · intro w
    let f := fun p => w + τ * m p
    have hf : ContractingWith (‖τ‖₊ * L) f := by
      refine ⟨hτ, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
      simpa [f, dist_eq_norm] using perturb_bound hm τ p q
    exact ⟨hf.fixedPoint f, by
      have h := hf.fixedPoint_isFixedPt.eq
      change w + τ * m (hf.fixedPoint f) = hf.fixedPoint f at h
      unfold characteristic
      linear_combination -h⟩

/-- The two-dimensional trace identity in the density change of variables in §5. -/
theorem characteristic_trace (H : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) :
    (H * (1 + h • (!![1, 0; 0, -1] * H)).adjugate).trace = H.trace := by
  simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct]
  ring

end ZeroEvolution

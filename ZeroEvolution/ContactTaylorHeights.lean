/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferAtom
import ZeroEvolution.ContactFloor
import ZeroEvolution.ContactRecovery

noncomputable section
open Set MeasureTheory Filter Real Metric
open scoped Topology NNReal
namespace ZeroEvolution

theorem canonical_shift_upperSemicontinuous (μ : FiniteMeasure ℂ) (a : ℝ) :
    UpperSemicontinuous (fun z => canonicalPotential μ z+(a:EReal)) := fun z =>
  UpperSemicontinuousAt.add' (canonicalPotential_upperSemicontinuous μ z) upperSemicontinuousAt_const
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))

theorem canonical_shift_le_max {μ u v : FiniteMeasure ℂ} {c a b : ℝ}
    (h : ∀ᵐ z : ℂ, normalizedPotential μ z+c ≤ max (normalizedPotential u z+a) (normalizedPotential v z+b))
    (z : ℂ) : canonicalPotential μ z+(c:EReal) ≤
      max (canonicalPotential u z+(a:EReal)) (canonicalPotential v z+(b:EReal)) := by
  have husc := (canonical_shift_upperSemicontinuous u (a-c)).sup (canonical_shift_upperSemicontinuous v (b-c))
  have hle := canonicalPotential_le_of_usc_majorant (μ := μ) husc (by
    filter_upwards [h,canonicalPotential_ae u,canonicalPotential_ae v] with y hy hu hv
    rw [le_max_iff] at hy ⊢
    simp only [hu,hv,← EReal.coe_add,EReal.coe_le_coe_iff]
    rcases hy with hy|hy
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)) z
  change _ ≤ max _ _ at hle
  rw [le_max_iff] at hle ⊢
  rcases hle with h'|h'
  · exact Or.inl (by simpa only [add_assoc,← EReal.coe_add,sub_add_cancel] using add_le_add_left h' (c:EReal))
  · exact Or.inr (by simpa only [add_assoc,← EReal.coe_add,sub_add_cancel] using add_le_add_left h' (c:EReal))

/-- Dividing out the exact Taylor zero factor identifies the high and
divided-tail measures and their shifted canonical potentials off the pole. -/
theorem canonical_high_eq_tail {v τ : FiniteMeasure ℂ} {b g : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (hH : ∀ᵐ z : ℂ, exp (normalizedPotential v z+b) = ‖z‖^(t:ℝ)*exp (normalizedPotential τ z+g)) :
    ∀ z ≠ (0:ℂ), canonicalPotential v z+(b:EReal) =
      (canonicalPotential τ z+(g:EReal))+(((t:ℝ)*log ‖z‖:ℝ):EReal) := by
  have hsum : ∀ᵐ z : ℂ, normalizedPotential (τ+t • point 0) z = normalizedPotential τ z+(t:ℝ)*log ‖z‖ := by
    filter_upwards [normalizedPotential_add_ae τ (t • point 0)] with z hz
    rw [hz]
    congr 1
    simp [normalizedPotential,point,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,NNReal.smul_def]
  have hlogs : ∀ᵐ z : ℂ, normalizedPotential v z+b = normalizedPotential τ z+g+(t:ℝ)*log ‖z‖ := by
    filter_upwards [hH,(Set.countable_singleton (0:ℂ)).ae_notMem (volume : Measure ℂ)] with z hz hn
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr (show z ≠ 0 from hn)
    rw [Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_eq_exp] at hz
    linarith
  have heq : v = τ+t • point 0 := by
    apply measure_eq_of_normalizedPotential_ae (c := g-b)
    filter_upwards [hlogs,hsum] with z hz hs
    rw [hs]; linarith
  obtain ⟨z,hz,hs⟩ := (hlogs.and hsum).exists
  rw [heq,hs] at hz
  have hbg : b=g := by linarith
  intro y hy
  rw [heq,hbg,canonicalPotential_add,canonicalPotential_smul_positive _ _ ht,canonicalPotential_point_value,if_neg hy]
  simp [← EReal.coe_mul,add_right_comm]

end ZeroEvolution

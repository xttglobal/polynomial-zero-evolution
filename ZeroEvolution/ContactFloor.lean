/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactMinimum
import ZeroEvolution.ContactCenterValue

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology NNReal
namespace ZeroEvolution

theorem normalizedPotential_add_ae (μ ν : FiniteMeasure ℂ) :
    ∀ᵐ z : ℂ, normalizedPotential (μ+ν) z = normalizedPotential μ z+normalizedPotential ν z := by
  filter_upwards [canonicalPotential_ae μ,canonicalPotential_ae ν,canonicalPotential_ae (μ+ν)]
    with z hu hv hs
  rw [canonicalPotential_add,hu,hv,← EReal.coe_add,EReal.coe_eq_coe_iff] at hs
  exact hs.symm

private theorem single_pole_height (w z : ℂ) (t : ℝ≥0) :
    normalizedPotential (t • point w) z = (t:ℝ)*(log ‖z-w‖-log (max 1 ‖w‖)) := by
  simp [normalizedPotential,point,FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def]

/-- Saturation fixes the entire minimum, including both independent constants
from compactness. The common maximum is represented by its finite phase-selected
zero measure, so equality of measures determines the harmonic remainder directly. -/
theorem contact_floor_from_saturation {low high m : FiniteMeasure ℂ} {a b c : ℝ} (w : ℂ) (t : ℝ≥0)
    (hcharge : low+high = m + t • point w)
    (hmax : ∀ᵐ z : ℂ, max (normalizedPotential low z+a) (normalizedPotential high z+b) =
      normalizedPotential m z+c) {z : ℂ} (hz : z ≠ w) :
    min (canonicalPotential low z+(a:EReal)) (canonicalPotential high z+(b:EReal)) =
      (((t:ℝ)*(log ‖z-w‖-log (max 1 ‖w‖)) + a+b-c : ℝ) : EReal) := by
  let H (y : ℂ) := (t:ℝ)*(log ‖y-w‖-log (max 1 ‖w‖))+a+b-c
  apply canonical_shifted_minimum_at (H := H) z
  · dsimp [H]
    fun_prop (disch := exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  filter_upwards [hmax, normalizedPotential_add_ae low high, normalizedPotential_add_ae m (t • point w)]
    with y hm hsum hs
  rw [hcharge,hs,single_pole_height] at hsum
  dsimp [H]
  rcases le_total (normalizedPotential low y+a) (normalizedPotential high y+b) with e|e
  · rw [max_eq_right e] at hm
    rw [min_eq_left e]; linarith
  · rw [max_eq_left e] at hm
    rw [min_eq_right e]; linarith

end ZeroEvolution

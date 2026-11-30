/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.DiskCircleAverages
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set Metric MeasureTheory Real
namespace ZeroEvolution

private theorem radial_linear_integral {a b : ℝ} (h : a ≤ b) (M : ℝ) :
    (∫ r in Ioc a b, (2*π*r)*M) = π*(b^2-a^2)*M := by
  rw [← intervalIntegral.integral_of_le h]
  simp_rw [show ∀ r : ℝ, (2*π*r)*M = (2*π*M)*r by intro r; ring]
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring

private theorem radial_linear_integrable (a b M : ℝ) :
    IntegrableOn (fun r : ℝ => (2*π*r)*M) (Ioc a b) :=
  (((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_compact
    (isCompact_Icc (a := a) (b := b))).mono_set Ioc_subset_Icc_self

/-- Uniform bounds for the circle means control the disk integral.
The lower bound may be imposed just on an annulus. -/
theorem disk_integral_between_means {F : ℂ → ℝ} (hf : Measurable F) (x : ℂ) {R B u l s : ℝ}
    (hR : 0 < R) (hs : 0 ≤ s) (hsR : s ≤ R)
    (hb : ∀ z ∈ closedBall x R, ‖F z‖ ≤ B)
    (hn : ∀ r ∈ Ioc 0 R, 0 ≤ circleAverage F x r)
    (hu : ∀ r ∈ Ioc 0 R, circleAverage F x r ≤ u)
    (hl : ∀ r ∈ Ioc s R, l ≤ circleAverage F x r) :
    π*(R^2-s^2)*l ≤ ∫ y in closedBall x R, F y ∧
      (∫ y in closedBall x R, F y) ≤ π*R^2*u := by
  obtain ⟨hi,hi'⟩ := closedBall_circleAverages F hf x hR hb
  rw [hi']
  have hsub := Ioc_subset_Ioc hs (le_refl R)
  constructor
  · rw [← radial_linear_integral hsR l]
    apply (setIntegral_mono_on (radial_linear_integrable s R l) (hi.mono_set hsub)
      measurableSet_Ioc (fun r hr => mul_le_mul_of_nonneg_left (hl r hr)
        (mul_nonneg two_pi_pos.le (hs.trans hr.1.le)))).trans
    apply setIntegral_mono_set hi _ hsub.eventuallyLE
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      mul_nonneg (mul_nonneg two_pi_pos.le hr.1.le) (hn r hr)
  · calc
      _ ≤ ∫ r in Ioc 0 R, (2*π*r)*u :=
        setIntegral_mono_on hi (radial_linear_integrable 0 R u) measurableSet_Ioc
          (fun r hr => mul_le_mul_of_nonneg_left (hu r hr) (mul_nonneg two_pi_pos.le hr.1.le))
      _ = _ := by simp [radial_linear_integral hR.le u]

/-- A submean bound with monotone circular means gives pointwise control
by the disk average on any disk where the function is bounded. -/
theorem disk_integral_submean {F : ℂ → ℝ} (hf : Measurable F) (x : ℂ) {R B : ℝ}
    (hR : 0 < R) (hb : ∀ z ∈ closedBall x R, ‖F z‖ ≤ B)
    (hl : ∀ r ∈ Ioc 0 R, F x ≤ circleAverage F x r) :
    π*R^2*F x ≤ ∫ y in closedBall x R, F y := by
  obtain ⟨hi,hi'⟩ := closedBall_circleAverages F hf x hR hb
  rw [hi',← sub_zero (R^2),← zero_pow (by decide : 2 ≠ 0),← radial_linear_integral hR.le]
  simpa only [zero_pow (by decide : 2 ≠ 0)] using setIntegral_mono_on (radial_linear_integrable 0 R _) hi measurableSet_Ioc
    fun r hr => mul_le_mul_of_nonneg_left (hl r hr) (mul_nonneg two_pi_pos.le hr.1.le)

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPhase
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open MeasureTheory Filter Metric Real Set
open scoped Topology ENNReal
namespace ZeroEvolution

/-- A sequence of scalar phases realizes the two-field maximum at logarithmic
scale on every fixed disk. The phases are selected on disks of radius
the fourth root of the scale, so even their total error is sublinear. -/
theorem exists_phases_local_log_max {A B : ℕ → ℂ → ℂ}
    (hA : ∀ n, Measurable (A n)) (hB : ∀ n, Measurable (B n))
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    ∃ θ : ℕ → ℝ, (∀ n, θ n ∈ Ioc 0 (2*π)) ∧ ∀ R : ℝ,
      (∀ᶠ n in atTop, IntegrableOn (fun z =>
        |log ‖A n z + B n z * circleMap 0 1 (θ n)‖ - log (max ‖A n z‖ ‖B n z‖)|) (closedBall (0:ℂ) R)) ∧
      Tendsto (fun n => (∫ z in closedBall (0:ℂ) R,
        |log ‖A n z + B n z * circleMap 0 1 (θ n)‖ -
          log (max ‖A n z‖ ‖B n z‖)|) / (d n : ℝ)) atTop (𝓝 0) := by
  let r (n : ℕ) := √(√(d n : ℝ))
  let S (n : ℕ) := closedBall (0:ℂ) (r n)
  haveI (n : ℕ) : IsFiniteMeasure ((volume : Measure ℂ).restrict (S n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  choose θ hθ hi he using fun n => exists_phase_log_max (hA n) (hB n) (volume.restrict (S n))
  refine ⟨θ,hθ, fun R => ?_⟩
  let G (n : ℕ) (z : ℂ) := |log ‖A n z + B n z * circleMap 0 1 (θ n)‖ - log (max ‖A n z‖ ‖B n z‖)|
  have hn : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hn)
  have hx (n : ℕ) : (volume.restrict (S n)).real univ = √(d n : ℝ)*π := by
    rw [measureReal_restrict_apply_univ, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (sqrt_nonneg _), ENNReal.coe_toReal, Real.sq_sqrt (sqrt_nonneg _)]
    rfl
  constructor
  · filter_upwards [hr.eventually_ge_atTop R] with n hn
    exact (hi n).mono_measure (Measure.restrict_mono_set _ (closedBall_subset_closedBall hn))
  change Tendsto (fun n => (∫ z in closedBall (0:ℂ) R, G n z) / (d n : ℝ)) _ _
  apply squeeze_zero' (g := fun n => (2*log 2*π) / √(d n : ℝ))
    (.of_forall (fun n => div_nonneg (integral_nonneg fun z => abs_nonneg _) (Nat.cast_nonneg _))) _
    ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop _)
  filter_upwards [hr.eventually_ge_atTop R, hn.eventually_gt_atTop 0] with n hR hd'
  have hmono := setIntegral_mono_set (hi n) (ae_of_all _ fun z => abs_nonneg _)
    (ae_of_all _ fun z hz => closedBall_subset_closedBall hR hz)
  have hu : (∫ z in closedBall (0:ℂ) R, G n z) ≤ (2*log 2)*(√(d n : ℝ)*π) :=
    hmono.trans ((he n).trans_eq (by rw [hx]))
  calc
    _ ≤ ((2*log 2)*(√(d n : ℝ)*π)) / (d n : ℝ) := div_le_div_of_nonneg_right hu hd'.le
    _ = _ := by
      have hs := sq_sqrt hd'.le
      field_simp [hd'.ne', (sqrt_pos_of_pos hd').ne']
      nlinarith

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicircleExterior
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Topology

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology
namespace ZeroEvolution


theorem heatMode_measurable (h s : ℝ) : Measurable (heatMode h s) := by
  unfold heatMode
  split
  · apply measurable_const.mul
    have hm : Measurable (fun p : ℂ × ℝ => Real.log ‖p.1-(p.2:ℂ)‖) := by fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · exact measurable_const

private theorem heatMode_analytic_slice (h s : ℝ) {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => heatMode h s ((u:ℂ)+(y:ℂ)*I)) x := by
  unfold heatMode
  split
  · rename_i hd
    apply analyticAt_const.mul
    let f := semicircleComplexLog (h*s) hd
    have hadd (u : ℝ) : ((u:ℂ)+(y:ℂ)*I).im ≠ 0 := by simpa using hy
    have he : (fun u : ℝ => semicirclePotential (h*s) hd ((u:ℂ)+(y:ℂ)*I)) =
        fun u : ℝ => (f ((u:ℂ)+(y:ℂ)*I)).re := by
      funext u
      exact (semicircleComplexLog_re hd (hadd u)).symm
    rw [he]
    apply AnalyticAt.re_ofReal (f := fun z => f (z+(y:ℂ)*I))
    have hh : DifferentiableOn ℂ f {w | w.im ≠ 0} :=
      fun _ hw => (semicircleComplexLog_hasDerivAt hd hw).differentiableAt.differentiableWithinAt
    have ha := hh.analyticAt ((isOpen_ne.preimage Complex.continuous_im).mem_nhds (hadd x))
    exact ha.comp (f := fun z : ℂ => z+(y:ℂ)*I) (x := (x:ℂ)) (analyticAt_id.add analyticAt_const)
  · exact analyticAt_const

theorem heatMode_log_slope {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s)
    {ι : Type*} {l : Filter ι} {w : ι → ℂ} (hw : Tendsto (fun n => ‖w n‖) l atTop) :
    Tendsto (fun n => heatMode h s (w n)/Real.log ‖w n‖) l (𝓝 s) := by
  rcases eq_or_lt_of_le hs with e|hs'
  · subst s
    simpa [heatMode] using (tendsto_const_nhds (f := l) (x := (0:ℝ)))
  · have hd := mul_pos hh hs'
    have hl := Real.tendsto_log_atTop.comp hw
    have H := (semicirclePotential_far_field hd hw).div_atTop hl
    have H' := (H.add_const 1).const_mul s
    simp only [zero_add, mul_one] at H'
    apply H'.congr'
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    change 0 < Real.log ‖w n‖ at hn
    simp only [heatMode,dif_pos hd,Function.comp_apply]
    field_simp [hn.ne'] <;> ring

theorem heatMode_ne_ae {h s t : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≠ t) :
    ∀ᵐ z : ℂ, heatMode h s z ≠ heatMode h t z := by
  let Z (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I
  have hslice (y : ℝ) (hy : y ≠ 0) : ∀ᵐ x, heatMode h s (Z x y) ≠ heatMode h t (Z x y) := by
    have H := AnalyticOnNhd.eqOn_or_eventually_ne_of_preconnected
      (U := (univ : Set ℝ)) (fun x _ => heatMode_analytic_slice h s hy x)
      (fun x _ => heatMode_analytic_slice h t hy x) isPreconnected_univ
    rcases H with he|he
    · have hfar : Tendsto (fun x : ℝ => ‖Z x y‖) atTop atTop := by
        apply tendsto_atTop_mono (f := id) _ tendsto_id
        intro x
        simpa [Z] using Complex.re_le_norm (Z x y)
      have ht' := heatMode_log_slope hh ht hfar
      exact (hst (tendsto_nhds_unique_of_eventuallyEq (heatMode_log_slope hh hs hfar) ht'
        (.of_forall fun x => congrArg (· /Real.log ‖Z x y‖) (he (mem_univ x))))).elim
    · have hAE := ae_restrict_le_codiscreteWithin (μ := (volume:Measure ℝ)) MeasurableSet.univ he
      rw [Measure.restrict_univ] at hAE
      exact hAE
  have hm : MeasurableSet {p : ℝ × ℝ | heatMode h s (Z p.1 p.2) ≠ heatMode h t (Z p.1 p.2)} :=
    (measurableSet_eq_fun ((heatMode_measurable _ _).comp (by unfold Z; fun_prop))
      ((heatMode_measurable _ _).comp (by unfold Z; fun_prop))).compl
  have hp := (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr ((volume.ae_ne 0).mono hslice))
  have hu := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually hp
  simpa [Z] using hu

end ZeroEvolution

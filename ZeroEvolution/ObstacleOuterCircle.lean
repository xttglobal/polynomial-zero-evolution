/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessCircleCoefficients
import ZeroEvolution.CircleWitness
import ZeroEvolution.FinitePotentialValue

noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology
namespace ZeroEvolution

/-- A surrounding circle adds any required mass and leaves the normalized
potential and restriction on a given compact obstacle unchanged. -/
theorem exists_outer_circle_charge {K : Set ℂ} (hK : IsCompact K) :
    ∃ γ : FiniteMeasure ℂ, γ.mass=1 ∧ (γ:Measure ℂ).restrict K=0 ∧ ∀ w ∈ K, canonicalPotential γ w=0 := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let R := max 1 B + 1
  have hR : 1 ≤ R := by dsimp only [R]; linarith [le_max_left 1 B]
  have hr : 0 < R := zero_lt_one.trans_le hR
  let γ := angular (R:ℂ)
  have hs : ∀ᵐ x ∂(γ:Measure ℂ), ‖x‖=R := by
    rw [show (γ:Measure ℂ) = ((angular (R:ℂ)):Measure ℂ) from rfl,angular,FiniteMeasure.toMeasure_map]
    exact (ae_map_iff (continuous_const.mul continuous_unitAt).aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)).mpr (.of_forall fun x => by
        simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr])
  have hw (w : ℂ) (hw : w ∈ K) : ‖w‖ < R := (hB w hw).trans_lt (by dsimp only [R]; linarith [le_max_right 1 B])
  have hμ : γ.mass=1 := (baseline_prepares hr).mass_eq_one
  have hreal : (γ:Measure ℂ).real univ=1 := by change (γ.mass:ℝ)=1; exact_mod_cast hμ
  refine ⟨γ,hμ,Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr (hs.mono fun w h wK => (hw w wK).ne h)),?_⟩
  intro w wK
  let S := sphere (0:ℂ) R
  have hS : ∀ᵐ x ∂(γ:Measure ℂ), x ∈ S := by simpa [S,mem_sphere] using hs
  have hne (x : ℂ) (hx : x ∈ S) : w-x ≠ 0 := by
    intro e
    exact (hw w wK).ne (by rw [sub_eq_zero.mp e]; simpa [S,mem_sphere] using hx)
  have hc : ContinuousOn (fun x : ℂ => log ‖w-x‖) S :=
    (continuous_const.sub continuous_id).norm.continuousOn.log fun x hx => norm_ne_zero_iff.mpr (hne x hx)
  have hi : Integrable (fun x : ℂ => log ‖w-x‖) (γ:Measure ℂ) := by
    simpa only [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hS] using hc.integrableOn_compact (μ := (γ:Measure ℂ)) (show IsCompact S from isCompact_sphere ..)
  have off : (fun x : ℂ => log (max 1 ‖x‖)) =ᵐ[(γ:Measure ℂ)] fun _ => log R :=
    hs.mono fun x hx => by simp only [hx,max_eq_right hR]
  have hi' := (integrable_const (μ := (γ:Measure ℂ)) (log R)).congr off.symm
  rw [canonicalPotential_of_integrable γ w (hs.mono fun x hx e => (hw w wK).ne (e ▸ hx)) (hi.sub hi')]
  unfold normalizedPotential
  rw [integral_sub hi hi',integral_congr_ae off,integral_const,hreal,one_smul]
  have he : (∫ x, log ‖w-x‖ ∂(γ:Measure ℂ))=log R := by
    change (∫ x, log ‖w-x‖ ∂(angular (R:ℂ):Measure ℂ))=_
    rw [angular,FiniteMeasure.toMeasure_map,integral_map (show AEMeasurable (fun t => (R:ℂ)*unitAt t) _ from (continuous_const.mul continuous_unitAt).aemeasurable)
      (show AEStronglyMeasurable (fun x : ℂ => log ‖w-x‖) _ from (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable)]
    change (∫ t in Ioc (0:ℝ) 1, log ‖w-(R:ℂ)*unitAt t‖)=_
    have hu (t : ℝ) : (R:ℂ)*unitAt t = circleMap 0 R ((2*π)*t) := by simp [unitAt,circleMap]
    have hz := circleAverage_log_norm_sub_const_of_mem_closedBall
      (R := R) (c := (0:ℂ)) (a := w) (by simpa [mem_closedBall,abs_of_pos hr] using (hw w wK).le)
    rw [← hz,← intervalIntegral.integral_of_le zero_le_one,circleAverage_def]
    simp_rw [hu,norm_sub_rev w]
    simpa only [mul_zero,mul_one] using intervalIntegral.integral_comp_mul_left
      (fun t => log ‖circleMap 0 R t-w‖) (a := 0) (b := 1) two_pi_pos.ne'
  simp [he]

end ZeroEvolution

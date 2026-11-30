/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactSweepExhaustion
import ZeroEvolution.HarmonicAreaGreen
import ZeroEvolution.ContactContinuity

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology ENNReal
namespace ZeroEvolution

/-- A continuous logarithmic potential of a compactly supported charge is a
harmonic moment test throughout the complement of its carrier. -/
theorem compact_charge_harmonic_test {η : FiniteMeasure ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ᵐ b ∂(η:Measure ℂ), b ∈ K) {U : ℂ → ℝ} (hc : Continuous U)
    (he : ∀ z, canonicalPotential η z = (U z:EReal)) :
    Continuous (ordinaryLogPotential η) ∧ ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ Kᶜ →
      circleAverage (ordinaryLogPotential η) c r = ordinaryLogPotential η c := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hbound := hs.mono (fun x hx => hR x hx)
  have hx (z : ℂ) : canonicalPotential η z ≠ ⊥ := he z ▸ EReal.coe_ne_bot _
  have hU : normalizedPotential η = U := funext fun z => EReal.coe_eq_coe_iff.mp
    ((finite_potential_value η z (hx z)).2.symm.trans (he z))
  let A := ∫ b, log (max 1 ‖b‖) ∂(η:Measure ℂ)
  have hfun : ordinaryLogPotential η = normalizedPotential η + fun _ => A :=
    funext fun z => ordinaryLogPotential_of_finite η hbound (hx z)
  rw [hfun]
  refine ⟨(hU ▸ hc).add continuous_const,?_⟩
  intro c r hr hB
  rw [circleAverage_add (circleAverage_normalizedPotential η c hr).1 continuous_const.continuousOn.circleIntegrable',
    circleAverage_const,Pi.add_apply,(circleAverage_normalizedPotential η c hr).2]
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with b hb
  have hn : r ≤ ‖c-b‖ := le_of_lt (lt_of_not_ge fun h => hB (by simpa [mem_closedBall,dist_eq_norm'] using h) hb)
  simp [meanKernel,normalizedPotential,max_eq_right hn,Real.log_div (hr.trans_le hn).ne' (lt_max_of_lt_left zero_lt_one).ne']

/-- A compact obstacle carrying a probability with continuous potential
captures a fixed pole with probability tending to one as the enclosing
disks grow. The logarithmic test gives a quantitative escape estimate. -/
theorem harmonicMeasure_obstacle_capture {K : Set ℂ} (hK : IsCompact K) {η : FiniteMeasure ℂ}
    (hm : η.mass = 1) (hs : ∀ᵐ b ∂(η:Measure ℂ), b ∈ K) {U : ℂ → ℝ} (hc : Continuous U)
    (he : ∀ z, canonicalPotential η z = (U z:EReal)) (a : ℂ) (ha : a ∉ K)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRa : ∀ n, ‖a‖ < R n)
    (ω : ℕ → ProbabilityMeasure ℂ)
    (hw : ∀ n, IsHarmonicMeasure (connectedComponentIn (ball 0 (R n) \ K) a) a (ω n)) :
    Tendsto (fun n => (ω n : Measure ℂ).real (sphere 0 (R n))) atTop (𝓝 0) := by
  let V := ordinaryLogPotential η
  obtain ⟨hV,hmean⟩ := compact_charge_harmonic_test hK hs hc he
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hbound := hs.mono (fun x hx => hB x hx)
  have hfar := compact_log_far_field η hm hbound (l := comap (norm : ℂ → ℝ) atTop) (z := id) tendsto_comap
  have hnear := eventually_comap.mp (hfar.eventually_const_lt (by norm_num : (-1:ℝ)<0))
  have hstep : ∀ᶠ n in atTop, (ω n:Measure ℂ).real (sphere 0 (R n))*(log (R n)-1+M) ≤ V a+M := by
    filter_upwards [hR.eventually hnear,hR.eventually (tendsto_log_atTop.eventually_ge_atTop (1-M))] with n hn hlog
    let D := connectedComponentIn (ball (0:ℂ) (R n) \ K) a
    have hD : Bornology.IsBounded D := isBounded_ball.subset ((connectedComponentIn_subset _ _).trans sdiff_subset)
    have hDa : a ∈ D := mem_connectedComponentIn ⟨by simpa using hRa n,ha⟩
    have heval := (hw n).integral_eq_of_local_means hD hDa hV (fun c r hr hsub => hmean c r hr
      (hsub.trans ((connectedComponentIn_subset _ _).trans inter_subset_right)))
    have hfull : ∀ᵐ z ∂(ω n:Measure ℂ), z ∈ K ∪ sphere 0 (R n) := (hw n).support_compact_obstacle hK
    let w := (ω n : Measure ℂ)
    have hvI : Integrable V w := by
      have hi := hV.continuousOn.integrableOn_compact (μ := w) (hK.union (isCompact_sphere (0:ℂ) (R n)))
      rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hfull] at hi
    let m := log (R n)-1+M
    have hi : Integrable ((sphere (0:ℂ) (R n)).indicator (fun _ : ℂ => m)) w :=
      (integrable_const m).indicator isClosed_sphere.measurableSet
    have hcmp := integral_mono_ae ((integrable_const (-M)).add hi) hvI (hfull.mono fun z hz => by
      change -M+(sphere (0:ℂ) (R n)).indicator (fun _ => m) z ≤ V z
      by_cases hsph : z ∈ sphere (0:ℂ) (R n)
      · have hz' : ‖z‖ = R n := by simpa [mem_sphere] using hsph
        have hh := hn z hz'; change -1 < V z-log ‖z‖ at hh
        rw [hz'] at hh; rw [indicator_of_mem hsph]; dsimp only [m]; linarith
      · rw [indicator_of_notMem hsph,add_zero]
        exact (abs_le.mp (by simpa [Real.norm_eq_abs] using hM z (hz.resolve_right hsph))).1)
    simp only [Pi.add_apply] at hcmp
    rw [integral_add (integrable_const _) hi,integral_const,integral_indicator_const _ isClosed_sphere.measurableSet,
      show w.real univ = 1 from probReal_univ,one_smul,smul_eq_mul,heval] at hcmp
    dsimp only [w,m,V] at *; linarith
  have hden : Tendsto (fun n => log (R n)-1+M) atTop atTop := by
    simpa only [sub_eq_add_neg,Function.comp_apply] using tendsto_atTop_add_const_right atTop M
      (tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_log_atTop.comp hR))
  apply squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) _ ((tendsto_const_nhds (x := V a+M)).div_atTop hden)
  filter_upwards [hstep,hden.eventually_gt_atTop 0] with n hn hp
  exact (le_div_iff₀ hp).mpr hn

end ZeroEvolution

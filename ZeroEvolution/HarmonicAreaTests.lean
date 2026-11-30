/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HarmonicAreaGreen
import ZeroEvolution.ContactBalayage

noncomputable section
open Filter Set Metric MeasureTheory Real
open scoped Topology ENNReal NNReal
namespace ZeroEvolution

/-- Truncating a pole gives a uniform error for potentials of submeasures
of area. In particular their potentials are continuous at every point. -/
theorem area_potential_continuous (μ : FiniteMeasure ℂ) (hm : (μ:Measure ℂ) ≤ volume) :
    Continuous (normalizedPotential μ) := by
  let r := dyadicRadius
  have ht := (tendsto_nhdsWithin_iff.mp dyadicRadius_tendsto).1
  have hr j : r j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu (j : ℕ) (z : ℂ) : dist (normalizedPotential μ z) (regularizedPotential μ (r j) z) ≤ π*(r j)^2/2 := by
    let T := truncatedLogKernel (r j) z
    let E (b : ℂ) := log (max (r j) ‖z-b‖)-log ‖z-b‖
    have hT : Integrable T (μ:Measure ℂ) := (integrable_const _).mono'
      (((continuous_truncatedLogKernel (dyadicRadius_pos j)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (.of_forall (norm_truncatedLogKernel (dyadicRadius_pos j) (hr j) le_rfl))
    have hE : Integrable E volume := by
      have hdist : Measurable (fun b : ℂ => ‖z-b‖) := (measurable_const.sub measurable_id).norm
      have hmeas : Measurable E := (Real.measurable_log.comp (measurable_const.max hdist)).sub (Real.measurable_log.comp hdist)
      apply (integrable_norm_iff hmeas.aestronglyMeasurable).mp
      simpa [E,Real.norm_eq_abs,norm_sub_rev z] using integrable_logTruncation (dyadicRadius_pos j) z
    have hI : normalizedPotential μ z = (∫ b, T b ∂(μ:Measure ℂ)) - ∫ b,E b ∂(μ:Measure ℂ) := by
      rw [← integral_sub hT (hE.mono_measure hm)]
      apply integral_congr_ae
      exact .of_forall fun b => by dsimp [T,E,truncatedLogKernel]; ring
    rw [Real.dist_eq,hI]
    change |(_-_)-∫ b,T b ∂(μ:Measure ℂ)| ≤ _
    rw [sub_sub_cancel_left,abs_neg]
    apply (abs_integral_le_integral_abs).trans
    apply (integral_mono_measure hm (.of_forall fun _ => abs_nonneg _) hE.abs).trans_eq
    simpa [E,norm_sub_rev z] using integral_logTruncation (dyadicRadius_pos j) z
  have H : TendstoUniformly (fun j => regularizedPotential μ (r j)) (normalizedPotential μ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht' : Tendsto (fun j => π*(r j)^2/2) atTop (𝓝 0) := by
      simpa [r] using ((ht.pow 2).const_mul π).div_const 2
    exact (ht'.eventually_lt_const hε).mono fun n hn z => (hu n z).trans_lt hn
  exact H.continuous (.of_forall fun j => regularizedPotential_continuous μ (dyadicRadius_pos j) (hr j))

private theorem log_integrable_on_compact (μ : FiniteMeasure ℂ) (hm : (μ:Measure ℂ) ≤ volume)
    {R : ℝ} (hs : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ R) (z : ℂ) :
    Integrable (fun b => log ‖z-b‖) (μ:Measure ℂ) := by
  have hc := area_potential_continuous μ hm
  obtain ⟨_,hv⟩ := continuous_potential_representative (μ := μ) (c := 0) hc (by simp) z
  have hfin : canonicalPotential μ z ≠ ⊥ := hv ▸ EReal.coe_ne_bot _
  exact ((finite_potential_value μ z hfin).1.add (compact_log_offset_integrable μ hs)).congr
    (.of_forall fun b => sub_add_cancel ..)

/-- For a bounded area source disjoint from a disk the ordinary log
potential has the circle mean property on that disk. -/
theorem exterior_area_log_test {Ω : Set ℂ} (ν : FiniteMeasure ℂ) (hv : (ν:Measure ℂ) ≤ volume)
    {R : ℝ} (hr : ∀ᵐ b ∂(ν:Measure ℂ), ‖b‖ ≤ R) (he : ∀ᵐ b ∂(ν:Measure ℂ), b ∉ Ω) :
    Continuous (ordinaryLogPotential ν) ∧ ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ Ω →
      circleAverage (ordinaryLogPotential ν) c r = ordinaryLogPotential ν c := by
  let A := ∫ b, log (max 1 ‖b‖) ∂(ν:Measure ℂ)
  have hν : (ν:Measure ℂ) ≤ (1:ℝ≥0) • volume := by simpa using hv
  have hfun : ordinaryLogPotential ν = normalizedPotential ν + fun _ => A :=
    funext (ordinaryPotential_eq_normalized_add ν hν hr)
  rw [hfun]
  refine ⟨(area_potential_continuous ν hv).add continuous_const,?_⟩
  intro c r hr hd
  rw [circleAverage_add (circleAverage_normalizedPotential ν c hr).1 continuous_const.continuousOn.circleIntegrable',
    circleAverage_const,Pi.add_apply,(circleAverage_normalizedPotential ν c hr).2]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with b hb
  have hn : r ≤ ‖c-b‖ := le_of_lt (lt_of_not_ge (fun h => hb (hd (by simpa [mem_closedBall,dist_eq_norm'] using h))))
  simp [meanKernel,normalizedPotential,max_eq_right hn,Real.log_div (hr.trans_le hn).ne' (lt_max_of_lt_left zero_lt_one).ne']

private theorem joint_log_integrable (ν μ : FiniteMeasure ℂ) (hv : (ν:Measure ℂ) ≤ volume)
    {A B : ℝ} (hA : ∀ᵐ x ∂(ν:Measure ℂ), ‖x‖ ≤ A) (hB : ∀ᵐ b ∂(μ:Measure ℂ), ‖b‖ ≤ B) :
    Integrable (fun p : ℂ × ℂ => log ‖p.1-p.2‖) ((ν:Measure ℂ).prod (μ:Measure ℂ)) := by
  let T (p : ℂ × ℂ) := log (max 1 ‖p.1-p.2‖)
  let E (p : ℂ × ℂ) := T p-log ‖p.1-p.2‖
  have hc : Continuous T := (continuous_const.max (continuous_fst.sub continuous_snd).norm).log
    (fun _ => (lt_max_of_lt_left zero_lt_one).ne')
  have hT : Integrable T ((ν:Measure ℂ).prod (μ:Measure ℂ)) := by
    apply (integrable_const (log (max 1 (A+B)))).mono' hc.aestronglyMeasurable
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (μ:Measure ℂ))).tendsto_ae.eventually hA,
      (Measure.quasiMeasurePreserving_snd (μ := (ν:Measure ℂ))).tendsto_ae.eventually hB] with p hp hq
    rw [Real.norm_of_nonneg (log_nonneg (le_max_left ..))]
    exact log_le_log (lt_max_of_lt_left zero_lt_one) (max_le_max_left 1 ((norm_sub_le ..).trans (add_le_add hp hq)))
  have hm : Measurable E := hc.measurable.sub (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm)
  have hD : Integrable E ((volume:Measure ℂ).prod (μ:Measure ℂ)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun b => ?_,?_⟩
    · apply (integrable_norm_iff ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mp
      simpa only [E,T,Real.norm_eq_abs,Function.comp_apply,id_eq] using integrable_logTruncation zero_lt_one b
    · have H (b : ℂ) : ∫ z : ℂ, ‖E (z,b)‖ = π/2 := by
        simpa [E,T,Real.norm_eq_abs] using integral_logTruncation zero_lt_one b
      simp_rw [H]
      exact integrable_const _
  exact (hT.sub (hD.mono_measure (Measure.prod_mono hv le_rfl))).congr (.of_forall fun p => by simp [E])

/-- The Green potential of an arbitrary bounded domain vanishes area-almost
everywhere outside it, including on positive-area boundary pieces. -/
theorem IsHarmonicMeasure.green_ae_zero_on {Ω E : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hΩ : Bornology.IsBounded Ω) (ha : a ∈ Ω)
    (hE : MeasurableSet E) (hb : Bornology.IsBounded E) (he : E ⊆ Ωᶜ) :
    ∀ᵐ z ∂volume.restrict E, ordinaryLogPotential ω.toFiniteMeasure z = log ‖z-a‖ := by
  haveI : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let ν : FiniteMeasure ℂ := ⟨volume.restrict E,inferInstance⟩
  have hv : (ν:Measure ℂ) ≤ volume := Measure.restrict_le_self
  obtain ⟨R,hr⟩ := hb.exists_norm_le
  have hE' : ∀ᵐ z ∂(ν:Measure ℂ), z ∈ E := ae_restrict_mem hE
  have hR := hE'.mono fun z hz => hr z hz
  obtain ⟨S,hS⟩ := hω.compact_support hΩ
  have H := joint_log_integrable ν ω.toFiniteMeasure hv hR hS
  obtain ⟨hc,hm⟩ := exterior_area_log_test ν hv hR (hE'.mono fun _ hz => he hz)
  have htest := hω.integral_eq_of_local_means hΩ ha hc hm
  have hswap := integral_integral_swap (f := fun z b : ℂ => log ‖z-b‖) H
  have hi : ∫ z, ordinaryLogPotential ω.toFiniteMeasure z ∂(ν:Measure ℂ) =
      ∫ z, log ‖z-a‖ ∂(ν:Measure ℂ) := by
    apply hswap.trans
    change (∫ y, ∫ x, log ‖x-y‖ ∂(ν:Measure ℂ) ∂(ω:Measure ℂ)) = ∫ z, log ‖z-a‖ ∂(ν:Measure ℂ)
    have hh (y : ℂ) : (∫ x, log ‖x-y‖ ∂(ν:Measure ℂ)) = ordinaryLogPotential ν y := by
      unfold ordinaryLogPotential; exact integral_congr_ae (.of_forall fun x => congrArg log (norm_sub_rev x y))
    simpa only [hh] using htest
  have hge : (fun z => log ‖z-a‖) ≤ᵐ[(ν:Measure ℂ)] ordinaryLogPotential ω.toFiniteMeasure :=
    hE'.mono fun z hz => by simpa only [norm_sub_rev a z] using hω.log_pole_le_potential hΩ ha (z := z) (fun e => he hz (e.symm ▸ ha))
  exact ((integral_eq_iff_of_ae_le (log_integrable_on_compact ν hv hR a |>.congr
    (.of_forall fun z => congrArg log (norm_sub_rev a z))) H.integral_prod_left hge).mp hi.symm).symm

end ZeroEvolution


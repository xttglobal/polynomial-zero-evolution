/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleHeatUniversal
import ZeroEvolution.SemicircleScaling
import ZeroEvolution.CompactOrdinaryScaling
import ZeroEvolution.CompactOutput

noncomputable section
open Filter Set MeasureTheory Real Polynomial
open scoped Topology
namespace ZeroEvolution

/-- Original-radius sharp dichotomy, with the quantifier ranging over all
ordinary weak preparations at the specified circle. -/
theorem circle_heat_determined_iff {R y : ℝ} (hR : 0 < R) (hy : 1 < y)
    (he : returnEquation y = 0) (τ : ℂ) :
    (∃ η : FiniteMeasure ℂ, ∀ P : ℕ → ℂ[X], Prepares P (angular R) →
      Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 η)) ↔ τ=0 ∨ y*R^2 ≤ ‖τ‖ := by
  constructor
  · rintro ⟨η,hη⟩
    by_contra! hn
    obtain ⟨P,Q,μ,ν,hP,hQ,_,hu,hv,hd⟩ := circle_subcritical_heat hR hy he hn.1 hn.2
    exact hd ((tendsto_nhds_unique hu (hη P hP)).trans (tendsto_nhds_unique (hη Q hQ) hv))
  · rintro (rfl|ht)
    · exact ⟨_,fun _ hP => heat_zero_limit hP⟩
    · obtain ⟨c,η,a,_,_,_,_,_,hη,_⟩ := circle_supercritical_heat hR hy he ht
      exact ⟨_,hη⟩

private theorem unit_circle_support : ∀ᵐ z ∂(angular 1 : Measure ℂ), ‖z‖ ≤ 1 := by
  rw [angular,FiniteMeasure.toMeasure_map]
  exact (ae_map_iff (continuous_const.mul continuous_unitAt).aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr (.of_forall fun _ => by simp)

private theorem semicirclePlane_scale_rotate {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (u : ℂ) :
    (semicirclePlane d hd).map ((u*(R:ℂ))*·) =
      (semicirclePlane (R^2*d) (mul_pos (sq_pos_of_pos hR) hd)).map (u*·) := by
  apply FiniteMeasure.toMeasure_injective
  unfold semicirclePlane
  rw [← semicircle_real_dilate hR hd]
  have hc (v : ℂ) : Measurable (fun z : ℂ => v*z) := measurable_const.mul measurable_id
  have hr : Measurable (fun x : ℝ => R*x) := measurable_const.mul measurable_id
  have hι := Complex.continuous_ofReal.measurable
  simp only [FiniteMeasure.toMeasure_map,Measure.map_map (hc _) hι,Measure.map_map ((hc _).comp hι) hr]
  congr 1
  funext x
  simp [Function.comp_def,mul_assoc]

private theorem ordinary_unit_return_profile {d y : ℝ} (hd : 0 < d) (hy : 1 < y)
    (he : returnEquation y = 0) (hdy : y ≤ d) {η : FiniteMeasure ℂ} {a : ℝ}
    (hm : η.mass = 1) (ha : ∀ᵐ w, normalizedPotential η w+a = baselineHeatHeight d w) :
    ∃ S : ℝ, (∀ᵐ z ∂(η:Measure ℂ), ‖z‖ ≤ S) ∧
      ∀ w, ordinaryLogPotential η w=max 0 (semicirclePotential d hd w) ∧ canonicalPotential η w ≠ ⊥ := by
  have hplain : ∀ᵐ w, normalizedPotential η w+a=max 0 (semicirclePotential d hd w) := by
    simpa [baselineHeatHeight,heatMode,hd] using ha
  obtain ⟨ρ,b,_,hb,Hρ⟩ := unit_circle_supercritical_heat hy he hdy
  have eq : η=ρ := by
    apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add η ρ (b-a)
    filter_upwards [hplain,hb] with w hw hv
    linarith
  have hbase : Prepares (baselineGrid 1) (angular 1) := by simpa using baseline_prepares (R := 1) zero_lt_one
  rw [← eq] at Hρ
  have hs := hbase.compact_heat_output (by norm_num : (0:ℝ) ≤ 1) unit_circle_support (-(d:ℂ)) Hρ
  have hz : Tendsto (fun n : ℕ => ‖(n:ℂ)‖) atTop atTop := by simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨T,_,hT⟩ := semicirclePotential_exterior_positive hd
  have asym := (semicirclePotential_far_field hd hz).congr' ((hz.eventually_gt_atTop T).mono fun n hn =>
    congrArg (·-log ‖(n:ℂ)‖) (max_eq_right (hT _ hn).le).symm)
  exact ⟨_,hs,compact_ordinary_of_asymptotic hm hs (continuous_const.max (semicirclePotential_continuous hd)) hplain asym⟩

private theorem rescale_max_potential {η : FiniteMeasure ℂ} (hm : η.mass=1) {S : ℝ}
    (hs : ∀ᵐ z ∂(η:Measure ℂ), ‖z‖ ≤ S) {R h d : ℝ} (hR : 0 < R) (hh : 0 < h) (hd : 0 < d)
    (hv : R^2*d=h) {u c : ℂ} (hc : c ≠ 0) (hcR : ‖c‖=R) (hcu : u*(R:ℂ)=c)
    (hprof : ∀ w, ordinaryLogPotential η w=max 0 (semicirclePotential d hd w) ∧ canonicalPotential η w ≠ ⊥)
    (z : ℂ) : ordinaryLogPotential (η.map (c*·)) (u*z)=max (log R) (semicirclePotential h hh z) := by
  subst h
  obtain ⟨w,ew⟩ := (Homeomorph.mulLeft₀ (R:ℂ) (by exact_mod_cast hR.ne')).surjective z
  change (R:ℂ)*w=z at ew
  subst z
  rw [← mul_assoc,hcu,ordinaryLogPotential_dilate η hm hs hc w (hprof w).2,hcR,(hprof w).1,
    semicirclePotential_dilate hR hd,add_max,add_zero]

private theorem rescale_semicircle_measure {R h d : ℝ} (hR : 0 < R) (hh : 0 < h) (hd : 0 < d)
    (hv : R^2*d=h) (u c : ℂ) (hcu : u*(R:ℂ)=c) :
    (semicirclePlane d hd).map (c*·) = (semicirclePlane h hh).map (u*·) := by
  subst h
  subst c
  exact semicirclePlane_scale_rotate hR hd u

private theorem rescale_heat_time {R : ℝ} (hR : 0 < R) {τ c : ℂ}
    (et : c^2*(-((‖τ‖/R^2:ℝ):ℂ))=τ) :
    (c/(R:ℂ))^2*(-(‖τ‖:ℂ))=τ := by
  apply Eq.trans _ et
  push_cast
  field_simp <;> ring

/-- At and above the return root, the ordinary potential after rotating
the output is exactly the maximum with log R. Both the variance
and the semicircle onset threshold are in the original length units. -/
theorem circle_heat_ordinary_output {R y : ℝ} (hR : 0 < R) (hy : 1 < y) (he : returnEquation y=0)
    {τ : ℂ} (ht : y*R^2 ≤ ‖τ‖) :
    ∃ (u : ℂ) (ν : FiniteMeasure ℂ) (hτ : 0 < ‖τ‖), ‖u‖=1 ∧ u^2*(-(‖τ‖:ℂ))=τ ∧
      (∀ P : ℕ → ℂ[X], Prepares P (angular R) →
        Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 ν)) ∧
      (∀ z, ordinaryLogPotential ν (u*z)=max (log R) (semicirclePotential ‖τ‖ hτ z)) ∧
      (ν=(semicirclePlane ‖τ‖ hτ).map (u*·) ↔ exp 1*R^2 ≤ ‖τ‖) := by
  let d := ‖τ‖/R^2
  have hR2 := sq_pos_of_pos hR
  have hτ := (mul_pos (zero_lt_one.trans hy) hR2).trans_le ht
  have hd : 0 < d := div_pos hτ hR2
  have hdy : y ≤ d := (le_div_iff₀ hR2).mpr ht
  have hvar : R^2*d=‖τ‖ := by dsimp [d]; field_simp
  obtain ⟨c,η,a,hc,hcR,et,hm,ha,H,hon⟩ := circle_supercritical_heat hR hy he ht
  let u := c/(R:ℂ)
  have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hcu : u*(R:ℂ)=c := div_mul_cancel₀ _ hRc
  have hu : ‖u‖=1 := by simp [u,hcR,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hR.ne']
  obtain ⟨S,hs,hprof⟩ := ordinary_unit_return_profile hd hy he hdy hm ha
  refine ⟨u,η.map (c*·),hτ,hu,rescale_heat_time hR et,H,?_,?_⟩
  · exact rescale_max_potential hm hs hR hτ hd hvar hc hcR hcu hprof
  · have htransport := rescale_semicircle_measure hR hτ hd hvar u c hcu
    exact ⟨fun h => (hon hd).mp (h.trans htransport.symm), fun h => ((hon hd).mpr h).trans htransport⟩

end ZeroEvolution

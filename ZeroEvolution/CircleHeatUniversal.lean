/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleHeatSubcritical
import ZeroEvolution.CircleRecovery
import ZeroEvolution.CircleGlobalEnvelope
import ZeroEvolution.TightnessCircleEnvelope
import ZeroEvolution.TightnessCircleFarField
import ZeroEvolution.TightnessPlateauGaussian

noncomputable section
open Filter Set Metric Real MeasureTheory Polynomial
open scoped Topology ENNReal
namespace ZeroEvolution

private theorem circle_heat_cluster_profile {h y : ℝ} (hy : 1 < y) (he : returnEquation y = 0)
    (ht : y ≤ h) {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun n => zeroMeasure (φ n) (heat (φ n) (-h) (P (φ n)))) atTop (𝓝 η))
    (hc : Tendsto (fun n => logOffset (φ n) (P (φ n)) (heat (φ n) (-h) (P (φ n)))) atTop (𝓝 c)) :
    ∀ᵐ z, normalizedPotential η z+c = max 0 (semicirclePotential h (by linarith) z) := by
  have hh : 0 < h := by linarith
  let G (z : ℂ) := max 0 (semicirclePotential h hh z)
  have hG : Continuous G := continuous_const.max (semicirclePotential_continuous hh)
  have hb (z : ℂ) : EReal.exp (canonicalPotential η z + (c:EReal)) ≤ ENNReal.ofReal (exp (G z)) := by
    apply hp.circle_heat_canonical_le hh hφ hw hc ((ENNReal.continuous_ofReal.comp continuous_exp).comp hG) _ z
    intro w _ s hs
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    simpa [G,heatMode,hh] using heatMode_global_envelope hy he ht hs w
  obtain ⟨q,hq,hfar⟩ := hp.circle_heat_far_recovery hh hφ.tendsto_atTop hw hc
  exact circle_canonical_recovery (hy.trans_le ht) (fun z => EReal.exp_le_exp_iff.mp
    (by simpa only [EReal.exp_coe] using hb z)) hq hfar (hp.circle_inverse_gaussian_plateau hh hφ hw hc)

/-- Common ordinary weak law for all unit-circle preparations at every real
time at or above the return threshold. Its normalized logarithmic potential
is the truncated semicircle potential up to one additive constant. -/
theorem unit_circle_supercritical_heat {h y : ℝ} (hy : 1 < y) (he : returnEquation y = 0)
    (ht : y ≤ h) :
    ∃ (η : FiniteMeasure ℂ) (a : ℝ), η.mass = 1 ∧
      (∀ᵐ z, normalizedPotential η z+a = max 0 (semicirclePotential h (by linarith) z)) ∧
      ∀ P : ℕ → ℂ[X], Prepares P (angular 1) →
        Tendsto (fun n => zeroMeasure n (heat n (-h) (P n))) atTop (𝓝 η) := by
  have hh : 0 < h := by linarith
  obtain ⟨η,a,hm,_,hη⟩ := baseline_heat_weak hh
  have ha : ∀ᵐ z, normalizedPotential η z+a = max 0 (semicirclePotential h hh z) := by
    simpa [baselineHeatHeight,heatMode,hh] using hη
  refine ⟨η,a,hm,ha,?_⟩
  intro P hp
  let τ : ℂ := -(h:ℂ)
  let Z (n : ℕ) := zeroMeasure n (heat n τ (P n))
  let b := max 1 (sqrt ‖τ‖)
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have hτ : ‖τ‖ ≤ b^2 := by
    calc ‖τ‖ = (sqrt ‖τ‖)^2 := (sq_sqrt (norm_nonneg _)).symm
         _ ≤ b^2 := by gcongr; exact le_max_right ..
  let C := 2*Real.log 2+Real.log (1+b)
  have hbound : ∀ᶠ n in atTop, logOffset n (P n) (heat n τ (P n)) ∈ Icc (-C) C := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact abs_le.mp (heat_logOffset_abs_le hn (hp.1 _).1 (hp.1 _).2.le τ hb hτ)
  change Tendsto Z _ _
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨ν,_,hν⟩ := (hp.heat_compact_closure τ).exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
    (Frequently.of_forall fun n => subset_closure (mem_range_self (f := Z) (ψ n)))
  obtain ⟨ξ,hξ,hν⟩ := finiteMeasure_sequence_of_cluster hν
  have h' := (hψ.comp hξ.tendsto_atTop).eventually hbound
  obtain ⟨c,_,σ,hσ,hc⟩ := isCompact_Icc.tendsto_subseq' h'.frequently
  -- Extract a strictly increasing subsubsequence of the original index map.
  obtain ⟨ι,hι,hindex⟩ := strictMono_subseq_of_tendsto_atTop ((hψ.comp hξ.tendsto_atTop).comp hσ.tendsto_atTop)
  have hν' := (hν.comp hσ.tendsto_atTop).comp hι.tendsto_atTop
  have H := circle_heat_cluster_profile hy he ht hp hindex hν' (hc.comp hι.tendsto_atTop)
  have eq : ν = η := by
    apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add ν η (a-c)
    filter_upwards [H,ha] with w h₁ h₂
    linarith
  exact ⟨ξ,eq ▸ hν⟩

/-- The common supercritical law equals the full semicircle precisely at
and above the second threshold. -/
theorem circle_semicircle_onset {h : ℝ} (hh' : 1 < h) {η : FiniteMeasure ℂ} {a : ℝ}
    (he : ∀ᵐ z, normalizedPotential η z+a = max 0 (semicirclePotential h (zero_lt_one.trans hh') z)) :
    η = semicirclePlane h (zero_lt_one.trans hh') ↔ exp 1 ≤ h := by
  have hh := zero_lt_one.trans hh'
  let F := semicirclePotential h hh
  let b := ∫ t : ℝ, Real.log (max 1 |t|) ∂(semicircle h hh : Measure ℝ)
  have hF (z : ℂ) : F z = normalizedPotential (semicirclePlane h hh) z+b := semicirclePotential_normalized hh z
  have hc := semicirclePotential_continuous hh
  have hz : F 0 = (Real.log h-1)/2 := by
    simpa [F,realModeHeight,hh.le] using semicirclePotential_real hh (le_refl (0:ℝ))
  constructor
  · rintro rfl
    have e : (fun z => F z+(a-b)) = fun z => max 0 (F z) := by
      apply Measure.eq_of_ae_eq (μ := (volume : Measure ℂ)) _ (hc.add continuous_const) (continuous_const.max hc)
      filter_upwards [he] with z hz'
      change _ = max 0 (F z) at hz'
      change F z+(a-b)=max 0 (F z)
      linarith [hF z]
    obtain ⟨R,_,hr⟩ := semicirclePotential_exterior_positive hh
    let w : ℂ := (|R|+1:ℝ)
    have hw := hr w (by
      change R < ‖((|R|+1:ℝ):ℂ)‖
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < |R|+1)]
      linarith [le_abs_self R])
    have hw' := congrFun e w
    change F w + (a-b) = max 0 (F w) at hw'
    rw [max_eq_right hw.le] at hw'
    have h₀ := congrFun e 0
    change F 0+(a-b) = max 0 (F 0) at h₀
    apply (Real.le_log_iff_exp_le hh).mp
    linarith [le_max_left (0:ℝ) (F 0)]
  · intro ht
    have h₀ : 0 ≤ F 0 := by rw [hz]; linarith [(Real.le_log_iff_exp_le hh).mpr ht]
    have hnon (z : ℂ) : 0 ≤ F z := by
      by_contra! hn
      have hr := (semicirclePotential_re_le hh z).trans_lt hn
      have ha : F (z.re:ℂ) = realModeHeight h |z.re| := by
        change semicirclePotential h hh (z.re:ℂ) = _
        rw [← semicirclePotential_fold hh (z.re:ℂ)]
        simpa [foldedTarget] using semicirclePotential_real hh (abs_nonneg z.re)
      rw [show semicirclePotential h hh (z.re:ℂ) = realModeHeight h |z.re| from ha] at hr
      have H := (realModeHeight_plateau_segment hh' (abs_nonneg _) hr
        (show (0:ℝ) ∈ Icc 0 |z.re| from ⟨le_rfl,abs_nonneg _⟩)).trans_lt hr
      simpa [realModeHeight,hh.le,← hz,not_lt.mpr h₀] using H
    apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add _ _ (b-a)
    filter_upwards [he] with z hz'
    change _ = max 0 (F z) at hz'
    rw [max_eq_right (hnon z)] at hz'
    linarith [hF z]

/-- Scaling and rotation transport both thresholds and the common output to
the original circle and complex heat time. -/
theorem circle_supercritical_heat {R y : ℝ} (hR : 0 < R) (hy : 1 < y) (he : returnEquation y = 0)
    {τ : ℂ} (ht : y*R^2 ≤ ‖τ‖) :
    ∃ (c : ℂ) (η : FiniteMeasure ℂ) (a : ℝ), c ≠ 0 ∧ ‖c‖ = R ∧
      c^2 * (-(‖τ‖/R^2:ℝ):ℂ) = τ ∧ η.mass = 1 ∧
      (∀ᵐ z, normalizedPotential η z+a = baselineHeatHeight (‖τ‖/R^2) z) ∧
      (∀ P : ℕ → ℂ[X], Prepares P (angular R) →
        Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 (η.map (c*·)))) ∧
      (∀ hh : 0 < ‖τ‖/R^2, η.map (c*·) = (semicirclePlane (‖τ‖/R^2) hh).map (c*·) ↔
        exp 1*R^2 ≤ ‖τ‖) := by
  have hh := (le_div_iff₀ (sq_pos_of_pos hR)).mpr ht
  have hh' := hy.trans_le hh
  have hh₀ := zero_lt_one.trans hh'
  have hτ : τ ≠ 0 := by intro eq; simp [eq] at ht; nlinarith [sq_pos_of_pos hR]
  obtain ⟨c,hc,hn,et⟩ := time_scale_factor hτ hR
  obtain ⟨η,a,hm,ha,H⟩ := unit_circle_supercritical_heat hy he hh
  refine ⟨c,η,a,hc,hn,et,hm,by simpa [baselineHeatHeight,heatMode,hh₀] using ha,?_,?_⟩
  · intro P hP
    have hA : (angular R).map (c⁻¹*·) = angular 1 := by
      rw [angular_scale,angular_rotate,norm_mul,norm_inv,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,inv_mul_cancel₀ hR.ne']
      norm_num
    have hp := hP.scale (inv_ne_zero hc)
    rw [hA] at hp
    have hl := heat_limit_scale (c := c) hc (H _ hp)
    have hcancel (A : ℂ[X]) : scaleInput c (scaleInput c⁻¹ A) = A := by
      simpa only [inv_inv] using scaleInput_inv (inv_ne_zero hc) A
    simpa only [et,hcancel] using hl
  · intro hh
    rw [← le_div_iff₀ (sq_pos_of_pos hR),← circle_semicircle_onset hh' ha]
    exact ⟨fun e => scale_measure_injective hc e,congrArg (fun μ : FiniteMeasure ℂ => μ.map (c*·))⟩

end ZeroEvolution


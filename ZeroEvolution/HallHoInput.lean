/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HallHoPDE
import ZeroEvolution.CanonicalPotential
import ZeroEvolution.LogTruncation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace ZeroEvolution

/-- The Cauchy transform in the convention of the zero evolution. -/
def inputCauchyTransform (μ : FiniteMeasure ℂ) (z : ℂ) : ℂ :=
  ∫ b, (z - b)⁻¹ ∂(μ : Measure ℂ)

private def unitPole (r : ℝ) : ℝ := if r ≤ 1 then r⁻¹ else 0

private theorem integrable_unitPole : Integrable (fun z : ℂ => unitPole ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := unitPole)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have he : EqOn (fun r : ℝ => r * unitPole r)
      ((Ioc 0 1).indicator (fun _ : ℝ => (1 : ℝ))) (Ioi 0) := by
    intro r (hr : 0 < r)
    by_cases h : r ≤ 1
    · simp [unitPole, h, hr.ne', hr]
    · simp [unitPole, h]
  apply (integrableOn_congr_fun he measurableSet_Ioi).mpr
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by simp : (volume : Measure ℝ) (Ioc 0 1) ≠ ⊤))).integrableOn

private theorem cauchyKernel_integral_bound (μ : FiniteMeasure ℂ) {C : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (z : ℂ) :
    Integrable (fun b : ℂ => (z-b)⁻¹) (μ : Measure ℂ) ∧
    (∫ b, ‖(z-b)⁻¹‖ ∂(μ : Measure ℂ)) ≤
      C * (∫ w : ℂ, unitPole ‖w‖) + (μ : Measure ℂ).real univ := by
  let q := fun b : ℂ => unitPole ‖b-z‖
  have hq : Integrable q (C • (volume : Measure ℂ)) :=
    (integrable_unitPole.comp_sub_right z).smul_measure_nnreal
  have hq' := hq.mono_measure hμ
  have hqpos (b : ℂ) : 0 ≤ q b := by
    dsimp [q, unitPole]; split <;> positivity
  have hb (b : ℂ) : ‖(z-b)⁻¹‖ ≤ q b + 1 := by
    rw [norm_inv, norm_sub_rev]
    dsimp [q, unitPole]
    split
    · linarith
    · rename_i h
      simpa using inv_le_one_of_one_le₀ (le_of_not_ge h)
  have hi : Integrable (fun b : ℂ => (z-b)⁻¹) (μ : Measure ℂ) :=
    (hq'.add (integrable_const 1)).mono' (by fun_prop) (ae_of_all _ hb)
  refine ⟨hi, (integral_mono hi.norm (hq'.add (integrable_const 1)) hb).trans ?_⟩
  change (∫ b, q b + 1 ∂(μ : Measure ℂ)) ≤ _
  rw [integral_add hq' (integrable_const (1 : ℝ)), integral_const, smul_eq_mul, mul_one]
  apply add_le_add_left
  have hm := integral_mono_measure hμ (ae_of_all _ hqpos) hq
  simpa [q, integral_smul_nnreal_measure, NNReal.smul_def,
    integral_sub_right_eq_self (fun w : ℂ => unitPole ‖w‖) z] using hm

private theorem inputLogKernel_integrable (μ : FiniteMeasure ℂ) {C : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (z : ℂ) :
    Integrable (fun b : ℂ => Real.log ‖z-b‖ - Real.log (max 1 ‖b‖)) (μ : Measure ℂ) := by
  have ht : Integrable (truncatedLogKernel 1 z) (μ : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel zero_lt_one).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel zero_lt_one le_rfl le_rfl))
  have he := ((integrable_logTruncation zero_lt_one z).smul_measure_nnreal (c := C)).mono_measure hμ
  have hd : Integrable (fun b : ℂ => Real.log (max 1 ‖z-b‖) - Real.log ‖z-b‖) (μ : Measure ℂ) := by
    apply (integrable_norm_iff (by fun_prop)).mp
    simpa only [Real.norm_eq_abs, norm_sub_rev z] using he
  exact (ht.sub hd).congr (ae_of_all _ fun b => by simp [truncatedLogKernel])

private theorem ae_outside_line (μ : FiniteMeasure ℂ) {C : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (z v : ℂ) :
    ∀ᵐ b ∂(μ : Measure ℂ), ∀ t : ℝ, z + t • v - b ≠ 0 := by
  have hproper : (ℝ ∙ v : Submodule ℝ ℂ) ≠ ⊤ := by
    intro he
    have hd := congrArg (fun S : Submodule ℝ ℂ => Module.finrank ℝ S) he
    by_cases hv : v = 0
    · rw [hv, Submodule.span_zero_singleton] at he
      exact bot_ne_top he
    · simp [finrank_span_singleton hv, Complex.finrank_real_complex] at hd
  have hnull : ∀ᵐ w : ℂ, w ∉ (ℝ ∙ v : Submodule ℝ ℂ) := by
    exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule (volume : Measure ℂ) _ hproper)
  have htrans := (measurePreserving_add_right (volume : Measure ℂ) (-z)).quasiMeasurePreserving.ae hnull
  filter_upwards [ae_mono hμ (Measure.ae_smul_measure htrans C)] with b hb
  intro t ht
  have he : b + -z = t • v := by rw [← sub_eq_zero.mp ht]; abel
  apply hb
  rw [he]
  exact (ℝ ∙ v : Submodule ℝ ℂ).smul_mem t (Submodule.mem_span_singleton_self v)

private theorem deriv_log_line (z v b : ℂ) (t : ℝ) (hn : z+t • v-b ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log ‖z+s • v-b‖) (((z+t • v-b)⁻¹ * v).re) t := by
  let w := fun s : ℝ => z+s • v-b
  have hd : HasDerivAt w v t := by
    simpa [w] using (((hasDerivAt_id' t).smul_const v).const_add z).sub_const b
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hs : Complex.normSq (w t) ≠ 0 := mt Complex.normSq_eq_zero.mp hn
  have h := ((((hr.mul hr).add (hi.mul hi)).log hs).div_const 2)
  convert! h using 1
  · funext s
    change Real.log ‖w s‖ = Real.log (Complex.normSq (w s)) / 2
    rw [← Complex.sq_norm, Real.log_pow]
    ring
  · change ((w t)⁻¹ * v).re = _
    change ((w t)⁻¹*v).re =
      ((v.re*(w t).re+(w t).re*v.re)+(v.im*(w t).im+(w t).im*v.im)) /
        Complex.normSq (w t) / 2
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    ring

/-- Fundamental theorem for the potential along any segment. Bounded planar density
makes the moving inverse pole integrable on the product of the segment and the source. -/
theorem normalizedPotential_segment (μ : FiniteMeasure ℂ) {C : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (z v : ℂ) :
    normalizedPotential μ (z+v) - normalizedPotential μ z =
      ∫ t in (0 : ℝ)..1, (inputCauchyTransform μ (z+t • v) * v).re := by
  let σ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let k := fun p : ℝ × ℂ => (z+p.1 • v-p.2)⁻¹
  let A : ℝ := C * (∫ w : ℂ, unitPole ‖w‖) + (μ : Measure ℂ).real univ
  haveI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr (by simp)
  have hm : Measurable k := by dsimp [k]; fun_prop
  have hprod : Integrable k (σ.prod (μ : Measure ℂ)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t => (cauchyKernel_integral_bound μ hμ (z+t • v)).1), ?_⟩
    apply (integrable_const A).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine ae_of_all _ (fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (cauchyKernel_integral_bound μ hμ (z+t • v)).2
  let D := realDifferential v
  have hf : Integrable (fun p : ℝ × ℂ => D (k p)) (σ.prod (μ : Measure ℂ)) :=
    D.integrable_comp hprod
  have hFTC : ∀ᵐ b ∂(μ : Measure ℂ),
      (∫ t, D (k (t,b)) ∂σ) = Real.log ‖z+v-b‖ - Real.log ‖z-b‖ := by
    filter_upwards [ae_outside_line μ hμ z v] with b hb
    have hcont : Continuous (fun t : ℝ => D (k (t,b))) :=
      D.continuous.comp ((by fun_prop : Continuous (fun t : ℝ => z+t • v-b)).inv₀ hb)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun t : ℝ => Real.log ‖z+t • v-b‖)
      (f' := fun t : ℝ => D (k (t,b)))
      (fun t _ => by simpa [D, k, mul_comm v] using deriv_log_line z v b t (hb t))
      (hcont.intervalIntegrable ..)
    simpa [σ, intervalIntegral.integral_of_le zero_le_one] using h
  unfold normalizedPotential
  rw [← integral_sub (inputLogKernel_integrable μ hμ (z+v)) (inputLogKernel_integrable μ hμ z)]
  calc
    _ = ∫ b, (∫ t, D (k (t,b)) ∂σ) ∂(μ : Measure ℂ) := by
      apply integral_congr_ae
      filter_upwards [hFTC] with b hb
      rw [hb]
      ring
    _ = ∫ t, (∫ b, D (k (t,b)) ∂(μ : Measure ℂ)) ∂σ := (integral_integral_swap hf).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by
        change (∫ b, D ((z+t • v-b)⁻¹) ∂(μ : Measure ℂ)) = _
        rw [D.integral_comp_comm (cauchyKernel_integral_bound μ hμ (z+t • v)).1]
        simp [D, inputCauchyTransform, mul_comm v])

/-- For a bounded planar density with a Lipschitz Cauchy transform, the
normalized logarithmic potential has that transform as its complex gradient. -/
theorem normalizedPotential_hasFDerivAt_of_bounded_density (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    (z : ℂ) : HasFDerivAt (normalizedPotential μ) (realDifferential (inputCauchyTransform μ z)) z := by
  let m := inputCauchyTransform μ
  have hb (v : ℂ) : ‖normalizedPotential μ (z+v) - normalizedPotential μ z -
      realDifferential (m z) v‖ ≤ (L : ℝ) * ‖v‖ ^ 2 := by
    rw [normalizedPotential_segment μ hμ]
    let g := fun t : ℝ => (m (z+t • v) * v).re
    have hc : Continuous g :=
      Complex.continuous_re.comp ((hm.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
    have hc' := hc.sub (continuous_const (y := (m z * v).re))
    have he : (∫ t in (0 : ℝ)..1, g t) - (m z * v).re =
        ∫ t in (0 : ℝ)..1, g t - (m z * v).re := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const]
      simp
    change ‖(∫ t in (0 : ℝ)..1, g t) - (m z * v).re‖ ≤ _
    rw [he]
    apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, (L : ℝ) * ‖v‖^2 := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (hc'.norm.intervalIntegrable ..) intervalIntegrable_const
        intro t ht
        have h := hm.dist_le_mul (z+t • v) z
        change dist (m _) (m _) ≤ _ at h
        simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1] at h
        change |(m (z+t • v)*v).re - (m z*v).re| ≤ _
        rw [← Complex.sub_re, ← sub_mul]
        calc
          _ ≤ ‖m (z+t • v)-m z‖ * ‖v‖ := by simpa using Complex.abs_re_le_norm ((m (z+t • v)-m z)*v)
          _ ≤ (L : ℝ)*‖v‖^2 := by
            have ht' := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
            nlinarith [mul_le_mul_of_nonneg_left (by simpa using ht' : t*‖v‖ ≤ ‖v‖) L.coe_nonneg,
              mul_le_mul_of_nonneg_right h (norm_nonneg v),
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by simpa using ht' : t*‖v‖ ≤ ‖v‖) L.coe_nonneg) (norm_nonneg v)]
      _ = _ := by simp
  rw [hasFDerivAt_iff_tendsto]
  have hlim : Tendsto (fun y : ℂ => (L : ℝ)*‖y-z‖) (𝓝 z) (𝓝 0) := by
    simpa using (show Continuous (fun y : ℂ => (L : ℝ)*‖y-z‖) by fun_prop).tendsto z
  apply squeeze_zero' (Eventually.of_forall fun y =>
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) _ hlim
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y = z
  · simp [hy]
  · rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))]
    simpa [show z+(y-z)=y by abel, sq, mul_comm, mul_left_comm, mul_assoc, m] using hb (y-z)

/-- On compactly supported inputs the ordinary logarithmic potential used by
Hall and Ho is the normalized potential plus the input's logarithmic moment. -/
theorem ordinaryPotential_eq_normalized_add (μ : FiniteMeasure ℂ) {C : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) {R : ℝ}
    (hR : ∀ᵐ b ∂(μ : Measure ℂ), ‖b‖ ≤ R) (z : ℂ) :
    (∫ b, Real.log ‖z-b‖ ∂(μ : Measure ℂ)) =
    normalizedPotential μ z + ∫ b, Real.log (max 1 ‖b‖) ∂(μ : Measure ℂ) := by
  have hm : Integrable (fun b : ℂ => Real.log (max 1 ‖b‖)) (μ : Measure ℂ) := by
    apply (integrable_const (Real.log (max 1 R))).mono'
      (((continuous_const.max continuous_norm).log fun b : ℂ =>
        (zero_lt_one.trans_le (le_max_left 1 ‖b‖)).ne').aestronglyMeasurable)
    filter_upwards [hR] with b hb
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_max_left _ _))]
    exact Real.log_le_log (lt_max_of_lt_left zero_lt_one) (max_le_max_left _ hb)
  unfold normalizedPotential
  rw [← integral_add (inputLogKernel_integrable μ hμ z) hm]
  apply integral_congr_ae
  exact ae_of_all _ fun b => (sub_add_cancel _ _).symm

theorem ordinaryPotential_hasFDerivAt_of_bounded_density (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    {R : ℝ} (hR : ∀ᵐ b ∂(μ : Measure ℂ), ‖b‖ ≤ R) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => ∫ b, Real.log ‖w-b‖ ∂(μ : Measure ℂ))
      (realDifferential (inputCauchyTransform μ z)) z := by
  simp_rw [ordinaryPotential_eq_normalized_add μ hμ hR]
  exact (normalizedPotential_hasFDerivAt_of_bounded_density μ hμ hm z).add_const _

/-- Hamilton–Jacobi dynamics of the characteristic potential formed from a
bounded-density input, throughout the short-time disk. -/
theorem boundedDensity_characteristic_pde (μ : FiniteMeasure ℂ) {C L : ℝ≥0}
    (hμ : (μ : Measure ℂ) ≤ C • volume) (hm : LipschitzWith L (inputCauchyTransform μ))
    (x : ℂ × ℂ) (ht : ‖x.1‖ * L < 1) :
    let S := fun y : ℂ × ℂ => 2 * characteristicPotential
      (normalizedPotential μ) (inputCauchyTransform μ) y.1 y.2
    let D := fderiv ℝ S x
    wirtingerComponent D (1,0) (Complex.I,0) =
      (wirtingerComponent D (0,1) (0,Complex.I))^2 / 2 :=
  characteristic_pde hm (normalizedPotential_hasFDerivAt_of_bounded_density μ hμ hm) x ht

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactDerivativeBarrier
import ZeroEvolution.ContactExterior
import ZeroEvolution.HeatTransferEscape
import ZeroEvolution.PreparationExistence

noncomputable section
open Set Filter MeasureTheory Polynomial Real Complex Metric
open scoped Topology
namespace ZeroEvolution

@[simp] theorem finitePoles_compactify (μ : FiniteMeasure ℂ) : finitePoles (compactifyPoles μ)=μ := by
  apply FiniteMeasure.toMeasure_injective
  exact includePole_openEmbedding.measurableEmbedding.comap_map _

theorem canonicalPotential_le_loop_sup (μ : FiniteMeasure ℂ) (hm : μ.mass=1) (w : ℂ) (γ : EnclosingLoop 0) :
    canonicalPotential μ w ≤ ⨆ s : ℝ, canonicalPotential μ (w+γ.path s) := by
  obtain ⟨P,hP⟩ := exists_preparation μ hm
  have h0 (n : ℕ) : macDerivative 0 (P n)=P n := by simp [macDerivative]
  have hweak := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP.2 includePole_openEmbedding.continuous
  have h := derivative_cluster_le_barrier (w := w) (t := 0) (d := id) (k := fun _ => 0)
    (fun i => (hP.1 i).1) (fun i => (hP.1 i).2.le) tendsto_id (by simp) hP.2
    (by simpa only [h0] using fun n => (hP.1 n).1)
    (σ := compactifyPoles μ) (by simpa only [h0,compactifyPoles,id_eq] using hweak)
    (c := 0) (by simp [h0,logOffset])
  apply (show canonicalPotential μ w ≤ derivativeBarrier μ w 0 by simpa using h).trans
  exact (iInf_le _ γ).trans_eq (by simp)

theorem EnclosingLoop.positive_ray (γ : EnclosingLoop 0) :
    ∃ s : ℝ, γ.path s = (‖γ.path s‖:ℂ) := by
  let n := ⌈γ.angle 0/(2*Real.pi)⌉
  have h1 : γ.angle 1=γ.angle 0+2*Real.pi := by simpa using γ.wind 0
  have hlo : γ.angle 0 ≤ n*(2*Real.pi) := (div_le_iff₀ two_pi_pos).mp (Int.le_ceil _)
  have hhi := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (γ.angle 0/(2*Real.pi))) two_pi_pos
  have hhi' : (n:ℝ)*(2*Real.pi) ≤ γ.angle 1 := by rw [h1]; dsimp [n]; rw [add_mul,div_mul_cancel₀ _ two_pi_pos.ne',one_mul] at hhi; exact hhi.le
  obtain ⟨s,hs⟩ := intermediate_value_univ 0 1 γ.angle_cont ⟨hlo,hhi'⟩
  refine ⟨s,Complex.ext ?_ ?_⟩
  · simpa [hs,Real.cos_int_mul_two_pi] using γ.re_eq s
  · have hsin : Real.sin (n*(2*Real.pi))=0 := by simpa using Real.sin_add_int_mul_two_pi 0 n
    simpa [hs,hsin] using γ.im_eq s

/-- The normalized potential on an almost-everywhere horizontal line has
enough growth to absorb any logarithmic penalty with coefficient ≤ 1/4. -/
private theorem canonical_positive_ray_growth (μ : FiniteMeasure ℂ) (hm : μ.mass=1) :
    ∀ᵐ w : ℂ, ∀ b : ℝ, ∀ᶠ r : ℝ in atTop,
      ((b+(1/4)*Real.log r:ℝ):EReal) ≤ canonicalPotential μ (w+r) := by
  have good := (horizontal_log_slope μ).and ((good_horizontal_ordinates μ).and (good_ordinate_heat_lower μ))
  have H := (Measure.quasiMeasurePreserving_snd (μ := (volume:Measure ℝ)) (ν := volume)).tendsto_ae.eventually good
  filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually H]
    with w ⟨hs,hord,hl⟩
  change ∀ b : ℝ, ∀ᶠ r : ℝ in atTop, _
  intro b
  have hnorm : Tendsto (fun x : ℝ => ‖w+x‖) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [eventually_ge_atTop (M-w.re)] with r hr
    linarith [Complex.re_le_norm (w+(r:ℂ)),show (w+(r:ℂ)).re=w.re+r by simp]
  have ht := hs (fun r : ℝ => w+r) (fun r => by simp) hnorm
  rw [hm,NNReal.coe_one] at ht
  obtain ⟨_,hi⟩ := hl w rfl 1 zero_lt_one
  filter_upwards [ht.eventually_const_lt (by norm_num : (1/2:ℝ)<1),hnorm.eventually_gt_atTop 0,
      Real.tendsto_log_atTop.eventually_gt_atTop (4*b+2*Real.log 2),eventually_ge_atTop (max 1 (2*‖w‖))] with r hr hnr hlog hr'
  have hval := canonicalPotential_of_integrable μ (w+r) (hord.2.mono fun a ha => by
    intro e
    apply ha
    change w.im = a.im
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using congrArg Complex.im e.symm) (hi r).1
  rw [hval,EReal.coe_le_coe_iff]
  have hden : 0 < Real.log (1+‖w+r‖) := Real.log_pos (by linarith)
  have hr₁ := (lt_div_iff₀ hden).mp hr
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left ..).trans hr')
  have hrs : r ≤ 2*(1+‖w+(r:ℂ)‖) := by
    have e : ‖(r:ℂ)‖ ≤ ‖w+(r:ℂ)‖+‖w‖ := by simpa using norm_sub_le (w+(r:ℂ)) w
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrp] at e
    linarith [show 2*‖w‖ ≤ r from (le_max_right ..).trans hr']
  have h := Real.log_le_log hrp hrs
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  linarith

/-- As the positive differentiation fraction decreases to zero, the
barrier is at least the initial potential in the limit at almost every
center. This assertion does not use the singularity hypothesis. -/
theorem derivativeBarrier_lower_near_zero (μ : FiniteMeasure ℂ) (hm : μ.mass=1) :
    ∀ᵐ w : ℂ, ∀ b : ℝ, (b:EReal)<canonicalPotential μ w →
      ∀ᶠ t in 𝓝[>] (0:ℝ), (b:EReal) ≤ derivativeBarrier μ w t := by
  filter_upwards [canonical_positive_ray_growth μ hm] with w hRay
  intro b hbw
  obtain ⟨a,hba,haw⟩ := EReal.exists_between_coe_real hbw
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hRay b)
  obtain ⟨R,hR,hRp,hcircle⟩ := canonicalPotential_good_superlog_circles μ w
    (t := 1/4) (by rw [hm]; norm_num) b (max 2 X)
  have hR1 : 1 < R := lt_of_lt_of_le (by norm_num) ((le_max_left ..).trans hR)
  have hlR := Real.log_pos hR1
  have hab := EReal.coe_lt_coe_iff.mp hba
  filter_upwards [Ioc_mem_nhdsGT (show 0 < min (1/4:ℝ) ((a-b)/Real.log R) by positivity)] with t ht
  have htm := ht.2.trans (min_le_left ..)
  have htt := (le_div_iff₀ hlR).mp (ht.2.trans (min_le_right ..))
  apply le_iInf
  intro γ
  let U := canonicalPotential μ
  let f (s : ℝ) := U (w+γ.path s)-((t*Real.log ‖γ.path s‖:ℝ):EReal)
  have bound (s : ℝ) (h : ((b+t*Real.log ‖γ.path s‖:ℝ):EReal) ≤ U (w+γ.path s)) : (b:EReal) ≤ ⨆ i, f i := by
    apply le_iSup_of_le s
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mpr (by simpa only [← EReal.coe_add] using h)
  by_cases cross : ∃ s, ‖γ.path s‖=R
  · obtain ⟨s,hs⟩ := cross
    apply bound s
    have hc := hcircle (w+γ.path s) (by simpa using hs)
    rw [hs]
    exact (EReal.coe_le_coe (by nlinarith [mul_le_mul_of_nonneg_right htm hlR.le])).trans hc.le
  obtain ⟨s,hs⟩ := γ.positive_ray
  by_cases hfar : R ≤ ‖γ.path s‖
  · apply bound s
    have hlog := Real.log_nonneg (hR1.le.trans hfar)
    have h := hX _ (((le_max_right ..).trans hR).trans hfar)
    change _ ≤ canonicalPotential μ (w+γ.path s)
    conv_rhs => rw [hs]
    exact (EReal.coe_le_coe (add_le_add_right (mul_le_mul_of_nonneg_right htm hlog) b)).trans h
  · have hall (u : ℝ) : ‖γ.path u‖ ≤ R := by
      by_contra! hu
      obtain ⟨v,hv⟩ := intermediate_value_univ s u γ.smooth.continuous.norm ⟨(lt_of_not_ge hfar).le,hu.le⟩
      exact cross ⟨v,hv⟩
    have htt' := canonicalPotential_le_loop_sup μ hm w γ
    obtain ⟨u,hu⟩ := lt_iSup_iff.mp (haw.trans_le htt')
    apply bound u
    have hn : 0<‖γ.path u‖ := norm_pos_iff.mpr (by simpa using γ.avoids u)
    have hb' : b+t*Real.log ‖γ.path u‖ ≤ a := by
      linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hn (hall u)) ht.1.le]
    exact (EReal.coe_le_coe hb').trans hu.le

end ZeroEvolution

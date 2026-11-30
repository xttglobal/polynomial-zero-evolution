/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicirclePrimitive
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Set Filter MeasureTheory Complex Metric
open scoped Topology
namespace ZeroEvolution

theorem semicirclePotential_far_field {d : ℝ} (hd : 0 < d) {ι : Type*} {l : Filter ι}
    {z : ι → ℂ} (hz : Tendsto (fun n => ‖z n‖) l atTop) :
    Tendsto (fun n => semicirclePotential d hd (z n) - Real.log ‖z n‖) l (𝓝 0) := by
  let μ := semicircle d hd
  let A := 2*Real.sqrt d
  have hm : (μ : Measure ℝ).real univ = 1 := by
    change (μ.mass : ℝ) = 1
    exact_mod_cast (semicircle_transform hd).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hlog⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log one_ne_zero)
    (ε/2) (half_pos hε)
  have ht := ((tendsto_const_nhds (x := A)).div_atTop hz).eventually_lt_const hδ
  filter_upwards [ht, hz.eventually_gt_atTop (max A 0)] with n hn hn'
  let w := z n
  have hw : 0 < ‖w‖ := (le_max_right _ _).trans_lt hn'
  have hb : A < ‖w‖ := (le_max_left _ _).trans_lt hn'
  have hin (x : ℝ) (hx : |x| ≤ A) : w-(x:ℂ) ≠ 0 := by
    intro h
    apply hb.not_ge
    simpa [sub_eq_zero.mp h] using hx
  have hinteg : Integrable (fun x : ℝ => Real.log ‖w-x‖) (μ : Measure ℝ) := by
    have hS : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-A) A :=
      (semicircle_support hd).mono fun _ h => abs_le.mp h
    have hc : ContinuousOn (fun x : ℝ => Real.log ‖w-x‖) (Icc (-A) A) := by
      apply ContinuousOn.log (by fun_prop)
      exact fun x hx => norm_ne_zero_iff.mpr (hin x (abs_le.mpr hx))
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hS] using
      hc.integrableOn_compact (μ := (μ : Measure ℝ)) isCompact_Icc
  have he : semicirclePotential d hd w - Real.log ‖w‖ =
      ∫ x : ℝ, Real.log ‖w-x‖ - Real.log ‖w‖ ∂(μ : Measure ℝ) := by
    rw [integral_sub hinteg (integrable_const _), integral_const, hm, one_smul]
    rfl
  have hbound : ∀ᵐ (x : ℝ) ∂(μ : Measure ℝ), ‖Real.log ‖w-(x:ℂ)‖ - Real.log ‖w‖‖ ≤ ε/2 := by
    filter_upwards [semicircle_support hd] with x hx
    have hrev := abs_norm_sub_norm_le (w-(x:ℂ)) w
    have hre : |‖w-(x:ℂ)‖ - ‖w‖| ≤ A := hrev.trans (by simpa using hx)
    have hrat : dist (‖w-(x:ℂ)‖/‖w‖) 1 < δ := by
      rw [Real.dist_eq, div_sub_one hw.ne', abs_div, abs_of_pos hw]
      exact (div_le_div_of_nonneg_right hre hw.le).trans_lt hn
    simpa [Real.dist_eq, Real.log_div (norm_ne_zero_iff.mpr (hin x hx)) hw.ne',
      Real.norm_eq_abs] using (hlog hrat).le
  rw [dist_zero_right, he]
  exact (norm_integral_le_of_norm_le_const hbound).trans_lt (by rw [hm, mul_one]; exact half_lt_self hε)

private def exteriorConstant (d : ℝ) (hd : 0 < d) (p : ℂ) :=
  semicircleComplexLog d hd (joukowski d p) - Complex.log p - (d:ℂ)/2*p⁻¹^2

private theorem exteriorConstant_on_ray {d : ℝ} (hd : 0 < d) {p : ℂ}
    (hp : Real.sqrt d < ‖p‖) (hi : p.im ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    exteriorConstant d hd ((r:ℂ)*p) = exteriorConstant d hd p := by
  let f (x : ℝ) := exteriorConstant d hd ((x:ℂ)*p)
  have hf (x : ℝ) (hx : x ∈ Ici 1) : HasDerivAt f 0 x := by
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hq : Real.sqrt d < ‖(x:ℂ)*p‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx']
      exact hp.trans_le (le_mul_of_one_le_left (norm_nonneg p) hx)
    have hqi : ((x:ℂ)*p).im ≠ 0 := by simpa using mul_ne_zero hx'.ne' hi
    have H := (exterior_primitive_deriv hd hq hqi).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).mul_const p)
    simpa only [f, exteriorConstant, Function.comp_def, id_eq, zero_mul] using H.comp_ofReal
  have H := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt) (C := 0) (fun _ _ => by simp)
    (self_mem_Ici (a := (1:ℝ))) (show r ∈ Ici 1 from hr)
  have hfr : f r = f 1 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using H))
  simpa only [f, Complex.ofReal_one, one_mul] using hfr


/-- Semicircle potential with its additive constant fixed at infinity. -/
theorem semicirclePotential_exterior {d : ℝ} (hd : 0 < d) {p : ℂ}
    (hp : Real.sqrt d < ‖p‖) (hi : p.im ≠ 0) :
    semicirclePotential d hd (joukowski d p) = Real.log ‖p‖ + d/2*(p⁻¹^2).re := by
  have hp₀ : 0 < ‖p‖ := (Real.sqrt_nonneg d).trans_lt hp
  let q (n : ℕ) : ℂ := n*p
  let u (n : ℕ) : ℂ := 1 + (d:ℂ)*(q n)⁻¹^2
  let w (n : ℕ) := joukowski d (q n)
  have hq : Tendsto (fun n => ‖q n‖) atTop atTop := by
    simpa [q] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp₀
  have hinv : Tendsto (fun n => (q n)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hq
  have hu : Tendsto u atTop (𝓝 1) := by simpa [u] using ((hinv.pow 2).const_mul (d:ℂ)).const_add 1
  have eq (n : ℕ) (hn : n ≠ 0) : w n = u n * q n := by
    have hn' : q n ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) (norm_pos_iff.mp hp₀)
    dsimp only [w, u, joukowski]
    field_simp
  have hw : Tendsto (fun n => ‖w n‖) atTop atTop := by
    have hnorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 1) := by simpa using hu.norm
    apply (hnorm.pos_mul_atTop zero_lt_one hq).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change ‖u n‖ * ‖q n‖ = ‖w n‖
    exact ((congrArg norm (eq n hn.ne')).trans (norm_mul _ _)).symm
  have hcorr : Tendsto (fun n => Real.log ‖w n‖ - Real.log ‖q n‖) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n => ‖u n‖) atTop (𝓝 1) := by simpa using hu.norm
    have hlog : Tendsto (fun n => Real.log ‖u n‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuousAt_log one_ne_zero |>.tendsto.comp hnorm
    apply hlog.congr'
    filter_upwards [eventually_gt_atTop 0, hq.eventually_gt_atTop 0,
      hnorm.eventually_const_lt zero_lt_one] with n hn hnq hnu
    rw [eq n hn.ne', norm_mul, Real.log_mul hnu.ne' hnq.ne']
    ring
  have hmain := (semicirclePotential_far_field hd hw).add hcorr
  have hterm := ((Complex.continuous_re.continuousAt.tendsto.comp (hinv.pow 2)).const_mul (d/2))
  have hlim : Tendsto (fun n => (exteriorConstant d hd (q n)).re) atTop (𝓝 0) := by
    have h := hmain.sub hterm
    simp only [zero_add, zero_pow (by decide : 2 ≠ 0), Complex.zero_re, mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0, hq.eventually_gt_atTop (Real.sqrt d)] with n hn hnq
    have hiq : (q n).im ≠ 0 := by simpa [q] using mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0) hi
    simp [exteriorConstant, Complex.log_re, semicircleComplexLog_re hd (exterior_im hd hnq hiq),
      w, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hconst : Tendsto (fun n => (exteriorConstant d hd (q n)).re) atTop
      (𝓝 (exteriorConstant d hd p).re) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact congrArg Complex.re (exteriorConstant_on_ray hd hp hi (r := n) (by exact_mod_cast hn)).symm
  have h := tendsto_nhds_unique hconst hlim
  simp [exteriorConstant, Complex.log_re, semicircleComplexLog_re hd (exterior_im hd hp hi),
    Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im] at h ⊢
  linarith

end ZeroEvolution

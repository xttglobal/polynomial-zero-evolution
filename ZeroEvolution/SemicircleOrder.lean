/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicircleReal

noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology
namespace ZeroEvolution

theorem semicircle_log_integrable {d : ℝ} (hd : 0 < d) (w : ℂ) :
    Integrable (fun t : ℝ => Real.log ‖w-t‖) (semicircle d hd : Measure ℝ) := by
  by_cases hw : w.im = 0
  · have e : (w.re:ℂ) = w := Complex.ext (by simp) (by simp [hw])
    have h := real_log_dist_integrable hd w.re
    rw [← e]
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
  · simpa [Complex.log_re] using (complexLog_integrable hd hw).re

theorem semicircle_integral_neg {d : ℝ} (hd : 0 < d) (F : ℝ → ℝ) :
    (∫ t : ℝ, F (-t) ∂(semicircle d hd : Measure ℝ)) = ∫ t, F t ∂(semicircle d hd : Measure ℝ) := by
  change (∫ t, F (-t) ∂volume.withDensity _) = ∫ t, F t ∂volume.withDensity _
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold semicircleDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by unfold semicircleDensity; fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa [semicircleDensity] using integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun t => (ENNReal.ofReal (semicircleDensity d t)).toReal • F t)

theorem semicirclePotential_neg {d : ℝ} (hd : 0 < d) (w : ℂ) :
    semicirclePotential d hd (-w) = semicirclePotential d hd w := by
  have eq (t : ℝ) : ‖-w-(t:ℂ)‖ = ‖w-(-t:ℝ)‖ := by push_cast; rw [← norm_neg (w-(-(t:ℂ))), neg_sub]; abel_nf
  simpa [semicirclePotential,eq] using semicircle_integral_neg hd (fun t => Real.log ‖w-(t:ℂ)‖)

theorem semicirclePotential_conj {d : ℝ} (hd : 0 < d) (w : ℂ) :
    semicirclePotential d hd (star w) = semicirclePotential d hd w := by
  unfold semicirclePotential
  apply integral_congr_ae
  exact .of_forall fun t => by
    have e : star w-(t:ℂ) = star (w-(t:ℂ)) := by simp
    change Real.log ‖star w-(t:ℂ)‖ = _
    rw [e,norm_star]

theorem semicirclePotential_re_le {d : ℝ} (hd : 0 < d) (w : ℂ) :
    semicirclePotential d hd (w.re:ℂ) ≤ semicirclePotential d hd w := by
  apply integral_mono_ae (semicircle_log_integrable hd _) (semicircle_log_integrable hd _)
  have hn : ∀ᵐ t ∂(semicircle d hd : Measure ℝ), t ≠ w.re :=
    (withDensity_absolutelyContinuous volume _).ae_le (volume.ae_ne w.re)
  filter_upwards [hn] with t ht
  have hi : (w.re:ℂ)-(t:ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ht.symm
  apply Real.log_le_log (norm_pos_iff.mpr hi)
  simpa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using Complex.abs_re_le_norm (w-(t:ℂ))

theorem semicirclePotential_unit {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : ‖w‖ = 1) :
    semicirclePotential d hd 1 ≤ semicirclePotential d hd w := by
  let μ := (semicircle d hd : Measure ℝ)
  let L (u : ℂ) (t : ℝ) := Real.log ‖u-(t:ℂ)‖
  have hs (u : ℂ) : (∫ t, L u t+L (-u) t ∂μ) = 2*semicirclePotential d hd u := by
    rw [integral_add (semicircle_log_integrable hd u) (semicircle_log_integrable hd (-u))]
    change semicirclePotential d hd u + semicirclePotential d hd (-u) = _
    rw [semicirclePotential_neg]; ring
  have hn (t : ℝ) : ∀ᵐ x ∂μ, x ≠ t :=
    (withDensity_absolutelyContinuous volume _).ae_le (volume.ae_ne t)
  have id (u : ℂ) (t : ℝ) (ha : u-(t:ℂ) ≠ 0) (hb : u+(t:ℂ) ≠ 0) :
      L u t+L (-u) t = Real.log ‖(u-t)*(u+t)‖ := by
    rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
    simp only [L,show -u-(t:ℂ) = -(u+t) by ring,norm_neg]
  have H : ∀ᵐ t ∂μ, L 1 t+L (-1) t ≤ L w t+L (-w) t := by
    filter_upwards [hn 1,hn (-1),hn w.re,hn (-w.re)] with t h₁ h₂ h₃ h₄
    have a : (1:ℂ)-(t:ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h₁.symm
    have b : (1:ℂ)+(t:ℂ) ≠ 0 := by exact_mod_cast (by intro e; apply h₂; linarith : 1+t ≠ 0)
    have c : w-(t:ℂ) ≠ 0 := by intro e; apply h₃; simpa using (congrArg Complex.re (sub_eq_zero.mp e)).symm
    have e : w+(t:ℂ) ≠ 0 := by intro eq; apply h₄; have hh := congrArg Complex.re eq; simp at hh; linarith
    rw [id 1 t a b, id w t c e]
    apply Real.log_le_log (norm_pos_iff.mpr (mul_ne_zero a b))
    have H : ((1:ℂ)-t)*(1+t) = ((1-t^2:ℝ):ℂ) := by push_cast; ring
    rw [H,Complex.norm_real,Real.norm_eq_abs]
    exact circle_paired_factors hw t
  have hh := integral_mono_ae ((semicircle_log_integrable hd 1).add (semicircle_log_integrable hd (-1)))
    ((semicircle_log_integrable hd w).add (semicircle_log_integrable hd (-w))) H
  change (∫ t, L 1 t + L (-1) t ∂μ) ≤ ∫ t, L w t + L (-w) t ∂μ at hh
  rw [hs,hs] at hh
  linarith


/-- Monotonicity along every vertical half-line, including its starting
point on the support. -/
theorem semicirclePotential_vertical_mono {d : ℝ} (hd : 0 < d) (x : ℝ) {y v : ℝ}
    (hy : |y| ≤ |v|) : semicirclePotential d hd ((x:ℂ)+(y:ℂ)*I) ≤
      semicirclePotential d hd ((x:ℂ)+(v:ℂ)*I) := by
  apply integral_mono_ae (semicircle_log_integrable hd _) (semicircle_log_integrable hd _)
  have hn : ∀ᵐ t ∂(semicircle d hd : Measure ℝ), t ≠ x :=
    (withDensity_absolutelyContinuous volume _).ae_le (volume.ae_ne x)
  filter_upwards [hn] with t ht
  have h : (x:ℂ)+(y:ℂ)*I-t ≠ 0 := by
    intro e
    have h' := congrArg Complex.re e
    simp at h'
    exact ht (by linarith)
  apply Real.log_le_log (norm_pos_iff.mpr h)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have e := (sq_le_sq₀ (abs_nonneg y) (abs_nonneg v)).mpr hy
  simp only [sq_abs] at e
  simp [Complex.sq_norm,Complex.normSq_apply,← sq]
  linarith

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicircleReal
import ZeroEvolution.HeatModeTies
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ZeroEvolution

private theorem label_quadratic {d : ℝ} (hd : 0 < d) {w : ℂ} (hr : 0 ≤ w.re) (hi : 0 < w.im) :
    upperLabel d w ^ 2 - w*upperLabel d w + d = 0 := by
  obtain ⟨hq,_,hqi⟩ := upperLabel_exterior hd hr hi
  let p := upperLabel d w
  have hp : p ≠ 0 := fun e => by change 0 < p.im at hqi; simp [e] at hqi
  have he := congrArg (·*p) hq
  change (p+(d:ℂ)/p)*p = w*p at he
  rw [add_mul,div_mul_cancel₀ _ hp] at he
  change p^2-w*p+d = 0
  linear_combination he

private theorem label_time_continuous (h : ℝ) (w : ℂ) :
    Continuous (fun t : ℝ => upperLabel (h*t) w) := by
  unfold upperLabel
  apply Continuous.div_const
  apply continuous_const.add
  exact upperRadical_continuous.comp (by fun_prop)

private theorem label_time_deriv {h s : ℝ} (hh : 0 < h) (hs : 0 < s) {w : ℂ}
    (hr : 0 ≤ w.re) (hi : 0 < w.im) :
    HasDerivAt (fun t : ℝ => upperLabel (h*t) w) (-(h:ℂ)/(2*upperLabel (h*s) w-w)) s := by
  let p (t : ℝ) := upperLabel (h*t) w
  have eq (t : ℝ) (ht : 0 < t) := label_quadratic (mul_pos hh ht) hr hi
  have hp := upperLabel_exterior (mul_pos hh hs) hr hi
  have hd : 2*p s-w ≠ 0 := by
    intro e
    have hw : w = 2*p s := (sub_eq_zero.mp e).symm
    have H := eq s hs
    change p s^2-w*p s+(↑(h*s):ℂ) = 0 at H
    rw [hw] at H
    have he : p s^2 = (h*s:ℝ) := by linear_combination -H
    have he' := congrArg norm he
    have hs' := hp.2.1
    simp [Complex.norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,abs_of_pos hs] at he'
    change Real.sqrt (h*s) < ‖p s‖ at hs'
    nlinarith [Real.sq_sqrt (mul_pos hh hs).le,Real.sqrt_nonneg (h*s),norm_nonneg (p s)]
  have hc : ContinuousAt p s := (label_time_continuous h w).continuousAt
  have hg : ContinuousAt (fun t => p t + p s-w) s := (hc.add (continuousAt_const (y := p s))).sub continuousAt_const
  have hden : p s+p s-w ≠ 0 := by simpa [two_mul] using hd
  have hlim := (continuousAt_const (y := -(h:ℂ))).div hg hden
  rw [hasDerivAt_iff_tendsto_slope]
  apply (by simpa [two_mul,Pi.div_def] using hlim.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun t => -(h:ℂ)/(p t+p s-w)) (𝓝[≠] s) (𝓝 (-(h:ℂ)/(2*p s-w)))).congr'
  filter_upwards [self_mem_nhdsWithin, (hg.eventually_ne hden).filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds hs).filter_mono nhdsWithin_le_nhds] with t hts hne ht
  have he : (p t+p s-w)*(p t-p s) = -(h:ℂ)*((t:ℂ)-s) := by
    have H := eq t ht
    have H' := eq s hs
    change p t^2-w*p t+(↑(h*t):ℂ) = 0 at H
    change p s^2-w*p s+(↑(h*s):ℂ) = 0 at H'
    push_cast at H H'
    linear_combination H-H'
  have hn : (t:ℂ)-(s:ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (show t ≠ s from hts)
  change -(h:ℂ)/(p t+p s-w) = (t-s)⁻¹ • (p t-p s)
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub]
  field_simp
  linear_combination -he

private def labelMode (h : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ) * Complex.log (upperLabel (h*t) w) + (h:ℂ)/2 * ((t:ℂ)/upperLabel (h*t) w)^2

private theorem labelMode_agrees {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) {w : ℂ}
    (hr : 0 ≤ w.re) (hi : 0 < w.im) : heatMode h t w = (labelMode h w t).re := by
  rcases eq_or_lt_of_le ht with e|hpos
  · subst t
    simp [heatMode,labelMode]
  have hd := mul_pos hh hpos
  obtain ⟨he,hn,hi'⟩ := upperLabel_exterior hd hr hi
  have H := semicirclePotential_exterior hd hn hi'.ne'
  rw [he] at H
  simp [heatMode,hd,labelMode,H,Complex.mul_re,Complex.log_re,div_eq_mul_inv,mul_pow,
    ← Complex.ofReal_pow]
  ring

/-- At a fixed nonreal target in the first quadrant the derivative with
respect to the surviving degree fraction is the log of the exterior label norm. -/
theorem heatMode_deriv_fraction {h s : ℝ} (hh : 0 < h) (hs : 0 < s) {w : ℂ}
    (hr : 0 ≤ w.re) (hi : 0 < w.im) :
    HasDerivAt (fun t => heatMode h t w) (Real.log ‖upperLabel (h*s) w‖) s := by
  let p (t : ℝ) := upperLabel (h*t) w
  have hp := label_time_deriv hh hs hr hi
  have hq := upperLabel_exterior (mul_pos hh hs) hr hi
  have hn : p s ≠ 0 := by intro e; have H : 0 < (p s).im := hq.2.2; simp [e] at H
  have hslit : p s ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hq.2.2.ne')
  have hid := (hasDerivAt_id s).ofReal_comp
  have H := (hid.mul (hp.clog_real hslit)).add (((hid.div hp hn).pow 2).const_mul ((h:ℂ)/2))
  have H' : HasDerivAt (labelMode h w) (Complex.log (p s)) s := by
    apply H.congr_deriv
    change ((1:ℝ):ℂ) * Complex.log (p s) + (s:ℂ)*(-(h:ℂ)/(2*p s-w)/p s) +
      (h:ℂ)/2 * (2*((s:ℂ)/p s)^1 * ((((1:ℝ):ℂ)*p s - (s:ℂ)*(-(h:ℂ)/(2*p s-w)))/(p s)^2)) = _
    have he := hq.1
    change p s+(↑(h*s):ℂ)/p s = w at he
    push_cast at he
    have hden : p s^2 ≠ (h:ℂ)*s := by
      intro e
      have H := congrArg norm e
      simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,abs_of_pos hs] at H
      have H' : Real.sqrt (h*s) < ‖p s‖ := hq.2.1
      nlinarith [Real.sq_sqrt (mul_pos hh hs).le,Real.sqrt_nonneg (h*s),norm_nonneg (p s)]
    rw [← he]
    have hden' : p s^2-(s:ℂ)*h ≠ 0 := sub_ne_zero.mpr (by simpa [mul_comm] using hden)
    field_simp [sub_ne_zero.mpr hden] <;> ring_nf <;> push_cast <;> field_simp [hden'] <;> ring
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s H'
  apply (by simpa [Complex.log_re,Function.comp_def] using hreal :
    HasDerivAt (fun t => (labelMode h w t).re) (Real.log ‖p s‖) s).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact labelMode_agrees hh ht.le hr hi


private theorem label_nonzero {h : ℝ} {w : ℂ} (hi : 0 < w.im) (t : ℝ) :
    upperLabel (h*t) w ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  right
  apply ne_of_gt
  simp only [upperLabel,Complex.div_ofNat_im,Complex.add_im]
  exact div_pos (add_pos_of_pos_of_nonneg hi (Real.sqrt_nonneg _)) (by norm_num)

theorem heatMode_fraction_continuous {h : ℝ} (hh : 0 < h) {w : ℂ} (hr : 0 ≤ w.re) (hi : 0 < w.im) :
    ContinuousOn (fun t => heatMode h t w) (Ici 0) := by
  let p (t : ℝ) := upperLabel (h*t) w
  have hp := label_time_continuous h w
  have hn (t : ℝ) : p t ≠ 0 := slitPlane_ne_zero (label_nonzero hi t)
  have hlog : Continuous (fun t => Complex.log (p t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.hasDerivAt_log (label_nonzero (h := h) hi t)).continuousAt.comp (f := p) hp.continuousAt
  have H : Continuous (labelMode h w) :=
    (Complex.continuous_ofReal.mul hlog).add (continuous_const.mul ((Complex.continuous_ofReal.div hp hn).pow 2))
  exact (Complex.continuous_re.comp H).continuousOn.congr (fun t ht => labelMode_agrees hh ht hr hi)

/-- The endpoint envelope dominates every degree fraction inside the unit
target disk. The proof is a scalar maximization in the surviving fraction. -/
theorem heatMode_disk_first_quadrant {h s : ℝ} (hh : 0 < h) (hs : s ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hr : 0 ≤ w.re) (hi : 0 < w.im) (hw : ‖w‖ ≤ 1) :
    heatMode h s w ≤ max 0 (heatMode h 1 w) := by
  have hc := (heatMode_fraction_continuous hh hr hi).mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
  obtain ⟨q,hq,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  apply (hmax hs).trans
  rcases eq_or_lt_of_le hq.1 with eq|h₀
  · simp [← eq,heatMode]
  rcases eq_or_lt_of_le hq.2 with eq|h₁
  · rw [eq]; exact le_max_right .. 
  have hl := hmax.isLocalMax (Icc_mem_nhds h₀ h₁)
  have hD := heatMode_deriv_fraction hh h₀ hr hi
  have hlog : Real.log ‖upperLabel (h*q) w‖ = 0 := hD.deriv.symm.trans hl.deriv_eq_zero
  obtain ⟨he,hp,hi'⟩ := upperLabel_exterior (mul_pos hh h₀) hr hi
  have hnorm : ‖upperLabel (h*q) w‖ = 1 := by
    rcases Real.log_eq_zero.mp hlog with H|H|H
    · linarith [Real.sqrt_nonneg (h*q)]
    · exact H
    · linarith [norm_nonneg (upperLabel (h*q) w)]
  have hle := stationary_disk_height hnorm (mul_pos hh h₀) (show ‖joukowski (h*q) (upperLabel (h*q) w)‖ ≤ 1 by rwa [he])
  have heq := semicirclePotential_exterior (mul_pos hh h₀) hp hi'.ne'
  rw [he] at heq
  exact (show heatMode h q w ≤ 0 by
    simpa [heatMode,mul_pos hh h₀,heq] using mul_nonpos_of_nonneg_of_nonpos h₀.le hle).trans (le_max_left ..)

end ZeroEvolution

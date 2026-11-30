/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferGaussianContour
import ZeroEvolution.HeatTransferLaplace
import ZeroEvolution.HeatTransferComparison

noncomputable section
open Complex Filter Polynomial Set MeasureTheory Metric
open scoped Topology
namespace ZeroEvolution

private theorem contour_tail_cutoff (γ : HeatContour) {h : ℝ} (hh : 0 < h) (w : ℂ) (s : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∉ Icc (-R) R, ∀ n : ℕ, 0 < n → ∀ P : ℂ[X],
      P ≠ 0 → P.natDegree ≤ n → ∀ v ∈ closedBall w 1,
        ‖polynomialHeatIntegrand P v (n/(2*h)) (γ.path y)*deriv γ.path y‖ ≤
          (radialMahler P 1*Real.exp (n*s))*Real.exp (-(1/(8*h))*y^2) := by
  obtain ⟨a,ha⟩ := γ.lower_tail
  obtain ⟨b,hb⟩ := γ.upper_tail
  obtain ⟨A,hA⟩ := eventually_atBot.mp ha
  obtain ⟨B,hB⟩ := eventually_atTop.mp hb
  have ha' := heat_weighted_tail hh a w s
  have hb' := heat_weighted_tail hh b w s
  rw [cocompact_eq_atBot_atTop,eventually_sup] at ha' hb'
  obtain ⟨C,hC⟩ := eventually_atBot.mp ha'.1
  obtain ⟨D,hD⟩ := eventually_atTop.mp hb'.2
  let R := max (max (-A) B) (max (-C) D)+1+|max (max (-A) B) (max (-C) D)|
  have hR : max (max (-A) B) (max (-C) D) < R := by dsimp [R];linarith [abs_nonneg (max (max (-A) B) (max (-C) D))]
  have hpos : 0 < R := by dsimp [R];linarith [neg_abs_le (max (max (-A) B) (max (-C) D))]
  refine ⟨R,hpos,?_⟩
  intro y hy n hn P hp hd v hv
  have affine (c : ℂ) (he : γ.path =ᶠ[𝓝 y] fun x : ℝ => c+x*I) : deriv γ.path y = I := by
    rw [he.deriv_eq]
    simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const I).const_add c).deriv
  rcases lt_or_ge y (-R) with hl|hl
  · have hyA : y < A := by linarith [(le_max_left (-A) B).trans (le_max_left _ (max (-C) D))]
    have hyC : y ≤ C := by linarith [(le_max_left (-C) D).trans (le_max_right (max (-A) B) _)]
    have he : γ.path =ᶠ[𝓝 y] fun x : ℝ => a+x*I :=
      Filter.Eventually.mono (show ∀ᶠ x in 𝓝 y, x < A from Iio_mem_nhds hyA) fun x hx => hA x hx.le
    rw [norm_mul,affine a he,Complex.norm_I,mul_one,he.eq_of_nhds]
    exact hC y hyC n hn P hp hd v hv
  · have hu : R < y := lt_of_not_ge fun h => hy ⟨hl,h⟩
    have hyB : B < y := by linarith [(le_max_right (-A) B).trans (le_max_left _ (max (-C) D))]
    have hyD : D ≤ y := by linarith [(le_max_right (-C) D).trans (le_max_right (max (-A) B) _)]
    have he : γ.path =ᶠ[𝓝 y] fun x : ℝ => b+x*I :=
      Filter.Eventually.mono (show ∀ᶠ x in 𝓝 y, B < x from Ioi_mem_nhds hyB) fun x hx => hB x hx.le
    rw [norm_mul,affine b he,Complex.norm_I,mul_one,he.eq_of_nhds]
    exact hD y hyD n hn P hp hd v hv

private theorem gaussian_prefactor_subexponential {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, (Real.sqrt (2*Real.pi*(h/n)))⁻¹*A ≤ Real.exp (n*ε) := by
  have hgrowth := (tendsto_exp_mul_div_rpow_atTop (1/2) ε hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hgrowth.eventually_ge_atTop (A/Real.sqrt (2*Real.pi*h)),eventually_gt_atTop 0] with n hb hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change _ ≤ Real.exp (ε*n)/(n:ℝ)^(1/(2:ℝ)) at hb
  rw [← Real.sqrt_eq_rpow,le_div_iff₀ (Real.sqrt_pos.mpr hn')] at hb
  rw [← mul_div_assoc,Real.sqrt_div (by positivity),inv_div,mul_comm (n:ℝ) ε]
  calc
    _ = A/Real.sqrt (2*Real.pi*h)*Real.sqrt (n:ℝ) := by ring
    _ ≤ _ := hb

/-- A heat contour whose entire canonical phase is below s gives a common
local exponential rate s for the finite heat outputs. -/
theorem Prepares.heat_contour_rate {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hP : Prepares P μ)
    {h : ℝ} (hh : 0 < h) (γ : HeatContour) (w : ℂ) {s : ℝ}
    (hs : (⨆ y : ℝ, canonicalPotential μ (γ.path y)+((((γ.path y-w)^2).re/(2*h):ℝ):EReal)) < (s:EReal)) :
    LocalExponentialRate id (fun n => radialMahler (P n) 1) (fun n v => (heat n (-h) (P n)).eval v) w s := by
  classical
  obtain ⟨a,ha,has⟩ := EReal.exists_between_coe_real hs
  obtain ⟨R,hR,htail⟩ := contour_tail_cutoff γ hh w a
  let J := Icc (-R) R
  let H (p : ℂ × ℂ) := ((p.1-p.2)^2).re/(2*h)
  have hphase (z : ℂ) (hz : z ∈ γ.path '' J) : canonicalPotential μ z + (H (z,w):EReal) < (a:EReal) := by
    obtain ⟨y,_,rfl⟩ := hz
    exact (le_iSup _ y).trans_lt ha
  obtain ⟨r,hr,hcompact⟩ := hP.compact_weighted_rate (isCompact_Icc.image γ.continuous_path)
    (H := H) (by unfold H;fun_prop) hphase
  let B := J.indicator (fun t : ℝ => ‖deriv γ.path t‖) + (fun t => Real.exp (-(1/(8*h))*t^2))
  have hJ : IntegrableOn (fun t => deriv γ.path t) J := by
    have hi := (γ.integrate_primitive (f := fun _ => (1:ℂ)) (F := id)
      continuous_const (fun z => hasDerivAt_id z) (a := -R) (b := R) (by linarith)).1
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (f := fun t => deriv γ.path t) (by linarith : -R ≤ R)).mp
    simpa only [one_mul] using hi
  have hB : Integrable B := (integrable_indicator_iff measurableSet_Icc).mpr hJ.norm |>.add (integrable_exp_neg_mul_sq (by positivity))
  have hB₀ (t : ℝ) : 0 ≤ B t := by
    dsimp only [B,Pi.add_apply]
    exact add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _) (Real.exp_pos _).le
  refine ⟨min 1 r,lt_min zero_lt_one hr,?_⟩
  filter_upwards [hcompact,gaussian_prefactor_subexponential hh (sub_pos.mpr (EReal.coe_lt_coe_iff.mp has)) (∫ t, B t),
    eventually_gt_atTop 0] with n hn hf hn'
  intro v hv
  let M := radialMahler (P n) 1*Real.exp (n*a)
  have hM : 0 ≤ M := mul_nonneg (radialMahler_pos (hP.1 n).1 zero_lt_one).le (Real.exp_pos _).le
  have hg (t : ℝ) : ‖polynomialHeatIntegrand (P n) v (n/(2*h)) (γ.path t)*deriv γ.path t‖ ≤ M*B t := by
    by_cases ht : t ∈ J
    · have hcompact' := hn v (closedBall_subset_closedBall (min_le_right ..) hv) _ ⟨t,ht,rfl⟩
      have hp : ‖polynomialHeatIntegrand (P n) v (n/(2*h)) (γ.path t)‖ ≤ M := by
        rw [polynomialHeatIntegrand,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
        rw [show (n:ℝ)/(2*h)*((γ.path t-v)^2).re = n*H (γ.path t,v) by dsimp [H];ring]
        exact hcompact'
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      apply mul_le_mul_of_nonneg_left _ hM
      dsimp only [B,Pi.add_apply]
      rw [indicator_of_mem ht]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · have h := htail t ht n hn' (P n) (hP.1 n).1 (hP.1 n).2.le v (closedBall_subset_closedBall (min_le_left ..) hv)
      simpa [B,ht,M] using h
  have hglobal := hB.const_mul M
  have hbound {u : ℝ} (hu : 0 ≤ u) :
      ‖∫ t in -u..u, polynomialHeatIntegrand (P n) v (n/(2*h)) (γ.path t)*deriv γ.path t‖ ≤ M*(∫ t, B t) := by
    have hp : -u ≤ u := by linarith
    apply (intervalIntegral.norm_integral_le_of_norm_le hp (.of_forall fun t _ => hg t) hglobal.intervalIntegrable).trans
    rw [intervalIntegral.integral_of_le hp,← integral_const_mul]
    exact setIntegral_le_integral hglobal (.of_forall fun t => mul_nonneg hM (hB₀ t))
  have hlim := (heat_contour_gaussian hn' hh (P n) (hP.1 n).2.le v γ).norm
  apply (le_of_tendsto hlim ?_).trans
  · change (Real.sqrt (2*Real.pi*(h/n)))⁻¹*(M*(∫ t, B t)) ≤ radialMahler (P n) 1*Real.exp (n*s)
    calc _ = M*((Real.sqrt (2*Real.pi*(h/n)))⁻¹*(∫ t, B t)) := by ring
         _ ≤ M*Real.exp (n*(s-a)) := mul_le_mul_of_nonneg_left hf hM
         _ = _ := by rw [show (n:ℝ)*s=n*a+n*(s-a) by ring,Real.exp_add];dsimp [M];ring
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    rw [norm_div,norm_mul,Complex.norm_I,div_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbound hu) (by positivity)

end ZeroEvolution

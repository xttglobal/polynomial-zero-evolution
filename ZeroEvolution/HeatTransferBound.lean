/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferSymbol
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Polynomial

noncomputable section
open Complex Real Filter Set Metric MeasureTheory
open scoped Topology
namespace ZeroEvolution

/-- Integrating the Euler operator on a radius gains the factor 1/(m+1). -/
private theorem radial_euler_bound {F G : ℂ → ℂ} (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (m : ℕ) (z : ℂ) (M : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖(m+1:ℂ)*F (t*z)+(t*z)*G (t*z)‖ ≤ M) :
    ‖F z‖ ≤ M/(m+1) := by
  let g (t : ℝ) := (t:ℂ)^m * ((m+1:ℂ)*F (t*z)+(t*z)*G (t*z))
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hi : ∫ t in (0:ℝ)..1, g t = F z := by
    have H (t : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)^(m+1)*F (t*z)) (g t) t := by
      apply HasDerivAt.comp_ofReal (e := fun s : ℂ => s^(m+1)*F (s*z))
      convert! (((hasDerivAt_id (t:ℂ)).pow (m+1)).fun_mul
        ((hF (t*z)).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const z))) using 1
      dsimp [g]
      push_cast
      rw [pow_succ]
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
      ((show Continuous g by dsimp [g]; fun_prop).intervalIntegrable 0 1)
  rw [← hi]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, t^m*M := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
        ((show Continuous (fun t : ℝ => t^m*M) by fun_prop).intervalIntegrable 0 1)
      filter_upwards with t ht
      have ht' : 0 ≤ t := ht.1.le
      dsimp only [g]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht']
      exact mul_le_mul_of_nonneg_left (h t ⟨ht',ht.2⟩) (pow_nonneg ht' _)
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_pow]; simp; ring

private theorem radial_exponential_bound {F G : ℂ → ℂ} (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : Continuous G) (z : ℂ) {K : ℝ} (hK : 0 < K) (B : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖G (t*z)‖ ≤ B * Real.exp (K*t*‖z‖)) :
    ‖F z‖ ≤ ‖F 0‖ + B/K*(Real.exp (K*‖z‖)-1) := by
  let g (t : ℝ) := G (t*z)*z
  have hi : ∫ t in (0:ℝ)..1, g t = F z - F 0 := by
    have H (t : ℝ) : HasDerivAt (fun t : ℝ => F (t*z)) (g t) t := by
      simpa [g] using ((hF (t*z)).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const z)).comp_ofReal
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
      ((show Continuous g by dsimp [g]; fun_prop).intervalIntegrable 0 1)
  have H (t : ℝ) : HasDerivAt (fun s => B/K * Real.exp (K*s*‖z‖))
      (B * Real.exp (K*t*‖z‖) * ‖z‖) t := by
    convert! (((((hasDerivAt_id t).const_mul K).mul_const ‖z‖).exp).const_mul (B/K)) using 1
    field_simp
    simp [mul_comm, mul_left_comm, mul_assoc]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t)
    ((show Continuous (fun t : ℝ => B*Real.exp (K*t*‖z‖)*‖z‖) by fun_prop).intervalIntegrable 0 1)
  have hn : ‖∫ t in (0:ℝ)..1, g t‖ ≤ ∫ t in (0:ℝ)..1, B*Real.exp (K*t*‖z‖)*‖z‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      ((show Continuous (fun t : ℝ => B*Real.exp (K*t*‖z‖)*‖z‖) by fun_prop).intervalIntegrable 0 1)
    filter_upwards with t ht
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h t ⟨ht.1.le,ht.2⟩) (norm_nonneg z)
  simp only [mul_one, mul_zero, zero_mul, Real.exp_zero] at he
  rw [hi, he] at hn
  linarith [norm_sub_norm_le (F z) (F 0)]

/-- A weighted maximum on the disk bounds the solution of the corrected
symbol equation without choosing branches of its complex logarithm. -/
private theorem disk_euler_bound {F G H : ℂ → ℂ} (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (H x) x) (hH : Continuous H) {m : ℕ} {V a : ℝ}
    (hV : 0 ≤ V) (ha : 0 < a) (h₀ : ‖F 0‖ ≤ 1)
    (he : ∀ z : ℂ, ‖z‖ ≤ V → ‖(m+1:ℂ)*G z+z*H z‖ ≤
      ((m:ℝ)+1)/2*‖G z‖ + ((m:ℝ)+1)*a*‖F z‖) :
    ∀ z : ℂ, ‖z‖ ≤ V → ‖F z‖ ≤ 2*Real.exp (4*a*‖z‖) := by
  let K := 4*a
  have hK : 0 < K := by dsimp [K]; positivity
  have hcF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  have hcG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  let D := closedBall (0:ℂ) V
  have hDc : IsCompact D := isCompact_closedBall _ _
  have hDn : D.Nonempty := ⟨0, mem_closedBall_self hV⟩
  let wt (f : ℂ → ℂ) (z : ℂ) := ‖f z‖ / Real.exp (K*‖z‖)
  have hw {f : ℂ → ℂ} (hf : Continuous f) : Continuous (wt f) := hf.norm.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨x,hx,hxM⟩ := hDc.exists_isMaxOn hDn (hw hcF).continuousOn
  obtain ⟨y,hy,hyM⟩ := hDc.exists_isMaxOn hDn (hw hcG).continuousOn
  let A := wt F x
  let B := wt G y
  have hA : 0 ≤ A := by dsimp [A, wt]; positivity
  have hB : 0 ≤ B := by dsimp [B, wt]; positivity
  have hFb (z : ℂ) (hz : ‖z‖ ≤ V) : ‖F z‖ ≤ A*Real.exp (K*‖z‖) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hxM (show z ∈ D by simpa [D] using hz))
  have hGb (z : ℂ) (hz : ‖z‖ ≤ V) : ‖G z‖ ≤ B*Real.exp (K*‖z‖) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hyM (show z ∈ D by simpa [D] using hz))
  have norm_seg (z : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      ‖(t:ℂ)*z‖ = t*‖z‖ := by simp [norm_mul, Complex.norm_real, abs_of_nonneg ht.1]
  have xV : ‖x‖ ≤ V := by simpa [D] using hx
  have yV : ‖y‖ ≤ V := by simpa [D] using hy
  have hxI := radial_exponential_bound hF hcG x hK B (fun t ht => by
    have htx := norm_seg x ht
    simpa only [htx, mul_assoc] using hGb ((t:ℂ)*x)
      (by rw [htx]; exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans xV))
  have hAx : A ≤ 1 + B/K := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hex : 1 ≤ Real.exp (K*‖x‖) := Real.one_le_exp (mul_nonneg hK.le (norm_nonneg _))
    nlinarith [div_nonneg hB hK.le]
  let c := ((m:ℝ)+1)/2*B + ((m:ℝ)+1)*a*A
  have heI := radial_euler_bound hG hH m y (c * Real.exp (K*‖y‖)) (fun t ht => by
    let u : ℂ := t*y
    have hnorm : ‖u‖ ≤ ‖y‖ := (norm_seg y ht).trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    have hV' := hnorm.trans yV
    have hex : Real.exp (K*‖u‖) ≤ Real.exp (K*‖y‖) := by gcongr
    calc
      _ ≤ ((m:ℝ)+1)/2*‖G u‖ + ((m:ℝ)+1)*a*‖F u‖ := he u hV'
      _ ≤ ((m:ℝ)+1)/2*(B*Real.exp (K*‖y‖)) + ((m:ℝ)+1)*a*(A*Real.exp (K*‖y‖)) := by
        gcongr
        · exact (hGb u hV').trans (mul_le_mul_of_nonneg_left hex hB)
        · exact (hFb u hV').trans (mul_le_mul_of_nonneg_left hex hA)
      _ = _ := by dsimp [c]; ring)
  have hm0 : 0 < (m:ℝ)+1 := by positivity
  have hBy : B ≤ 2*a*A := by
    have hq : B ≤ c/((m:ℝ)+1) := by
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      simpa only [div_mul_eq_mul_div] using heI
    rw [le_div_iff₀ hm0] at hq
    dsimp [c] at hq
    nlinarith [mul_pos hm0 (show 0 < a from ha)]
  have hA₂ : A ≤ 2 := by
    have hx' : (A-1)*K ≤ B := (le_div_iff₀ hK).mp (by linarith)
    dsimp [K] at hx'
    nlinarith
  intro z hz
  exact (hFb z hz).trans (mul_le_mul_of_nonneg_right hA₂ (Real.exp_pos _).le)

/-- Uniform saddle estimate, with no contour assumptions. For |v| ≤ V ≤ m/10,
the logarithmic cost after the quadratic cancellation is O(V/m + V³/m²). -/
theorem correctedSymbol_bound {m : ℕ} (hm : 0 < m) {V : ℝ} (hV : 0 ≤ V)
    (hsmall : 10*V ≤ m) {z : ℂ} (hz : ‖z‖ ≤ V) :
    ‖correctedSymbol m z‖ ≤ 2*Real.exp (4*((2+8*V^2/m)/m)*‖z‖) := by
  let a := (2+8*V^2/m)/m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha : 0 < a := by dsimp [a]; positivity
  have hF (x : ℂ) : AnalyticAt ℂ (correctedSymbol m) x := by
    unfold correctedSymbol
    exact (by fun_prop : AnalyticAt ℂ (fun v : ℂ => Complex.exp (v^2/m-v)) x).mul
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (binomialExponential m) x (mem_univ x))
  apply disk_euler_bound (m := m) (V := V) (a := a)
    (fun x => (hF x).differentiableAt.hasDerivAt)
    (fun x => (hF x).deriv.differentiableAt.hasDerivAt)
    (continuous_iff_continuousAt.mpr fun x => (hF x).deriv.deriv.continuousAt)
    hV ha (by simp [correctedSymbol_zero]) _ z hz
  intro u hu
  have hODE := correctedSymbol_ode hm.ne' u
  let b : ℂ := 3*u-4*u^2/m
  let c : ℂ := 1-4*u/m-6*u^2/m+4*u^3/(m:ℂ)^2
  have he : (m+1:ℂ)*deriv (correctedSymbol m) u + u*deriv (deriv (correctedSymbol m)) u =
      -(b*deriv (correctedSymbol m) u + c*correctedSymbol m u) := by
    dsimp [b,c]
    linear_combination hODE
  have hr : V/(m:ℝ) ≤ 1/10 := (div_le_iff₀ hm').mpr (by linarith)
  have h2 : V^2/m ≤ V/10 := by
    calc V^2/m = V*(V/m) := by ring
         _ ≤ V*(1/10) := mul_le_mul_of_nonneg_left hr hV
         _ = _ := by ring
  have h3 : V^3/(m:ℝ)^2 ≤ (V^2/m)/10 := by
    calc V^3/(m:ℝ)^2 = V^2/m*(V/m) := by ring
         _ ≤ V^2/m*(1/10) := mul_le_mul_of_nonneg_left hr (by positivity)
         _ = _ := by ring
  have hb : ‖b‖ ≤ ((m:ℝ)+1)/2 := by
    calc ‖b‖ ≤ ‖3*u‖+‖4*u^2/(m:ℂ)‖ := norm_sub_le .. 
         _ ≤ 3*V+4*V^2/m := by simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat,
                                  Complex.norm_natCast]; gcongr
         _ ≤ _ := by rw [mul_div_assoc 4]; linarith
  have hc : ‖c‖ ≤ 2+8*V^2/m := by
    have H := norm_add_le (1-4*u/m-6*u^2/m) (4*u^3/(m:ℂ)^2)
    have H₂ := norm_sub_le (1-4*u/m) (6*u^2/(m:ℂ))
    have H₃ := norm_sub_le (1:ℂ) (4*u/(m:ℂ))
    calc ‖c‖ ≤ 1 + 4*‖u‖/m + 6*‖u‖^2/m + 4*‖u‖^3/(m:ℝ)^2 := by
           simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_natCast,
             norm_one] at H H₂ H₃
           dsimp [c]; linarith
         _ ≤ 1+4*V/m+6*V^2/m+4*V^3/(m:ℝ)^2 := by gcongr
         _ ≤ _ := by rw [mul_div_assoc 4 V, mul_div_assoc 6, mul_div_assoc 4 (V^3), mul_div_assoc 8]; linarith [div_nonneg (sq_nonneg V) hm'.le]
  have ha' : 2+8*V^2/m ≤ ((m:ℝ)+1)*a := by
    have he : (m:ℝ)*a = 2+8*V^2/m := by dsimp [a]; field_simp
    nlinarith
  rw [he, norm_neg]
  exact (norm_add_le ..).trans (by rw [norm_mul,norm_mul]; gcongr; exact hc.trans ha')

end ZeroEvolution

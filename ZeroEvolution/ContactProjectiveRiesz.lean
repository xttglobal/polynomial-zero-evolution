/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactWronskian
import ZeroEvolution.PotentialUniqueness
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

noncomputable section
open MeasureTheory Filter Set Real Polynomial Complex InnerProductSpace
open scoped Topology Laplacian
namespace ZeroEvolution

set_option maxHeartbeats 1500000

private def tripleFactor (a b c : ℂ[X]) := GCDMonoid.gcd (GCDMonoid.gcd a b) c

private theorem factor_coordinates (a b c : ℂ[X]) (ha : a ≠ 0) :
    let g := tripleFactor a b c
    ∃ p q r : ℂ[X], a=g*p ∧ b=g*q ∧ c=g*r ∧ ∀ z : ℂ, 0 < ‖p.eval z‖^2+‖q.eval z‖^2+‖r.eval z‖^2 := by
  intro g
  have hga : g ∣ a := (gcd_dvd_left (gcd a b) c).trans (gcd_dvd_left a b)
  have hgb : g ∣ b := (gcd_dvd_left (gcd a b) c).trans (gcd_dvd_right a b)
  have hgc : g ∣ c := gcd_dvd_right (gcd a b) c
  obtain ⟨p,hp⟩ := hga
  obtain ⟨q,hq⟩ := hgb
  obtain ⟨r,hr⟩ := hgc
  have hg : g ≠ 0 := by rintro h; simp [h] at hp; exact ha hp
  refine ⟨p,q,r,hp,hq,hr,fun z => ?_⟩
  by_contra! hz
  have he (x : ℂ) (h : ‖x‖^2 ≤ 0) : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  have h₁ := dvd_iff_isRoot.mpr (show p.IsRoot z from he _ (by linarith [sq_nonneg ‖q.eval z‖,sq_nonneg ‖r.eval z‖]))
  have h₂ := dvd_iff_isRoot.mpr (show q.IsRoot z from he _ (by linarith [sq_nonneg ‖p.eval z‖,sq_nonneg ‖r.eval z‖]))
  have h₃ := dvd_iff_isRoot.mpr (show r.IsRoot z from he _ (by linarith [sq_nonneg ‖p.eval z‖,sq_nonneg ‖q.eval z‖]))
  have hpa : g*(X-C z) ∣ a := by rw [hp]; exact mul_dvd_mul_left g h₁
  have hqb : g*(X-C z) ∣ b := by rw [hq]; exact mul_dvd_mul_left g h₂
  have hrc : g*(X-C z) ∣ c := by rw [hr]; exact mul_dvd_mul_left g h₃
  have hd : g*(X-C z) ∣ g := dvd_gcd (dvd_gcd hpa hqb) hrc
  exact not_isUnit_X_sub_C z (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp (by simpa using hd : g*(X-C z) ∣ g*1)))

private theorem common_factor_eq (p q r g : ℂ[X]) {z : ℂ} (hg : g.eval z ≠ 0)
    (h : 0 < ‖p.eval z‖^2+‖q.eval z‖^2+‖r.eval z‖^2) :
    projectiveLog (g*p) (g*q) (g*r) z = Real.log ‖g.eval z‖+projectiveLog p q r z := by
  unfold projectiveLog
  simp only [eval_mul,norm_mul,mul_pow,← mul_add]
  rw [Real.log_mul (pow_ne_zero _ (norm_pos_iff.mpr hg).ne') h.ne',Real.log_pow]; ring

private theorem projective_smooth (p q r : ℂ[X]) (hh : ∀ z : ℂ, 0 < ‖p.eval z‖^2+‖q.eval z‖^2+‖r.eval z‖^2) :
    ContDiff ℝ 2 (projectiveLog p q r) := by
  have hp (a : ℂ[X]) : ContDiff ℝ 2 (fun z : ℂ => ‖a.eval z‖^2) := by
    have h : ContDiff ℂ 2 (fun z : ℂ => a.eval z) := by simpa using a.contDiff_aeval (𝕜 := ℂ) 2
    exact (h.restrict_scalars ℝ).norm_sq (𝕜 := ℂ)
  exact contDiff_const.mul ((((hp p).add (hp q)).add (hp r)).log (fun z => (hh z).ne'))

private theorem log_poly_riesz (p : ℂ[X]) (hp : p ≠ 0) {ψ : ℂ → ℝ} (hs : ContDiff ℝ 2 ψ) (hK : HasCompactSupport ψ) :
    Integrable (fun z => Real.log ‖p.eval z‖*(Δ ψ) z) ∧
      (∫ z : ℂ, Real.log ‖p.eval z‖*(Δ ψ) z) = 2*Real.pi*∫ b, ψ b ∂(zeroMeasure 1 p : Measure ℂ) := by
  let c := Real.log ‖p.leadingCoeff‖+(p.roots.map (fun b => Real.log (max 1 ‖b‖))).sum
  have h := polynomialPotential_ae 1 p hp
  have he : ∀ᵐ z : ℂ, normalizedPotential (zeroMeasure 1 p) z*(Δ ψ) z+c*(Δ ψ) z = Real.log ‖p.eval z‖*(Δ ψ) z := by
    filter_upwards [h] with z hz
    change (normalizedPotential (zeroMeasure 1 p) z) = _ at hz
    simp only [Nat.cast_one,inv_one,one_mul] at hz
    rw [hz]; dsimp [c]; ring
  have h₁ := integrable_potential_test (zeroMeasure 1 p) (continuous_test_laplacian hs) (compactSupport_test_laplacian hs hK)
  have h₂ := (continuous_test_laplacian hs).integrable_of_hasCompactSupport (μ := volume) (compactSupport_test_laplacian hs hK)
  refine ⟨(h₁.add (h₂.const_mul c)).congr he,?_⟩
  rw [← integral_congr_ae he,integral_add h₁ (h₂.const_mul c),integral_const_mul,
    integral_test_laplacian_eq_zero hs hK,mul_zero,add_zero,normalizedPotential_riesz_identity _ hs hK]

private theorem integral_smooth_test {f ψ : ℂ → ℝ} (hf : Continuous f) (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun z => f z*(Δ ψ) z) := (hf.mul (continuous_test_laplacian hψ)).integrable_of_hasCompactSupport
      ((compactSupport_test_laplacian hψ hs).mul_left (f := f))

/-- The polynomial three-value curvature inequality tested across every zero
and every common factor. Factoring the projective coordinates leaves a smooth
pair of logarithms and the positive zero charge of one additional polynomial. -/
theorem threeValue_distribution (a b : ℂ[X]) (ha : a ≠ 0) (hb : b ≠ 0) (hp : a+b ≠ 0)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) (hn : ∀ z, 0 ≤ ψ z) :
    Integrable (fun z : ℂ => (projectiveLog a b 0 z-threeValueLog a b z)*(Δ ψ) z) ∧
    (∫ z : ℂ, (projectiveLog a b 0 z-threeValueLog a b z)*(Δ ψ) z) ≤ 8*∫ z, ψ z := by
  let W := polynomialWronskian a b
  let g := tripleFactor a b 0
  let h := tripleFactor (a*b*(a+b)) (W*a) (W*b)
  obtain ⟨p,q,r,he₁,he₂,he₃,hpos⟩ := factor_coordinates a b 0 ha
  obtain ⟨P,Q,R,hf₁,hf₂,hf₃,Hpos⟩ := factor_coordinates (a*b*(a+b)) (W*a) (W*b) (mul_ne_zero (mul_ne_zero ha hb) hp)
  change a = g*p at he₁
  change b = g*q at he₂
  change (0 : ℂ[X]) = g*r at he₃
  change a*b*(a+b) = h*P at hf₁
  change W*a = h*Q at hf₂
  change W*b = h*R at hf₃
  have hga : g ∣ a := ⟨p,he₁⟩
  have hgb : g ∣ b := ⟨q,he₂⟩
  have hgh : g ∣ h := dvd_gcd (dvd_gcd ((hga.trans (dvd_mul_right a b)).trans (dvd_mul_right _ _))
    (hga.trans (dvd_mul_left a W))) (hgb.trans (dvd_mul_left b W))
  obtain ⟨k,hk⟩ := hgh
  have hg : g ≠ 0 := fun e => ha (by simpa [g,e] using he₁)
  have hh : h ≠ 0 := fun e => mul_ne_zero (mul_ne_zero ha hb) hp (by simpa [h,e] using hf₁)
  have hk₀ : k ≠ 0 := fun e => hh (by simpa [e] using hk)
  let U := projectiveLog p q r
  let H := projectiveLog P Q R
  have hU := projective_smooth p q r hpos
  have hH := projective_smooth P Q R Hpos
  have leq (z : ℂ) (hg' : g.eval z ≠ 0) : projectiveLog a b 0 z = Real.log ‖g.eval z‖+U z := by
    calc _ = projectiveLog (g*p) (g*q) (g*r) z := by rw [← he₁,← he₂,← he₃]
         _ = _ := common_factor_eq p q r g hg' (hpos z)
  have heq (z : ℂ) (hh' : h.eval z ≠ 0) : threeValueLog a b z = Real.log ‖h.eval z‖+H z := by
    change projectiveLog (a*b*(a+b)) (W*a) (W*b) z = _
    calc _ = projectiveLog (h*P) (h*Q) (h*R) z := by rw [← hf₁,← hf₂,← hf₃]
         _ = _ := common_factor_eq P Q R h hh' (Hpos z)
  have hcur : ∀ᵐ z : ℂ, (Δ U) z ≤ (Δ H) z+8 := by
    filter_upwards [polynomial_eval_ae_ne_zero ha,polynomial_eval_ae_ne_zero hb,polynomial_eval_ae_ne_zero hp,
      polynomial_eval_ae_ne_zero hg,polynomial_eval_ae_ne_zero hh] with z haz hbz hpz hgz hhz
    have hd (f : ℂ[X]) (hf : f.eval z ≠ 0) (F G : ℂ → ℝ) (hF : ContDiff ℝ 2 F)
        (he : ∀ y : ℂ, f.eval y ≠ 0 → G y = Real.log ‖f.eval y‖+F y) : (Δ G) z = (Δ F) z := by
      have hl : HarmonicAt (fun y => Real.log ‖f.eval y‖) z := (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) f z (mem_univ z)).harmonicAt_log_norm hf
      have hnear := (f.continuous.continuousAt.eventually_ne hf).mono (fun y hy => he y hy)
      rw [(laplacian_congr_nhds hnear).eq_of_nhds]
      change (Δ ((fun y => Real.log ‖f.eval y‖)+F)) z = _
      rw [hl.1.laplacian_add hF.contDiffAt,hl.2.eq_of_nhds]; simp
    have hc := threeValue_curvature a b z haz hbz hpz
    rwa [hd g hgz U _ hU leq,hd h hhz H _ hH heq] at hc
  let T := fun z => (Δ ψ) z
  have hsplit : ∀ᵐ z : ℂ, (projectiveLog a b 0 z-threeValueLog a b z)*T z =
      (U z-H z)*T z-Real.log ‖k.eval z‖*T z := by
    filter_upwards [polynomial_eval_ae_ne_zero hg,polynomial_eval_ae_ne_zero hk₀] with z hgz hkz
    have hx : h.eval z ≠ 0 := by rw [hk,eval_mul]; exact mul_ne_zero hgz hkz
    rw [leq z hgz,heq z hx,hk,eval_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hgz) (norm_ne_zero_iff.mpr hkz)]; ring
  have hsmooth : ContDiff ℝ 2 (U-H) := hU.sub hH
  have hlog := log_poly_riesz k hk₀ hψ hs
  have hI := integral_smooth_test hsmooth.continuous hψ hs
  refine ⟨(hI.sub hlog.1).congr (hsplit.mono (fun _ e => e.symm)),?_⟩
  change (∫ z : ℂ, (projectiveLog a b 0 z-threeValueLog a b z)*T z) ≤ _
  rw [integral_congr_ae hsplit]
  change (∫ z : ℂ, (U-H) z*(Δ ψ) z-Real.log ‖k.eval z‖*(Δ ψ) z) ≤ _
  rw [integral_sub hI hlog.1,hlog.2,integral_mul_laplacian hsmooth hψ hs]
  have hsg : 0 ≤ 2*Real.pi*(∫ b, ψ b ∂(zeroMeasure 1 k : Measure ℂ)) := mul_nonneg (by positivity) (integral_nonneg hn)
  apply (sub_le_self _ hsg).trans
  rw [← integral_const_mul]
  have hleft : Integrable (fun z => ψ z*(Δ (U-H)) z) :=
    (hψ.continuous.mul (continuous_test_laplacian hsmooth)).integrable_of_hasCompactSupport (hs.mul_right (f' := Δ (U-H)))
  apply integral_mono_ae hleft ((hψ.continuous.integrable_of_hasCompactSupport hs).const_mul _)
  filter_upwards [hcur] with z hz
  rw [hU.contDiffAt.laplacian_sub hH.contDiffAt]
  nlinarith only [mul_le_mul_of_nonneg_left hz (hn z)]

end ZeroEvolution

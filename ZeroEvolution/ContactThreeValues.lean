/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactProjectiveRiesz
import ZeroEvolution.ContactTestLimits

noncomputable section
open MeasureTheory Filter Metric Real Polynomial Set
open scoped Topology Laplacian
namespace ZeroEvolution

@[fun_prop] theorem polynomial_eval_measurable (p : ℂ[X]) : Measurable (fun z : ℂ => p.eval z) := p.continuous.measurable

def threeValueGap (a b : ℂ[X]) (z : ℂ) :=
  log (max ‖a.eval z‖ ‖b.eval z‖) - (log ‖a.eval z‖+log ‖b.eval z‖+log ‖(a+b).eval z‖)

private theorem pair_max_error (a b : ℂ[X]) (z : ℂ) (ha : a.eval z ≠ 0) :
    |log (max ‖a.eval z‖ ‖b.eval z‖) - projectiveLog a b 0 z| ≤ log 2 := by
  let M := max ‖a.eval z‖ ‖b.eval z‖
  let S := ‖a.eval z‖^2+‖b.eval z‖^2
  have hm : 0 < M := (norm_pos_iff.mpr ha).trans_le (le_max_left ..)
  have hs : M^2 ≤ S := by
    rcases le_total ‖a.eval z‖ ‖b.eval z‖ with h|h
    · simp [M,S,max_eq_right h,sq_nonneg]
    · simp [M,S,max_eq_left h,sq_nonneg]
  have hb : S ≤ 2*M^2 := by
    have h₁ : ‖a.eval z‖^2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left ..) _
    have h₂ : ‖b.eval z‖^2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _
    dsimp only [S]; linarith
  have h₁ := log_le_log (pow_pos hm 2) hs
  have h₂ := log_le_log ((pow_pos hm 2).trans_le hs) hb
  rw [log_pow] at h₁
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_pos hm 2).ne',log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  simp only [projectiveLog,eval_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  change |log M-1/2*log S| ≤ log 2
  rw [abs_le]; constructor <;> linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

/-- The error in replacing all four logarithms by smooth projective norms
is integrable after multiplication by a compact Laplacian test. -/
theorem threeValue_test_bound {a b : ℂ[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hp : a+b ≠ 0)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) (hn : ∀ z, 0 ≤ ψ z)
    {R C : ℝ} (hD : Function.support (Δ ψ) ⊆ closedBall 0 R) (hC : ∀ z, ‖(Δ ψ) z‖ ≤ C) :
    (∫ z : ℂ, threeValueGap a b z*(Δ ψ) z) ≤ 8*(∫ z, ψ z)+
      C*(volume.real (closedBall (0:ℂ) R)*log 2+∫ z in closedBall (0:ℂ) R, log (1+threeValueDensity a b z)) := by
  let F z := projectiveLog a b 0 z-threeValueLog a b z
  let E z := threeValueGap a b z-F z
  let g z := log (1+threeValueDensity a b z)
  let D := closedBall (0:ℂ) R
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hg : IntegrableOn g D := threeValue_error_integrableOn ha hb hp R
  have hm : Measurable E := by unfold E F threeValueGap threeValueLog projectiveLog; fun_prop
  have he : ∀ᵐ z : ℂ, |E z| ≤ log 2+g z := by
    filter_upwards [polynomial_eval_ae_ne_zero ha,polynomial_eval_ae_ne_zero hb,polynomial_eval_ae_ne_zero hp] with z hz hz' hz''
    let T := log ‖a.eval z‖+log ‖b.eval z‖+log ‖(a+b).eval z‖
    have eqn : E z = (log (max ‖a.eval z‖ ‖b.eval z‖)-projectiveLog a b 0 z)+(threeValueLog a b z-T) := by
      dsimp only [E,F,threeValueGap,T]; ring
    exact eqn ▸ (abs_add_le ..).trans (add_le_add (pair_max_error a b z hz) (threeValueLog_error a b z hz hz' hz''))
  have hI := compact_test_error (continuous_test_laplacian hψ) hD hC hm.aestronglyMeasurable
    ((integrable_const (μ := volume.restrict D) (log 2)).add hg) he
  have hr := threeValue_distribution a b ha hb hp hψ hs hn
  have heq : (fun z : ℂ => threeValueGap a b z*(Δ ψ) z) = fun z => F z*(Δ ψ) z+E z*(Δ ψ) z := by
    funext z; dsimp only [E]; ring
  rw [heq,integral_add hr.1 hI.1]
  apply add_le_add hr.2
  have hh := (le_abs_self _).trans hI.2
  have step : (∫ z in D, log 2+g z) = volume.real D*log 2+∫ z in D, g z := by
    rw [integral_add (integrable_const (μ := volume.restrict D) (log 2)) hg,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
  exact hh.trans_eq (congrArg (C*·) step)

/-- For every sequence of polynomial identities `a+b=p`, division by the
ambient degree removes both the smooth curvature error and all three poles. -/
theorem threeValue_gap_asymptotic {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (A B : ℕ → ℂ[X])
    (ha : ∀ i, A i ≠ 0) (hb : ∀ i, B i ≠ 0) (hp : ∀ i, A i+B i ≠ 0)
    (hA : ∀ i, (A i).natDegree ≤ d i) (hB : ∀ i, (B i).natDegree ≤ d i)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) (hn : ∀ z, 0 ≤ ψ z)
    {x : ℝ} (hx : Tendsto (fun i => (∫ z : ℂ, threeValueGap (A i) (B i) z*(Δ ψ) z)/(d i:ℝ)) atTop (𝓝 x)) :
    x ≤ 0 := by
  obtain ⟨R,_,hD,C,hC⟩ := compact_test_disk_bounds (continuous_test_laplacian hψ) (compactSupport_test_laplacian hψ hs)
  have hd' : Tendsto (fun i => (d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  let c := 8*(∫ z, ψ z)+C*(volume.real (closedBall (0:ℂ) R)*log 2)
  have hl := ((tendsto_const_nhds (x := c)).div_atTop hd').add
    ((threeValue_log_error_limit hd A B ha hb hp hA hB R).const_mul C)
  simp only [mul_zero,add_zero] at hl
  apply le_of_tendsto_of_tendsto' hx hl
  intro i
  have h := div_le_div_of_nonneg_right (threeValue_test_bound (ha i) (hb i) (hp i) hψ hs hn hD hC) (by positivity : (0:ℝ) ≤ d i)
  dsimp only [c]; convert h using 1 <;> ring

end ZeroEvolution

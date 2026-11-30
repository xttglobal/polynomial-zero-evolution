/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Filter Metric Real MeasureTheory ProbabilityTheory Complex
open scoped Topology BoundedContinuousFunction NNReal
namespace ZeroEvolution

/-- Cauchy transform of a finite real measure, with the sign convention of §6. -/
def realStieltjes (μ : FiniteMeasure ℝ) (z : ℂ) := ∫ t : ℝ, (z-t)⁻¹ ∂(μ : Measure ℝ)

def resolventTest (z : ℂ) (hz : z.im ≠ 0) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ => (z-t)⁻¹)
    ((continuous_const.sub Complex.continuous_ofReal).inv₀ (fun t e =>
      hz (by simpa using congrArg Complex.im (sub_eq_zero.mp e))))
    (1/|z.im|) (fun t => by
      rw [norm_inv, ← one_div]
      exact one_div_le_one_div_of_le (abs_pos.mpr hz) (by simpa using Complex.abs_im_le_norm (z-(t:ℂ))))

theorem realStieltjes_weak {μs : ℕ → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (hm : Tendsto μs atTop (𝓝 μ)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n => realStieltjes (μs n) z) atTop (𝓝 (realStieltjes μ z)) :=
  (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hm (resolventTest z hz)

private theorem cauchy_affine (f : ℝ → ℝ) (b : ℝ) {y : ℝ≥0} (hy : 0 < y) :
    (∫ x, f x * cauchyPDFReal b y x) =
      ∫ t, f (b+y*t) * cauchyPDFReal 0 1 t := by
  let g := fun u : ℝ => f (u+b) * cauchyPDFReal b y (u+b)
  have hy' : 0 < (y:ℝ) := hy
  have he (t : ℝ) : (y:ℝ)*g (y*t) = f (b+y*t) * cauchyPDFReal 0 1 t := by
    simp [g, cauchyPDFReal_def', hy'.ne', add_comm b, mul_div_cancel_left₀, field]
  calc
    _ = ∫ u, g u := (integral_add_right_eq_self (fun x => f x * cauchyPDFReal b y x) b).symm
    _ = (y:ℝ) * ∫ t, g (y*t) := by
      rw [Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr hy'.le), smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hy'.ne', one_mul]
    _ = _ := by rw [← integral_const_mul]; exact integral_congr_ae (.of_forall he)

private theorem cauchy_test_bound (f : ℝ →ᵇ ℝ) (b : ℝ) {y : ℝ≥0} (hy : 0 < y) :
    Integrable (fun x => f x * cauchyPDFReal b y x) ∧
      (∫ x, ‖f x * cauchyPDFReal b y x‖) ≤ ‖f‖ := by
  have h := (integrable_cauchyPDFReal (γ := y) b).const_mul ‖f‖
  have hb (x : ℝ) : ‖f x * cauchyPDFReal b y x‖ ≤ ‖f‖ * cauchyPDFReal b y x := by
    rw [norm_mul, Real.norm_eq_abs (cauchyPDFReal ..), abs_of_pos (cauchyPDF_pos b hy.ne' x)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (cauchyPDF_pos b hy.ne' x).le
  have hi : Integrable (fun x => f x * cauchyPDFReal b y x) := h.mono' (by fun_prop) (.of_forall hb)
  refine ⟨hi, (integral_mono hi.norm h hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_cauchyPDFReal_eq_one _ hy.ne', mul_one]

theorem cauchy_smoothing_limit (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) {y : ℕ → ℝ≥0}
    (hy : ∀ n, 0 < y n) (hlim : Tendsto (fun n => (y n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ b, (∫ x, f x * cauchyPDFReal b (y n) x) ∂(μ : Measure ℝ))
      atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ =>
      f p.2 * cauchyPDFReal p.1 (y n) p.2)
    unfold cauchyPDFReal
    apply Measurable.stronglyMeasurable
    have hf := f.continuous.measurable
    fun_prop
  · exact integrable_const _
  · intro n
    exact .of_forall fun b => (norm_integral_le_integral_norm _).trans (cauchy_test_bound f b (hy n)).2
  · apply ae_of_all
    intro b
    simp_rw [cauchy_affine f b (hy _)]
    have hp : 0 < (1:ℝ≥0) := zero_lt_one
    have hd : Tendsto (fun n => ∫ t, f (b+(y n:ℝ)*t) * cauchyPDFReal 0 1 t) atTop
        (𝓝 (∫ t, f b * cauchyPDFReal 0 1 t)) := by
      apply tendsto_integral_of_dominated_convergence (fun t => ‖f‖*cauchyPDFReal 0 1 t)
      · intro n; fun_prop
      · exact (integrable_cauchyPDFReal (γ := 1) 0).const_mul _
      · intro n
        apply ae_of_all
        intro t
        rw [norm_mul, Real.norm_eq_abs (cauchyPDFReal ..), abs_of_pos (cauchyPDF_pos _ hp.ne' _)]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (cauchyPDF_pos _ hp.ne' _).le
      · exact .of_forall fun t => ((f.continuous.continuousAt.tendsto.comp
          (by simpa using (hlim.mul_const t).const_add b)).mul_const _)
    simpa [integral_const_mul, integral_cauchyPDFReal_eq_one _ hp.ne'] using hd

/-- Poisson-kernel form of the Stieltjes inversion formula, tested against an
arbitrary bounded continuous real function. No density assumption on the measure. -/
theorem stieltjes_inversion (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) {y : ℕ → ℝ≥0}
    (hy : ∀ n, 0 < y n) (hlim : Tendsto (fun n => (y n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : ℝ, f x * (-(realStieltjes μ ((x:ℂ)+(y n:ℝ)*I)).im / Real.pi))
      atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  apply (cauchy_smoothing_limit μ f hy hlim).congr
  intro n
  let F (p : ℝ × ℝ) := f p.2 * cauchyPDFReal p.1 (y n) p.2
  have meas : StronglyMeasurable F := by
    dsimp [F, cauchyPDFReal]
    apply Measurable.stronglyMeasurable
    have hf := f.continuous.measurable
    fun_prop
  have hint : Integrable F ((μ : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
    exact ⟨.of_forall (fun b => (cauchy_test_bound f b (hy n)).1),
      (integrable_const ‖f‖).mono' meas.norm.integral_prod_right'.aestronglyMeasurable
        (.of_forall fun b => by rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
                                exact (cauchy_test_bound f b (hy n)).2)⟩
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let z : ℂ := (x:ℂ)+(y n:ℝ)*I
  have hz : z.im ≠ 0 := by simpa [z] using (hy n).ne'
  have hi : Integrable (fun t : ℝ => (z-t)⁻¹) (μ : Measure ℝ) := (resolventTest z hz).integrable _
  change (∫ t, f x * cauchyPDFReal t (y n) x ∂(μ : Measure ℝ)) = f x * (-(realStieltjes μ z).im / _)
  rw [integral_const_mul, realStieltjes, ← RCLike.im_to_complex, ← integral_im hi,
    ← integral_neg, ← integral_div]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp [z, cauchyPDFReal_def, Complex.inv_im, Complex.normSq_apply, div_eq_mul_inv]
  ring

def regularizationScale (n : ℕ) : ℝ≥0 := ((n:ℝ≥0)+1)⁻¹

theorem regularizationScale_pos (n : ℕ) : 0 < regularizationScale n := by
  unfold regularizationScale
  positivity

theorem regularizationScale_limit : Tendsto (fun n => (regularizationScale n:ℝ)) atTop (𝓝 0) := by
  simpa [regularizationScale, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem realStieltjes_ext {μ ν : FiniteMeasure ℝ}
    (he : ∀ z : ℂ, 0 < z.im → realStieltjes μ z = realStieltjes ν z) : μ = ν := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have h₁ := stieltjes_inversion μ f regularizationScale_pos regularizationScale_limit
  have h₂ := stieltjes_inversion ν f regularizationScale_pos regularizationScale_limit
  apply tendsto_nhds_unique h₁
  apply h₂.congr
  intro n
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [he ((x:ℂ)+(regularizationScale n:ℝ)*I) (by simpa using regularizationScale_pos n)]

end ZeroEvolution

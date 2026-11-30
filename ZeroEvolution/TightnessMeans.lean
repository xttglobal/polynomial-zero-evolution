/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessRadial
import Mathlib.MeasureTheory.Measure.TightNormed

noncomputable section
open MeasureTheory Filter Set Real Metric Polynomial
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

def radialMean (μ : FiniteMeasure ℂ) (r : ℝ) := ∫ a, meanKernel 0 r a ∂μ

theorem radial_kernel_range {r : ℝ} (hr : 1 ≤ r) (a : ℂ) :
    0 ≤ meanKernel 0 r a ∧ meanKernel 0 r a ≤ log r := by
  have hp : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hl := (one_le_div hp).mpr (max_le_max hr (le_refl ‖a‖))
  have hu : max r ‖a‖ / max 1 ‖a‖ ≤ r := by
    rw [div_le_iff₀ hp]
    exact max_le (le_mul_of_one_le_right (zero_le_one.trans hr) (le_max_left ..))
      ((le_max_right ..).trans (le_mul_of_one_le_left hp.le hr))
  simpa [meanKernel] using And.intro (log_nonneg hl) (log_le_log (zero_lt_one.trans_le hl) hu)

private def meanTest (r : ℝ) (hr : 1 ≤ r) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (meanKernel 0 r)
    (continuous_meanKernel 0 (zero_lt_one.trans_le hr)) (log r)
    (fun a => by simpa [Real.norm_eq_abs, abs_of_nonneg (radial_kernel_range hr a).1] using
      (radial_kernel_range hr a).2)

theorem radialMean_le_disk_mass (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 1 ≤ r) :
    radialMean μ r ≤ (μ : Measure ℂ).real (closedBall 0 r) * log r := by
  let D : Set ℂ := closedBall 0 r
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have h : ∀ a : ℂ, meanKernel 0 r a ≤ D.indicator (fun _ => log r) a := by
    intro a
    by_cases ha : a ∈ D
    · simpa [ha] using (radial_kernel_range hr a).2
    · have he : r < ‖a‖ := by simpa [D, mem_closedBall] using ha
      simp [indicator_of_notMem ha, meanKernel, max_eq_right he.le,
        max_eq_right (hr.trans he.le), (zero_lt_one.trans (hr.trans_lt he)).ne']
  calc
    _ ≤ ∫ a, D.indicator (fun _ => log r) a ∂(μ : Measure ℂ) :=
      integral_mono ((meanTest r hr).integrable _) ((integrable_const _).indicator hD) h
    _ = _ := by rw [integral_indicator_const _ hD, smul_eq_mul]

theorem radialMean_le_mass (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 1 ≤ r) :
    radialMean μ r ≤ μ.mass * log r := by
  apply (radialMean_le_disk_mass μ hr).trans
  exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (log_nonneg hr)

private theorem log_product_sum (s : Multiset ℂ) {r : ℝ} (hr : 0 < r) :
    log (s.map (fun a => max r ‖a‖)).prod - log (s.map (fun a => max 1 ‖a‖)).prod =
      (s.map (meanKernel 0 r)).sum := by
  have hpos (s : Multiset ℂ) {r : ℝ} (hr : 0 < r) : 0 < (s.map (fun a => max r ‖a‖)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_pos (hr.trans_le (le_max_left ..)) ih
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, meanKernel, zero_sub, norm_neg,
      log_mul (lt_max_of_lt_left hr).ne' (hpos s hr).ne',
      log_mul (lt_max_of_lt_left zero_lt_one).ne' (hpos s zero_lt_one).ne',
      log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne']
    simp only [meanKernel, zero_sub, norm_neg,
      log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne'] at ih
    linarith

theorem radialMean_zeroMeasure (N : ℕ) {P : ℂ[X]} (hp : P ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    radialMean (zeroMeasure N P) r =
      (log (radialMahler P r) - log (radialMahler P 1)) / N := by
  let f := meanTest r hr
  have hr₀ := zero_lt_one.trans_le hr
  have hc : ‖P.leadingCoeff‖ ≠ 0 := norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hprod (a : ℝ) (ha : 0 < a) : (P.roots.map (fun b => max a ‖b‖)).prod ≠ 0 := by
    intro h
    have hx := radialMahler_pos hp ha
    rw [radialMahler_product _ ha, h, mul_zero] at hx
    exact lt_irrefl _ hx
  rw [radialMahler_product _ hr₀, radialMahler_product _ zero_lt_one,
    log_mul hc (hprod r hr₀), log_mul hc (hprod 1 zero_lt_one), add_sub_add_left_eq_sub,
    log_product_sum _ hr₀]
  change (∫ a, f a ∂(zeroMeasure N P)) = _
  rw [zeroMeasure, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, integral_counting]
  simp [f, meanTest, NNReal.smul_def, smul_eq_mul, div_eq_inv_mul]

theorem Prepares.mass_eq_one {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) :
    μ.mass = 1 := by
  apply tendsto_nhds_unique hp.2.mass
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [zeroMeasure_mass, (hp.1 n).2, hn.ne']

/-- A lower bound on large-circle means implies tightness for the entire sequence. -/
theorem tight_of_radialMean {ν : ℕ → FiniteMeasure ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 1 < r ∧
      ∀ᶠ n in atTop, (ν n).mass - ε ≤ radialMean (ν n) r / log r) :
    IsTightMeasureSet (range (fun n => (ν n : Measure ℂ))) := by
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases het : e = ⊤
  · simp [het]
  have he₀ : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  obtain ⟨r, hr, hh⟩ := h e.toReal he₀
  filter_upwards [eventually_ge_atTop r] with R hR
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hh] with n hn
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) het).mp
  have hi := radialMean_le_disk_mass (ν n) hr.le
  rw [le_div_iff₀ (log_pos hr)] at hn
  have hm := (mul_le_mul_iff_of_pos_right (log_pos hr)).mp (hn.trans hi)
  have hu := measureReal_compl (μ := (ν n : Measure ℂ)) (isClosed_closedBall (x := (0 : ℂ)) (ε := r)).measurableSet
  have ht : {x : ℂ | R < ‖x‖} ⊆ (closedBall 0 r)ᶜ := by
    intro x hx
    simpa [mem_closedBall] using hR.trans_lt hx
  have hmono := measureReal_mono (μ := (ν n : Measure ℂ)) ht
  change (ν n : Measure ℂ).real {x | R < ‖x‖} ≤ _
  rw [hu] at hmono
  have hmass : (ν n : Measure ℂ).real univ = ((ν n).mass : ℝ) := FiniteMeasure.measureReal_eq_coe_coeFn
  rw [hmass] at hmono
  linarith

end ZeroEvolution

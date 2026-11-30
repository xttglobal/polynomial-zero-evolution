/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.NormalizedPotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Testing the planar logarithmic potential against continuous functions of compact support. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace ZeroEvolution

/-- A translated logarithmic pole is absolutely integrable against each test. -/
theorem integrable_logPole_mul_test (b : ℂ) {g : ℂ → ℝ} (hg : Continuous g)
    (hs : HasCompactSupport g) : Integrable (fun z ↦ Real.log ‖z-b‖ * g z) := by
  let T := fun z : ℂ ↦ Real.log (max 1 ‖z-b‖)
  have hc : Continuous T := (continuous_const.max (continuous_id.sub continuous_const).norm).log
    (fun z ↦ (zero_lt_one.trans_le (le_max_left 1 ‖z-b‖)).ne')
  have hT : Integrable (fun z ↦ T z * g z) :=
    (hc.mul hg).integrable_of_hasCompactSupport hs.mul_left
  have hD : Integrable (fun z : ℂ ↦ T z - Real.log ‖z-b‖) := by
    apply (integrable_norm_iff (by dsimp [T]; fun_prop)).mp
    exact integrable_logTruncation zero_lt_one b
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  apply (hT.sub (hD.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC))).congr
  filter_upwards with z
  change T z * g z - (T z - Real.log ‖z-b‖) * g z = _
  ring

/-- The smoothed logarithm converges distributionally against continuous compactly
supported tests, including tests which are nonzero at the pole. -/
theorem tendsto_smoothLog_test {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ ∫ z : ℂ, ((1/2:ℝ) * Real.log (ε^2 + ‖z‖^2)) * g z)
      (𝓝[>] 0) (𝓝 (∫ z : ℂ, Real.log ‖z‖ * g z)) := by
  let U := fun (z : ℂ) ↦ (1/2:ℝ) * Real.log (1 + ‖z‖^2)
  have hU : Continuous U := continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).log
    (fun z : ℂ ↦ (show 0 < 1 + ‖z‖^2 by positivity).ne'))
  have hi : Integrable (fun z : ℂ ↦ Real.log ‖z‖ * g z) := by
    simpa using integrable_logPole_mul_test 0 hg hs
  have hUtest : Integrable (fun z ↦ U z * g z) :=
    (hU.mul hg).integrable_of_hasCompactSupport hs.mul_left
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by
    change ({0} : Set ℂ)ᶜ ∈ ae volume
    exact compl_mem_ae_iff.mpr (measure_singleton _)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℂ ↦ ‖Real.log ‖z‖ * g z‖ + ‖U z * g z‖) (Eventually.of_forall (fun ε ↦ by
      apply Measurable.aestronglyMeasurable; fun_prop))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with ε hε he
    filter_upwards [hne] with z hz
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlo := Real.log_le_log (sq_pos_of_pos hn) (show ‖z‖^2 ≤ ε^2+‖z‖^2 by nlinarith [sq_nonneg ε])
    have hhi := Real.log_le_log (show 0 < ε^2+‖z‖^2 by positivity)
      (show ε^2+‖z‖^2 ≤ 1+‖z‖^2 by have : 0 < ε := hε; nlinarith [sq_nonneg (ε-1), mul_nonneg this.le (sub_nonneg.mpr he.le)])
    rw [Real.log_pow] at hlo
    norm_num at hlo
    have hl : Real.log ‖z‖ ≤ (1/2:ℝ)*Real.log (ε^2+‖z‖^2) := by linarith
    have hu : (1/2:ℝ)*Real.log (ε^2+‖z‖^2) ≤ U z := by dsimp [U]; linarith
    have hA : |(1/2:ℝ)*Real.log (ε^2+‖z‖^2)| ≤ |Real.log ‖z‖| + |U z| := by
      apply abs_le.mpr
      constructor
      · exact le_trans (by linarith only [neg_le_abs (Real.log ‖z‖), abs_nonneg (U z)]) hl
      · exact hu.trans (by linarith only [le_abs_self (U z), abs_nonneg (Real.log ‖z‖)])
    simpa [norm_mul, Real.norm_eq_abs, add_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg (g z))
  · exact hi.norm.add hUtest.norm
  · filter_upwards [hne] with z hz
    have hc : ContinuousAt (fun ε : ℝ ↦ ((1/2:ℝ) * Real.log (ε^2 + ‖z‖^2)) * g z) 0 := by
      fun_prop (disch := simp [hz])
    simpa [Real.log_pow] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

private def poleError (p : ℂ × ℂ) := Real.log (max 1 ‖p.1-p.2‖) - Real.log ‖p.1-p.2‖

private theorem integrable_poleError (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Integrable poleError (volume.prod μ) := by
  have hm : Measurable poleError := by unfold poleError; fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun b ↦ ?_), ?_⟩
  · apply (integrable_norm_iff (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mp
    exact integrable_logTruncation zero_lt_one b
  · have he (b : ℂ) : (∫ z, ‖poleError (z,b)‖) = Real.pi/2 := by
      simpa [poleError, Real.norm_eq_abs] using integral_logTruncation (δ := 1) zero_lt_one b
    simp_rw [he]; exact integrable_const _

/-- Absolute integrability on area × source measure, with no logarithmic moment
assumption on the finite source. -/
theorem integrable_normalizedKernel_test (μ : Measure ℂ) [IsFiniteMeasure μ]
    {g : ℂ → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun p : ℂ × ℂ ↦ (Real.log ‖p.1-p.2‖ - Real.log (max 1 ‖p.2‖)) * g p.1)
      (volume.prod μ) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  obtain ⟨R,hR⟩ := hs.isBounded.exists_norm_le
  have hD := (integrable_poleError μ).mul_bdd ((hg.comp continuous_fst).aestronglyMeasurable)
    (ae_of_all _ (fun p ↦ hC p.1))
  have ht : Integrable (fun p : ℂ × ℂ ↦ truncatedLogKernel 1 p.1 p.2 * g p.1) (volume.prod μ) := by
    have hgI := hg.integrable_of_hasCompactSupport hs (μ := volume)
    have hb := (hgI.norm.const_mul (Real.log (1+R))).mul_prod (integrable_const (μ := μ) (1:ℝ))
    apply hb.mono' (((continuous_truncatedLogKernel zero_lt_one).mul (hg.comp continuous_fst)).aestronglyMeasurable)
    filter_upwards with p
    change ‖truncatedLogKernel 1 p.1 p.2 * g p.1‖ ≤ _
    rw [norm_mul, mul_one]
    by_cases hp : p.1 ∈ tsupport g
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa using norm_truncatedLogKernel (δ := 1) zero_lt_one le_rfl (hR p.1 hp) p.2
    · simp [image_eq_zero_of_notMem_tsupport hp]
  apply (ht.sub hD).congr
  filter_upwards with p
  change truncatedLogKernel 1 p.1 p.2 * g p.1 - poleError p * g p.1 = _
  unfold truncatedLogKernel poleError; ring

/-- Testing the potential commutes with the finite source integral. -/
theorem normalizedPotential_test_fubini (μ : FiniteMeasure ℂ) {g : ℂ → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g) :
    (∫ z, normalizedPotential μ z * g z) = ∫ b, ∫ z : ℂ,
      (Real.log ‖z-b‖ - Real.log (max 1 ‖b‖)) * g z ∂volume ∂(μ : Measure ℂ) := by
  unfold normalizedPotential
  simp_rw [← integral_mul_const]
  exact integral_integral_swap (integrable_normalizedKernel_test (μ : Measure ℂ) hg hs)

/-- A zero-mean test removes the pole normalization for every source location. -/
theorem normalizedPotential_test_fubini_zero_mean (μ : FiniteMeasure ℂ) {g : ℂ → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g) (h0 : ∫ z, g z = 0) :
    (∫ z, normalizedPotential μ z * g z) = ∫ b, ∫ z : ℂ,
      Real.log ‖z-b‖ * g z ∂volume ∂(μ : Measure ℂ) := by
  rw [normalizedPotential_test_fubini μ hg hs]
  apply integral_congr_ae
  filter_upwards with b
  simp_rw [sub_mul]
  rw [integral_sub (integrable_logPole_mul_test b hg hs)
    ((hg.integrable_of_hasCompactSupport hs).const_mul _), integral_const_mul, h0, mul_zero, sub_zero]

end ZeroEvolution

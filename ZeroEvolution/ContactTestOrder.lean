/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.PotentialUniqueness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology ContDiff ENNReal
namespace ZeroEvolution

/-- Smooth compactly supported nonnegative tests detect domination of finite
planar measures. A smooth function positive exactly on a bounded open set
yields bounded smooth approximations of its indicator by taking powers. -/
theorem measure_le_of_smooth_tests {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ht : ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      (∫ z, ψ z ∂μ) ≤ ∫ z, ψ z ∂ν) : μ ≤ ν := by
  have hU (U : Set ℂ) (ho : IsOpen U) (hb : Bornology.IsBounded U) : μ U ≤ ν U := by
    obtain ⟨f,hf,hsm,hr⟩ := ho.exists_contDiff_support_eq (n := ⊤)
    have hfr (z : ℂ) : f z ∈ Icc 0 1 := hr (mem_range_self z)
    let q (n : ℕ) (z : ℂ) := 1-(1-f z)^n
    have hq (n : ℕ) (z : ℂ) : q n z ∈ Icc 0 1 := by
      have h := hfr z
      exact ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])),
        sub_le_self _ (pow_nonneg (by linarith [h.2]) _)⟩
    have hsm₂ : ContDiff ℝ 2 f := contDiff_infty.mp hsm 2
    have hqs (n : ℕ) : ContDiff ℝ 2 (q n) := contDiff_const.sub ((contDiff_const.sub hsm₂).pow _)
    have hK (n : ℕ) : HasCompactSupport (q n) := by
      apply (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩).of_isClosed_subset (isClosed_tsupport _)
      apply closure_mono
      intro z hz
      by_contra hnot
      have he : f z = 0 := by by_contra hn; exact hnot (hf ▸ (show z ∈ Function.support f from hn))
      simpa [q,he] using hz
    have hlim (m : Measure ℂ) [IsFiniteMeasure m] : Tendsto (fun n => ∫ z, q n z ∂m) atTop (𝓝 (m.real U)) := by
      have hl := tendsto_integral_of_dominated_convergence (μ := m) (F := q) (f := U.indicator (fun _ => (1:ℝ)))
        (fun _ => (1:ℝ)) (fun n => (hqs n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (hq n z).1] using (hq n z).2)
        (ae_of_all _ fun z => by
          by_cases hz : z ∈ U
          · have hn : f z ≠ 0 := Function.mem_support.mp (hf ▸ hz)
            have hp : f z > 0 := lt_of_le_of_ne (hfr z).1 hn.symm
            simpa [q,indicator_of_mem hz] using (tendsto_const_nhds (x := (1:ℝ))).sub
              (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (hfr z).2) (by linarith : 1-f z < 1))
          · have he : f z = 0 := by by_contra hn; exact hz (hf ▸ (show z ∈ Function.support f from hn))
            simpa [q,he,hz] using tendsto_const_nhds (x := (0:ℝ)))
      simpa only [integral_indicator_const _ ho.measurableSet,smul_eq_mul,mul_one] using hl
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (le_of_tendsto_of_tendsto' (hlim μ) (hlim ν) (fun n => ht _ (hqs n) (hK n) (fun z => (hq n z).1)))
  apply Measure.le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ S)]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hc => (show μ K ≤ ν K from ?_).trans (measure_mono hKS)
  rw [K.measure_eq_iInf_isOpen ν]
  refine le_iInf₂ fun U hKU => le_iInf fun ho => ?_
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : ℂ)).mp hc.isBounded
  have hin : K ⊆ U ∩ ball 0 R := subset_inter hKU hR
  exact (measure_mono (μ := μ) hin).trans ((hU _ (ho.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)).trans
    (measure_mono inter_subset_left))

end ZeroEvolution

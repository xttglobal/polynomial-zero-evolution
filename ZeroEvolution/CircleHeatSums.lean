/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteLog
import ZeroEvolution.HeatModeTies
import ZeroEvolution.ModeDominance
import ZeroEvolution.OutputIdentification

noncomputable section
open Set Filter Finset Polynomial Complex MeasureTheory
open scoped Topology
namespace ZeroEvolution

theorem im_ne_zero_ae : ∀ᵐ z : ℂ, z.im ≠ 0 := by
  have hp := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).tendsto_ae.eventually
    ((volume : Measure ℝ).ae_ne 0)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually hp

theorem heatMode_exponentialSize {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s)
    {j : ℕ → ℕ} (hle : ∀ᶠ n in atTop, j n ≤ n)
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s)) {w : ℂ} (hw : w.im ≠ 0) :
    Tendsto (fun n => exponentialSize n (hermiteValue n h (j n) w)) atTop (𝓝 (Real.exp (heatMode h s w))) := by
  apply exponentialSize_of_log
  · exact hle.mono fun _ hn => hermiteValue_ne_zero_of_im hn hh.le hw
  rcases eq_or_lt_of_le hs with e|hs'
  · subst s
    simpa [heatMode] using (hermiteLog_zero_locally_uniform hh.le hle hj).tendsto_at hw
  · simpa [heatMode, mul_pos hh hs'] using (hermiteLog_locally_uniform hs' hh hle hj).tendsto_at hw

/-- An arbitrary fixed number of distinct degree fractions and arbitrary
unit phases gives the upper envelope almost everywhere along the whole sequence. -/
theorem finite_heat_modes_profile {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (hinj : Function.Injective s)
    (j : ι → ℕ → ℕ) (hle : ∀ i, ∀ᶠ n in atTop, j i n ≤ n)
    (hj : ∀ i, Tendsto (fun n => (j i n:ℝ)/n) atTop (𝓝 (s i)))
    (a : ι → ℕ → ℂ) (ha : ∀ i n, ‖a i n‖ = 1) :
    ∀ᵐ z : ℂ, Tendsto (fun n => exponentialSize n (∑ i, a i n*hermiteValue n h (j i n) z)) atTop
      (𝓝 (Real.exp (univ.sup' univ_nonempty (fun i => heatMode h (s i) z)))) := by
  classical
  have hsep : ∀ᵐ z : ℂ, ∀ i k : ι, i ≠ k → heatMode h (s i) z ≠ heatMode h (s k) z := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro k
    by_cases e : i = k
    · simp [e]
    exact (heatMode_ne_ae hh (hs i) (hs k) (fun h => e (hinj h))).mono fun _ h _ => h
  filter_upwards [im_ne_zero_ae,hsep] with z hz hsep
  let H i := heatMode h (s i) z
  obtain ⟨k,hk,hm⟩ := exists_mem_eq_sup' (s := (univ : Finset ι)) univ_nonempty H
  rw [show univ.sup' univ_nonempty (fun i => heatMode h (s i) z) = H k from hm]
  apply exponentialSize_sum_of_unique_max univ (fun i n => a i n*hermiteValue n h (j i n) z)
    (fun i => Real.exp (H i)) k hk (Real.exp_pos _)
  · intro i _
    simpa [H, exponentialSize, norm_mul, ha] using heatMode_exponentialSize hh (hs i) (hle i) (hj i) hz
  · intro i hi
    apply Real.exp_lt_exp.mpr
    exact lt_of_le_of_ne (hm ▸ le_sup' H (mem_univ i)) (hsep i k (mem_erase.mp hi).1)

end ZeroEvolution

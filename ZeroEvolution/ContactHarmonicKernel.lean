/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactHarnack
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Defs

noncomputable section
open Classical Filter Set Metric Real MeasureTheory InnerProductSpace ProbabilityTheory
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace ZeroEvolution

theorem IsHarmonicMeasure.integral_eq_upperPerron {Ω : Set ℂ} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {a : ℂ} (ha : a ∈ Ω) {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (f : ℂ →ᵇ ℝ) : ∫ z, f z ∂(ω : Measure ℂ) = upperPerron Ω a f := by
  exact EReal.coe_eq_coe_iff.mp ((hω.perron f).trans (ereal_upperPerron ho hb ha f).symm)

/-- Perron integrals of continuous bounded tests depend measurably on the pole.
Differences of supermean envelopes approximate all of them uniformly. -/
theorem measurable_upperPerron_pole {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (f : ℂ →ᵇ ℝ) : Measurable (fun z : Ω => upperPerron Ω z f) := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A B hA hB hclose using fun n => exists_supermean_difference_approximation hb f (he n)
  choose U hU _ _ hu using fun n => supermean_envelope_represents ho hb (A n) (hA n)
  choose V hV _ _ hv using fun n => supermean_envelope_represents ho hb (B n) (hB n)
  apply measurable_of_tendsto_metrizable (f := fun n (z : Ω) => U n (z:ℂ)-V n z)
    (fun n => ((hU n).sub (hV n)).comp measurable_subtype_coe)
  apply tendsto_pi_nhds.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hel.eventually_lt_const hδ] with n hn
  have h := upperPerron_close (f := f) (g := A n-B n) ho hb
    (fun x hx => (hclose n x (frontier_subset_closure hx)).le) z.2
  change |upperPerron Ω z f - upperPerronLinear ho hb z.2 (A n-B n)| ≤ _ at h
  rw [map_sub] at h
  change |upperPerron Ω z f-(upperPerron Ω z (A n)-upperPerron Ω z (B n))| ≤ _ at h
  rw [hu n z z.2,hv n z z.2] at h
  rw [Real.dist_eq,abs_sub_comm]
  exact h.trans_lt hn

private def closedTest (s : Set ℂ) (n : ℕ) : ℂ →ᵇ ℝ :=
  let T := thickenedIndicator (δ := 1/((n:ℝ)+1)) (by positivity) s
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℂ => (T x:ℝ))
    (NNReal.continuous_coe.comp T.continuous) 1 (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T x).coe_nonneg]
      exact (NNReal.coe_le_coe.mpr (show T x ≤ 1 from
        thickenedIndicator_le_one (δ := 1/((n:ℝ)+1)) (by positivity) s x)))

private theorem closedTest_limit (μ : Measure ℂ) [IsFiniteMeasure μ] {s : Set ℂ} (hs : IsClosed s) :
    Tendsto (fun n => ∫ x, closedTest s n x ∂μ) atTop (𝓝 (μ.real s)) :=
  tendsto_integral_thickenedIndicator_of_isClosed μ hs (δs := fun n => 1/((n:ℝ)+1))
    (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The harmonic measures of all poles of a bounded open set form a
measurable kernel. It applies to an arbitrary choice of Perron representatives. -/
theorem measurable_harmonicMeasures {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ω : Ω → ProbabilityMeasure ℂ) (hω : ∀ z : Ω, IsHarmonicMeasure Ω z (ω z)) :
    Measurable (fun z => (ω z : Measure ℂ)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  refine MeasurableSpace.induction_on_inter (C := fun t _ => Measurable (fun z : Ω => (ω z : Measure ℂ) t))
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed ?_ ?_ ?_ ?_ s hs
  · simp
  · intro S hS
    have hreal : Measurable (fun z => (ω z : Measure ℂ).real S) := by
      apply measurable_of_tendsto_metrizable (f := fun n (z : Ω) => upperPerron Ω z (closedTest S n))
        (fun n => measurable_upperPerron_pole ho hb (closedTest S n))
      apply tendsto_pi_nhds.mpr
      intro z
      simpa only [← (hω z).integral_eq_upperPerron ho hb z.2] using closedTest_limit (ω z : Measure ℂ) hS
    simpa only [Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.measurable_ofReal.comp hreal
  · intro S hS ih
    simp only [measure_compl hS (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub ih
  · intro S hdis hS ih
    simp only [measure_iUnion hdis hS]
    exact Measurable.ennreal_tsum ih

/-- The Harnack estimate dominates the entire boundary measure at a nearby
pole, with a single constant for all Borel sets. -/
theorem harmonicMeasure_harnack {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c y : ℂ} {r : ℝ} (hr : 0 < r) (hc : closedBall c (2*r) ⊆ Ω) (hy : y ∈ closedBall c r)
    {σ τ : ProbabilityMeasure ℂ} (hσ : IsHarmonicMeasure Ω y σ) (hτ : IsHarmonicMeasure Ω c τ) :
    (σ : Measure ℂ) ≤ (4:ℝ≥0∞) • (τ : Measure ℂ) := by
  have hcx : c ∈ Ω := hc (mem_closedBall_self (by positivity))
  have hyx : y ∈ Ω := hc (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hy)
  have hK (K : Set ℂ) (hK : IsCompact K) : (σ:Measure ℂ) K ≤ 4*(τ:Measure ℂ) K := by
    have h := le_of_tendsto_of_tendsto' (closedTest_limit (σ:Measure ℂ) hK.isClosed)
      ((closedTest_limit (τ:Measure ℂ) hK.isClosed).const_mul 4)
      (fun n => by
        rw [hσ.integral_eq_upperPerron ho hb hyx,hτ.integral_eq_upperPerron ho hb hcx]
        exact upperPerron_harnack ho hb _ (fun z _ => (thickenedIndicator _ K z).coe_nonneg) hr hc hy)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))).mp
    simpa [Measure.real,ENNReal.toReal_mul] using h
  apply Measure.le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (σ:Measure ℂ) S)]
  exact iSup_le fun K => iSup_le fun hKS => iSup_le fun hk =>
    (hK K hk).trans (mul_le_mul_left' (measure_mono hKS) _)

end ZeroEvolution

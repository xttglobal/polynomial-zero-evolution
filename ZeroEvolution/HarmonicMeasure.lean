/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.Measures
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open Set Filter Metric MeasureTheory Real InnerProductSpace
open scoped Topology BoundedContinuousFunction ENNReal
namespace ZeroEvolution

/-- Upper Perron class for bounded continuous boundary data. The superharmonic
functions are bounded below. Finite-valued upper functions suffice for bounded
data, since one can cap an upper function at any constant above the data. -/
structure PerronMajorant (Ω : Set ℂ) (f : ℂ →ᵇ ℝ) (u : ℂ → ℝ) : Prop where
  lower : ∃ c : ℝ, ∀ z ∈ Ω, c ≤ u z
  lsc : LowerSemicontinuousOn u Ω
  mean : ∀ c r, 0 < r → closedBall c r ⊆ Ω →
    CircleIntegrable u c r ∧ circleAverage u c r ≤ u c
  boundary : ∀ x ∈ frontier Ω, ∀ d < f x, ∀ᶠ z in 𝓝[Ω] x, d ≤ u z

/-- Boundary harmonic measure, specified by the upper Perron solution evaluated
at the pole. The boundary condition uses limits from inside the open domain. -/
structure IsHarmonicMeasure (Ω : Set ℂ) (a : ℂ) (ω : ProbabilityMeasure ℂ) : Prop where
  supported : (ω : Measure ℂ) (frontier Ω)ᶜ = 0
  perron : ∀ f : ℂ →ᵇ ℝ, ((∫ x, f x ∂(ω : Measure ℂ) : ℝ) : EReal) =
    ⨅ u : {u : ℂ → ℝ // PerronMajorant Ω f u}, (u.val a : EReal)

/-- The hypothesis of Theorem 1, quantifying over all bounded planar domains
and all choices of pole. -/
def SingularToHarmonicMeasure (μ : Measure ℂ) : Prop :=
  ∀ (Ω : Set ℂ), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ a ∈ Ω, ∀ ω : ProbabilityMeasure ℂ, IsHarmonicMeasure Ω a ω → μ ⟂ₘ (ω : Measure ℂ)

theorem IsHarmonicMeasure.integral_le {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) {f : ℂ →ᵇ ℝ} {u : ℂ → ℝ} (hu : PerronMajorant Ω f u) :
    (∫ x, f x ∂(ω : Measure ℂ)) ≤ u a := by
  apply EReal.coe_le_coe_iff.mp
  rw [hω.perron]
  exact iInf_le (fun v : {v : ℂ → ℝ // PerronMajorant Ω f v} => (v.val a : EReal)) ⟨u, hu⟩

/-- A logarithmic pole outside the domain gives a Perron majorant for all dominated data. -/
theorem perronMajorant_log_of_le {Ω : Set ℂ} {b : ℂ} {A : ℝ} {f : ℂ →ᵇ ℝ}
    (hb : b ∉ Ω) (hA : ∀ z ∈ Ω, ‖z-b‖ ≤ A)
    (hf : ∀ z ∈ Ω, f z ≤ Real.log A - Real.log ‖z-b‖) :
    PerronMajorant Ω f (fun z => Real.log A - Real.log ‖z-b‖) := by
  have hh : HarmonicOnNhd (fun z : ℂ => Real.log A - Real.log ‖z-b‖) Ω :=
    fun z hz => (harmonicAt_const _).sub (AnalyticAt.harmonicAt_log_norm
      (f := fun z : ℂ => z-b) (by fun_prop) (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hb)))
  refine ⟨⟨0, fun z hz => sub_nonneg.mpr (Real.log_le_log
    (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hb))) (hA z hz))⟩,
    hh.continuousOn.lowerSemicontinuousOn, ?_, ?_⟩
  · intro c r hr hB
    have hball := hh.mono hB
    exact ⟨(hball.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le,
      (HarmonicOnNhd.circleAverage_eq (by simpa only [abs_of_pos hr] using hball)).le⟩
  · intro x hx d hd
    filter_upwards [self_mem_nhdsWithin, (f.continuous.continuousWithinAt (s := Ω)).eventually
      (lt_mem_nhds hd)] with z hz hz'
    exact hz'.le.trans (hf z hz)

private def tent (b : ℂ) (n δ : ℝ) (hn : 0 ≤ n) (hd : 0 < δ) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => max 0 (n*(1-‖z-b‖/δ)))
    (by fun_prop) n (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le hn (by nlinarith [mul_nonneg hn (div_nonneg (norm_nonneg (z-b)) hd.le)]))

/-- Every singleton is null for planar harmonic measure, including isolated or
irregular boundary points. A logarithm with its pole at the point dominates
tent functions of arbitrarily large height. -/
theorem IsHarmonicMeasure.singleton {Ω : Set ℂ} {a : ℂ} {ω : ProbabilityMeasure ℂ}
    (hω : IsHarmonicMeasure Ω a ω) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (ha : a ∈ Ω) (b : ℂ) : (ω : Measure ℂ) {b} = 0 := by
  by_cases hb : b ∈ frontier Ω
  · have hb' : b ∉ Ω := fun h => (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ) hb h)
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall b).mp hbd
    let A := max 1 R
    have hA : 0 < A := lt_max_of_lt_left zero_lt_one
    have hAz (z : ℂ) (hz : z ∈ Ω) : ‖z-b‖ ≤ A :=
      (show ‖z-b‖ ≤ R by simpa [mem_closedBall, dist_eq_norm] using hR hz).trans (le_max_right ..)
    let H := Real.log A - Real.log ‖a-b‖
    have hn (n : ℝ) (n0 : 0 < n) : (ω : Measure ℂ).real {b} * n ≤ H := by
      let δ := A * Real.exp (-n)
      have hd : 0 < δ := mul_pos hA (Real.exp_pos _)
      let f := tent b n δ n0.le hd
      have hf (z : ℂ) (hz : z ∈ Ω) : f z ≤ Real.log A - Real.log ‖z-b‖ := by
        change max 0 (n*(1-‖z-b‖/δ)) ≤ _
        have hp : 0 < ‖z-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hb'))
        have hu := Real.log_le_log hp (hAz z hz)
        apply max_le (sub_nonneg.mpr hu)
        by_cases hc : ‖z-b‖ ≤ δ
        · have hs := Real.log_le_log hp hc
          rw [show Real.log δ = Real.log A - n by
            rw [show δ = A * Real.exp (-n) from rfl, Real.log_mul hA.ne' (Real.exp_pos _).ne',
              Real.log_exp]; ring] at hs
          nlinarith [mul_nonneg n0.le (div_nonneg hp.le hd.le)]
        · have h₁ : 1 ≤ ‖z-b‖/δ := (one_le_div hd).mpr (le_of_not_ge hc)
          nlinarith [mul_nonneg n0.le (sub_nonneg.mpr h₁)]
      calc
        _ = ∫ z, ({b} : Set ℂ).indicator (fun _ => n) z ∂(ω : Measure ℂ) := by
          rw [integral_indicator_const _ (measurableSet_singleton b), smul_eq_mul]
        _ ≤ ∫ z, f z ∂(ω : Measure ℂ) := by
          apply integral_mono ((integrable_const (μ := (ω : Measure ℂ)) n).indicator (measurableSet_singleton b)) (BoundedContinuousFunction.integrable (ω : Measure ℂ) f)
          intro z
          by_cases hz : z = b
          · simp [hz, f, tent, n0.le]
          · rw [indicator_of_notMem (by simpa using hz)]
            exact le_max_left ..
        _ ≤ H := hω.integral_le (perronMajorant_log_of_le hb' hAz hf)
    by_contra h
    have hp : 0 < (ω : Measure ℂ).real {b} :=
      ENNReal.toReal_pos h (measure_ne_top _ _)
    have hH : 0 ≤ H := sub_nonneg.mpr (Real.log_le_log
      (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem ha hb'))) (hAz a ha))
    have hex := hn ((H+1)/(ω : Measure ℂ).real {b}) (div_pos (by linarith) hp)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne'] at hex
    linarith
  · exact measure_mono_null (singleton_subset_iff.mpr hb) hω.supported

theorem dirac_singularToHarmonicMeasure (b : ℂ) :
    SingularToHarmonicMeasure (Measure.dirac b) := by
  intro Ω hΩ _ hbd a ha ω hω
  letI : NullSingletonClass (ω : Measure ℂ) := ⟨hω.singleton hΩ hbd ha⟩
  exact mutuallySingular_dirac b _

/-- An arbitrary countable atomic summand preserves the hypothesis. -/
theorem SingularToHarmonicMeasure.add_atomic {ι : Type*} [Countable ι]
    {μ : Measure ℂ} (hμ : SingularToHarmonicMeasure μ) (b : ι → ℂ) (r : ι → ℝ≥0∞) :
    SingularToHarmonicMeasure (μ + Measure.sum (fun i => r i • Measure.dirac (b i))) := by
  intro Ω hΩ hconn hbd a ha ω hω
  apply (hμ Ω hΩ hconn hbd a ha ω hω).add_left
  apply Measure.MutuallySingular.sum_left.mpr
  intro i
  exact (dirac_singularToHarmonicMeasure (b i) Ω hΩ hconn hbd a ha ω hω).smul (r i)

end ZeroEvolution

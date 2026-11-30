/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactObstacleKernel
import ZeroEvolution.ContactIncreasingMoments

noncomputable section
open Classical MeasureTheory Filter Metric Set Real
open scoped Topology ENNReal BoundedContinuousFunction
namespace ZeroEvolution

/-- Bounded harmonic moments of a fixed exterior pole pass to its hitting
measure on the obstacle. The complementary boundary mass tends to zero. -/
theorem diskObstacleMeasure_integral_tendsto {K : Set ℂ} (hK : IsCompact K) {η : FiniteMeasure ℂ}
    (hη : IsObstacleProbe K η) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {z : ℂ} (hz : z ∉ K) (f : ℂ →ᵇ ℝ)
    (hf : ∀ c r, 0 < r → closedBall c r ⊆ Kᶜ → circleAverage (f:ℂ → ℝ) c r = f c) :
    Tendsto (fun n => ∫ x, f x ∂diskObstacleMeasure hK (R n) z) atTop (𝓝 (f z)) := by
  let M n := diskObstacleMeasure hK (R n) z
  have hm : Tendsto (fun n => (M n).real univ) atTop (𝓝 1) := by
    simpa [M,Measure.real,Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp
      (diskObstacleMeasure_mass_tendsto hK hη hR hz)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by simpa only [sub_self,mul_zero] using ht.const_mul ‖f‖)
  filter_upwards [hR.eventually_gt_atTop ‖z‖] with n hn
  have hdom : z ∈ obstacleDomain K (R n) := ⟨by simpa using hn,hz⟩
  obtain ⟨ω,hω,he⟩ := openComponentMeasure_eq (domOpen hK (R n)) (domBound _ _) hdom
  have hI := hω.integral_eq_of_circleMean f (fun c r hr hD => hf c r hr
    (hD.trans ((connectedComponentIn_subset _ _).trans inter_subset_right)))
  have hd : M n = (ω:Measure ℂ).restrict K := by dsimp only [M,diskObstacleMeasure]; rw [he]
  have hsum := integral_add_compl₀ (μ := (ω:Measure ℂ)) hK.measurableSet.nullMeasurableSet (f.integrable _)
  have hdiff : (∫ x, f x ∂M n)-f z = -(∫ x in Kᶜ, f x ∂(ω:Measure ℂ)) := by rw [hd]; linarith
  change ‖(∫ x, f x ∂M n)-f z‖ ≤ ‖f‖*(1-(M n).real univ)
  rw [hdiff,norm_neg,hd,measureReal_restrict_apply_univ,← probReal_univ (μ := (ω:Measure ℂ)),← measureReal_compl hK.measurableSet]
  simpa only [measureReal_restrict_apply_univ] using norm_integral_le_of_norm_le_const
    (μ := (ω:Measure ℂ).restrict Kᶜ) (.of_forall fun x => f.norm_coe_le_norm x)

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactOpenKernel
import ZeroEvolution.ContactObstacleRecurrence
import ZeroEvolution.ContactObstacleOrder
import ZeroEvolution.ContactSweepData
import Mathlib.MeasureTheory.Measure.Sub

noncomputable section
open Classical MeasureTheory Metric Filter Set Real
open scoped Topology ENNReal BoundedContinuousFunction
namespace ZeroEvolution

def obstacleDomain (K : Set ℂ) (R : ℝ) := ball (0:ℂ) R \ K

theorem domOpen {K : Set ℂ} (hK : IsCompact K) (R : ℝ) : IsOpen (obstacleDomain K R) :=
  isOpen_ball.sdiff hK.isClosed

theorem domBound (K : Set ℂ) (R : ℝ) : Bornology.IsBounded (obstacleDomain K R) :=
  isBounded_ball.subset sdiff_subset

def diskObstacleMeasure {K : Set ℂ} (hK : IsCompact K) (R : ℝ) (z : ℂ) :=
  (openComponentMeasure (domOpen hK R) (domBound K R) z).restrict K

theorem diskObstacleMeasure_measurable {K : Set ℂ} (hK : IsCompact K) (R : ℝ) :
    Measurable (diskObstacleMeasure hK R) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [diskObstacleMeasure,Measure.restrict_apply hS]
  exact (Measure.measurable_coe (hS.inter hK.measurableSet)).comp (measurable_openComponentMeasure _ _)

theorem diskObstacleMeasure_mono {K : Set ℂ} (hK : IsCompact K) {r R : ℝ}
    (hKr : K ⊆ ball 0 r) (hr : r ≤ R) (z : ℂ) : diskObstacleMeasure hK r z ≤ diskObstacleMeasure hK R z := by
  by_cases hz : z ∈ obstacleDomain K r
  · have hz' : z ∈ obstacleDomain K R := ⟨ball_subset_ball hr hz.1,hz.2⟩
    obtain ⟨σ,hσ,h⟩ := openComponentMeasure_eq (domOpen hK r) (domBound _ _) hz
    obtain ⟨τ,hτ,h'⟩ := openComponentMeasure_eq (domOpen hK R) (domBound _ _) hz'
    unfold diskObstacleMeasure; rw [h,h']
    exact harmonicMeasure_nested_obstacle_restrict hK hKr hr hσ hτ
  · simp only [diskObstacleMeasure,openComponentMeasure,dif_neg hz,Measure.restrict_zero]
    exact bot_le

theorem diskObstacleMeasure_mass_le {K : Set ℂ} (hK : IsCompact K) (r : ℝ) (z : ℂ) :
    diskObstacleMeasure hK r z univ ≤ 1 := by
  by_cases hz : z ∈ obstacleDomain K r
  · obtain ⟨σ,_,h⟩ := openComponentMeasure_eq (domOpen hK r) (domBound _ _) hz
    simpa [diskObstacleMeasure,h] using prob_le_one (μ := (σ:Measure ℂ)) (s := K)
  · simp [diskObstacleMeasure,openComponentMeasure,hz]

theorem diskObstacleMeasure_mass_tendsto {K : Set ℂ} (hK : IsCompact K)
    {η : FiniteMeasure ℂ} (hη : IsObstacleProbe K η) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {z : ℂ} (hz : z ∉ K) : Tendsto (fun n => (diskObstacleMeasure hK (R n) z) univ) atTop (𝓝 1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hR.eventually_gt_atTop ‖z‖)
  let r (n : ℕ) := R (n+N)
  have hr : Tendsto r atTop atTop := hR.comp (tendsto_add_atTop_nat N)
  have hz' (n : ℕ) : z ∈ obstacleDomain K (r n) := ⟨by simpa [r] using hN (n+N) (by omega),hz⟩
  choose ω hw he using fun n => openComponentMeasure_eq (domOpen hK (r n)) (domBound _ _) (hz' n)
  obtain ⟨U,hU,hid⟩ := hη.continuous_potential
  have hesc := harmonicMeasure_obstacle_capture hK hη.mass hη.supported hU hid z hz hr
    (fun n => hN _ (by omega)) ω hw
  have hsmall : Tendsto (fun n => (ω n : Measure ℂ).real Kᶜ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hesc
    intro n
    have hh := (hw n).support_compact_obstacle hK
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hh] with x hx hnot
    exact hx.resolve_left hnot
  have hc := (tendsto_const_nhds (x := (1:ℝ))).sub hsmall
  have realLim : Tendsto (fun n => (ω n : Measure ℂ).real K) atTop (𝓝 1) := by
    simp only [sub_zero] at hc
    exact hc.congr fun n => by have h := measureReal_add_measureReal_compl (μ := (ω n:Measure ℂ)) hK.measurableSet; rw [probReal_univ] at h; linarith
  have hlim := ENNReal.continuous_ofReal.tendsto (1:ℝ) |>.comp realLim
  have htail : Tendsto (fun n => diskObstacleMeasure hK (R (n+N)) z univ) atTop (𝓝 1) := by
    have H : Tendsto (fun n => (ω n:Measure ℂ) K) atTop (𝓝 1) := by
      simpa only [Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one] using hlim
    apply H.congr
    intro n
    change (ω n:Measure ℂ) K = (openComponentMeasure (domOpen hK (r n)) (domBound _ _) z).restrict K univ
    rw [he,Measure.restrict_apply_univ]
  exact (tendsto_add_atTop_iff_nat N).mp htail

end ZeroEvolution

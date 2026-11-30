/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleHeatProfiles
import ZeroEvolution.SemicircleReal
import ZeroEvolution.CircleRotation

noncomputable section
open Set Filter Polynomial Complex Metric MeasureTheory
open scoped Topology
namespace ZeroEvolution

private theorem constant_of_height_difference {h s a b : ℝ} (hh : 0 < h) (hs : 0 < s) (hs' : s < 1)
    {U : ℂ → ℝ} (hA : ∀ᵐ z, U z+a = baselineHeatHeight h z)
    (hB : ∀ᵐ z, U z+b = twoGridHeatHeight h s z) : a = b := by
  have H (n : ℕ) : ∃ z : ℂ, (n:ℝ) < ‖z‖ ∧ U z+a = baselineHeatHeight h z ∧ U z+b = twoGridHeatHeight h s z := by
    let S : Set ℂ := {z | (n:ℝ) < ‖z‖}
    have ho : IsOpen S := isOpen_lt continuous_const continuous_norm
    have hn : S.Nonempty := ⟨((n+1:ℕ):ℂ), by change (n:ℝ) < ‖((n+1:ℕ):ℂ)‖; rw [Complex.norm_natCast]; exact_mod_cast Nat.lt_succ_self n⟩
    exact Measure.exists_mem_of_measure_ne_zero_of_ae (ho.measure_pos volume hn).ne' (ae_restrict_of_ae (hA.and hB))
  choose z hz he using H
  have ht : Tendsto (fun n => ‖z n‖) atTop atTop := tendsto_atTop_mono (fun n => (hz n).le) tendsto_natCast_atTop_atTop
  have hs₁ := heatMode_log_slope hh hs.le ht
  have hs₂ := heatMode_log_slope hh (sub_nonneg.mpr hs'.le) ht
  have h₃ := heatMode_log_slope hh zero_le_one ht
  obtain ⟨n,h₁,h₂,hn⟩ := ((hs₁.eventually_lt h₃ hs').and ((hs₂.eventually_lt h₃ (by linarith)).and
    ((Real.tendsto_log_atTop.comp ht).eventually_gt_atTop 0))).exists
  have h₁' := (div_lt_div_iff_of_pos_right hn).mp h₁
  have h₂' := (div_lt_div_iff_of_pos_right hn).mp h₂
  have h : max (heatMode h s (z n)) (heatMode h (1-s) (z n)) ≤ baselineHeatHeight h (z n) :=
    (max_le h₁'.le h₂'.le).trans (le_max_right ..)
  have hB' := (he n).2
  rw [twoGridHeatHeight, max_eq_left h] at hB'
  linarith [(he n).1]

/-- At every positive subcritical negative real heat time there are two
simple-root unit-circle preparations with distinct full-sequence weak output laws. -/
theorem unit_circle_subcritical_heat {h y : ℝ} (hh : 0 < h) (hy : 1 < y)
    (he : returnEquation y = 0) (ht : h < y) :
    ∃ (P Q : ℕ → ℂ[X]) (μ ν : FiniteMeasure ℂ),
      Prepares P (angular 1) ∧ Prepares Q (angular 1) ∧
      (∀ n, (P n).roots.Nodup ∧ (Q n).roots.Nodup ∧
        (∀ z ∈ (P n).roots, ‖z‖ = 1) ∧ (∀ z ∈ (Q n).roots, ‖z‖ = 1)) ∧
      Tendsto (fun n => zeroMeasure n (heat n (-h) (P n))) atTop (𝓝 μ) ∧
      Tendsto (fun n => zeroMeasure n (heat n (-h) (Q n))) atTop (𝓝 ν) ∧ μ ≠ ν := by
  obtain ⟨s,hs,hs',z,r,hr,hgap⟩ := subcritical_open_excess hh hy he ht
  let j (n : ℕ) := ⌊s*n⌋₊
  have hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨μ,a,_,hμ,hA⟩ := baseline_heat_weak hh
  obtain ⟨ν,b,_,hν,hB⟩ := twoGrids_heat_weak hh hs (by linarith) hj
  refine ⟨baselineGrid 1,fun n => twoGrids 1 n (j n),μ,ν,baseline_prepares zero_lt_one,
    twoGrids_prepares zero_lt_one hs (by linarith) hj,fun n => ?_,hμ,hν,?_⟩
  · have h₁ := (baseline_data zero_lt_one n).2.2
    have h₂ := (twoGrids_data zero_lt_one n (j n)).2.2
    exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩
  · rintro rfl
    have hc := constant_of_height_difference hh hs (by linarith) hA hB
    obtain ⟨w,hw,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (measure_ball_pos (volume : Measure ℂ) z hr).ne' (ae_restrict_of_ae (hA.and hB))
    have hig := (hgap w hw).2
    have hlow : baselineHeatHeight h w < heatMode h s w := by
      simpa [baselineHeatHeight, heatMode, hh, mul_pos hh hs] using hig
    have H' : baselineHeatHeight h w < twoGridHeatHeight h s w :=
      hlow.trans_le ((le_max_left ..).trans (le_max_right ..))
    linarith


/-- All radii and all nonzero complex subcritical heat times. -/
theorem circle_subcritical_heat {R y : ℝ} (hR : 0 < R) (hy : 1 < y)
    (he : returnEquation y = 0) {τ : ℂ} (hτ : τ ≠ 0) (ht : ‖τ‖ < y*R^2) :
    ∃ (P Q : ℕ → ℂ[X]) (μ ν : FiniteMeasure ℂ),
      Prepares P (angular R) ∧ Prepares Q (angular R) ∧
      (∀ n, (P n).roots.Nodup ∧ (Q n).roots.Nodup ∧
        (∀ z ∈ (P n).roots, ‖z‖ = R) ∧ (∀ z ∈ (Q n).roots, ‖z‖ = R)) ∧
      Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 μ) ∧
      Tendsto (fun n => zeroMeasure n (heat n τ (Q n))) atTop (𝓝 ν) ∧ μ ≠ ν := by
  let h := ‖τ‖/R^2
  have hp : 0 < h := div_pos (norm_pos_iff.mpr hτ) (sq_pos_of_pos hR)
  have hlt : h < y := (div_lt_iff₀ (sq_pos_of_pos hR)).mpr ht
  obtain ⟨c,hc,hn,et⟩ := time_scale_factor hτ hR
  have htime : c^2*(-(h:ℂ))=τ := et
  obtain ⟨P,Q,μ,ν,hP,hQ,hS,hμ,hν,hne⟩ := unit_circle_subcritical_heat hp hy he hlt
  have hinit : (angular 1).map (c*·) = angular R := by rw [angular_scale, mul_one, angular_rotate c, hn]
  have hroots (A : ℂ[X]) (hA : A.roots.Nodup) (hs : ∀ z ∈ A.roots, ‖z‖ = 1) :
      (scaleInput c A).roots.Nodup ∧ ∀ z ∈ (scaleInput c A).roots, ‖z‖ = R := by
    rw [scaleInput_roots hc]
    refine ⟨hA.map (fun _ _ e => mul_left_cancel₀ hc e), ?_⟩
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    simp [norm_mul, hn, hs a ha]
  refine ⟨_,_,_,_,hinit ▸ hP.scale hc,hinit ▸ hQ.scale hc,fun n => ?_,?_,?_,fun e => hne (scale_measure_injective hc e)⟩
  · have h₁ := hroots (P n) (hS n).1 (hS n).2.2.1
    have h₂ := hroots (Q n) (hS n).2.1 (hS n).2.2.2
    exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩
  · simpa only [htime] using heat_limit_scale (τ := -(h:ℂ)) hc hμ
  · simpa only [htime] using heat_limit_scale (τ := -(h:ℂ)) hc hν

end ZeroEvolution

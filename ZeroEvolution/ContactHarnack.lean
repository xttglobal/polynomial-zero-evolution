/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPerronLinear
import ZeroEvolution.DiskMeanBounds

noncomputable section
open Classical Filter Set Real Metric MeasureTheory InnerProductSpace
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

theorem supermean_envelope_represents {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (f : ℂ →ᵇ ℝ) (hf : SupermeanOn (f : ℂ → ℝ) Ω) :
    ∃ H : ℂ → ℝ, Measurable H ∧ (∀ z, ‖H z‖ ≤ ‖f‖) ∧
      (∀ c r, 0 < r → closedBall c r ⊆ Ω → circleAverage H c r = H c) ∧
      ∀ x ∈ Ω, upperPerron Ω x f = H x := by
  obtain ⟨H,v,hn,hv,hlim,hm,hb',hc⟩ := supermean_perron_approximation ho hb f hf
  refine ⟨H,hm,hb',hc,fun x hx => ?_⟩
  have h₁ := upperPerron_le ho hb hx hn
  change upperPerron Ω x (-f) ≤ -(H x) at h₁
  rw [upperPerron_neg ho hb hx] at h₁
  exact le_antisymm (ge_of_tendsto' (hlim x) (fun n => upperPerron_le ho hb hx (hv n))) (neg_le_neg_iff.mp h₁)

theorem upperPerron_close {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f g : ℂ →ᵇ ℝ} {e : ℝ} (he : ∀ x ∈ frontier Ω, |f x-g x| ≤ e) {z : ℂ} (hz : z ∈ Ω) :
    |upperPerron Ω z f - upperPerron Ω z g| ≤ e := by
  let C := BoundedContinuousFunction.const ℂ e
  have hC : upperPerron Ω z C = e := upperPerron_const ho hb hz e
  have h₁ : upperPerron Ω z f ≤ upperPerron Ω z (g+C) := upperPerron_mono ho hb hz fun x hx => by
    change f x ≤ g x+e; linarith [(abs_le.mp (he x hx)).2]
  have h₂ : upperPerron Ω z g ≤ upperPerron Ω z (f+C) := upperPerron_mono ho hb hz fun x hx => by
    change g x ≤ f x+e; linarith [(abs_le.mp (he x hx)).1]
  rw [upperPerron_add ho hb hz,hC] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Area means give a local Harnack estimate for nonnegative measurable
functions with the circle mean property, without a differentiability assumption. -/
theorem mean_harnack_local {Ω : Set ℂ} {H : ℂ → ℝ} (hm : Measurable H) {M : ℝ}
    (hb : ∀ z ∈ Ω, ‖H z‖ ≤ M) (hn : ∀ z ∈ Ω, 0 ≤ H z)
    (hmean : ∀ c r, 0 < r → closedBall c r ⊆ Ω → circleAverage H c r = H c)
    {c y : ℂ} {r : ℝ} (hr : 0 < r) (hc : closedBall c (2*r) ⊆ Ω) (hy : y ∈ closedBall c r) :
    H y ≤ 4*H c := by
  have hr' : 0 < 2*r := by positivity
  have hc' : c ∈ Ω := hc (mem_closedBall_self hr'.le)
  have hsub : closedBall y r ⊆ closedBall c (2*r) := closedBall_subset_closedBall' (by
    have h : dist y c ≤ r := hy
    linarith)
  have h₁ := disk_integral_submean hm y hr (fun x hx => hb x (hc (hsub hx)))
    (fun s hs => (hmean y s hs.1 ((closedBall_subset_closedBall hs.2).trans (hsub.trans hc))).ge)
  have h₂ := (disk_integral_between_means (s := 0) (u := H c) (l := H c) hm c hr' le_rfl hr'.le
    (fun x hx => hb x (hc hx)) (fun s hs => by rw [hmean c s hs.1 ((closedBall_subset_closedBall hs.2).trans hc)]; exact hn c hc')
    (fun s hs => (hmean c s hs.1 ((closedBall_subset_closedBall hs.2).trans hc)).le)
    (fun s hs => (hmean c s hs.1 ((closedBall_subset_closedBall hs.2).trans hc)).ge)).2
  have hI : IntegrableOn H (closedBall c (2*r)) := by
    apply (integrableOn_const (C := M) (isCompact_closedBall c (2*r)).measure_lt_top.ne).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with z hz
    exact hb z (hc hz)
  have hl := setIntegral_mono_set hI
    (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => hn z (hc hz))
    (ae_of_all _ fun z hz => hsub hz)
  have he := h₁.trans (hl.trans h₂)
  apply (mul_le_mul_iff_right₀ (mul_pos pi_pos (sq_pos_of_pos hr))).mp
  nlinarith only [he]

/-- The Harnack estimate for Perron values has a universal factor
on a concentric half disk and holds for every nonnegative boundary test. -/
theorem upperPerron_harnack {Ω : Set ℂ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (f : ℂ →ᵇ ℝ) (hf : ∀ z ∈ frontier Ω, 0 ≤ f z)
    {c y : ℂ} {r : ℝ} (hr : 0 < r) (hc : closedBall c (2*r) ⊆ Ω) (hy : y ∈ closedBall c r) :
    upperPerron Ω y f ≤ 4*upperPerron Ω c f := by
  have hc' : c ∈ Ω := hc (mem_closedBall_self (by positivity))
  have hy' : y ∈ Ω := hc (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hy)
  by_contra! hrev
  let e := (upperPerron Ω y f-4*upperPerron Ω c f)/10
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨A,B,hA,hB,hclose⟩ := exists_supermean_difference_approximation hb f he
  obtain ⟨U,hU,hUb,hu,hp⟩ := supermean_envelope_represents ho hb A hA
  obtain ⟨V,hV,hVb,hv,hq⟩ := supermean_envelope_represents ho hb B hB
  have hnear (z : ℂ) (hz : z ∈ Ω) : |upperPerron Ω z f-(U z-V z)| ≤ e := by
    have h₁ := upperPerron_close (f := f) (g := A-B) ho hb (fun x hx => (hclose x (frontier_subset_closure hx)).le) hz
    change |upperPerron Ω z f - upperPerronLinear ho hb hz (A-B)| ≤ e at h₁
    rw [map_sub] at h₁
    change |upperPerron Ω z f - (upperPerron Ω z A-upperPerron Ω z B)| ≤ e at h₁
    rwa [hp z hz,hq z hz] at h₁
  let H (z : ℂ) := U z-V z+e
  have hm : Measurable H := (hU.sub hV).add measurable_const
  have hn (z : ℂ) (hz : z ∈ Ω) : 0 ≤ H z := by
    have h0 := upperPerron_mono ho hb hz (f := BoundedContinuousFunction.const ℂ 0) hf
    rw [upperPerron_const ho hb hz] at h0
    dsimp [H]; linarith [(abs_le.mp (hnear z hz)).2]
  have hbound (z : ℂ) (_ : z ∈ Ω) : ‖H z‖ ≤ ‖A‖+‖B‖+‖e‖ :=
    (norm_add_le ..).trans (add_le_add_left ((norm_sub_le ..).trans (add_le_add (hUb _) (hVb _))) _)
  have hmean (x : ℂ) (s : ℝ) (hs : 0 < s) (hB : closedBall x s ⊆ Ω) : circleAverage H x s = H x := by
    have hi {W : ℂ → ℝ} {L : ℝ} (hw : Measurable W) (hb : ∀ z, ‖W z‖ ≤ L) : CircleIntegrable W x s := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mpr
      apply (integrable_const L).mono' (hw.comp (continuous_circleMap ..).measurable).aestronglyMeasurable
      exact ae_of_all _ fun _ => hb _
    change circleAverage ((U-V)+(fun _ => e)) x s = U x-V x+e
    rw [circleAverage_add ((hi hU hUb).sub (hi hV hVb)) (circleIntegrable_const e _ _),
      circleAverage_const,circleAverage_sub (hi hU hUb) (hi hV hVb),hu x s hs hB,hv x s hs hB]
  have hh := mean_harnack_local hm hbound hn hmean hr hc hy
  dsimp [H,e] at hh
  have hyb := abs_le.mp (hnear y hy')
  have hcb := abs_le.mp (hnear c hc')
  dsimp [e] at hyb hcb
  linarith

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferLoop
import ZeroEvolution.HeatTransferPaths
import ZeroEvolution.HeatTransferRadialLower
import ZeroEvolution.HeatTransferEscape

noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution


def distantPhase (μ : FiniteMeasure ℂ) (w : ℂ) (h D : ℝ) (z : ℂ) : EReal :=
  if z = (D:ℂ) then ⊥ else
    canonicalPotential μ (w+z) + ((D^2/(2*h)*rationalKernel (-z/D):ℝ):EReal)

def distantBarrier (μ : FiniteMeasure ℂ) (w : ℂ) (h D : ℝ) : EReal :=
  ⨅ γ : EnclosingLoop (D/2), ⨆ t : ℝ, distantPhase μ w h D (γ.path t)

def heatBarrier (μ : FiniteMeasure ℂ) (w : ℂ) (h : ℝ) : EReal :=
  contourBarrier (fun z => canonicalPotential μ z + (((z-w)^2).re/(2*h):ℝ))

/-- For every real level below the heat barrier, all sufficiently distant
auxiliary barriers lie above that level. This is the lower-limit comparison
of §4, on almost every horizontal ordinate. -/
theorem distantBarrier_eventually_ge (μ : FiniteMeasure ℂ) (hm : μ.mass = 1)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ t : ℝ, ∀ w : ℂ, w.im = t → ∀ c c' : ℝ, c < c' → (c':EReal) < heatBarrier μ w h →
      ∀ᶠ D : ℝ in atTop, (c:EReal) ≤ distantBarrier μ w h D := by
  have hmpos : 0 < μ.mass := by rw [hm]; exact zero_lt_one
  filter_upwards [canonical_horizontal_escape μ hmpos] with t ht
  intro w hw c c' hcc hW
  let ε := (c'-c)/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨R₀,hR₀⟩ := ht w hw c
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.mp (canonicalPotential_outer_upper μ w hε)
  obtain ⟨R,hbase,hR,hlower⟩ := canonicalPotential_good_radii μ w hε
    (max (max R₀ R₁) (2*h+1))
  have h₀ := (le_max_left R₀ R₁).trans ((le_max_left ..).trans hbase)
  have h₁ := (le_max_right R₀ R₁).trans ((le_max_left ..).trans hbase)
  have hRh : 2*h ≤ R^2 := by nlinarith [(le_max_right ..).trans hbase, sq_nonneg (R-1)]
  have hup := hR₁ R h₁
  filter_upwards [eventually_ge_atTop (4*R),eventually_ge_atTop (5*R^3/(2*h*ε))] with D hDR hDE
  have hD : 0 < D := by linarith
  have hclose : 5*R^3/(2*h*D) ≤ ε := by
    rw [div_le_iff₀ (by positivity)] at hDE ⊢
    linarith
  apply le_iInf
  intro γ
  by_contra! hf
  have hpath (v : ℝ) : distantPhase μ w h D (γ.path v) < (c:EReal) := (le_iSup _ v).trans_lt hf
  have hgate (v : ℝ) (hp : (γ.path v).re ≤ D/2) (hy : (γ.path v).im = 0) : ‖γ.path v‖ < R := by
    by_contra! hr
    let x := (γ.path v).re
    have he : γ.path v = (x:ℂ) := Complex.ext rfl (by simpa using hy)
    have hlt : x < D/2 := lt_of_le_of_ne hp (fun e => γ.avoids v (by rw [he,e]))
    have hp' : 0 < 1+2*(-x/D) := by field_simp; linarith
    have hrat := rationalKernel_real_nonnegative hp'
    have hrat' : 0 ≤ D^2/(2*h)*rationalKernel (-(γ.path v)/D) := by
      rw [he]
      push_cast at hrat
      exact mul_nonneg (by positivity) hrat
    have hnorm : ‖γ.path v‖ = |x| := by simp [he]
    have hu := hR₀ x (h₀.trans (by simpa [hnorm] using hr))
    have H := hpath v
    have hnode : γ.path v ≠ (D:ℂ) := by
      intro e
      rw [e,Complex.ofReal_re] at hp
      linarith
    rw [distantPhase,if_neg hnode] at H
    have hu' : (c:EReal) < canonicalPotential μ (w+γ.path v) := by rw [he];exact hu
    exact hu'.not_ge ((le_add_of_nonneg_right (EReal.coe_nonneg.mpr hrat')).trans H.le)
  obtain ⟨a,b,hab,hra,hia,hrb,hib,hin⟩ := enclosing_loop_disk_crossing γ.smooth.continuous
    γ.angle_cont γ.wind (fun v => norm_pos_iff.mpr (sub_ne_zero.mpr (γ.avoids v))) γ.re_eq γ.im_eq
    (by linarith : R ≤ D/2) hgate
  let U := fun z : ℂ => canonicalPotential μ (w+z)
  let J := centeredRadialMean μ w
  have H := arc_to_heat_barrier (U := U) (J := J) hh hR hRh hε.le
    (fun z hz => hup ‖z‖ hz (w+z) (by simp))
    (fun z hz => hlower (w+z) (by simpa using hz))
    (fun s hs => by simpa [J,hm] using centeredRadialMean_increment μ w hR hs)
    γ.smooth hab ⟨hra,hia⟩ ⟨hrb,hib⟩ (c := c+ε) (fun v hv => by
      have hk := abs_le.mp ((distantKernel_uniform_bound hD hh hDR (hin v hv)).trans hclose)
      have hq : ((γ.path v)^2).re/(2*h) ≤ D^2/(2*h)*rationalKernel (-(γ.path v)/D)+ε := by linarith [hk.1]
      apply (add_le_add_right (EReal.coe_le_coe_iff.mpr hq) (U (γ.path v))).trans
      rw [EReal.coe_add, ← add_assoc, EReal.coe_add]
      have hnode : γ.path v ≠ (D:ℂ) := by
        intro e
        have hz := hin v hv
        rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD] at hz
        linarith
      have hp := hpath v
      rw [distantPhase,if_neg hnode] at hp
      exact add_le_add hp.le le_rfl)
  have H' : heatBarrier μ w h ≤ ((c+ε+2*ε:ℝ):EReal) := by
    unfold heatBarrier
    rw [← contourBarrier_translate _ w]
    simpa only [U, add_sub_cancel_left] using H
  exact (not_lt_of_ge (H'.trans (EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith)))) hW

/-- The limiting loop comparison at planar-almost every target. -/
theorem heatBarrier_le_liminf_distantBarrier (μ : FiniteMeasure ℂ) (hm : μ.mass = 1)
    {h : ℝ} (hh : 0 < h) : ∀ᵐ w : ℂ,
      heatBarrier μ w h ≤ liminf (fun D : ℝ => distantBarrier μ w h D) atTop := by
  have ht := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).tendsto_ae.eventually
    (distantBarrier_eventually_ge μ hm hh)
  have hw := Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually ht
  filter_upwards [hw] with w hwin
  apply (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro b hb
  obtain ⟨c,hbc,hc⟩ := EReal.exists_between_coe_real hb
  obtain ⟨c',hcc,hc'⟩ := EReal.exists_between_coe_real hc
  exact (hwin w rfl c c' (EReal.coe_lt_coe_iff.mp hcc) hc').mono (fun _ H => hbc.trans_le H)

end ZeroEvolution

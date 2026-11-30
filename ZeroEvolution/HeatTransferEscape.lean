/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferOrdinates
import ZeroEvolution.CanonicalPotential

noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution

/-- A good ordinate contains no atoms or polar evaluations. On such an
ordinate the canonical potential tends to +∞ at both ends if the input has
positive mass. -/
theorem canonical_horizontal_escape (μ : FiniteMeasure ℂ) (hm : 0 < μ.mass) :
    ∀ᵐ t : ℝ, ∀ w : ℂ, w.im = t → ∀ C : ℝ, ∃ R : ℝ, ∀ x : ℝ, R ≤ |x| →
      (C:EReal) < canonicalPotential μ (w+x) := by
  filter_upwards [horizontal_log_slope μ, good_horizontal_ordinates μ, good_ordinate_heat_lower μ]
    with t ht hg hlow
  intro w hw C
  obtain ⟨_,hint⟩ := hlow w hw 1 zero_lt_one
  have hid (x : ℝ) : canonicalPotential μ (w+x) = (normalizedPotential μ (w+x):EReal) := by
    refine canonicalPotential_of_integrable μ _ ?_ (hint x).1
    filter_upwards [hg.2] with b hb
    rintro rfl
    simp [hw] at hb
  have hdir (v : ℝ → ℂ) (him : ∀ r, (v r).im = t) (hinf : Tendsto (fun r => ‖v r‖) atTop atTop) :
      ∀ᶠ r : ℝ in atTop, C < normalizedPotential μ (v r) := by
    have hs : Tendsto (fun r => 1+‖v r‖) atTop atTop :=
      tendsto_atTop_mono (fun r => by linarith) hinf
    have hlog := Real.tendsto_log_atTop.comp hs
    have h := (ht v him hinf).pos_mul_atTop (by exact_mod_cast hm) hlog
    have H : Tendsto (fun r => normalizedPotential μ (v r)) atTop atTop := by
      apply h.congr'
      filter_upwards [hlog.eventually_gt_atTop 0] with r hr
      exact div_mul_cancel₀ _ hr.ne'
    exact H.eventually_gt_atTop _
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hdir (fun x => w+x) (by simp [hw]) (by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k-w.re)] with r hr
    linarith [Complex.re_le_norm (w+(r:ℂ)),show (w+(r:ℂ)).re=w.re+r by simp]))
  obtain ⟨v,hv⟩ := eventually_atTop.mp (hdir (fun x => w+(-x:ℝ)) (by simp [hw]) (by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k+w.re)] with r hr
    have h := (abs_le.mp (Complex.abs_re_le_norm (w+(-r:ℝ)))).1
    simp only [Complex.add_re,Complex.ofReal_re] at h
    linarith))
  refine ⟨max u v, fun x hx => ?_⟩
  rw [hid, EReal.coe_lt_coe_iff]
  rcases le_total 0 x with h|h
  · exact hu x ((le_max_left ..).trans (by simpa [abs_of_nonneg h] using hx))
  · simpa using hv (-x) ((le_max_right ..).trans (by simpa [abs_of_nonpos h] using hx))

end ZeroEvolution

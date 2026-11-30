/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteWeak
import ZeroEvolution.SemicircleDensity

noncomputable section
open MeasureTheory Complex Filter Polynomial
open scoped Topology
namespace ZeroEvolution

/-- The single-power semicircle limit in §6. Each zero has weight 1/j, where
the heat operator itself uses N. Both the density and variance are explicit. -/
theorem hermite_semicircle_limit {j : ℕ → ℕ} {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hle : ∀ᶠ n in atTop, j n ≤ n)
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s)) :
    Tendsto (fun n => zeroMeasure (j n) (heat n (-h) (X^(j n)))) atTop
      (𝓝 ((semicircle (h*s) (mul_pos hh hs)).map Complex.ofReal)) := by
  obtain ⟨μ,_,hm,hchar⟩ := hermiteLaw_weak hs hh.le hle hj
  have he := semicircle_of_transform (mul_pos hh hs) (fun z hz => hchar z hz.ne')
  exact he ▸ hm

theorem semicircle_transform {d : ℝ} (hd : 0 < d) :
    (semicircle d hd).mass = 1 ∧ ∀ z : ℂ, z.im ≠ 0 →
      StieltjesBranch d z (realStieltjes (semicircle d hd) z) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn => by simp [hn.ne'])
  obtain ⟨μ,hμ,_,hchar⟩ := hermiteLaw_weak zero_lt_one hd.le (.of_forall fun n => le_rfl) hu
  simp only [mul_one] at hchar
  have he := semicircle_of_transform hd (fun z hz => hchar z hz.ne')
  exact he ▸ ⟨hμ,hchar⟩

end ZeroEvolution

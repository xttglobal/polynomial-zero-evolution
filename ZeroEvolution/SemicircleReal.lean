/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.SemicircleExterior
import ZeroEvolution.SemicircleLabels
import ZeroEvolution.SemicircleVertical

noncomputable section
open Complex Set Filter Metric MeasureTheory
open scoped Topology
namespace ZeroEvolution

/-- Both real-axis formulas for the ordinary log potential, including the band edges. -/
theorem semicirclePotential_real {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    semicirclePotential d hd (x:ℂ) = realModeHeight d x := by
  let z (y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa [z] using ((Complex.continuous_ofReal.tendsto (0:ℝ)).mul_const I).const_add (x:ℂ)
  have hl := (upperLabel_continuous d).continuousAt.tendsto.comp hz
  obtain ⟨hp,e⟩ := upperLabel_real_height hd hx
  have he := ((Real.continuousAt_log (norm_ne_zero_iff.mpr hp)).tendsto.comp hl.norm).add
    ((Complex.continuous_re.continuousAt.tendsto.comp ((hl.inv₀ hp).pow 2)).const_mul (d/2))
  rw [e] at he
  have h : Tendsto (fun y => semicirclePotential d hd (z y)) (𝓝[>] 0) (𝓝 (realModeHeight d x)) := by
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ⟨hz',hr,hi⟩ := upperLabel_exterior hd (w := z y) (by simpa [z] using hx) (by simpa [z] using hy)
    exact hz' ▸ (semicirclePotential_exterior hd hr hi.ne').symm
  exact tendsto_nhds_unique ((semicirclePotential_vertical hd x).mono_left nhdsWithin_le_nhds) h

/-- The smaller positive mode exceeds the baseline on a nonempty open ball
above the real line at every positive time below the return threshold. -/
theorem subcritical_open_excess {h y : ℝ} (hh : 0 < h) (hy : 1 < y)
    (he : returnEquation y = 0) (ht : h < y) :
    ∃ (s : ℝ) (hs : 0 < s), s < 1/4 ∧ ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧
      ∀ w ∈ ball z r, 0 < w.im ∧
        max 0 (semicirclePotential h hh w) < s*semicirclePotential (h*s) (mul_pos hh hs) w := by
  obtain ⟨s,hs,hs',_,hx⟩ := subcritical_crossing hh hy he ht
  refine ⟨s,hs,hs',?_⟩
  let x := 1+h*s
  have hdx : 0 ≤ x := by dsimp [x]; positivity
  let d := h*s
  have hd := mul_pos hh hs
  have hx' : max 0 (semicirclePotential h hh (x:ℂ)) < s*semicirclePotential d hd (x:ℂ) := by
    rw [semicirclePotential_real hh hdx,semicirclePotential_real hd hdx]
    exact hx
  let z (b : ℝ) := (x:ℂ)+(b:ℂ)*I
  have h₁ := (tendsto_const_nhds (x := (0:ℝ))).max (semicirclePotential_vertical hh x)
  have h₂ := (semicirclePotential_vertical hd x).const_mul s
  have H := (h₁.eventually_lt h₂ hx').filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨b,hb,hB⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and H).exists
  have hi : 0 < (z b).im := by simpa [z] using hb
  have hcont (a : ℝ) (ha : 0 < a) : ContinuousAt (semicirclePotential a ha) (z b) := by
    have hh := (Complex.continuous_re.continuousAt.comp (semicircleComplexLog_hasDerivAt ha hi.ne').continuousAt)
    apply hh.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually_ne hi.ne'] with v hv
    exact (semicircleComplexLog_re ha hv).symm
  have hn := (continuousAt_const.max (hcont h hh)).eventually_lt (continuousAt_const.mul (hcont d hd)) hB
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((Complex.continuous_im.continuousAt.eventually_const_lt hi).and hn)
  exact ⟨z b,r,hr,fun w hw => hr' hw⟩

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteRiccati
import ZeroEvolution.RootTransform
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Polynomial Complex Filter Metric
open scoped Topology
namespace ZeroEvolution

/-- Bounds on the logarithmic derivative and its derivative, independent of
the initial degree and mode. The sign selects the Stieltjes branch. -/
theorem hermiteTransform_bounds {N j : ℕ} (hj : j ≤ N) (hj₀ : 0 < j)
    {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z.im ≠ 0) :
    ‖hermiteTransform N h j z‖ ≤ 1/|z.im| ∧
    ‖deriv (hermiteTransform N h j) z‖ ≤ 1/|z.im|^2 ∧
    z.im*(hermiteTransform N h j z).im ≤ 0 := by
  let K : ℂ[X] := heat N (-h) (X^j)
  have hK : K.eval z ≠ 0 := hermiteValue_ne_zero_of_im hj hh hz
  have hn : z ∉ K.roots := fun h => hK (isRoot_of_mem_roots h)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj₀
  have hcard : K.roots.card = j := by simp [K, IsAlgClosed.card_roots_eq_natDegree, heat_natDegree_preserved]
  have hs (y : ℂ) (hy : K.eval y ≠ 0) :
      hermiteTransform N h j y = rootSum K.roots y/(j:ℂ) := by
    rw [← eval_derivative_div K hy]
    change _/(_*_) = _/ _ / _
    ring
  have he : hermiteTransform N h j =ᶠ[𝓝 z] (fun y => rootSum K.roots y/(j:ℂ)) :=
    ((K.hasDerivAt z).continuousAt.eventually_ne hK).mono hs
  obtain ⟨hb,hd,hi⟩ := rootSum_bounds K.roots
    (fun b h => (hermite_root_support hj hh (isRoot_of_mem_roots h)).1) hz
  have hcoef := (rootSum_hasDerivAt K.roots hn).div_const (j:ℂ)
  rw [hs z hK, he.deriv_eq, hcoef.deriv, ← (rootSum_hasDerivAt K.roots hn).deriv]
  simp only [hcard] at hb hd
  simp only [norm_div, Complex.norm_natCast, Complex.div_natCast_im]
  refine ⟨(div_le_iff₀ hj').mpr (by linarith [show (j:ℝ)/|z.im| = (1/|z.im|)*j by ring]),
    (div_le_iff₀ hj').mpr (by linarith [show (j:ℝ)/|z.im|^2 = (1/|z.im|^2)*j by ring]), ?_⟩
  rw [← mul_div_assoc]
  exact div_nonpos_of_nonpos_of_nonneg hi hj'.le

def StieltjesBranch (d : ℝ) (z m : ℂ) : Prop :=
  (d:ℂ)*m^2-z*m+1 = 0 ∧ z.im*m.im ≤ 0

/-- Of the two scalar roots, at most one has imaginary part of the required sign. -/
theorem stieltjesBranch_unique {d : ℝ} (hd : 0 ≤ d) {z m n : ℂ} (hz : z.im ≠ 0)
    (hm : StieltjesBranch d z m) (hn : StieltjesBranch d z n) : m = n := by
  have h : (m-n)*((d:ℂ)*(m+n)-z) = 0 := by linear_combination hm.1 - hn.1
  rcases mul_eq_zero.mp h with e|e
  · exact sub_eq_zero.mp e
  · have he := congrArg Complex.im (sub_eq_zero.mp e)
    simp only [Complex.im_ofReal_mul, Complex.add_im] at he
    have hneg : d*(z.im*m.im+z.im*n.im) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd (add_nonpos hm.2 hn.2)
    nlinarith [congrArg (z.im * ·) he, sq_pos_of_ne_zero hz]

/-- For j/N tending to a positive fraction, the logarithmic derivatives
converge at every nonreal target to the unique root of the semicircle quadratic
with Stieltjes sign. -/
theorem hermiteTransform_limit {j : ℕ → ℕ} {s h : ℝ} (hs : 0 < s) (hh : 0 ≤ h)
    (hle : ∀ᶠ n in atTop, j n ≤ n)
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s)) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ m : ℂ, StieltjesBranch (h*s) z m ∧
      Tendsto (fun n => hermiteTransform n h (j n) z) atTop (𝓝 m) := by
  let u n := hermiteTransform n h (j n) z
  let v n := deriv (hermiteTransform n h (j n)) z
  have hj₀ : ∀ᶠ n in atTop, 0 < j n := by
    filter_upwards [hj.eventually_const_lt hs] with n hn
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at hn
  have hb := (hle.and hj₀).mono fun n hn => hermiteTransform_bounds hn.1 hn.2 hh hz
  have hball : ∀ᶠ n in atTop, u n ∈ closedBall (0:ℂ) (1/|z.im|) :=
    hb.mono fun n hn => by simpa [mem_closedBall, u] using hn.1
  have herr : Tendsto (fun n => ((h:ℂ)/n)*v n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun n : ℕ => (h/n)*(1/|z.im|^2)) (.of_forall fun n => norm_nonneg _)
    · filter_upwards [hb] with n hn
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hn.2.1 (by positivity)
    · simpa only [zero_mul] using (tendsto_const_div_atTop_nhds_zero_nat h).mul_const (1/|z.im|^2)
  have hd : Tendsto (fun n => (h:ℂ)*(j n)/n) atTop (𝓝 ((h*s:ℝ):ℂ)) := by
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (hj.const_mul h)
    simpa [Function.comp_def, mul_div_assoc] using ht
  have branch (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) {m : ℂ}
      (hm : Tendsto (u ∘ ν) atTop (𝓝 m)) : StieltjesBranch (h*s) z m := by
    constructor
    · have e := ((((hd.comp hν).mul (hm.pow 2)).add (herr.comp hν)).sub (hm.const_mul z)).add_const 1
      simp only [add_zero] at e
      apply tendsto_nhds_unique e
      apply tendsto_const_nhds.congr'
      filter_upwards [hν.eventually hle, hν.eventually hj₀] with n hn hn'
      exact (hermite_riccati hn hn' h (hermiteValue_ne_zero_of_im hn hh hz)).symm
    · apply le_of_tendsto ((Complex.continuous_im.continuousAt.tendsto.comp hm).const_mul z.im)
      exact (hν.eventually hb).mono fun n hn => hn.2.2
  obtain ⟨m, _, φ, hφ, hm⟩ := (isCompact_closedBall ..).tendsto_subseq' hball.frequently
  have hm' := branch φ hφ.tendsto_atTop hm
  refine ⟨m, hm', tendsto_of_subseq_tendsto fun ν hν => ?_⟩
  obtain ⟨v, _, ψ, hψ, hv⟩ := (isCompact_closedBall ..).tendsto_subseq' (hν.eventually hball).frequently
  have hv' := branch (ν ∘ ψ) (hν.comp hψ.tendsto_atTop) hv
  obtain rfl := stieltjesBranch_unique (mul_nonneg hh hs.le) hz hv' hm'
  exact ⟨ψ, hv⟩

end ZeroEvolution

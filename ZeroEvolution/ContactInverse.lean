/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactPolarEnergy

noncomputable section
open MeasureTheory Filter Finset Metric Real Set
open scoped Topology ENNReal
namespace ZeroEvolution

private theorem dyadic_difference_bound {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z ≤ normalizedPotential ν z + c) (w : ℂ) :
    ∃ C : ℝ, ∀ n, dyadicEnergy ν w n - dyadicEnergy μ w n ≤ C := by
  let J (η : FiniteMeasure ℂ) (r : ℝ) := ∫ a, meanKernel w r a ∂η
  have hL : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(J ν 1 - J μ 1 + c)/log 2 + ν.mass, fun n => ?_⟩
  have hu := (dyadicEnergy_jensen μ w n).2
  have hv := (dyadicEnergy_jensen ν w n).1
  have ho := mean_comparison_of_ae h w (dyadicRadius_pos n)
  change J μ 1 - J μ (dyadicRadius n) ≤ _ at hu
  change _ ≤ J ν 1 - J ν (dyadicRadius n) at hv
  change J μ (dyadicRadius n) ≤ J ν (dyadicRadius n) + c at ho
  rw [← sub_le_iff_le_add, le_div_iff₀ hL]
  nlinarith

private theorem energy_bounded_of_density_gap {m μ ν : FiniteMeasure ℂ} (w : ℂ)
    {e C : ℝ} (he : 0 < e) (hc : ∀ n, dyadicEnergy ν w n - dyadicEnergy μ w n ≤ C)
    (hgap : ∀ᶠ n : ℕ in atTop, e * diskMass m w n ≤ diskMass ν w n - diskMass μ w n) :
    ∃ K : ℝ, ∀ n, dyadicEnergy m w n ≤ K := by
  let F (n : ℕ) := e*dyadicEnergy m w n - dyadicEnergy ν w n + dyadicEnergy μ w n
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgap
  let D := ∑ j ∈ range (N+1), |F j|
  have hb (n : ℕ) (hn : n ≤ N) : F n ≤ D := by
    apply (le_abs_self _).trans
    exact single_le_sum (f := fun j => |F j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
  have hd (n : ℕ) : F n ≤ D := by
    induction n with
    | zero => exact hb _ (Nat.zero_le _)
    | succ n ih =>
      by_cases hn : n+1 ≤ N
      · exact hb _ hn
      · have h₁ := hN n (by omega)
        exact le_trans (by dsimp [F,dyadicEnergy]; rw [sum_range_succ, sum_range_succ, sum_range_succ]; nlinarith : F (n+1) ≤ F n) ih
  refine ⟨(D+C)/e, fun n => (le_div_iff₀ he).mpr ?_⟩
  have h₁ := hd n; dsimp [F] at h₁
  nlinarith [hc n]

private theorem rn_ratio_limit {η m : FiniteMeasure ℂ} (x : ℂ)
    (h : Tendsto (fun r => (η : Measure ℂ) (closedBall x r) / (m : Measure ℂ) (closedBall x r))
      (𝓝[>] 0) (𝓝 ((η : Measure ℂ).rnDeriv (m : Measure ℂ) x)))
    (hf : (η : Measure ℂ).rnDeriv (m : Measure ℂ) x ≠ ∞) :
    Tendsto (fun n => diskMass η x n / diskMass m x n) atTop
      (𝓝 (((η : Measure ℂ).rnDeriv (m : Measure ℂ) x).toReal)) := by
  have hh := ENNReal.continuousAt_toReal hf |>.tendsto.comp (h.comp dyadicRadius_tendsto)
  simpa only [Function.comp_def, ENNReal.toReal_div, diskMass, Measure.real] using hh

/-- Inverse maximum principle on logarithmically polar sets. A polar witness
is a finite planar logarithmic potential equal to minus infinity on the set.
The proof uses dyadic Jensen energies, mutual energy symmetry and differentiation
of measures, without any regularity assumption on the two compared measures. -/
theorem inverse_maximum_on_polar {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z ≤ normalizedPotential ν z + c)
    {s : Set ℂ} (hs : MeasurableSet s) (σ : FiniteMeasure ℂ)
    (hp : ∀ z ∈ s, canonicalPotential σ z = ⊥) :
    (ν : Measure ℂ).restrict s ≤ (μ : Measure ℂ).restrict s := by
  let m := μ+ν
  let ref := (m : Measure ℂ)
  have hder : ∀ᵐ x ∂ref.restrict s, (ν : Measure ℂ).rnDeriv ref x ≤ (μ : Measure ℂ).rnDeriv ref x := by
    rw [ae_restrict_iff' hs]
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (ν : Measure ℂ) ref,
      Besicovitch.ae_tendsto_rnDeriv (μ : Measure ℂ) ref, Measure.rnDeriv_ne_top (ν : Measure ℂ) ref,
      Measure.rnDeriv_ne_top (μ : Measure ℂ) ref, ae_infinite_self_potential_on_pole_set m σ]
      with x hν hμ hνf hμf hpol hx
    by_contra! hrev
    let A := ((μ : Measure ℂ).rnDeriv ref x).toReal
    let B := ((ν : Measure ℂ).rnDeriv ref x).toReal
    have hab : A < B := (ENNReal.toReal_lt_toReal hμf hνf).mpr hrev
    let e := (B-A)/2
    have he : 0 < e := by dsimp [e]; linarith
    have hlim := (rn_ratio_limit (m := m) (η := ν) x hν hνf).sub
      (rn_ratio_limit (m := m) (η := μ) x hμ hμf)
    have hgap : ∀ᶠ n : ℕ in atTop, e * diskMass m x n ≤ diskMass ν x n - diskMass μ x n := by
      have he' : e < B-A := by dsimp [e]; linarith
      filter_upwards [hlim.eventually_const_lt he'] with n hn
      change e < _/_ - _/_ at hn
      rw [← sub_div] at hn
      by_cases h0 : diskMass m x n = 0
      · simp [h0] at hn
        linarith
      · exact ((lt_div_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0))).mp hn).le
    obtain ⟨C,hC⟩ := dyadic_difference_bound h x
    have hbd := energy_bounded_of_density_gap x he hC hgap
    exact (canonicalPotential_ne_bot_iff_energy_bounded m x).mpr hbd (hpol (hp x hx))
  have hμ : (μ : Measure ℂ) ≪ ref := Measure.AbsolutelyContinuous.rfl.add_right _
  have hν : (ν : Measure ℂ) ≪ ref := Measure.AbsolutelyContinuous.rfl.add_right' _
  calc
    _ = (ref.restrict s).withDensity ((ν : Measure ℂ).rnDeriv ref) := by
      rw [← restrict_withDensity hs, Measure.withDensity_rnDeriv_eq _ _ hν]
    _ ≤ _ := withDensity_mono hder
    _ = _ := by rw [← restrict_withDensity hs, Measure.withDensity_rnDeriv_eq _ _ hμ]

end ZeroEvolution

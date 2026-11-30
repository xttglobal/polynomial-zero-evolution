/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferRates
import ZeroEvolution.TightnessHartogsDisks

noncomputable section
open Filter Set MeasureTheory Metric Real Polynomial
open scoped Topology ENNReal
namespace ZeroEvolution

private theorem normalized_rate_iff {n : ℕ} (hn : 0 < n) {P Q : ℂ[X]} (hp : P ≠ 0) (z : ℂ) (c : ℝ) :
    ENNReal.ofReal (normalizedModulus n P Q z) ≤ EReal.exp (c:EReal) ↔
      ‖Q.eval z‖ ≤ radialMahler P 1*Real.exp (n*c) := by
  have hp' := radialMahler_pos hp zero_lt_one
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [EReal.exp_coe,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, normalizedModulus,
    Real.rpow_inv_le_iff_of_pos (by positivity) (Real.exp_pos _).le hn',
    Real.rpow_def_of_pos (Real.exp_pos c),Real.log_exp,div_le_iff₀ hp',mul_comm c (n:ℝ),mul_comm (Real.exp _) _]

theorem rate_from_disk_limits {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c s : ℝ}
    (hp : ∀ n, P n ≠ 0) (hd : Tendsto d atTop atTop) {w : ℂ}
    (hs : canonicalPotential η w + c < (s:EReal))
    (hlim : ∀ r : ℝ, 0 < r → Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x+(c:EReal))))) :
    LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s := by
  obtain ⟨a,h₁,h₂⟩ := EReal.exists_between_coe_real hs
  have hshift : canonicalPotential η w < ((a-c:ℝ):EReal) := by
    rw [EReal.coe_sub,EReal.lt_sub_iff_add_lt (by simp) (by simp)]
    exact h₁
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.eventually_iff.mp ((canonicalPotential_upperSemicontinuous η w) _ hshift)
  have hsup : (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x + (c:EReal))) < EReal.exp (s:EReal) := by
    apply lt_of_le_of_lt _ (EReal.exp_lt_exp_iff.mpr h₂)
    apply iSup_le
    intro x
    apply EReal.exp_le_exp_iff.mpr
    apply le_of_lt
    apply (EReal.lt_sub_iff_add_lt (by simp) (by simp)).mp
    rw [← EReal.coe_sub]
    exact hu x.2
  refine ⟨r,hr,?_⟩
  filter_upwards [(hlim r hr).eventually_lt_const hsup,hd.eventually_gt_atTop 0] with n hn hdn
  intro z hz
  apply (normalized_rate_iff hdn (hp n) z s).mp
  exact (le_iSup (fun x : closedBall w r => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) x)) ⟨z,hz⟩).trans hn.le

/-- For a compactified zero-law subsequence with finite normalization offset,
every level strictly above its canonical log potential is a local
exponential rate with the original polynomial's Mahler normalization. -/
theorem canonical_exponential_rate {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {σ : FiniteMeasure PoleSphere}
    {w : ℂ} {c s : ℝ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : Tendsto d atTop atTop)
    (hdeg : ∀ n, (Q n).natDegree ≤ d n)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    (hs : canonicalPotential (finitePoles σ) w+c < (s:EReal)) :
    LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s :=
  rate_from_disk_limits hp hd hs (fun _ hr => diskModulus_tendsto hp hq hdeg hσ hc w hr)

theorem canonical_le_rate_from_disk_limits {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ}
    {w : ℂ} {c s : ℝ} (hp : ∀ n, P n ≠ 0) (hd : Tendsto d atTop atTop)
    (hlim : ∀ r : ℝ, 0 < r → Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x+(c:EReal)))))
    (hs : LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s) :
    canonicalPotential η w+c ≤ (s:EReal) := by
  obtain ⟨r,hr,hbound⟩ := hs
  apply EReal.exp_le_exp_iff.mp
  apply (le_iSup (fun x : closedBall w r => EReal.exp (canonicalPotential η x+(c:EReal)))
    ⟨w,mem_closedBall_self hr.le⟩).trans
  apply le_of_tendsto (hlim r hr)
  filter_upwards [hbound,hd.eventually_gt_atTop 0] with n hn hdn
  exact iSup_le fun x => (normalized_rate_iff hdn (hp n) x s).mpr (hn x x.2)

/-- Conversely, a local rate for the finite polynomial sequence bounds its
canonical log potential at the center, even in the presence of escaped mass. -/
theorem canonical_le_exponential_rate {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {σ : FiniteMeasure PoleSphere}
    {w : ℂ} {c s : ℝ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : Tendsto d atTop atTop)
    (hdeg : ∀ n, (Q n).natDegree ≤ d n)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    (hs : LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s) :
    canonicalPotential (finitePoles σ) w+c ≤ (s:EReal) :=
  canonical_le_rate_from_disk_limits hp hd (fun _ hr => diskModulus_tendsto hp hq hdeg hσ hc w hr) hs

end ZeroEvolution

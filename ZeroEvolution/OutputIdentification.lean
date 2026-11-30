/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessAELimits
import ZeroEvolution.PotentialUniqueness

noncomputable section
open Filter Set Metric MeasureTheory Polynomial Real
open scoped Topology
namespace ZeroEvolution

/-- Full ordinary weak convergence follows from an almost everywhere profile
for the normalized moduli. No logarithmic moment of the limiting charge is used. -/
theorem output_weak_of_modulus_limit {P Q : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hq : ∀ n, Q n ≠ 0) (hcomp : IsCompact (closure (range (fun n => zeroMeasure n (Q n)))))
    {A B : ℝ} (hb : ∀ᶠ n in atTop, logOffset n (P n) (Q n) ∈ Icc A B)
    (V : ℂ → ℝ) (hv : ∀ᵐ z, Tendsto (fun n => normalizedModulus n (P n) (Q n) z)
      atTop (𝓝 (exp (V z)))) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), Tendsto (fun n => zeroMeasure n (Q n)) atTop (𝓝 η) ∧
      ∀ᵐ z, normalizedPotential η z + c = V z := by
  let Z n := zeroMeasure n (Q n)
  have identify {φ : ℕ → ℕ} {η : FiniteMeasure ℂ} (hφ : Tendsto φ atTop atTop)
      (hw : Tendsto (Z ∘ φ) atTop (𝓝 η)) :
      ∃ c : ℝ, ∀ᵐ z, normalizedPotential η z+c = V z := by
    obtain ⟨c,_,ψ,hψ,hc⟩ := isCompact_Icc.tendsto_subseq' ((hφ.eventually hb).frequently)
    let d := φ ∘ ψ
    have hd : Tendsto d atTop atTop := hφ.comp hψ.tendsto_atTop
    have hL := fun R (hR : 0 ≤ R) => inputNormalizedLog_local_L1
      (d := d) (P := P ∘ d) (Q := Q ∘ d) (fun n => hq (d n)) (hw.comp hψ.tendsto_atTop) hc hR
    obtain ⟨σ,hσ,H⟩ := polynomial_modulus_ae_of_local_L1 (fun n => hp (d n)) (fun n => hq (d n)) hL
    refine ⟨c, ?_⟩
    filter_upwards [H,hv] with z hz hz'
    exact Real.exp_injective (tendsto_nhds_unique hz (hz'.comp (hd.comp hσ.tendsto_atTop)))
  obtain ⟨η,φ,hφ,hη⟩ := finiteMeasure_subsequence hcomp
  obtain ⟨c,he⟩ := identify hφ.tendsto_atTop hη
  refine ⟨η,c,?_,he⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨ν,_,hν⟩ := hcomp.exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
    (Frequently.of_forall fun n => subset_closure (mem_range_self (f := Z) (ψ n)))
  obtain ⟨ξ,hξ,hν⟩ := finiteMeasure_sequence_of_cluster hν
  obtain ⟨a,ha⟩ := identify (hψ.comp hξ.tendsto_atTop) hν
  have e : ν = η := by
    apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add ν η (c-a)
    filter_upwards [ha,he] with _ h₁ h₂
    linarith
  exact ⟨ξ,e ▸ hν⟩

theorem Prepares.heat_weak_of_modulus_limit {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (τ : ℂ) (V : ℂ → ℝ) (hv : ∀ᵐ z, Tendsto (fun n => normalizedModulus n (P n) (heat n τ (P n)) z)
      atTop (𝓝 (exp (V z)))) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), η.mass = 1 ∧
      Tendsto (fun n => zeroMeasure n (heat n τ (P n))) atTop (𝓝 η) ∧
      ∀ᵐ z, normalizedPotential η z+c = V z := by
  let b := max 1 (sqrt ‖τ‖)
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have ht : ‖τ‖ ≤ b^2 := by
    calc ‖τ‖ = (sqrt ‖τ‖)^2 := (sq_sqrt (norm_nonneg _)).symm
         _ ≤ b^2 := by gcongr; exact le_max_right .. 
  obtain ⟨η,c,h,he⟩ := output_weak_of_modulus_limit (fun n => (hp.1 n).1)
    (fun n => heat_ne_zero n (hp.1 n).1 τ) (hp.heat_compact_closure τ)
    (A := -(2*log 2+log (1+b))) (B := 2*log 2+log (1+b)) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact abs_le.mp (heat_logOffset_abs_le hn (hp.1 n).1 (hp.1 n).2.le τ hb ht)) V hv
  refine ⟨η,c,tendsto_nhds_unique h.mass ?_,h,he⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [zeroMeasure_mass, heat_natDegree_preserved, (hp.1 n).2, hn.ne']

end ZeroEvolution

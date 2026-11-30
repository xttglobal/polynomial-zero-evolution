/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.DerivativeEndpoint
import ZeroEvolution.PotentialUniqueness

noncomputable section
open Filter Set MeasureTheory Polynomial Real InnerProductSpace
open scoped Topology Laplacian
namespace ZeroEvolution

private theorem identify_profile {η ν : FiniteMeasure ℂ} {c b : ℝ} {V : ℂ → EReal}
    (h : ∀ᵐ w : ℂ, canonicalPotential η w+c=V w)
    (h' : ∀ᵐ w : ℂ, canonicalPotential ν w+b=V w) : η=ν ∧ c=b := by
  have he : ∀ᵐ w : ℂ, normalizedPotential η w+c = normalizedPotential ν w+b := by
    filter_upwards [h,h',canonicalPotential_ae η,canonicalPotential_ae ν] with w h₁ h₂ h₃ h₄
    have hh := h₁.trans h₂.symm
    simpa only [h₃,h₄,← EReal.coe_add,EReal.coe_eq_coe_iff] using hh
  have hm : η=ν := by
    apply finiteMeasure_eq_of_normalizedPotential_ae_eq_add η ν (b-c)
    filter_upwards [he] with w hw
    linarith
  subst ν
  obtain ⟨x,hx⟩ := he.exists
  exact ⟨rfl,by linarith⟩

private theorem Prepares.derivative_profile_cluster (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    {k d : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) (hd : StrictMono d)
    {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (d i) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (d i) (P (d i)) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 c)) :
    ∀ᵐ w : ℂ, canonicalPotential η w+c = derivativeBarrier μ w t := by
  rcases ht₀.eq_or_lt with he|ht₀
  · subst t
    simpa only [derivativeBarrier_zero μ hp.mass_eq_one] using hp.derivative_zero_cluster H hp.mass_eq_one hs hk ht hd hw hc
  filter_upwards [canonicalPotential_ae μ] with w hfin
  exact (hp.derivative_cluster_upper hk ht hd.tendsto_atTop hw hc w).antisymm
    (H P μ hp hs k hk t ht₀ ht₁ ht w (no_atom_of_finite_potential μ w (by rw [hfin];exact EReal.coe_ne_bot _))
      d hd η c hw hc)

theorem Prepares.derivative_law_of_barrier (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), (η.mass:ℝ)=1-t ∧
      Tendsto (fun n => zeroMeasure n (macDerivative (k n) (P n))) atTop (𝓝 η) ∧
      Tendsto (fun n => logOffset n (P n) (macDerivative (k n) (P n))) atTop (𝓝 c) ∧
      ∀ᵐ w : ℂ, canonicalPotential η w+c = derivativeBarrier μ w t := by
  let ν n := zeroMeasure n (macDerivative (k n) (P n))
  let u n := logOffset n (P n) (macDerivative (k n) (P n))
  obtain ⟨A,B,hK⟩ := hp.derivative_offsets_bounded k hk ht₁ ht
  obtain ⟨η,d,hd,hm,hw⟩ := hp.derivative_subsequence k hk ht
  obtain ⟨c,_,g,hg,hc⟩ := isCompact_Icc.tendsto_subseq' (hd.tendsto_atTop.eventually hK).frequently
  have he := hp.derivative_profile_cluster H hs hk ht₀ ht₁ ht (hd.comp hg) (hw.comp hg.tendsto_atTop) hc
  have joint : Tendsto (fun n => (ν n,u n)) atTop (𝓝 (η,c)) := by
    apply tendsto_of_subseq_tendsto
    intro f hf
    obtain ⟨s,hs',hfs⟩ := strictMono_subseq_of_tendsto_atTop hf
    obtain ⟨ν',_,hν⟩ := (hp.derivative_compact_closure k hk).exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
      (Frequently.of_forall fun n => subset_closure (mem_range_self (f := ν) (f (s n))))
    obtain ⟨g,hg,hw'⟩ := finiteMeasure_sequence_of_cluster hν
    obtain ⟨b,_,j,hj,hb⟩ := isCompact_Icc.tendsto_subseq' ((hfs.comp hg).tendsto_atTop.eventually hK).frequently
    have he' := hp.derivative_profile_cluster H hs hk ht₀ ht₁ ht ((hfs.comp hg).comp hj) (hw'.comp hj.tendsto_atTop) hb
    obtain ⟨rfl,rfl⟩ := identify_profile he' he
    exact ⟨s ∘ g ∘ j,(hw'.comp hj.tendsto_atTop).prodMk_nhds hb⟩
  rw [nhds_prod_eq] at joint
  refine ⟨η,c,hm,?_,?_,he⟩
  · simpa only [Function.comp_def,ν] using joint.fst
  · simpa only [Function.comp_def,u] using joint.snd

/-- The same probability input and differentiation fraction give one
ordinary weak law and one local logarithmic profile for all preparations
and integer schedules. The measure is the distributional Riesz charge of
the enclosing-loop barrier. -/
theorem deterministic_derivative_law_of_barrier (H : DerivativeBarrierLowerAtNonatoms)
    (μ : FiniteMeasure ℂ) (hm : μ.mass=1) (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    ∃ η : FiniteMeasure ℂ, (η.mass:ℝ)=1-t ∧
      (∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂ, (derivativeBarrier μ z t).toReal*(Δ ψ) z) = 2*Real.pi*∫ z, ψ z ∂(η:Measure ℂ)) ∧
      ∀ (P : ℕ → ℂ[X]), Prepares P μ → ∀ k : ℕ → ℕ, (∀ n, k n ≤ n) →
        Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t) →
        Tendsto (fun n => zeroMeasure n (macDerivative (k n) (P n))) atTop (𝓝 η) ∧
        ∀ R ≥ 0, Tendsto (fun n => ∫ z in Metric.closedBall (0:ℂ) R,
          |inputNormalizedLog n (P n) (macDerivative (k n) (P n)) z - (derivativeBarrier μ z t).toReal|) atTop (𝓝 0) := by
  obtain ⟨P,hP⟩ := exists_preparation μ hm
  let k (n : ℕ) := ⌊t*n⌋₊
  have hk (n : ℕ) : k n ≤ n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right ht₁.le (Nat.cast_nonneg n : (0:ℝ)≤n)
  have hfrac : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht₀).comp tendsto_natCast_atTop_atTop
  obtain ⟨η,c,hm',_,_,he⟩ := hP.derivative_law_of_barrier H hs hk ht₀ ht₁ hfrac
  refine ⟨η,hm',?_,?_⟩
  · intro ψ hψ hsupp
    have hi := integrable_potential_test η (continuous_test_laplacian hψ) (compactSupport_test_laplacian hψ hsupp)
    have hc := (continuous_test_laplacian hψ).integrable_of_hasCompactSupport (μ := volume) (compactSupport_test_laplacian hψ hsupp)
    rw [← normalizedPotential_riesz_identity η hψ hsupp]
    calc
      _ = ∫ z : ℂ, normalizedPotential η z*(Δ ψ) z+c*(Δ ψ) z := by
        apply integral_congr_ae
        filter_upwards [he,canonicalPotential_ae η] with z hz hz'
        rw [← hz,hz',← EReal.coe_add,EReal.toReal_coe,add_mul]
      _ = _ := by rw [integral_add hi (hc.const_mul c),integral_const_mul,
        integral_test_laplacian_eq_zero hψ hsupp,mul_zero,add_zero]
  · intro Q hQ j hj ht
    obtain ⟨ν,b,_,hw,hb,hv⟩ := hQ.derivative_law_of_barrier H hs hj ht₀ ht₁ ht
    obtain ⟨rfl,rfl⟩ := identify_profile hv he
    refine ⟨hw,fun R hR => ?_⟩
    have hL := inputNormalizedLog_local_L1 (fun n => macDerivative_ne_zero_of_le (hQ.1 n).1 (hQ.1 n).2 (hj n)) hw hb hR
    apply hL.congr'
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hv,ae_restrict_of_ae (canonicalPotential_ae _)] with z hz hz'
    rw [← hz,hz',← EReal.coe_add,EReal.toReal_coe]

theorem Prepares.sublinear_derivative_law (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => zeroMeasure n (macDerivative (k n) (P n))) atTop (𝓝 μ) := by
  obtain ⟨η,c,_,hw,hc,he⟩ := hp.derivative_law_of_barrier H hs hk le_rfl zero_lt_one ht
  have h₀ : ∀ᵐ z : ℂ, canonicalPotential μ z+(0:ℝ) = derivativeBarrier μ z 0 :=
    .of_forall fun z => by simp [derivativeBarrier_zero μ hp.mass_eq_one]
  exact (identify_profile he h₀).1 ▸ hw

end ZeroEvolution


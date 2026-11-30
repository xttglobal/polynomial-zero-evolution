/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTaylorCharges
import ZeroEvolution.ContactTaylorSeparator
import ZeroEvolution.ContactDerivativeLimit
import ZeroEvolution.HeatTransferDerivativeCriterion
import ZeroEvolution.ContactBranchCharge

noncomputable section
open Set MeasureTheory Filter Real Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

/-- The harmonic-measure contact inequality for logarithmic potentials implies
the nonatom lower bound for every subsequential derivative law. -/
theorem derivative_barrier_lower_of_harmonic_contact (H : HarmonicContactChargeBound) :
    DerivativeBarrierLowerAtNonatoms := by
  intro P μ hp hs k hk t ht ht₁ hfrac w hw d hd η c hη hc
  obtain ⟨φ,L,G,V,hφ,hL,hG,hH,hcontact⟩ := taylor_contact_on_subsequence (P := P ∘ d) (d := d)
    (fun i => (hp.1 _).1) (fun i => (hp.1 _).2.le) hd.tendsto_atTop (hp.2.comp hd.tendsto_atTop) (k ∘ d) w
  let e := d ∘ φ
  let F := P ∘ e
  let j := k ∘ e
  have he : StrictMono e := hd.comp hφ
  have hdeg (i : ℕ) : (F i).natDegree ≤ e i := (hp.1 _).2.le
  have hP (i : ℕ) : F i ≠ 0 := (hp.1 _).1
  change HasModulusLimit e F (fun i => taylorLow (F i) w (j i)) L at hL
  change HasModulusLimit e F (fun i => taylorTail (F i) w (j i)) G at hG
  change HasModulusLimit e F (fun i => X^(j i)*taylorTail (F i) w (j i)) V at hH
  have ht' : Tendsto (fun i => (j i:ℝ)/e i) atTop (𝓝 t) := hfrac.comp he.tendsto_atTop
  let q : ℝ≥0 := ⟨t,ht.le⟩
  have hq : 0<q := ht
  have hq₁ : q<1 := ht₁
  have hj : Tendsto (fun i => (j i:ℝ≥0)/e i) atTop (𝓝 q) :=
    NNReal.tendsto_coe.mp (by
      rw [show (q:ℝ)=t from rfl]
      simpa only [NNReal.coe_div,NNReal.coe_natCast] using ht')
  have hzero : μ {w} = 0 := (μ.null_iff_toMeasure_null _).mpr (by simpa [ae_iff] using hw)
  obtain ⟨hL₀,hV₀⟩ := taylor_contact_noncollapse hp.mass_eq_one hzero hq hq₁ hj hL.1 hH.1 hcontact
  have hG₀ := divided_taylor_noncollapse hP w ht' hH hG hV₀
  obtain ⟨u,a,eu,hun,huo,huσ⟩ := hL.1.resolve_left (fun h => hL₀ h.1)
  obtain ⟨τ,g,et,htn,hto,htσ⟩ := hG.1.resolve_left (fun h => hG₀ h.1)
  obtain ⟨v,b,ev,hvn,hvo,hvσ⟩ := hH.1.resolve_left (fun h => hV₀ h.1)
  have htall := divided_taylor_modulus_relation hP w ht' hH.2 hG.2
  rw [eu] at hL hcontact
  rw [ev] at hH hcontact htall
  rw [et] at htall
  obtain ⟨m,C,p,htr,heq,hmax,hμ⟩ := taylor_saturated_profiles H w hP hdeg he.tendsto_atTop
    (hp.2.comp he.tendsto_atTop) hs hp.mass_eq_one hzero hj hun hvn htn huσ hvσ huo hvo hL.2 hH.2 hcontact
  have hbar := taylor_barrier_le_divided_center μ (finitePoles u) (finitePoles v) (finitePoles τ) m w
    hp.mass_eq_one hzero hq hq₁ htr (taylorLow_limit_mass w ht' huσ) heq hmax hμ
    (canonical_high_eq_tail hq htall)
  apply hbar.trans
  have hweak := hη.comp hφ.tendsto_atTop
  have hσ := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak includePole_openEmbedding.continuous
  have hh := divided_tail_le_derivative_limit (P := F) (d := e) (k := j) w hP hdeg he.tendsto_atTop
    (fun i => macDerivative_ne_zero_of_le (hp.1 _).1 (hp.1 _).2 (hk _)) htn
    (σ := compactifyPoles η) hσ htσ (hc.comp hφ.tendsto_atTop) hto
  have heη : finitePoles (compactifyPoles η)=η := by
    apply FiniteMeasure.toMeasure_injective
    exact includePole_openEmbedding.measurableEmbedding.comap_map _
  simpa only [heη] using hh

/-- The nonatom lower bound for macroscopic differentiation, with its
normalization supplied by the derivative subsequence. -/
theorem derivative_barrier_lower_at_nonatoms : DerivativeBarrierLowerAtNonatoms :=
  derivative_barrier_lower_of_harmonic_contact harmonic_contact_charge_le_sum

theorem Prepares.derivative_barrier_at {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : 0<t) (ht₁ : t<1)
    (hf : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) {w : ℂ}
    (hw : ∀ᵐ z ∂(μ:Measure ℂ), z ≠ w) {d : ℕ → ℕ} (hd : StrictMono d)
    {η : FiniteMeasure ℂ} {c : ℝ}
    (hη : Tendsto (fun i => zeroMeasure (d i) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (d i) (P (d i)) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 c)) :
    derivativeBarrier μ w t ≤ canonicalPotential η w+c :=
  derivative_barrier_lower_at_nonatoms P μ hp hs k hk t ht ht₁ hf w hw d hd η c hη hc

end ZeroEvolution

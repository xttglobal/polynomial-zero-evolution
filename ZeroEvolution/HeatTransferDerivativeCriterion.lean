/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.DerivativeBarrier
import ZeroEvolution.HeatTransferCanonicalRates
import ZeroEvolution.HarmonicMeasure

noncomputable section
open Filter Set MeasureTheory Polynomial Real Metric
open scoped Topology
namespace ZeroEvolution

/-- The nonatom lower bound in the differentiation theorem, with the scalar
coming from the Maclaurin derivatives along the selected degrees. -/
def DerivativeBarrierLowerAtNonatoms : Prop :=
  ∀ (P : ℕ → ℂ[X]) (μ : FiniteMeasure ℂ), Prepares P μ → SingularToHarmonicMeasure (μ : Measure ℂ) →
    ∀ (k : ℕ → ℕ), (∀ n, k n ≤ n) → ∀ t : ℝ, 0 < t → t < 1 →
    Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t) → ∀ w : ℂ, (∀ᵐ b ∂(μ : Measure ℂ), b ≠ w) →
    ∀ (d : ℕ → ℕ), StrictMono d → ∀ (η : FiniteMeasure ℂ) (c : ℝ),
    Tendsto (fun i => zeroMeasure (d i) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 η) →
    Tendsto (fun i => logOffset (d i) (P (d i)) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 c) →
    derivativeBarrier μ w t ≤ canonicalPotential η w+c

/-- A local exponential rate for a selected derivative sequence bounds its
Taylor barrier at each nonatom of the prepared input. -/
theorem derivative_barrier_le_local_rate (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hs : SingularToHarmonicMeasure (μ : Measure ℂ))
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1)
    (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) (w : ℂ) (hw : ∀ᵐ a ∂(μ : Measure ℂ), a ≠ w)
    {d : ℕ → ℕ} (hd : StrictMono d) {b : ℝ}
    (hr : LocalExponentialRate d (fun i => radialMahler (P (d i)) 1)
      (fun i z => (macDerivative (k (d i)) (P (d i))).eval z) w b) : derivativeBarrier μ w t ≤ (b:EReal) := by
  let ν n := zeroMeasure n (macDerivative (k n) (P n))
  obtain ⟨η,_,hη⟩ := (hp.derivative_compact_closure k hk).exists_mapClusterPt_of_frequently (l := (atTop : Filter ℕ))
    (Frequently.of_forall fun n => subset_closure (mem_range_self (f := ν) (d n)))
  obtain ⟨f,hf,hf'⟩ := finiteMeasure_sequence_of_cluster hη
  obtain ⟨a,B,hK⟩ := hp.derivative_offsets_bounded k hk h₁ ht
  have hdf := hd.comp hf
  obtain ⟨c,_,g,hg,hg'⟩ := isCompact_Icc.tendsto_subseq' (hdf.tendsto_atTop.eventually hK).frequently
  let e := (d ∘ f) ∘ g
  have he : StrictMono e := hdf.comp hg
  have hν : Tendsto (fun i => ν (e i)) atTop (𝓝 η) := hf'.comp hg.tendsto_atTop
  apply (H P μ hp hs k hk t h₀ h₁ ht w hw e he η c hν hg').trans
  obtain ⟨r,hR,hbound⟩ := hr
  apply canonical_le_rate_from_disk_limits (fun n => (hp.1 (e n)).1) he.tendsto_atTop _
    ⟨r,hR,(hf.comp hg).tendsto_atTop.eventually hbound⟩
  intro r hr
  exact diskModulus_tendsto_weak (fun n => (hp.1 (e n)).1)
    (fun n => macDerivative_ne_zero_of_le (hp.1 _).1 (hp.1 _).2 (hk _))
    (fun n => by rw [macDerivative_natDegree,(hp.1 _).2];exact Nat.sub_le ..) hν hg' w hr

end ZeroEvolution

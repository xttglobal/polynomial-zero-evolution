/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTaylorExtraction
import ZeroEvolution.ContactTaylorTranslation
import ZeroEvolution.ContactTaylorSaturation
import ZeroEvolution.ContactPolynomialCharge
import ZeroEvolution.ContactMaximumMeasure

noncomputable section
open MeasureTheory Filter Set Real Polynomial Metric
open scoped Topology NNReal
namespace ZeroEvolution

private theorem log_max_exp (x y : ℝ) : log (max (exp x) (exp y))=max x y := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (exp_le_exp.mpr h),log_exp]
  · rw [max_eq_left h,max_eq_left (exp_le_exp.mpr h),log_exp]

/-- Apply the polynomial three-value inequality on the same subsequence as
the phase-selected maximum. The low and high measures are limits of zero
measures, so the degree bound and explicit Taylor atom saturate the inequality. -/
theorem taylor_saturated_profiles (H : HarmonicContactChargeBound)
    {P : ℕ → ℂ[X]} {d k : ℕ → ℕ} {μ : FiniteMeasure ℂ} (w : ℂ)
    (hp : ∀ i, P i ≠ 0) (hdeg : ∀ i, (P i).natDegree ≤ d i) (hd : Tendsto d atTop atTop)
    (hμ : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ))
    (hs : SingularToHarmonicMeasure (μ:Measure ℂ)) (hm : μ.mass=1) (hw : μ {w}=0)
    {t : ℝ≥0} (ht : Tendsto (fun i => (k i:ℝ≥0)/d i) atTop (𝓝 t))
    {u v : FiniteMeasure PoleSphere} {a b : ℝ}
    (hu : ∀ i, taylorLow (P i) w (k i) ≠ 0)
    (hv : ∀ i, X^(k i)*taylorTail (P i) w (k i) ≠ 0)
    (htail : ∀ i, taylorTail (P i) w (k i) ≠ 0)
    (huσ : Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (taylorLow (P i) w (k i)))) atTop (𝓝 u))
    (hvσ : Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (X^(k i)*taylorTail (P i) w (k i)))) atTop (𝓝 v))
    (huc : Tendsto (fun i => logOffset (d i) (P i) (taylorLow (P i) w (k i))) atTop (𝓝 a))
    (hvc : Tendsto (fun i => logOffset (d i) (P i) (X^(k i)*taylorTail (P i) w (k i))) atTop (𝓝 b))
    (huL : ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d i) (P i) (taylorLow (P i) w (k i)) z)
      atTop (𝓝 (exp (normalizedPotential (finitePoles u) z+a))))
    (hvL : ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d i) (P i) (X^(k i)*taylorTail (P i) w (k i)) z)
      atTop (𝓝 (exp (normalizedPotential (finitePoles v) z+b))))
    (hcontact : ∀ᵐ z : ℂ, let U := exp (normalizedPotential (finitePoles u) z+a)
      let V := exp (normalizedPotential (finitePoles v) z+b); let I := exp (normalizedPotential μ (z+w))
      max U V = max U I ∧ max U V = max V I) :
    ∃ (m : FiniteMeasure ℂ) (c p : ℝ),
      (∀ z, canonicalPotential (translatedMeasure μ (-w)) z+(p:EReal) = canonicalPotential μ (z+w)) ∧
      finitePoles u+finitePoles v = m+t • point 0 ∧
      (∀ᵐ z : ℂ, max (normalizedPotential (finitePoles u) z+a) (normalizedPotential (finitePoles v) z+b)=
        normalizedPotential m z+c) ∧
      ∀ᵐ z : ℂ, normalizedPotential (translatedMeasure μ (-w)) z+p ≤
        max (normalizedPotential (finitePoles u) z+a) (normalizedPotential (finitePoles v) z+b) := by
  let A i := taylorLow (P i) w (k i)
  let B i := X^(k i)*taylorTail (P i) w (k i)
  have hab (i : ℕ) : A i+B i=taylor w (P i) := by simp [A,B,taylorLow]
  have hp' (i : ℕ) : A i+B i ≠ 0 := by
    rw [hab];exact fun h => hp i (taylor_injective w (by simpa using h))
  have haD (i : ℕ) : (A i).natDegree ≤ d i :=
    ((taylor_piece_bounds (P i) w (k i) _ (Or.inl rfl)).1).trans (hdeg i)
  have hbD (i : ℕ) : (B i).natDegree ≤ d i :=
    ((taylor_piece_bounds (P i) w (k i) _ (Or.inr (Or.inr rfl))).1).trans (hdeg i)
  let ν := translatedMeasure μ (-w)
  obtain ⟨s,hs'⟩ := canonicalPotential_translated μ (-w)
  have htr (z : ℂ) : canonicalPotential ν z+((-s:ℝ):EReal)=canonicalPotential μ (z+w) := by
    have h := hs' (z+w)
    rw [add_neg_cancel_right] at h
    rw [show canonicalPotential ν z = _ from h,EReal.coe_neg,← sub_eq_add_neg,EReal.add_sub_cancel_right]
  have hin : ∀ᵐ z : ℂ, normalizedPotential ν z = normalizedPotential μ (z+w)+s := by
    have he := (measurePreserving_add_right (volume:Measure ℂ) w).quasiMeasurePreserving.ae (canonicalPotential_ae μ)
    filter_upwards [canonicalPotential_ae ν,he] with z hz hz'
    have hh := htr z
    rw [hz,hz',← EReal.coe_add,EReal.coe_eq_coe_iff] at hh
    linarith
  obtain ⟨m,c,φ,hφ,hmL,hM⟩ := taylor_maximum_has_measure_and_L1 hp hdeg hd w k huL hvL
    (.of_forall fun z => lt_max_of_lt_left (exp_pos _))
  have hAB : ∀ᵐ z : ℂ, normalizedPotential m z+c =
      max (normalizedPotential (finitePoles u) z+a) (normalizedPotential (finitePoles v) z+b) := by
    simpa only [log_max_exp,eq_comm] using hM
  have hAP : ∀ᵐ z : ℂ, normalizedPotential m z+c =
      max (normalizedPotential (finitePoles u) z+a) (normalizedPotential ν z+(-s)) := by
    filter_upwards [hcontact,hAB,hin] with z hz hAB' hi
    rw [hAB',hi,add_neg_cancel_right]
    simpa only [log_max_exp] using congrArg log hz.1
  have hBP : ∀ᵐ z : ℂ, normalizedPotential m z+c =
      max (normalizedPotential (finitePoles v) z+b) (normalizedPotential ν z+(-s)) := by
    filter_upwards [hcontact,hAB,hin] with z hz hAB' hi
    rw [hAB',hi,add_neg_cancel_right]
    simpa only [log_max_exp] using congrArg log hz.2
  have hdom := polynomial_maximum_charge_le_three (hd.comp hφ.tendsto_atTop) (A ∘ φ) (B ∘ φ)
    (fun i => hu _) (fun i => hv _) (fun i => hp' _) (fun i => haD _) (fun i => hbD _)
    (fun i => log (radialMahler (P (φ i)) 1)) m (finitePoles u) (finitePoles v) ν c a b (-s)
    hmL (fun R hR => (inputNormalizedLog_local_L1_of_potentials hu (fun _ hr => compactified_potential_local_L1 huσ hr) huc hR).comp hφ.tendsto_atTop)
    (fun R hR => (inputNormalizedLog_local_L1_of_potentials hv (fun _ hr => compactified_potential_local_L1 hvσ hr) hvc hR).comp hφ.tendsto_atTop)
    (fun R hR => by
      simp only [Function.comp_apply,hab]
      exact (translated_taylor_input_local_L1 hp hμ w hin R hR).comp hφ.tendsto_atTop)
  have htratio : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 (t:ℝ)) := by
    simpa only [NNReal.coe_div,NNReal.coe_natCast] using NNReal.tendsto_coe.mpr ht
  refine ⟨m,c,-s,htr,?_,hAB.mono (fun _ hz => hz.symm),?_⟩
  · exact taylor_charge_saturation H (singularToHarmonicMeasure_translate hs (-w)) ((translated_input_mass ..).trans hm)
      ((translated_input_atom ..).trans hw) (by exact_mod_cast taylorLow_limit_mass w htratio huσ)
      (finite_profile_mass_le_one hbD hvσ) (taylorHigh_limit_atom w ht (.of_forall htail) hvσ)
      hAB hAP hBP hdom
  · filter_upwards [hAP,hAB] with z hz h
    exact (le_max_right ..).trans_eq (hz.symm.trans h)

end ZeroEvolution

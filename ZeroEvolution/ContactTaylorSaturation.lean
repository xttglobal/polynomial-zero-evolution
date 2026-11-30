/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactOrder
import ZeroEvolution.TightnessSphere
import ZeroEvolution.ContactSaturation
import ZeroEvolution.HarmonicMeasure

noncomputable section
open Set Filter MeasureTheory Polynomial
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

/-- The harmonic-measure contact estimate used after extracting the
four logarithmic profiles in Taylor coordinates. -/
def HarmonicContactChargeBound : Prop :=
  ∀ (m u v μ : FiniteMeasure ℂ) (cM cA cB cP : ℝ), SingularToHarmonicMeasure (μ:Measure ℂ) →
    (∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential u z+cA) (normalizedPotential v z+cB)) →
    (∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential u z+cA) (normalizedPotential μ z+cP)) →
    (∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential v z+cB) (normalizedPotential μ z+cP)) →
    (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ)+(μ:Measure ℂ) →
    (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ)

theorem taylor_charge_saturation (H : HarmonicContactChargeBound) {m u v μ : FiniteMeasure ℂ}
    {cM cA cB cP : ℝ} (hs : SingularToHarmonicMeasure (μ:Measure ℂ))
    (hμ : μ.mass=1) (hμ₀ : μ {0}=0) {t : ℝ≥0} (hu : u.mass ≤ t) (hv : v.mass ≤ 1) (hv₀ : t ≤ v {0})
    (hAB : ∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential u z+cA) (normalizedPotential v z+cB))
    (hAP : ∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential u z+cA) (normalizedPotential μ z+cP))
    (hBP : ∀ᵐ z : ℂ, normalizedPotential m z+cM = max (normalizedPotential v z+cB) (normalizedPotential μ z+cP))
    (hdom : (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ)+(μ:Measure ℂ)) :
    u+v = m+t • point 0 := by
  have hcomp : ∀ᵐ z : ℂ, normalizedPotential μ z ≤ normalizedPotential m z+(cM-cP) := by
    filter_upwards [hAP] with z hz
    linarith [(le_max_right (normalizedPotential u z+cA) (normalizedPotential μ z+cP)).trans_eq hz.symm]
  have hmass := mass_comparison_of_ae hcomp
  rw [hμ] at hmass
  have hzero := atom_comparison_of_ae hcomp (0:ℂ)
  rw [FiniteMeasure.measureReal_eq_coe_coeFn,FiniteMeasure.measureReal_eq_coe_coeFn,hμ₀,NNReal.coe_zero] at hzero
  have hm0 : m {0} = 0 := bot_unique (by exact_mod_cast hzero)
  have h := charge_saturation (m := (m:Measure ℂ)) (u := (u:Measure ℂ)) (v := (v:Measure ℂ)) (0:ℂ) t
    (H m u v μ cM cA cB cP hs hAB hAP hBP hdom) (by rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,hm0];rfl)
    (by rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact_mod_cast hv₀) (by
      rw [Measure.add_apply,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      change (u.mass:ℝ≥0∞)+v.mass ≤ m.mass+t
      rw [add_comm (m.mass:ℝ≥0∞)]
      exact add_le_add (by exact_mod_cast hu) (by exact_mod_cast hv.trans hmass))
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul]
  exact h

theorem finite_profile_mass_le_one {d : ℕ → ℕ} {P : ℕ → ℂ[X]} {σ : FiniteMeasure PoleSphere}
    (hd : ∀ n, (P n).natDegree ≤ d n)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (P n))) atTop (𝓝 σ)) :
    (finitePoles σ).mass ≤ 1 := by
  apply (finitePoles_mass_le σ).trans (le_of_tendsto hσ.mass ?_)
  filter_upwards with n
  rw [compactifyPoles_mass,zeroMeasure_mass]
  exact div_le_one_of_le₀ (by exact_mod_cast hd n) (by positivity)

end ZeroEvolution

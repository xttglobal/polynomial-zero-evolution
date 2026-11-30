/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTranslation
import ZeroEvolution.ContactRecovery
import ZeroEvolution.TightnessTaylorLimits

noncomputable section
open MeasureTheory Filter Set Real Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

theorem translated_input_ae (μ : FiniteMeasure ℂ) (w : ℂ) :
    ∃ c : ℝ, ∀ᵐ z : ℂ, normalizedPotential (translatedMeasure μ (-w)) z = normalizedPotential μ (z+w)+c := by
  obtain ⟨c,hc⟩ := canonicalPotential_translated μ (-w)
  refine ⟨c,?_⟩
  have htr := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving.ae (canonicalPotential_ae μ)
  filter_upwards [canonicalPotential_ae (translatedMeasure μ (-w)),htr] with z hz ht
  have he := hc (z+w)
  rw [add_neg_cancel_right,hz,ht,← EReal.coe_add,EReal.coe_eq_coe_iff] at he
  exact he

theorem translated_input_atom (μ : FiniteMeasure ℂ) (w : ℂ) :
    translatedMeasure μ (-w) {0} = μ {w} := by
  rw [translatedMeasure, FiniteMeasure.map_apply _ (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext z
  change z + (-w) = 0 ↔ z = w
  rw [← sub_eq_add_neg, sub_eq_zero]

theorem translated_input_mass (μ : FiniteMeasure ℂ) (w : ℂ) : (translatedMeasure μ w).mass = μ.mass := by
  rw [translatedMeasure,FiniteMeasure.mass,FiniteMeasure.map_apply _ (by fun_prop) MeasurableSet.univ]; rfl

/-- Both Taylor parts survive at every nonatom of a unit input when the cut has
strictly intermediate limiting order. The compactness alternative is eliminated
using the retained atom and the degree cap, including when individual poles escape. -/
theorem taylor_contact_noncollapse {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} {w : ℂ}
    (hm : μ.mass = 1) (hw : μ {w} = 0) {t : ℝ≥0} (ht : 0 < t) (ht₁ : t < 1)
    (hk : Tendsto (fun i => (k i:ℝ≥0)/d i) atTop (𝓝 t))
    {L H : ℂ → ℝ} (hL : IsModulusProfile d P (fun i => taylorLow (P i) w (k i)) L)
    (hH : IsModulusProfile d P (fun i => X^(k i)*taylorTail (P i) w (k i)) H)
    (hcontact : ∀ᵐ z : ℂ, max (L z) (H z) = max (L z) (exp (normalizedPotential μ (z+w))) ∧
      max (L z) (H z) = max (H z) (exp (normalizedPotential μ (z+w)))) :
    L ≠ 0 ∧ H ≠ 0 := by
  let η := translatedMeasure μ (-w)
  obtain ⟨a,ha⟩ := translated_input_ae μ w
  have hsame (σ : FiniteMeasure PoleSphere) (c : ℝ)
      (he : ∀ᵐ z : ℂ, exp (normalizedPotential (finitePoles σ) z+c) = exp (normalizedPotential μ (z+w))) :
      finitePoles σ = η := by
    apply measure_eq_of_normalizedPotential_ae (c := -a-c)
    filter_upwards [ha,he] with z hz hh
    change normalizedPotential η z = _ at hz
    have := Real.exp_injective hh
    linarith
  have htr : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 (t:ℝ)) := by
    simpa only [NNReal.coe_div,NNReal.coe_natCast] using NNReal.tendsto_coe.mpr hk
  constructor
  · intro e
    have he : ∀ᵐ z : ℂ, H z = exp (normalizedPotential μ (z+w)) := by
      apply hcontact.mono
      intro z hz
      have h := hz.1
      rw [e,Pi.zero_apply,max_eq_right (exp_pos _).le] at h
      exact (max_cases (0:ℝ) (H z)).elim (fun h' => False.elim ((exp_pos _).ne (h'.1.symm.trans h))) (fun h' => h'.1.symm.trans h)
    rcases hH with ⟨e',_⟩ | ⟨σ,c,e',hn,_,hs⟩
    · obtain ⟨z,hz⟩ := he.exists
      rw [e',Pi.zero_apply] at hz
      exact (exp_pos _).ne' hz.symm
    · rw [e'] at he
      have ha₀ := taylorHigh_limit_atom w hk (.of_forall (fun i hzero => hn i (by simp [hzero]))) hs
      rw [hsame σ c he,show η {0} = 0 from (translated_input_atom μ w).trans hw] at ha₀
      exact ht.not_ge ha₀
  · intro e
    have he : ∀ᵐ z : ℂ, L z = exp (normalizedPotential μ (z+w)) := by
      apply hcontact.mono
      intro z hz
      have h := hz.2
      rw [e,Pi.zero_apply,max_eq_right (exp_pos _).le] at h
      exact (max_cases (L z) (0:ℝ)).elim (fun h' => h'.1.symm.trans h)
        (fun h' => False.elim ((exp_pos _).ne (h'.1.symm.trans h)))
    rcases hL with ⟨e',_⟩ | ⟨σ,c,e',_,_,hs⟩
    · obtain ⟨z,hz⟩ := he.exists
      rw [e',Pi.zero_apply] at hz
      exact (exp_pos _).ne' hz.symm
    · rw [e'] at he
      have hmass := taylorLow_limit_mass w htr hs
      rw [hsame σ c he,show η.mass = 1 from (translated_input_mass μ _).trans hm,NNReal.coe_one] at hmass
      exact (show (t:ℝ) < 1 by exact_mod_cast ht₁).not_ge hmass

/-- Dividing out the known Taylor zero factor passes exactly to subsequential
modulus limits at almost every point, with the same input normalization. -/
theorem divided_taylor_modulus_relation {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0) (w : ℂ)
    {t : ℝ} (hk : Tendsto (fun n => (k n:ℝ)/d n) atTop (𝓝 t)) {H G : ℂ → ℝ}
    (hH : ∀ᵐ z : ℂ, Tendsto (fun n => normalizedModulus (d n) (P n) (X^(k n)*taylorTail (P n) w (k n)) z)
      atTop (𝓝 (H z)))
    (hG : ∀ᵐ z : ℂ, Tendsto (fun n => normalizedModulus (d n) (P n) (taylorTail (P n) w (k n)) z)
      atTop (𝓝 (G z))) : ∀ᵐ z : ℂ, H z = ‖z‖^t*G z := by
  filter_upwards [hH,hG,(Set.countable_singleton (0:ℂ)).ae_notMem (volume : Measure ℂ)] with z hh hg hz
  have hn : z ≠ 0 := hz
  have hc := ((Real.continuous_const_rpow (norm_ne_zero_iff.mpr hn)).tendsto t).comp hk
  apply tendsto_nhds_unique hh
  apply (hc.mul hg).congr
  intro n
  have hmass := radialMahler_pos (hp n) zero_lt_one
  simp only [normalizedModulus,eval_mul,eval_pow,eval_X,norm_mul,norm_pow]
  rw [mul_div_assoc,Real.mul_rpow (pow_nonneg (norm_nonneg _) _)
    (div_nonneg (norm_nonneg _) hmass.le),← Real.rpow_natCast_mul (norm_nonneg z),div_eq_mul_inv]
  simp only [Function.comp_apply,div_eq_mul_inv]

/-- The divided tail cannot collapse when the high profile is nonzero. -/
theorem divided_taylor_noncollapse {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0) (w : ℂ)
    {t : ℝ} (hk : Tendsto (fun n => (k n:ℝ)/d n) atTop (𝓝 t)) {H G : ℂ → ℝ}
    (hH : HasModulusLimit d P (fun n => X^(k n)*taylorTail (P n) w (k n)) H)
    (hG : HasModulusLimit d P (fun n => taylorTail (P n) w (k n)) G) (hn : H ≠ 0) : G ≠ 0 := by
  intro he
  obtain ⟨σ,c,hpos,_,_,_⟩ := hH.1.resolve_left (fun h => hn h.1)
  obtain ⟨z,hz⟩ := (divided_taylor_modulus_relation hp w hk hH.2 hG.2).exists
  rw [he,Pi.zero_apply,mul_zero,hpos] at hz
  exact (exp_pos _).ne' hz

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ObstacleSweepEquality
import ZeroEvolution.ObstacleOuterCircle

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

/-- On a compact contact set the charge of the maximum is dominated by the
contact-branch charge up to a measure singular to the original input. -/
theorem compact_contact_singular_error {K : Set ℂ} (hK : IsCompact K) {m u input : FiniteMeasure ℂ}
    {b c s : ℝ} (hlm : ∀ w ∈ K, (b:EReal) ≤ canonicalPotential m w)
    (hlu : ∀ w ∈ K, (c:EReal) ≤ canonicalPotential u w)
    (he : ∀ w ∈ K, canonicalPotential m w=canonicalPotential u w+(s:EReal))
    (sweep : ∀ η : FiniteMeasure ℂ, IsObstacleProbe K η →
      ∀ source : FiniteMeasure ℂ, ∃ τ, IsCompactObstacleSweep K input source τ) :
    ∃ σ : Measure ℂ, (input:Measure ℂ) ⟂ₘ σ ∧ (m:Measure ℂ).restrict K ≤ (u:Measure ℂ).restrict K + σ := by
  by_cases hzero : (m:Measure ℂ) K=0
  · exact ⟨0,by simp,by rw [Measure.restrict_eq_zero.mpr hzero,add_zero]; exact Measure.zero_le _⟩
  obtain ⟨η,hη⟩ := exists_probe_on_finite_carrier hK.measurableSet (pos_iff_ne_zero.mpr hzero)
    (fun w hw => ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le (hlm w hw)))
  obtain ⟨γ,hγ,hγK,hγp⟩ := exists_outer_circle_charge hK
  let pad (ρ ν : FiniteMeasure ℂ) := ρ + (1+ν.mass) • γ
  have same (ρ ν : FiniteMeasure ℂ) (w : ℂ) (hw : w ∈ K) : canonicalPotential (pad ρ ν) w = canonicalPotential ρ w := by
    dsimp only [pad]
    rw [canonicalPotential_add,canonicalPotential_smul_positive γ w (show 0 < 1+ν.mass by positivity),hγp w hw,mul_zero,add_zero]
  have rest (ρ ν : FiniteMeasure ℂ) : (pad ρ ν : Measure ℂ).restrict K=(ρ:Measure ℂ).restrict K := by
    simp only [pad,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul,Measure.restrict_add,Measure.restrict_smul,hγK,smul_zero,add_zero]
  have mass : (pad m u).mass=(pad u m).mass := by
    change (pad m u) univ=(pad u m) univ
    have h := hγ
    change γ univ=1 at h
    simp only [pad,FiniteMeasure.coeFn_add,Pi.add_apply,FiniteMeasure.smul_apply,smul_eq_mul,h,mul_one,FiniteMeasure.mass]
    ac_rfl
  obtain ⟨α,hα⟩ := sweep η hη (pad m u)
  obtain ⟨β,hβ⟩ := sweep η hη (pad u m)
  have bound₁ (w : ℂ) (hw : w ∈ K) : (b:EReal) ≤ canonicalPotential (pad m u) w := (hlm w hw).trans_eq (same m u w hw).symm
  have bound₂ (w : ℂ) (hw : w ∈ K) : (c:EReal) ≤ canonicalPotential (pad u m) w := (hlu w hw).trans_eq (same u m w hw).symm
  have contact (w : ℂ) (hw : w ∈ K) : normalizedPotential (pad m u) w-normalizedPotential (pad u m) w=s := by
    have hm := (finite_potential_value (pad m u) w (ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le (bound₁ w hw)))).2
    have hu := (finite_potential_value (pad u m) w (ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le (bound₂ w hw)))).2
    have eq : canonicalPotential (pad m u) w=canonicalPotential (pad u m) w+(s:EReal) := by rw [same m u w hw,same u m w hw,he w hw]
    rw [hm,hu,← EReal.coe_add,EReal.coe_eq_coe_iff] at eq
    linarith
  have eq := compact_obstacle_sweeps_equal hK hη hα hβ mass bound₁ bound₂ contact
  obtain ⟨σ,ha,_,_⟩ := hα.outside
  obtain ⟨τ,hb,hs,_⟩ := hβ.outside
  rw [rest] at ha hb
  refine ⟨τ,hs,?_⟩
  rw [eq,hb] at ha
  rw [ha]
  exact Measure.le_add_right le_rfl

end ZeroEvolution

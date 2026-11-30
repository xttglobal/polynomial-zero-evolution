/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTaylorHeights
import ZeroEvolution.ContactNoncollapse
import ZeroEvolution.ContactExterior
import ZeroEvolution.SeparatorBarrier

noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology NNReal
namespace ZeroEvolution

private theorem min_sub_coe (x y : EReal) (v : ℝ) :
    min (x-(v:EReal)) (y-v) = min x y-v := by
  rcases le_total x y with h|h
  · simp only [min_eq_left h,min_eq_left (show x-v ≤ y-v from add_le_add_left h _)]
  · simp only [min_eq_right h,min_eq_right (show y-v ≤ x-v from add_le_add_left h _)]

private theorem max_sub_coe (x y : EReal) (v : ℝ) :
    max (x-(v:EReal)) (y-v) = max x y-v := by
  rcases le_total x y with h|h
  · simp only [max_eq_right h,max_eq_right (show x-v ≤ y-v from add_le_add_left h _)]
  · simp only [max_eq_left h,max_eq_left (show y-v ≤ x-v from add_le_add_left h _)]

/-- The saturated Taylor charges bound the enclosing-curve barrier by
the value of the divided tail at the Taylor center. -/
theorem taylor_barrier_le_divided_center (μ low high tail m : FiniteMeasure ℂ) (w : ℂ) {t : ℝ≥0}
    (hm : μ.mass=1) (hw : μ {w}=0) (ht : 0 < t) (ht₁ : t < 1) {a b g c p : ℝ}
    (htr : ∀ z, canonicalPotential (translatedMeasure μ (-w)) z+(p:EReal) = canonicalPotential μ (z+w))
    (hlmass : (low.mass:ℝ) ≤ t)
    (heq : low+high=m+t • point 0)
    (hmax : ∀ᵐ z : ℂ, max (normalizedPotential low z+a) (normalizedPotential high z+b)=normalizedPotential m z+c)
    (hinput : ∀ᵐ z : ℂ, normalizedPotential (translatedMeasure μ (-w)) z+p ≤
      max (normalizedPotential low z+a) (normalizedPotential high z+b))
    (hhigh : ∀ z ≠ (0:ℂ), canonicalPotential high z+(b:EReal) =
      canonicalPotential tail z+(g:EReal)+(((t:ℝ)*log ‖z‖:ℝ):EReal)) :
    derivativeBarrier μ w t ≤ canonicalPotential tail 0+(g:EReal) := by
  let C := a+b-c
  let T (z : ℂ) := (t:ℝ)*log ‖z‖
  let L (z : ℂ) := canonicalPotential low z+(a:EReal)-(T z:EReal)
  let G (z : ℂ) := canonicalPotential tail z+(g:EReal)
  have hmin (z : ℂ) (hz : z ≠ 0) : min (L z) (G z)=(C:EReal) := by
    have h := contact_floor_from_saturation (0:ℂ) t heq hmax hz
    have H := congrArg (fun v : EReal => v-(T z:EReal)) h
    rw [← min_sub_coe,hhigh z hz] at H
    change min (L z) (G z+(T z:EReal)-(T z:EReal))=_ at H
    rw [EReal.add_sub_cancel_right,← EReal.coe_sub] at H
    refine H.trans (congrArg (fun x : ℝ => (x:EReal)) ?_)
    simp [T,C]; ring
  have hphase (y : ℂ) (hy : y ≠ 0) :
      canonicalPotential μ (y+w)-(T y:EReal) ≤ max (L y) (G y) := by
    have H := canonical_shift_le_max hinput y
    rw [htr,hhigh y hy] at H
    have he := add_le_add_left H (-(T y:EReal))
    change _-(T y:EReal) ≤ max _ (G y+(T y:EReal))-(T y:EReal) at he
    rwa [← max_sub_coe,EReal.add_sub_cancel_right] at he
  have hG (y : ℂ) (hy : y ≠ 0) : (C:EReal) ≤ G y :=
    (hmin y hy).symm.le.trans (min_le_right ..)
  have hν₀ : ((translatedMeasure μ (-w)):Measure ℂ) {0}=0 := by
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,translated_input_atom,hw];rfl
  have hcenter := central_contact_value (μ := translatedMeasure μ (-w)) (η := tail) (C := C-g) (b := g-p)
    (w := 0) hν₀ (show 0 < (t:ℝ) from ht) (fun y hy => by
      rw [EReal.coe_sub,EReal.sub_le_iff_le_add (by simp) (by simp)]
      exact hG y hy) (fun y hy hgt => by
      rw [EReal.coe_sub,EReal.sub_lt_iff (by simp) (by simp)] at hgt
      have he := hmin y hy
      have hlt : L y < G y := by
        by_contra! hle
        rw [min_eq_right hle] at he
        exact hgt.not_ge he.le
      have hh := hphase y hy
      rw [max_eq_right hlt.le,← htr,EReal.sub_le_iff_le_add (by simp) (by simp)] at hh
      rw [← EReal.le_sub_iff_add_le (by simp) (by simp)] at hh
      change canonicalPotential (translatedMeasure μ (-w)) y ≤
        ((canonicalPotential tail y+(g:EReal))+(T y:EReal))-(p:EReal) at hh
      convert hh using 1
      simp only [T,sub_eq_add_neg,add_assoc,← EReal.coe_neg,← EReal.coe_add]
      congr 2;ring)
  have hc : G 0=(C:EReal) := by
    change canonicalPotential tail 0+(g:EReal)=_
    rw [hcenter,← EReal.coe_add,sub_add_cancel]
  rw [show canonicalPotential tail 0+(g:EReal)=G 0 from rfl,hc]
  have hmin' (z : ℂ) (hz : z ≠ w) := (hmin (z-w) (sub_ne_zero.mpr hz)).le
  have hphase' (z : ℂ) (hz : z ≠ w) :
      canonicalPotential μ z-(((t:ℝ)*log ‖z-w‖:ℝ):EReal) ≤ max (L (z-w)) (G (z-w)) := by
    simpa only [sub_add_cancel,T] using hphase (z-w) (sub_ne_zero.mpr hz)
  obtain ⟨R,hR,hring⟩ := taylor_contact_outer_circle μ w
    (show (t:ℝ)<(μ.mass:ℝ) by rw [hm,NNReal.coe_one];exact_mod_cast ht₁)
    (fun z => L (z-w)) (fun z => G (z-w)) (A := (low.mass:ℝ)*log 2+a) (fun z hz => by
      have hh := canonicalPotential_exterior_log_bound low hlmass (z-w) hz
      change canonicalPotential low (z-w)+(a:EReal)-(T (z-w):EReal) ≤ _
      rw [EReal.sub_le_iff_le_add (by simp) (by simp),← EReal.coe_add]
      apply (add_le_add_left hh (a:EReal)).trans_eq
      rw [← EReal.coe_add]
      congr 1;dsimp [T];ring) hmin' hphase'
  apply derivativeBarrier_le_of_contact_circle μ w t C (fun z => L (z-w)) (fun z => G (z-w)) _ _ (by simpa using hc.le) hmin' hR hring hphase'
  · intro z hz
    have hcont : ContinuousAt (fun z : ℂ => -((t:ℝ)*log ‖z-w‖)) z := by
      fun_prop (disch := exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
    have hf := continuous_coe_real_ereal.continuousAt.comp hcont
    have hlow : UpperSemicontinuousAt (fun y : ℂ => canonicalPotential low (y-w)+(a:EReal)) z :=
      (canonical_shift_upperSemicontinuous low a).comp (continuous_id.sub continuous_const) z
    simpa only [L,T,sub_eq_add_neg,EReal.coe_neg,Function.comp_def,Pi.add_apply] using
      UpperSemicontinuousAt.add' hlow
        hf.upperSemicontinuousAt (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  · exact (canonical_shift_upperSemicontinuous tail g).comp (continuous_id.sub continuous_const)

end ZeroEvolution

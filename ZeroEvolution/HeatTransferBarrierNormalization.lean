/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.DerivativeBarrier
import ZeroEvolution.HeatTransferAtom
import ZeroEvolution.HeatTransferComparison

noncomputable section
open Filter Set MeasureTheory Real Complex
open scoped NNReal Topology
namespace ZeroEvolution

def EnclosingLoop.translateZero (γ : EnclosingLoop 0) (p : ℝ) : EnclosingLoop p where
  path u := (p:ℂ)+γ.path u
  smooth := contDiff_const.add γ.smooth
  periodic := fun u => congrArg _ (γ.periodic u)
  simple := fun u hu v hv he => γ.simple hu hv (add_left_cancel he)
  angle := γ.angle
  angle_cont := γ.angle_cont
  wind := γ.wind
  avoids := fun u hu => γ.avoids u (by simpa using (add_eq_left.mp hu : γ.path u=0))
  re_eq := fun u => by simpa using congrArg (fun x : ℝ => p+x) (γ.re_eq u)
  im_eq := fun u => by simpa using γ.im_eq u

/-- Conversion of an enclosing Taylor barrier into the phase of the
distant derivative. The logarithmic Mahler normalization of the added atom
appears on the original degree scale. -/
theorem distantBarrier_le_augmented_level (μ : FiniteMeasure ℂ) (w : ℂ) {h D : ℝ}
    (hh : 0 < h) (hD : 0 < D) {q : ℝ≥0} (hq : (q:ℝ)=D^2/(2*h))
    {b : ℝ} (hb : derivativeBarrier ((1+2*q)⁻¹ • (μ+(2*q) • point (w+D))) (w+D/2)
      ((q:ℝ)/(1+2*q)) < (b:EReal)) :
    distantBarrier μ w h D ≤ (((1+2*(q:ℝ))*b+
      (2*(q:ℝ)*Real.log (max 1 ‖w+D‖)-q*Real.log 4-q*Real.log ‖(w+D/2)-(w+D)‖):ℝ):EReal) := by
  let A : ℂ := w+D
  let x : ℂ := w+D/2
  let s := 1+2*(q:ℝ)
  have hs : 0 < s := by dsimp [s];positivity
  have hqpos : 0 < q := by exact_mod_cast (show (0:ℝ)<q by rw [hq];positivity)
  obtain ⟨γ,hγ⟩ := iInf_lt_iff.mp hb
  apply iInf_le_of_le (γ.translateZero (D/2))
  apply iSup_le
  intro u
  let z := x+γ.path u
  have hnode : γ.path u ≠ 0 := by simpa using γ.avoids u
  have hzx : z ≠ x := by simpa [z] using hnode
  have huv := (le_iSup _ u).trans_lt hγ
  change canonicalPotential ((1+2*q)⁻¹ • (μ+(2*q) • point A)) z -
    (((q:ℝ)/s*Real.log ‖γ.path u‖:ℝ):EReal) < (b:EReal) at huv
  rw [canonicalPotential_smul_positive _ _ (by positivity)] at huv
  have e := augmented_canonical_phase μ w z hqpos hD hzx
  have he : z-w = ((D/2:ℝ):ℂ)+γ.path u := by dsimp [z,x];push_cast;ring
  have ht : w+(((D/2:ℝ):ℂ)+γ.path u) = z := by dsimp [z,x];push_cast;ring
  have ht' : ((D/2:ℝ):ℂ)+γ.path u = D ↔ z=w+D := by rw [← he];constructor <;> intro H <;> linear_combination H
  have hx : z-x = γ.path u := by simp [z]
  change distantPhase μ w h D (((D/2:ℝ):ℂ)+γ.path u) ≤ _
  unfold distantPhase
  simp only [ht',ht]
  rw [← he,← hq,← e]
  change canonicalPotential (μ+(2*q) • point A) z +
    ((2*(q:ℝ)*Real.log (max 1 ‖A‖)-q*Real.log ‖z-x‖-q*Real.log 4-q*Real.log ‖x-A‖:ℝ):EReal) ≤ _
  rw [hx]
  let U := canonicalPotential (μ+(2*q) • point A) z
  change ((↑((1+2*q)⁻¹:ℝ≥0):ℝ):EReal)*U- _ < _ at huv
  have hi : (((1+2*q)⁻¹:ℝ≥0):ℝ) = s⁻¹ := by simp [s]
  rw [hi] at huv
  change U + _ ≤ _
  by_cases hbot : U = ⊥
  · simp [hbot]
  have htop : U ≠ ⊤ := canonicalPotential_ne_top _ _
  lift U to ℝ using ⟨htop,hbot⟩ with U
  rw [← EReal.coe_mul,← EReal.coe_sub,EReal.coe_lt_coe_iff] at huv
  rw [← EReal.coe_add,EReal.coe_le_coe_iff]
  have h' := mul_lt_mul_of_pos_left huv hs
  have e₁ : s*(s⁻¹*U-(q:ℝ)/s*Real.log ‖γ.path u‖) = U-q*Real.log ‖γ.path u‖ := by field_simp
  rw [e₁] at h'
  change _ ≤ s*b+(2*(q:ℝ)*Real.log (max 1 ‖A‖)-q*Real.log 4-q*Real.log ‖x-A‖)
  linarith

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactJensen
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open Set Filter Metric MeasureTheory Real Complex
open scoped Topology
namespace ZeroEvolution

/-- Polar-coordinate identity for disk averages of Borel functions bounded
on the disk. The boundary circles and radii may contain discontinuities. -/
theorem closedBall_circleAverages (F : ℂ → ℝ) (hF : Measurable F) (x : ℂ) {R : ℝ}
    (hR : 0 < R) {B : ℝ} (hb : ∀ z ∈ closedBall x R, ‖F z‖ ≤ B) :
    IntegrableOn (fun r => (2*π*r)*circleAverage F x r) (Ioc 0 R) ∧
    (∫ z in closedBall x R, F z) = ∫ r in Ioc 0 R, (2*π*r)*circleAverage F x r := by
  let K := closedBall x R
  let V := K.indicator F
  let S : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioo (-π) π
  let T := Complex.polarCoord.target
  let g (p : ℝ × ℝ) := p.1*F (circleMap x p.1 p.2)
  have h0 : 0 ≤ B := (norm_nonneg (F x)).trans (hb x (mem_closedBall_self hR.le))
  have hcircle (p : ℝ × ℝ) : Complex.polarCoord.symm p+x = circleMap x p.1 p.2 := by
    simp only [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
    push_cast
    ring
  have hmem (p : ℝ × ℝ) (hp : p ∈ T) :
      Complex.polarCoord.symm p+x ∈ K ↔ p.1 ≤ R := by
    change 0 < p.1 ∧ _ at hp
    simp [K,mem_closedBall,dist_eq_norm,Complex.norm_polarCoord_symm,abs_of_pos hp.1]
  have hS : S ⊆ T := Set.prod_mono Ioc_subset_Ioi_self Subset.rfl
  have hI : IntegrableOn g S := by
    haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
      ((isCompact_Icc.prod (isCompact_Icc (a := -π) (b := π))).measure_lt_top.trans_le' (measure_mono
        (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self))).ne
    have hmeas : Measurable g := measurable_fst.mul (hF.comp (by unfold circleMap; fun_prop))
    apply (integrable_const (R*B)).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    have hx : circleMap x p.1 p.2 ∈ K := by rw [← hcircle]; exact (hmem p (hS hp)).mpr hp.1.2
    dsimp only [g]
    rw [norm_mul,Real.norm_of_nonneg hp.1.1.le]
    exact mul_le_mul hp.1.2 (hb _ hx) (norm_nonneg _) hR.le
  have he (r : ℝ) : (∫ t in Ioo (-π) π, F (circleMap x r t)) = 2*π*circleAverage F x r := by
    let f := fun t => F (circleMap x r t)
    have hp : Function.Periodic f (2*π) := (periodic_circleMap x r).comp F
    have H := hp.intervalIntegral_add_eq (-π) 0
    rw [show -π+2*π=π by ring,zero_add] at H
    change (∫ t in Ioo (-π) π,f t) = _
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),H]
    unfold circleAverage
    simp [f,smul_eq_mul,Real.pi_ne_zero] <;> field_simp [Real.pi_ne_zero] <;> ring
  have hinner (r : ℝ) : (∫ t in Ioo (-π) π,g (r,t)) = (2*π*r)*circleAverage F x r := by
    simp only [g,integral_const_mul,he]
    ring
  constructor
  · have hProd : Integrable g ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-π) π))) := by
      simpa only [S,IntegrableOn,Measure.volume_eq_prod,Measure.prod_restrict] using hI
    simpa only [hinner,IntegrableOn] using hProd.integral_prod_left
  calc
    (∫ z in closedBall x R, F z) = ∫ z, V (z+x) := by
      rw [integral_add_right_eq_self V x,integral_indicator measurableSet_closedBall]
    _ = ∫ p in T, p.1 • V (Complex.polarCoord.symm p+x) := (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in S,g p := by
      calc
        _ = ∫ p in S,p.1 • V (Complex.polarCoord.symm p+x) := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) hS
          rintro p ⟨hp,hs⟩
          have hn : ¬ p.1 ≤ R := fun h => hs ⟨⟨hp.1,h⟩,hp.2⟩
          simp only [V,indicator_of_notMem (mt (hmem p hp).mp hn),smul_zero]
        _ = _ := by
          apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
          intro p hp
          have hv : circleMap x p.1 p.2 ∈ K := hcircle p ▸ (hmem p (hS hp)).mpr hp.1.2
          simp only [V,hcircle,indicator_of_mem hv,smul_eq_mul,g]
    _ = ∫ r in Ioc 0 R, ∫ t in Ioo (-π) π,g (r,t) :=
      setIntegral_prod _ (by simpa only [S,Measure.volume_eq_prod] using hI)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      simp only [g,integral_const_mul,he]
      ring

end ZeroEvolution


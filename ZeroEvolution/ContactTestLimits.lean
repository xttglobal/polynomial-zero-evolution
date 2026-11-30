/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactTestOrder
import ZeroEvolution.ContactLogDerivative

noncomputable section
open MeasureTheory Filter Metric Real Polynomial Set
open scoped Topology Laplacian
namespace ZeroEvolution

/-- A compact test converts a local area error into an error in its pairing. -/
theorem compact_test_error {T f g : ℂ → ℝ} {R C : ℝ}
    (hT : Continuous T) (hD : Function.support T ⊆ closedBall 0 R)
    (hC : ∀ z, ‖T z‖ ≤ C) (hf : AEStronglyMeasurable f)
    (hg : IntegrableOn g (closedBall (0:ℂ) R))
    (hfg : ∀ᵐ z : ℂ, |f z| ≤ g z) :
    Integrable (fun z : ℂ => f z*T z) ∧
      |∫ z : ℂ, f z*T z| ≤ C*(∫ z in closedBall (0:ℂ) R, g z) := by
  let D := closedBall (0:ℂ) R
  have hC₀ : 0 ≤ C := (norm_nonneg (T 0)).trans (hC _)
  have hin : Function.support (fun z : ℂ => f z*T z) ⊆ D := by
    intro z hz
    apply hD
    by_contra ht
    exact hz (show f z*T z = 0 by rw [Function.notMem_support.mp ht,mul_zero])
  have hbound : ∀ᵐ z ∂volume.restrict D, ‖f z*T z‖ ≤ C*g z := by
    filter_upwards [ae_restrict_of_ae hfg] with z hz
    rw [norm_mul,mul_comm]
    exact mul_le_mul (hC _) (by simpa [Real.norm_eq_abs] using hz) (norm_nonneg _) hC₀
  have hi : IntegrableOn (fun z => f z*T z) D :=
    (hg.const_mul C).mono' (hf.restrict.mul hT.aestronglyMeasurable) hbound
  refine ⟨(integrableOn_iff_integrable_of_support_subset hin).mp hi,?_⟩
  have hzero (z : ℂ) (hz : z ∉ D) : f z*T z = 0 := Function.notMem_support.mp (fun h => hz (hin h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm (hg.const_mul _) hbound)

theorem compact_test_disk_bounds {T : ℂ → ℝ} (hT : Continuous T) (hs : HasCompactSupport T) :
    ∃ R ≥ 0, Function.support T ⊆ closedBall 0 R ∧ ∃ C : ℝ, ∀ z, ‖T z‖ ≤ C := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0:ℂ)).mp hs.isBounded
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hT.continuousOn
  refine ⟨max 0 R,le_max_left ..,(subset_tsupport T).trans
    (hR.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_right ..)))),max 0 C,fun z => ?_⟩
  by_cases hz : z ∈ tsupport T
  · exact (hC z hz).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport hz,le_max_left]

/-- Local area L¹ convergence implies distributional convergence against a
continuous compact test. -/
theorem local_L1_test_limit {F : ℕ → ℂ → ℝ} {G T : ℂ → ℝ}
    (hf : ∀ i R, IntegrableOn (F i) (closedBall (0:ℂ) R))
    (hg : ∀ R, IntegrableOn G (closedBall (0:ℂ) R))
    (hfm : ∀ i, AEStronglyMeasurable (F i)) (hgm : AEStronglyMeasurable G)
    (hl : ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0:ℂ) R, |F i z-G z|) atTop (𝓝 0))
    (ht : Continuous T) (hs : HasCompactSupport T) :
    Tendsto (fun i => ∫ z : ℂ, F i z*T z) atTop (𝓝 (∫ z : ℂ, G z*T z)) := by
  obtain ⟨R,hR,hD,C,hC⟩ := compact_test_disk_bounds ht hs
  have aux (f : ℂ → ℝ) (hf₁ : AEStronglyMeasurable f volume) (hf₂ : IntegrableOn f (closedBall (0:ℂ) R) volume) :=
    compact_test_error (f := f) (g := fun z => |f z|) ht hD hC hf₁ hf₂.abs (.of_forall fun _ => le_rfl)
  have hdiff (i : ℕ) := aux (F i-G) ((hfm i).sub hgm) ((hf i _).sub (hg _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun i => norm_nonneg _) _ (by simpa using (hl R hR).const_mul C)
  intro i
  rw [← integral_sub (aux (F i) (hfm i) (hf i _)).1 (aux G hgm (hg _)).1]
  simpa only [Real.norm_eq_abs,Pi.sub_apply,sub_mul] using (hdiff i).2

/-- The logarithmic positive error of the polynomial three-value estimate is
locally integrable for every triple of nonzero fibers. -/
theorem threeValue_error_integrableOn {A B : ℂ[X]} (ha : A ≠ 0) (hb : B ≠ 0) (hp : A+B ≠ 0) (R : ℝ) :
    IntegrableOn (fun z => log (1+threeValueDensity A B z)) (closedBall (0:ℂ) R) := by
  obtain ⟨_,_,hl⟩ := polynomialLogDeriv_local_bound R
  apply (((hl A).1.add (hl B).1).add ((hl (A+B)).1.const_mul 2)).mono'
  · apply Measurable.aestronglyMeasurable; unfold threeValueDensity; fun_prop
  filter_upwards [ae_restrict_of_ae (polynomial_eval_ae_ne_zero ha),
    ae_restrict_of_ae (polynomial_eval_ae_ne_zero hb),ae_restrict_of_ae (polynomial_eval_ae_ne_zero hp)] with z haz hbz hpz
  have hn : 0 ≤ threeValueDensity A B z := by unfold threeValueDensity; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg (le_add_of_nonneg_right hn))]
  exact (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+threeValueDensity A B z)] :
    log (1+threeValueDensity A B z) ≤ threeValueDensity A B z).trans (threeValueDensity_le A B z haz hbz hpz)

end ZeroEvolution

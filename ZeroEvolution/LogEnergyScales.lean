/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.GaussianChargeEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology
namespace ZeroEvolution

private def scaleKernel (M r t : ℝ) := (exp (-r^2*t)-exp (-M*t))/t

private theorem frullani {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let f := fun t => (exp (-a*t)-exp (-b*t))/t
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0,f t) = log b-log a := by
  let A := volume.restrict (Ioc a b)
  let T := volume.restrict (Ioi (0:ℝ))
  let F (p : ℝ × ℝ) := exp (-p.1*p.2)
  have hh (u : ℝ) (hu : 0 < u) : (∫ t, F (u,t) ∂T) = u⁻¹ := by
    simpa [F,T] using integral_exp_mul_Ioi (neg_lt_zero.mpr hu) 0
  have hI : Integrable F (A.prod T) := by
    apply (integrable_prod_iff (by unfold F; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (s := Ioc a b) measurableSet_Ioc] with u hu
      exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (ha.trans hu.1)) 0
    · have hInv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc a b) :=
        ((continuousOn_id.inv₀ (fun u (hu : u ∈ Icc a b) => (ha.trans_le hu.1).ne')).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      apply hInv.congr
      filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (s := Ioc a b) measurableSet_Ioc] with u hu
      simp only [F,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (hh u (ha.trans hu.1)).symm
  have hpair (t : ℝ) (ht : 0 < t) : (∫ u,F (u,t) ∂A)=(exp (-a*t)-exp (-b*t))/t := by
    change (∫ u in Ioc a b,exp (-u*t))=_
    rw [← intervalIntegral.integral_of_le hab]
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun u : ℝ => exp (-u*t)/(-t)) (f' := fun u : ℝ => exp (-u*t))
      (fun u _ => by
        apply (((hasDerivAt_id' u).neg.mul_const t).exp.div_const (-t)).congr_deriv
        simp only [Pi.neg_apply]
        field_simp [ht.ne'] <;> ring_nf)
      ((by fun_prop : Continuous (fun u : ℝ => exp (-u*t))).intervalIntegrable a b)
    rw [H]
    ring
  have he : (fun t => ∫ u,F (u,t) ∂A) =ᵐ[T] fun t => (exp (-a*t)-exp (-b*t))/t :=
    (ae_restrict_mem measurableSet_Ioi).mono hpair
  refine ⟨hI.integral_prod_right.congr he,?_⟩
  calc
    _ = ∫ t, ∫ u,F (u,t) ∂A ∂T := integral_congr_ae he.symm
    _ = ∫ u, ∫ t,F (u,t) ∂T ∂A := (integral_integral_swap hI).symm
    _ = ∫ u in Ioc a b,u⁻¹ := integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => hh u (ha.trans hu.1))
    _ = _ := by rw [← intervalIntegral.integral_of_le hab,integral_inv_of_pos ha (ha.trans_le hab),
      log_div (ha.trans_le hab).ne' ha.ne']

/-- These assumptions mean that the two-pole logarithm is
integrable, including its infinite singularity on the diagonal. -/
def FiniteLogInteraction (μ ν : Measure ℂ) : Prop :=
  (∀ᵐ p : ℂ × ℂ ∂μ.prod ν, p.1 ≠ p.2) ∧ Integrable (fun p : ℂ × ℂ => log ‖p.1-p.2‖) (μ.prod ν)

private def centeredGaussian (μ ν : Measure ℂ) (M t : ℝ) :=
  (radialInteraction μ ν (fun r => exp (-t*r^2)) - (μ.prod ν).real univ*exp (-M*t))/t

private theorem scale_representation (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M : ℝ}
    (hb : ∀ᵐ p : ℂ × ℂ ∂μ.prod ν, ‖p.1-p.2‖^2 ≤ M) (hf : FiniteLogInteraction μ ν) :
    IntegrableOn (centeredGaussian μ ν M) (Ioi 0) ∧
      (∫ t in Ioi 0,centeredGaussian μ ν M t) =
        (μ.prod ν).real univ*log M - 2*radialInteraction μ ν log := by
  let T := volume.restrict (Ioi (0:ℝ))
  let m := μ.prod ν
  let K (p : ℂ × ℂ) (t : ℝ) := scaleKernel M ‖p.1-p.2‖ t
  have hp : ∀ᵐ p ∂m, Integrable (K p) T ∧ (∫ t, K p t ∂T)= log M-2*log ‖p.1-p.2‖ ∧
      ∀ t, 0 < t → 0 ≤ K p t := by
    filter_upwards [hf.1,hb] with p hne hle
    have hR := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨hI,he⟩ := frullani (sq_pos_of_pos hR) hle
    refine ⟨hI,by simpa only [K,scaleKernel,T,Real.log_pow,Nat.cast_ofNat] using he,fun t ht => ?_⟩
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) ht.le))) ht.le
  have hI : Integrable (Function.uncurry K) (m.prod T) := by
    apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry K scaleKernel; fun_prop)).mpr
    refine ⟨hp.mono fun _ h => h.1,?_⟩
    apply ((integrable_const (log M)).sub (hf.2.const_mul 2)).congr
    filter_upwards [hp] with p h
    exact h.2.1.symm.trans (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (Real.norm_of_nonneg (h.2.2 t ht)).symm))
  have hpair (t : ℝ) (ht : 0 < t) : ∫ p, K p t ∂m = centeredGaussian μ ν M t := by
    have hi : Integrable (fun p : ℂ × ℂ => exp (-‖p.1-p.2‖^2*t)) m :=
      (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun p => by
        rw [Real.norm_of_nonneg (exp_nonneg _),Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le)
    simp only [K,scaleKernel,centeredGaussian,radialInteraction,integral_div,integral_sub hi (integrable_const _),
      integral_const,smul_eq_mul]
    congr 3
    funext p
    congr 1
    ring
  have H : (fun t => ∫ p, K p t ∂m) =ᵐ[T] centeredGaussian μ ν M :=
    (ae_restrict_mem (μ := (volume:Measure ℝ)) (s := Ioi (0:ℝ)) measurableSet_Ioi).mono hpair
  refine ⟨hI.integral_prod_right.congr H,?_⟩
  calc
    _ = ∫ t, ∫ p, K p t ∂m ∂T := integral_congr_ae H.symm
    _ = ∫ p, ∫ t, K p t ∂T ∂m := (integral_integral_swap hI).symm
    _ = ∫ p, log M-2*log ‖p.1-p.2‖ ∂m := integral_congr_ae (hp.mono fun _ h => h.2.1)
    _ = _ := by rw [integral_sub (integrable_const _) (hf.2.const_mul 2),integral_const_mul,integral_const,smul_eq_mul]; rfl

/-- Zero logarithmic energy is strict for a compactly supported signed
charge of mass zero. The four finite interactions also exclude any
product mass on the singular diagonal. -/
theorem eq_of_log_charge_zero (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ=ν univ) {R : ℝ} (hμ : ∀ᵐ a ∂μ, ‖a‖ ≤ R) (hν : ∀ᵐ a ∂ν, ‖a‖ ≤ R)
    (h₁ : FiniteLogInteraction μ μ) (h₂ : FiniteLogInteraction μ ν)
    (h₃ : FiniteLogInteraction ν μ) (h₄ : FiniteLogInteraction ν ν)
    (h : chargeInteraction μ ν log=0) : μ=ν := by
  let M := (2*max 0 R+1)^2
  have hb (m n : Measure ℂ) [IsFiniteMeasure m] [IsFiniteMeasure n]
      (h₁ : ∀ᵐ a ∂m, ‖a‖ ≤ R) (h₂ : ∀ᵐ b ∂n, ‖b‖ ≤ R) : ∀ᵐ p : ℂ × ℂ ∂m.prod n, ‖p.1-p.2‖^2 ≤ M := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := m) (ν := n)).tendsto_ae.eventually h₁,
      (Measure.quasiMeasurePreserving_snd (μ := m) (ν := n)).tendsto_ae.eventually h₂] with p hp hq
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    linarith [norm_sub_le p.1 p.2,le_max_right (0:ℝ) R]
  obtain ⟨i₁,e₁⟩ := scale_representation μ μ (hb _ _ hμ hμ) h₁
  obtain ⟨i₂,e₂⟩ := scale_representation μ ν (hb _ _ hμ hν) h₂
  obtain ⟨i₃,e₃⟩ := scale_representation ν μ (hb _ _ hν hμ) h₃
  obtain ⟨i₄,e₄⟩ := scale_representation ν ν (hb _ _ hν hν) h₄
  let F (t : ℝ) := chargeInteraction μ ν (fun r => exp (-t*r^2))/t
  have mass (m n : Measure ℂ) [IsFiniteMeasure m] [IsFiniteMeasure n] :
      (m.prod n).real univ=m.real univ*n.real univ := by
    simpa only [univ_prod_univ] using measureReal_prod_prod (μ := m) (ν := n) univ univ
  have hm' : μ.real univ=ν.real univ := congrArg ENNReal.toReal hm
  have hF : F = fun t => centeredGaussian μ μ M t-centeredGaussian μ ν M t-
      centeredGaussian ν μ M t+centeredGaussian ν ν M t := by
    funext t; simp only [F,chargeInteraction,centeredGaussian,mass,hm']; ring
  have hI : IntegrableOn F (Ioi 0) := by
    rw [hF]
    exact ((i₁.sub i₂).sub i₃).add i₄
  have hzero : ∫ t in Ioi 0, F t = 0 := by
    have i12 : IntegrableOn (fun t => centeredGaussian μ μ M t-centeredGaussian μ ν M t) (Ioi 0) := i₁.sub i₂
    have i123 : IntegrableOn (fun t => centeredGaussian μ μ M t-centeredGaussian μ ν M t-centeredGaussian ν μ M t) (Ioi 0) := i12.sub i₃
    rw [hF]
    dsimp only
    rw [integral_add i123 i₄,integral_sub i12 i₃,integral_sub i₁ i₂,e₁,e₂,e₃,e₄]
    simp only [mass,hm']
    unfold chargeInteraction at h
    linarith
  have hpos := (ae_restrict_mem (μ := (volume:Measure ℝ)) (s := Ioi (0:ℝ)) measurableSet_Ioi).mono
    fun t ht => div_nonneg (gaussian_charge_nonneg μ ν ht) ht.le
  have hz := (integral_eq_zero_iff_of_nonneg_ae (f := F) hpos hI).mp hzero
  haveI : NeZero ((volume : Measure ℝ).restrict (Ioi 0)) := ⟨fun e => by
    have hh := congrArg (fun m : Measure ℝ => m univ) e
    simpa using hh⟩
  obtain ⟨t,ht,he⟩ := ((ae_restrict_mem (μ := (volume:Measure ℝ)) (s := Ioi (0:ℝ)) measurableSet_Ioi).and hz).exists
  exact eq_of_gaussian_charge_zero μ ν ht ((div_eq_zero_iff.mp he).resolve_right ht.ne')

end ZeroEvolution


/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HallHoInput
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ContDiff Manifold

namespace ZeroEvolution

private def nearPole (r : ℝ) : ℝ := if r ≤ 1 then r⁻¹ else 0

private theorem integrable_nearPole : Integrable (fun z : ℂ => nearPole ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := nearPole)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
  have he : EqOn (fun r : ℝ => r * nearPole r)
      ((Ioc 0 1).indicator (fun _ : ℝ => (1 : ℝ))) (Ioi 0) := by
    intro r (hr : 0 < r)
    by_cases h : r ≤ 1
    · simp [nearPole, h, hr.ne', hr]
    · simp [nearPole, h]
  apply (integrableOn_congr_fun he measurableSet_Ioi).mpr
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by simp : (volume : Measure ℝ) (Ioc 0 1) ≠ ⊤))).integrableOn

private theorem norm_inv_le_nearPole (z : ℂ) : ‖z⁻¹‖ ≤ nearPole ‖z‖ + 1 := by
  rw [norm_inv]
  unfold nearPole
  split
  · linarith
  · rename_i h
    simpa using inv_le_one_of_one_le₀ (le_of_not_ge h)

/-- The reciprocal distance to one planar pole has a uniform local area bound,
including when the pole belongs to the disk of integration. -/
theorem reciprocal_pole_bound_on_disk (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℂ,
    IntegrableOn (fun z : ℂ => ‖(z-b)⁻¹‖) (Metric.closedBall 0 R) ∧
    (∫ z in Metric.closedBall (0:ℂ) R, ‖(z-b)⁻¹‖) ≤ C := by
  let B := Metric.closedBall (0:ℂ) R
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hn (z : ℂ) : 0 ≤ nearPole ‖z‖ := by unfold nearPole; split <;> positivity
  refine ⟨(∫ z : ℂ, nearPole ‖z‖)+volume.real B, add_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg,?_⟩
  intro b
  have hi := integrable_nearPole.comp_sub_right b
  have hu : IntegrableOn (fun z : ℂ => nearPole ‖z-b‖+1) B := hi.integrableOn.add (integrable_const 1)
  have h₁ : IntegrableOn (fun z : ℂ => ‖(z-b)⁻¹‖) B := hu.mono' (by fun_prop) <| ae_of_all _ fun z => by
    simpa using norm_inv_le_nearPole (z-b)
  refine ⟨h₁,(integral_mono h₁ hu (fun z => norm_inv_le_nearPole (z-b))).trans ?_⟩
  rw [integral_add hi.integrableOn (integrable_const 1),integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  apply add_le_add_left
  calc _ ≤ ∫ z : ℂ, nearPole ‖z-b‖ := setIntegral_le_integral hi (ae_of_all _ fun z => hn (z-b))
       _ = _ := integral_sub_right_eq_self (μ := volume) (fun z : ℂ => nearPole ‖z‖) b

private theorem integrable_shifted_nearPole (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℂ × ℂ => nearPole ‖p.1-p.2‖) (volume.prod μ) := by
  have hm : Measurable (fun p : ℂ × ℂ => nearPole ‖p.1-p.2‖) := by
    unfold nearPole
    exact Measurable.ite (measurableSet_le
      (by fun_prop : Measurable (fun p : ℂ × ℂ => ‖p.1-p.2‖)) measurable_const)
      (by fun_prop) measurable_const
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun b => integrable_nearPole.comp_sub_right b), ?_⟩
  simp_rw [integral_sub_right_eq_self (fun w : ℂ => ‖nearPole ‖w‖‖)]
  exact integrable_const _

/-- A compact test makes the Cauchy kernel integrable jointly for planar area
and any finite source measure, including sources with atoms. -/
theorem integrable_cauchyKernel_test (μ : Measure ℂ) [IsFiniteMeasure μ]
    {g : ℂ → ℝ} (hg : Continuous g) (hK : HasCompactSupport g) :
    Integrable (fun p : ℂ × ℂ => (p.1-p.2)⁻¹ * (g p.1 : ℂ)) (volume.prod μ) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuous hg
  have h₁ := (integrable_shifted_nearPole μ).mul_bdd (c := C)
    ((hg.comp continuous_fst).norm.aestronglyMeasurable)
    (ae_of_all _ (fun p => (by simpa using hC p.1)))
  have h₂ := ((hg.integrable_of_hasCompactSupport (μ := volume) hK).norm).mul_prod
    (integrable_const (μ := μ) (1:ℝ))
  apply (h₁.add h₂).mono' (by fun_prop)
  refine ae_of_all _ (fun p => ?_)
  change ‖(p.1-p.2)⁻¹ * (g p.1 : ℂ)‖ ≤ nearPole ‖p.1-p.2‖ * ‖g p.1‖ + ‖g p.1‖ * 1
  simp only [norm_mul, Complex.norm_real, mul_one, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (norm_inv_le_nearPole _) (norm_nonneg _)

/-- Fubini's identity for the distribution determined by the Cauchy transform. -/
theorem inputCauchyTransform_test_fubini (μ : FiniteMeasure ℂ) (v : ℂ)
    {g : ℂ → ℝ} (hg : Continuous g) (hK : HasCompactSupport g) :
    (∫ z, (inputCauchyTransform μ z * v).re * g z) =
      ∫ b, ∫ z : ℂ, ((z-b)⁻¹ * v).re * g z ∂volume ∂(μ : Measure ℂ) := by
  let D := realDifferential v
  let k := fun p : ℂ × ℂ => (p.1-p.2)⁻¹ * (g p.1 : ℂ)
  have hk : Integrable k (volume.prod (μ : Measure ℂ)) := integrable_cauchyKernel_test _ hg hK
  have he (z b : ℂ) : D (k (z,b)) = ((z-b)⁻¹ * v).re * g z := by
    change (v * ((z-b)⁻¹ * (g z : ℂ))).re = _
    rw [← mul_assoc, mul_comm v]
    simp
  calc
    _ = ∫ z, ∫ b, D (k (z,b)) ∂(μ : Measure ℂ) ∂volume := by
          apply integral_congr_ae
          filter_upwards [hk.prod_right_ae] with z hz
          rw [D.integral_comp_comm hz]
          change _ = D (∫ b, (z-b)⁻¹ * (g z : ℂ) ∂(μ : Measure ℂ))
          rw [integral_mul_const]
          change _ = (v * (inputCauchyTransform μ z * (g z : ℂ))).re
          rw [← mul_assoc, mul_comm v]
          simp
    _ = ∫ b, ∫ z : ℂ, D (k (z,b)) ∂volume ∂(μ : Measure ℂ) :=
          integral_integral_swap (D.integrable_comp hk)
    _ = _ := by simp_rw [he]

private def rayUnit (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + Real.sin θ * Complex.I

private theorem norm_rayUnit (θ : ℝ) : ‖rayUnit θ‖ = 1 := by simp [rayUnit]

/-- Pair the inverse pole with the gradient of a real test function. -/
def cauchyPoleTest (ψ : ℂ → ℝ) (b z : ℂ) : ℝ :=
  ((z-b)⁻¹ * 1).re * fderiv ℝ ψ z 1 +
  ((z-b)⁻¹ * Complex.I).re * fderiv ℝ ψ z Complex.I

private theorem polar_cauchyPoleTest (ψ : ℂ → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    r * cauchyPoleTest ψ 0 (r • rayUnit θ) = fderiv ℝ ψ (r • rayUnit θ) (rayUnit θ) := by
  let u := rayUnit θ
  have hN : Complex.normSq u = 1 := by rw [← Complex.sq_norm, norm_rayUnit]; norm_num
  have hu : u = u.re • (1:ℂ) + u.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im u).symm
  let D := fderiv ℝ ψ (r • u)
  change r * (((r • u - 0)⁻¹ * 1).re * D 1 +
    ((r • u - 0)⁻¹ * Complex.I).re * D Complex.I) = D u
  conv_rhs => rw [hu, map_add, map_smul, map_smul]
  simp only [sub_zero, mul_one, Complex.real_smul, mul_inv_rev,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, hN,
    mul_zero, zero_sub, smul_eq_mul]
  field_simp [hr.ne']
  ring

/-- The divergence of the inverse pole is a point mass of weight 2π.
The polar coordinate Jacobian cancels the singularity on each ray. -/
theorem integral_cauchyPole_test_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hK : HasCompactSupport ψ) :
    (∫ z, cauchyPoleTest ψ 0 z) = -(2*Real.pi*ψ 0) := by
  let G := fun p : ℝ × ℝ => fderiv ℝ ψ (p.1 • rayUnit p.2) (rayUnit p.2)
  have hc : Continuous G := by
    have hu : Continuous rayUnit := by unfold rayUnit; fun_prop
    exact ((hψ.continuous_fderiv one_ne_zero).comp
      (continuous_fst.smul (hu.comp continuous_snd))).clm_apply (hu.comp continuous_snd)
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let R := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  have hout {r : ℝ} (hr : R ≤ r) (θ : ℝ) : r • rayUnit θ ∉ tsupport ψ := by
    intro hs
    have hn := hB _ hs
    rw [norm_smul, norm_rayUnit, Real.norm_of_nonneg (hR.le.trans hr), mul_one] at hn
    dsimp [R] at hr
    linarith [le_max_left B 0]
  let S : Set (ℝ × ℝ) := Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi
  let T : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
  have hST : S ⊆ T := Set.prod_mono Ioc_subset_Ioi_self Subset.rfl
  have hGI : IntegrableOn G S := (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc (a := -Real.pi) (b := Real.pi)))).mono_set
    (Set.prod_mono (Ioc_subset_Icc_self) Ioo_subset_Icc_self)
  have hFTC (θ : ℝ) : (∫ r in Ioc 0 R, G (r,θ)) = -ψ 0 := by
    have hd (r : ℝ) : HasDerivAt (fun t : ℝ => ψ (t • rayUnit θ)) (G (r,θ)) r := by
      exact (hψ.differentiable one_ne_zero (r • rayUnit θ)).hasFDerivAt.comp_hasDerivAt
        r (by simpa using (hasDerivAt_id' r).smul_const (rayUnit θ))
    have hi : Continuous (fun r : ℝ => G (r,θ)) := hc.comp (continuous_id.prodMk continuous_const)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
      (fun r _ => hd r) (hi.intervalIntegrable ..)
    simpa only [intervalIntegral.integral_of_le hR.le,
      image_eq_zero_of_notMem_tsupport (hout le_rfl θ), zero_smul, zero_sub] using hh
  calc
    _ = ∫ p in T, p.1 • cauchyPoleTest ψ 0 (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in T, G p := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      change p.1 * cauchyPoleTest ψ 0 (Complex.polarCoord.symm p) =
        fderiv ℝ ψ (p.1 • rayUnit p.2) (rayUnit p.2)
      rw [show Complex.polarCoord.symm p = p.1 • rayUnit p.2 from
        Complex.polarCoord_symm_apply p]
      exact polar_cauchyPoleTest ψ hp.1 p.2
    _ = ∫ p in S, G p := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioi.prod measurableSet_Ioo) hST
      rintro ⟨r,θ⟩ ⟨ht,hs⟩
      have hr : R ≤ r := le_of_not_ge (fun h => hs ⟨⟨ht.1,h⟩,ht.2⟩)
      change fderiv ℝ ψ (r • rayUnit θ) (rayUnit θ) = 0
      simp only [fderiv_of_notMem_tsupport (𝕜 := ℝ) (hout hr θ), zero_apply]
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioc 0 R, G (r,θ) := by
      change (∫ p in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi, G p) = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact integral_prod_symm _ (by simpa only [S, IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hGI)
    _ = _ := by
      simp_rw [hFTC]
      have hlen : (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2*Real.pi := by
        rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring
      rw [setIntegral_const, hlen, smul_eq_mul]
      ring

/-- Translation of the inverse-pole identity to an arbitrary source point. -/
theorem integral_cauchyPole_test {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hK : HasCompactSupport ψ) (b : ℂ) :
    (∫ z, cauchyPoleTest ψ b z) = -(2*Real.pi*ψ b) := by
  let g := fun z : ℂ => ψ (z+b)
  have hg : ContDiff ℝ 1 g := hψ.comp (contDiff_id.add contDiff_const)
  have hk : HasCompactSupport g := hK.comp_homeomorph (Homeomorph.addRight b)
  rw [← integral_add_right_eq_self (fun z => cauchyPoleTest ψ b z) b]
  simpa [g, cauchyPoleTest, fderiv_comp_add_right] using integral_cauchyPole_test_zero hg hk

private theorem integrable_cauchyKernel_direction_test (μ : Measure ℂ) [IsFiniteMeasure μ]
    (v : ℂ) {g : ℂ → ℝ} (hg : Continuous g) (hK : HasCompactSupport g) :
    Integrable (fun p : ℂ × ℂ => ((p.1-p.2)⁻¹ * v).re * g p.1) (volume.prod μ) := by
  have h := (realDifferential v).integrable_comp (integrable_cauchyKernel_test μ hg hK)
  apply h.congr
  filter_upwards with p
  change (v * ((p.1-p.2)⁻¹ * (g p.1 : ℂ))).re = _
  rw [← mul_assoc, mul_comm v]
  simp

/-- The real divergence of the complex gradient convention is the source times 2π,
as an equality tested against compactly supported continuously differentiable functions. -/
theorem inputCauchyTransform_distribution (μ : FiniteMeasure ℂ) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) :
    (∫ z, (inputCauchyTransform μ z * 1).re * fderiv ℝ ψ z 1) +
    (∫ z, (inputCauchyTransform μ z * Complex.I).re * fderiv ℝ ψ z Complex.I) =
    -(2*Real.pi * ∫ z, ψ z ∂(μ : Measure ℂ)) := by
  let d := fun v z : ℂ => fderiv ℝ ψ z v
  have hc (v : ℂ) : Continuous (d v) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ih (v : ℂ) := integrable_cauchyKernel_direction_test (μ : Measure ℂ) v (hc v)
    (hK.fderiv_apply ℝ v)
  rw [inputCauchyTransform_test_fubini μ 1 (hc 1) (hK.fderiv_apply ℝ 1),
    inputCauchyTransform_test_fubini μ Complex.I (hc _) (hK.fderiv_apply ℝ _),
    ← integral_add (ih 1).integral_prod_right (ih _).integral_prod_right]
  rw [← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [(ih 1).prod_left_ae, (ih Complex.I).prod_left_ae] with b h₁ h₂
  rw [← integral_add h₁ h₂]
  exact integral_cauchyPole_test hψ hK b

private theorem lipschitz_component (μ : FiniteMeasure ℂ) {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) {v : ℂ} (hv : ‖v‖ = 1) :
    LipschitzWith L (fun z => (inputCauchyTransform μ z * v).re) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq, ← Complex.sub_re, ← sub_mul]
  calc
    _ ≤ ‖(inputCauchyTransform μ z - inputCauchyTransform μ w) * v‖ := Complex.abs_re_le_norm _
    _ = ‖inputCauchyTransform μ z - inputCauchyTransform μ w‖ := by rw [norm_mul, hv, mul_one]
    _ ≤ _ := by simpa only [dist_eq_norm] using hm.dist_le_mul z w

private theorem component_ibp (μ : FiniteMeasure ℂ) {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) {v : ℂ} (hv : ‖v‖ = 1)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) (hp : 0 ≤ ψ) :
    -(∫ z, (inputCauchyTransform μ z * v).re * fderiv ℝ ψ z v) ≤ L * ∫ z, ψ z := by
  let f := fun z => (inputCauchyTransform μ z * v).re
  have hf : LipschitzWith L f := lipschitz_component μ hm hv
  obtain ⟨D, hd⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hK hψ one_ne_zero
  have h := hf.integral_lineDeriv_mul_eq (μ := volume) hd hK v
  have he (z : ℂ) : lineDeriv ℝ ψ z (-v) * f z = -(f z * fderiv ℝ ψ z v) := by
    rw [(hψ.differentiable one_ne_zero z).lineDeriv_eq_fderiv, map_neg]; ring
  simp_rw [he] at h
  rw [integral_neg] at h
  rw [← h, ← integral_const_mul]
  have hi : Integrable (fun z => ψ z * lineDeriv ℝ f z v) :=
    (hψ.continuous.integrable_of_hasCompactSupport hK).smul_of_top_left
      (hf.memLp_lineDeriv (μ := volume) v)
  apply integral_mono (by simpa only [mul_comm] using hi)
    ((hψ.continuous.integrable_of_hasCompactSupport hK).const_mul _)
  intro z
  apply mul_le_mul_of_nonneg_right _ (hp z)
  apply (le_abs_self _).trans
  simpa [hv, Real.norm_eq_abs] using (norm_lineDeriv_le_of_lipschitz ℝ hf (x₀ := z) (v := v))

/-- The input integral of a nonnegative test is controlled by its area integral. -/
theorem inputCauchyTransform_test_bound (μ : FiniteMeasure ℂ) {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hK : HasCompactSupport ψ) (hp : 0 ≤ ψ) :
    (∫ z, ψ z ∂(μ : Measure ℂ)) ≤ (L : ℝ) * ∫ z, ψ z := by
  have h₁ := component_ibp μ hm (v := 1) (by simp) hψ hK hp
  have h₂ := component_ibp μ hm (v := Complex.I) (by simp) hψ hK hp
  have he := inputCauchyTransform_distribution μ hψ hK
  have hnon := integral_nonneg (μ := (μ : Measure ℂ)) hp
  have hπ : (1:ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  nlinarith [mul_nonneg (sub_nonneg.mpr hπ) hnon]

/-- A globally Lipschitz Cauchy transform forces the input to have bounded
density with respect to planar Lebesgue measure. The input may be any finite measure. -/
theorem boundedDensity_of_lipschitz_inputCauchyTransform (μ : FiniteMeasure ℂ) {L : ℝ≥0}
    (hm : LipschitzWith L (inputCauchyTransform μ)) : (μ : Measure ℂ) ≤ L • volume := by
  let ν := L • (volume : Measure ℂ)
  have hcompact (K : Set ℂ) (hK : IsCompact K) : (μ : Measure ℂ) K ≤ ν K := by
    rw [hK.measure_eq_iInf_isOpen (μ := ν)]
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
    obtain ⟨R,hKR⟩ := hK.isBounded.subset_ball (0:ℂ)
    let V := U ∩ Metric.ball (0:ℂ) R
    have hV : IsOpen V := hU.inter Metric.isOpen_ball
    have hKV : K ⊆ V := subset_inter hKU hKR
    obtain ⟨g,hg,hgRange,hgSupp,hgK⟩ :=
      exists_contMDiff_support_eq_eq_one_iff (n := 1) 𝓘(ℝ, ℂ) hV hK.isClosed hKV
    have hg' : ContDiff ℝ 1 g := hg.contDiff
    have hs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:ℂ) R) (by rw [hgSupp]; exact inter_subset_right.trans Metric.ball_subset_closedBall)
    have h01 (z : ℂ) := hgRange (mem_range_self (f := g) z)
    have htest : (∫ z, g z ∂(μ : Measure ℂ)) ≤ ∫ z, g z ∂ν := by
      simpa [ν, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] using
        inputCauchyTransform_test_bound μ hm hg' hs (fun z => (h01 z).1)
    calc
      _ ≤ ENNReal.ofReal (∫ z, g z ∂(μ : Measure ℂ)) :=
        (hg'.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
          (ae_of_all _ fun z => (h01 z).1) (fun z hz => ((hgK z).mp hz).ge)
      _ ≤ ENNReal.ofReal (∫ z, g z ∂ν) := ENNReal.ofReal_le_ofReal htest
      _ ≤ ν U := integral_le_measure (fun z _ => (h01 z).2) (fun z hz => by
        have hn : z ∉ Function.support g := by rw [hgSupp]; exact fun h => hz h.1
        exact (Function.notMem_support.mp hn).le)
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (μ : Measure ℂ) A)]
  exact iSup_le fun K => iSup_le fun hKA => iSup_le fun hk => (hcompact K hk).trans (ν.mono hKA)

/-- The canonical logarithmic potential has the prescribed complex gradient assuming
only Lipschitz continuity of its input Cauchy transform. -/
theorem normalizedPotential_hasFDerivAt_of_lipschitz_inputCauchyTransform
    (μ : FiniteMeasure ℂ) {L : ℝ≥0} (hm : LipschitzWith L (inputCauchyTransform μ)) (z : ℂ) :
    HasFDerivAt (normalizedPotential μ) (realDifferential (inputCauchyTransform μ z)) z :=
  normalizedPotential_hasFDerivAt_of_bounded_density μ
    (boundedDensity_of_lipschitz_inputCauchyTransform μ hm) hm z

/-- On the compact inputs of Section 5, the ordinary potential has this same gradient. -/
theorem ordinaryPotential_hasFDerivAt_of_lipschitz_inputCauchyTransform
    (μ : FiniteMeasure ℂ) {L : ℝ≥0} (hm : LipschitzWith L (inputCauchyTransform μ))
    {R : ℝ} (hR : ∀ᵐ b ∂(μ : Measure ℂ), ‖b‖ ≤ R) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => ∫ b, Real.log ‖w-b‖ ∂(μ : Measure ℂ))
      (realDifferential (inputCauchyTransform μ z)) z :=
  ordinaryPotential_hasFDerivAt_of_bounded_density μ
    (boundedDensity_of_lipschitz_inputCauchyTransform μ hm) hm hR z

end ZeroEvolution

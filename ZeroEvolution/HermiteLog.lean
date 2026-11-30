/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HermiteSemicircle
import ZeroEvolution.MovingLogKernel
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
open Set Filter MeasureTheory Polynomial Complex Real
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

private theorem log_multiset_factors (s : Multiset ℂ) (z : ℂ) (h : z ∉ s) :
    Real.log ‖(s.map (z-·)).prod‖ = (s.map fun b => Real.log ‖z-b‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.mem_cons, not_or] at h
    have hr : (s.map (z-·)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      simpa [Multiset.mem_map, sub_eq_zero] using h.2
    simp [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.1)) (norm_ne_zero_iff.mpr hr), ih h.2]

theorem hermite_monic (N j : ℕ) (τ : ℂ) : (heat N τ (X^j)).Monic := by
  rw [Monic, leadingCoeff, heat_natDegree_preserved, heat_coeff_of_natDegree_le N le_rfl]
  exact (monic_X_pow j).leadingCoeff

private theorem hermiteLog_eq_test {N j : ℕ} (hj : j ≤ N) (hj₀ : 0 < j) {h : ℝ} (hh : 0 ≤ h)
    {z : ℂ} {δ B : ℝ} (hd : 0 < δ) (hi : δ ≤ |z.im|) (hB : ‖z‖+2*Real.sqrt h ≤ B) :
    Real.log ‖hermiteValue N h j z‖ / N = ((j:ℝ)/N) *
      ∫ b, clippedLog hd B z b ∂(hermiteLaw N h j : Measure ℂ) := by
  let K : ℂ[X] := heat N (-h) (X^j)
  have he := (IsAlgClosed.splits K).eval_eq_prod_roots_of_monic (hermite_monic _ _ _) z
  have nz : z ∉ K.roots := fun hz => (abs_pos.mp (hd.trans_le hi))
    (hermite_root_support hj hh (isRoot_of_mem_roots hz)).1
  have hsmall : h*j/N ≤ h := by
    apply (div_le_iff₀ (show 0 < (N:ℝ) by exact_mod_cast (hj₀.trans_le hj))).mpr
    gcongr
  have hk (b : ℂ) (hb : b ∈ K.roots) : clippedLog hd B z b = Real.log ‖z-b‖ := by
    have hr := hermite_root_support hj hh (isRoot_of_mem_roots hb)
    have h₁ : δ ≤ ‖z-b‖ := hi.trans (by simpa [hr.1] using Complex.abs_im_le_norm (z-b))
    have hb' : ‖b‖ ≤ 2*Real.sqrt h := hr.2.trans (by gcongr)
    have h₂ : ‖z-b‖ ≤ B := (norm_sub_le z b).trans ((add_le_add_right hb' ‖z‖).trans hB)
    change Real.log (max δ (min B ‖z-b‖)) = _
    rw [min_eq_right h₂, max_eq_right h₁]
  change Real.log ‖K.eval z‖ / N = _ * ∫ b, clippedLog hd B z b ∂(zeroMeasure j K)
  rw [he, log_multiset_factors _ _ nz, zeroMeasure, FiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure, integral_counting, Multiset.map_congr rfl hk]
  simp [NNReal.smul_def, smul_eq_mul, hj₀.ne', field]

private theorem semicircle_test_eq {d δ B : ℝ} (hd : 0 < d) (hδ : 0 < δ) (z : ℂ)
    (hi : δ ≤ |z.im|) (hB : ‖z‖+2*Real.sqrt d ≤ B) :
    (∫ b, clippedLog hδ B z b ∂((semicircle d hd).map Complex.ofReal)) = semicirclePotential d hd z := by
  rw [FiniteMeasure.toMeasure_map, integral_map Complex.continuous_ofReal.aemeasurable
    (clippedLog hδ B z).continuous.aestronglyMeasurable, semicirclePotential]
  apply integral_congr_ae
  filter_upwards [semicircle_support hd] with x hx
  have h₁ : δ ≤ ‖z-(x:ℂ)‖ := hi.trans (by simpa using Complex.abs_im_le_norm (z-(x:ℂ)))
  have h₂ : ‖z-(x:ℂ)‖ ≤ B := (norm_sub_le _ _).trans ((add_le_add_right
    (show ‖(x:ℂ)‖ ≤ 2*Real.sqrt d by simpa using hx) ‖z‖).trans hB)
  change Real.log (max δ (min B ‖z-(x:ℂ)‖)) = _
  rw [min_eq_right h₂, max_eq_right h₁]

/-- Local uniform asymptotics of the log powers off the real line. -/
theorem hermiteLog_locally_uniform {j : ℕ → ℕ} {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (hle : ∀ᶠ n in atTop, j n ≤ n)
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 s)) :
    TendstoLocallyUniformlyOn (fun n z => Real.log ‖hermiteValue n h (j n) z‖ / n)
      (fun z => s*semicirclePotential (h*s) (mul_pos hh hs) z) atTop {z | z.im ≠ 0} := by
  let d := h*s
  have hd : 0 < d := mul_pos hh hs
  let μ := (semicircle d hd).map Complex.ofReal
  have hu : Tendsto (fun n => hermiteLaw n h (j n)) atTop (𝓝 μ) :=
    hermite_semicircle_limit hs hh hle hj
  have hj₀ : ∀ᶠ n in atTop, 0 < j n := by
    filter_upwards [hj.eventually_const_lt hs] with n hn
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at hn
  have ho : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro w hw
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 w
  let δ := |w.im|/2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hw)
  let B := ‖w‖+1+2*Real.sqrt h+2*Real.sqrt d
  have hi : ∀ᶠ z in 𝓝 w, δ ≤ |z.im| :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_const_lt
      (by dsimp [δ]; linarith [abs_pos.mpr hw])).mono fun _ h => h.le
  have hB : ∀ᶠ z in 𝓝 w, ‖z‖ ≤ ‖w‖+1 := (continuous_norm.continuousAt.eventually_lt_const
    (show ‖w‖ < ‖w‖+1 by linarith)).mono fun _ h => h.le
  have hB₁ {z : ℂ} (hz : ‖z‖ ≤ ‖w‖+1) : ‖z‖+2*Real.sqrt h ≤ B := by
    dsimp [B]; linarith [Real.sqrt_nonneg d]
  have hB₂ {z : ℂ} (hz : ‖z‖ ≤ ‖w‖+1) : ‖z‖+2*Real.sqrt d ≤ B := by
    dsimp [B]; linarith [Real.sqrt_nonneg h]
  have he := semicircle_test_eq hd hδ w (by dsimp [δ]; linarith [abs_nonneg w.im])
    (hB₂ (by linarith))
  have htrue : Tendsto (fun q : ℕ × ℂ => s*semicirclePotential d hd q.2) l
      (𝓝 (s*semicirclePotential d hd w)) := by
    have h := (clippedLog_joint_tendsto (μ := μ) tendsto_const_nhds
      (tendsto_snd : Tendsto Prod.snd l (𝓝 w)) hδ B).const_mul s
    rw [he] at h
    apply h.congr'
    filter_upwards [tendsto_snd.eventually hi, tendsto_snd.eventually hB] with q hq hq'
    rw [semicircle_test_eq hd hδ _ hq (hB₂ hq')]
  have hpol : Tendsto (fun q : ℕ × ℂ => Real.log ‖hermiteValue q.1 h (j q.1) q.2‖ / q.1) l
      (𝓝 (s*semicirclePotential d hd w)) := by
    have h := (hj.comp tendsto_fst).mul (clippedLog_joint_tendsto (hu.comp tendsto_fst)
      (tendsto_snd : Tendsto Prod.snd l (𝓝 w)) hδ B)
    rw [he] at h
    apply h.congr'
    filter_upwards [tendsto_fst.eventually hle, tendsto_fst.eventually hj₀,
      tendsto_snd.eventually hi,tendsto_snd.eventually hB] with q hq hk hd' hb'
    exact (hermiteLog_eq_test hq hk hh.le hδ hd' (hB₁ hb')).symm
  exact (htrue.prodMk_nhds hpol).mono_right (nhds_le_uniformity _)


/-- The zero-fraction endpoint allows an unbounded, sublinear sequence of powers. -/
theorem hermiteLog_zero_locally_uniform {j : ℕ → ℕ} {h : ℝ} (hh : 0 ≤ h)
    (hle : ∀ᶠ n in atTop, j n ≤ n)
    (hj : Tendsto (fun n => (j n:ℝ)/n) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun n z => Real.log ‖hermiteValue n h (j n) z‖ / n)
      (fun _ => 0) atTop {z | z.im ≠ 0} := by
  have ho : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro w hw
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 w
  let δ := |w.im|/2
  have hd : 0 < δ := half_pos (abs_pos.mpr hw)
  let B := ‖w‖+1+2*Real.sqrt h
  let C := δ⁻¹+‖clippedLog hd B w‖
  have hi : ∀ᶠ z in 𝓝 w, δ ≤ |z.im| :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_const_lt
      (by dsimp [δ]; linarith [abs_pos.mpr hw])).mono fun _ h => h.le
  have hb : ∀ᶠ z in 𝓝 w, ‖z-w‖ < 1 := by
    rw [Filter.eventually_iff]
    simpa only [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds w (by norm_num : (0:ℝ) < 1)
  have hlim : Tendsto (fun q : ℕ × ℂ => Real.log ‖hermiteValue q.1 h (j q.1) q.2‖/q.1)
      l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by simpa using (hj.comp tendsto_fst).mul_const C)
    filter_upwards [tendsto_fst.eventually hle, tendsto_snd.eventually hi,
      tendsto_snd.eventually hb] with q hq hq' hb'
    rcases Nat.eq_zero_or_pos (j q.1) with hz|hp
    · simp [hz]
    have hB : ‖q.2‖+2*Real.sqrt h ≤ B := by
      dsimp [B]
      linarith [norm_sub_norm_le q.2 w]
    rw [hermiteLog_eq_test hq hp hh hd hq' hB, norm_mul, Real.norm_eq_abs (_/_),
      abs_of_nonneg (by positivity : 0 ≤ (j q.1:ℝ)/q.1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm : (hermiteLaw q.1 h (j q.1) : Measure ℂ).real univ = 1 := by
      change ((hermiteLaw q.1 h (j q.1)).mass : ℝ) = 1
      simp [hermiteLaw, zeroMeasure_mass, heat_natDegree_preserved, hp.ne']
    have ht (b : ℂ) : ‖clippedLog hd B q.2 b‖ ≤ C := by
      have h₁ := norm_add_le (clippedLog hd B q.2 b-clippedLog hd B w b) (clippedLog hd B w b)
      rw [sub_add_cancel] at h₁
      calc
        _ ≤ _ := h₁
        _ ≤ δ⁻¹*‖q.2-w‖ + ‖clippedLog hd B w‖ :=
          add_le_add (clippedLog_target_bound hd B _ _ _) ((clippedLog hd B w).norm_coe_le_norm b)
        _ ≤ C := by
          dsimp [C]
          linarith [mul_le_mul_of_nonneg_left hb'.le (inv_nonneg.mpr hd.le)]
    simpa only [hm,mul_one] using norm_integral_le_of_norm_le_const
      (μ := (hermiteLaw q.1 h (j q.1) : Measure ℂ)) (.of_forall ht)
  exact ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds hlim).mono_right (nhds_le_uniformity _)

end ZeroEvolution

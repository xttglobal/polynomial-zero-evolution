/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactNoncollapse

noncomputable section
open Filter MeasureTheory Set Real Polynomial Metric
open scoped Topology
namespace ZeroEvolution

/-- Extract the three Taylor pieces after a degree subsequence has
already been chosen for the derivative measure and its normalization. -/
theorem taylor_contact_on_subsequence {d : ℕ → ℕ} {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hp : ∀ i, P i ≠ 0) (hdeg : ∀ i, (P i).natDegree ≤ d i) (hd : Tendsto d atTop atTop)
    (hμ : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ)) (k : ℕ → ℕ) (w : ℂ) :
    ∃ (φ : ℕ → ℕ) (L T H : ℂ → ℝ), StrictMono φ ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorLow (P (φ i)) w (k (φ i))) L ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorTail (P (φ i)) w (k (φ i))) T ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))) H ∧
      ∀ᵐ x : ℂ, max (L x) (H x) = max (L x) (exp (normalizedPotential μ (x+w))) ∧
        max (L x) (H x) = max (H x) (exp (normalizedPotential μ (x+w))) := by
  obtain ⟨α,hα,hI⟩ := weak_input_modulus_ae hp hμ
  obtain ⟨β,L,T,H,hβ,hL,hT,hH⟩ := joint_taylor_modulus_limits (P := P ∘ α) (d := d ∘ α)
    (fun i => hp _) (fun i => hdeg _) ((hd.comp hα.tendsto_atTop).eventually_gt_atTop 0) (k ∘ α) w
  let φ := α ∘ β
  have hφ : StrictMono φ := hα.comp hβ
  refine ⟨φ,L,T,H,hφ,hL,hT,hH,?_⟩
  have htran := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving.tendsto_ae.eventually hI
  filter_upwards [htran,hL.2,hH.2] with x hx hl hh
  have hi : Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (P (φ i)) (x+w)) atTop
      (𝓝 (exp (normalizedPotential μ (x+w)))) := hx.comp hβ.tendsto_atTop
  let ev (Q : ℕ → ℂ[X]) (y : ℂ) (i : ℕ) : ℂ := (Q i).eval y / (radialMahler (P (φ i)) 1 : ℂ)
  have he (Q : ℕ → ℂ[X]) (y : ℂ) (i : ℕ) :
      ‖ev Q y i‖ ^ ((d (φ i) : ℝ)⁻¹) = normalizedModulus (d (φ i)) (P (φ i)) (Q i) y := by
    simp only [ev,normalizedModulus,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (radialMahler_pos (hp _) zero_lt_one).le]
  let lo := fun i => taylorLow (P (φ i)) w (k (φ i))
  let hiP := fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))
  have hpow : Tendsto (fun i => (d (φ i) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (hd.comp hφ.tendsto_atTop))
  apply split_contact_maxima (a := ev lo x) (b := ev hiP x) (c := ev (P ∘ φ) (x+w))
    hpow (Eventually.of_forall fun _ => by positivity)
  · exact hl.congr (fun i => (he lo x i).symm)
  · exact hh.congr (fun i => (he hiP x i).symm)
  · exact hi.congr (fun i => (he (P ∘ φ) (x+w) i).symm)
  · filter_upwards with i
    unfold ev
    rw [← add_div]
    congr 1
    simpa only [Function.comp_apply,lo,hiP,eval_mul,eval_pow,eval_X,add_sub_cancel_right]
      using taylor_split (P (φ i)) w (x+w) (k (φ i))

/-- The translated input height converges on each disk. The translated disk
lies inside a fixed larger disk in the original coordinates. -/
theorem translated_taylor_input_local_L1 {d : ℕ → ℕ} {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hp : ∀ i, P i ≠ 0) (hμ : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ)) (w : ℂ) {c : ℝ}
    (hc : ∀ᵐ z : ℂ, normalizedPotential (translatedMeasure μ (-w)) z = normalizedPotential μ (z+w)+c)
    (R : ℝ) (hr : 0 ≤ R) :
    Tendsto (fun i => ∫ z in closedBall (0:ℂ) R,
      |inputNormalizedLog (d i) (P i) (taylor w (P i)) z -
        (normalizedPotential (translatedMeasure μ (-w)) z + (-c))|) atTop (𝓝 0) := by
  let S := closedBall (0:ℂ) R
  let D := closedBall (0:ℂ) (R+‖w‖)
  let f (i : ℕ) (z : ℂ) := |normalizedPotential (zeroMeasure (d i) (P i)) z-normalizedPotential μ z|
  have hlim := normalized_potential_local_L1 hμ (add_nonneg hr (norm_nonneg w))
  apply squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _) _ hlim
  intro i
  have he := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving.ae
    (inputNormalizedLog_eq_ae (d i) (P i) (hp i))
  calc
    _ = ∫ z in S, f i (z+w) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hc,ae_restrict_of_ae he] with z hz hz'
      change inputNormalizedLog (d i) (P i) (P i) (z+w) = _ at hz'
      simp only [logOffset,sub_self,zero_div,add_zero] at hz'
      rw [hz,add_neg_cancel_right]
      simpa only [f,inputNormalizedLog,taylor_eval] using congrArg (fun a : ℝ => |a-normalizedPotential μ (z+w)|) hz'
    _ = ∫ z in (·+w) '' S, f i z :=
      ((measurePreserving_add_right (volume : Measure ℂ) w).setIntegral_image_emb
        (Homeomorph.addRight w).measurableEmbedding (f i) S).symm
    _ ≤ ∫ z in D, f i z := by
      apply setIntegral_mono_set ((normalizedPotential_integrableOn _ _).sub (normalizedPotential_integrableOn _ _)).abs
        (.of_forall fun _ => abs_nonneg _)
      apply Filter.Eventually.of_forall
      rintro _ ⟨z,hz,rfl⟩
      apply mem_closedBall_zero_iff.mpr
      exact (norm_add_le z w).trans (add_le_add (mem_closedBall_zero_iff.mp hz) le_rfl)

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessAELimits
import ZeroEvolution.CanonicalPotential
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

noncomputable section
open Filter MeasureTheory Set Metric Polynomial Real
open scoped Topology ENNReal
namespace ZeroEvolution

theorem normalizedModulus_continuous (N : ℕ) (P Q : ℂ[X]) : Continuous (normalizedModulus N P Q) :=
  (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ)⁻¹)).comp
    (Q.continuous.norm.div_const _)

/-- A positive truncation of the empirical root potential bounds polynomial
values at every point of the plane, including their zeros. -/
theorem normalizedModulus_le_regularized (N : ℕ) {P Q : ℂ[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (m : ℕ) (z : ℂ) :
    normalizedModulus N P Q z ≤ exp (logOffset N P Q + regularizedPotential (zeroMeasure N Q) ((1/2:ℝ)^m) z) := by
  let μ := zeroMeasure N Q
  let r := (1/2:ℝ)^m
  have ha : ∀ᵐ x : ℂ, normalizedModulus N P Q x ≤ exp (logOffset N P Q + regularizedPotential μ r x) := by
    filter_upwards [normalizedModulus_ae N hp hq, inputNormalizedLog_eq_ae N P hq, canonicalPotential_ae μ]
      with x he hlog hrep
    have hu : canonicalPotential μ x ≤ (regularizedPotential μ r x : EReal) :=
      iInf_le (fun j : ℕ => (regularizedPotential μ ((1/2:ℝ)^j) x : EReal)) m
    rw [hrep] at hu
    rw [he,hlog,add_comm]
    exact exp_le_exp.mpr (add_le_add le_rfl (EReal.coe_le_coe_iff.mp hu))
  have hclosed : IsClosed {x : ℂ | normalizedModulus N P Q x ≤ exp (logOffset N P Q + regularizedPotential μ r x)} :=
    isClosed_le (normalizedModulus_continuous N P Q)
      (continuous_exp.comp (continuous_const.add
        (regularizedPotential_continuous μ (δ := r) (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)))))
  have hz := Measure.dense_of_ae ha z
  rw [hclosed.closure_eq] at hz
  exact hz

private theorem regularized_move_le (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (x y : ℂ) : regularizedPotential μ r x ≤ regularizedPotential μ r y +
      (μ.mass : ℝ) * log (1+‖x-y‖/r) := by
  let C := 1+‖x-y‖/r
  have hC : 1 ≤ C := by dsimp [C]; linarith [div_nonneg (norm_nonneg (x-y)) hr.le]
  have hi (w : ℂ) : Integrable (truncatedLogKernel r w) (μ : Measure ℂ) :=
    (integrable_const (log ((1+‖w‖)/r))).mono'
      (((continuous_truncatedLogKernel hr).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel hr hr' le_rfl))
  have h : ∀ b, truncatedLogKernel r x b ≤ truncatedLogKernel r y b + log C := by
    intro b
    let A := max r ‖y-b‖
    have hA : r ≤ A := le_max_left _ _
    have hh : max r ‖x-b‖ ≤ A*C := by
      apply max_le
      · exact hA.trans (le_mul_of_one_le_right (hr.le.trans hA) hC)
      · calc
          ‖x-b‖ ≤ ‖y-b‖ + ‖x-y‖ := by
            simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub x y b
          _ ≤ A + r*(‖x-y‖/r) := by rw [mul_div_cancel₀ _ hr.ne']; exact add_le_add (le_max_right _ _) le_rfl
          _ ≤ A*C := by
            dsimp [C]
            rw [mul_add, mul_one]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (by positivity))
    have hl := log_le_log (lt_max_of_lt_left hr) hh
    rw [log_mul (hr.trans_le hA).ne' (zero_lt_one.trans_le hC).ne'] at hl
    unfold truncatedLogKernel
    dsimp [A] at hl
    linarith
  have hI := integral_mono (hi x) ((hi y).add (integrable_const (log C))) h
  simpa only [Pi.add_apply,regularizedPotential,integral_add (hi y) (integrable_const (log C)), integral_const,
    smul_eq_mul, FiniteMeasure.measureReal_eq_coe_coeFn,FiniteMeasure.mass,C] using hI

/-- Joint Hartogs upper bound for moving evaluation points. Estimated in the
extended nonnegative reals, it gives a limit of zero at every minus-infinite pole. -/
theorem polynomial_hartogs_limsup_of_truncations {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c M : ℝ}
    {η : FiniteMeasure ℂ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hmass : Tendsto (fun n => ((zeroMeasure (d n) (Q n)).mass : ℝ)) atTop (𝓝 M))
    (hscalar : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    (hpot : ∀ m z, Tendsto (fun n => regularizedPotential (zeroMeasure (d n) (Q n)) ((1/2:ℝ)^m) z)
      atTop (𝓝 (regularizedPotential η ((1/2:ℝ)^m) z)))
    {x : ℕ → ℂ} {z : ℂ} (hx : Tendsto x atTop (𝓝 z)) :
    limsup (fun n => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) (x n))) atTop ≤
      EReal.exp (canonicalPotential η z + (c : EReal)) := by
  let r (m : ℕ) := (1/2:ℝ)^m
  have hr (m : ℕ) : 0 < r m := pow_pos (by norm_num) _
  have hr' (m : ℕ) : r m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let a (m : ℕ) := regularizedPotential η (r m) z
  have hanti : Antitone (fun m => (a m : EReal)) :=
    fun i j hij => EReal.coe_le_coe (regularizedPotential_mono η (hr j)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (hr' i) z)
  have hcap : Tendsto (fun m => (a m : EReal)) atTop (𝓝 (canonicalPotential η z)) :=
    tendsto_atTop_iInf hanti
  have hc : Tendsto (fun m => (a m : EReal) + (c : EReal)) atTop (𝓝 (canonicalPotential η z + (c : EReal))) :=
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).tendsto.comp
      (hcap.prodMk_nhds tendsto_const_nhds)
  apply ge_of_tendsto ((ENNReal.continuous_exp.tendsto _).comp hc)
  filter_upwards with m
  let ν := fun n => zeroMeasure (d n) (Q n)
  have hD : Tendsto (fun n => 1+‖x n-z‖/r m) atTop (𝓝 1) := by
    simpa using (((hx.sub_const z).norm.div_const (r m)).const_add 1)
  have hE : Tendsto (fun n => ((ν n).mass : ℝ)*log (1+‖x n-z‖/r m)) atTop (𝓝 0) := by
    change Tendsto (fun n => ((ν n).mass : ℝ)) _ _ at hmass
    simpa only [Function.comp_def,Real.log_one,mul_zero] using
      hmass.mul ((continuousAt_log one_ne_zero).tendsto.comp hD)
  have hB := hscalar.add ((hpot m z).add hE)
  simp only [add_zero] at hB
  have htop := (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_exp.tendsto _).comp hB)
  change _ ≤ EReal.exp ((a m : EReal) + c)
  rw [← EReal.coe_add,EReal.exp_coe,add_comm (a m) c,← htop.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards with n
  exact ENNReal.ofReal_le_ofReal ((normalizedModulus_le_regularized _ (hp n) (hq n) m (x n)).trans
    (exp_le_exp.mpr (add_le_add le_rfl (regularized_move_le (ν n) (hr m) (hr' m) (x n) z))))

theorem polynomial_hartogs_limsup {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {σ : FiniteMeasure PoleSphere}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hs : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {x : ℕ → ℂ} {z : ℂ} (hx : Tendsto x atTop (𝓝 z)) :
    limsup (fun n => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) (x n))) atTop ≤
      EReal.exp (canonicalPotential (finitePoles σ) z + (c : EReal)) :=
  polynomial_hartogs_limsup_of_truncations hp hq (by simpa using NNReal.tendsto_coe.mpr hs.mass)
    hc (fun _ z => sphere_truncated_limit hs (pow_pos (by norm_num) _) z) hx

theorem polynomial_hartogs_limsup_weak {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {η : FiniteMeasure ℂ}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hs : Tendsto (fun n => zeroMeasure (d n) (Q n)) atTop (𝓝 η))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {x : ℕ → ℂ} {z : ℂ} (hx : Tendsto x atTop (𝓝 z)) :
    limsup (fun n => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) (x n))) atTop ≤
      EReal.exp (canonicalPotential η z + (c : EReal)) :=
  polynomial_hartogs_limsup_of_truncations hp hq (NNReal.tendsto_coe.mpr hs.mass) hc
    (fun _ z => truncated_potential_weak_limit (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)) hs z) hx

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CharacteristicPotential
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

noncomputable section
open Filter Complex
open scoped Topology NNReal
namespace ZeroEvolution

def inputLabel (m : ℂ → ℂ) (τ : ℂ) := Function.invFun (characteristic m τ)

private theorem label_eq {L : ℝ≥0} {m : ℂ → ℂ} (hm : LipschitzWith L m) {τ : ℂ}
    (hτ : ‖τ‖*L < 1) (w : ℂ) : characteristic m τ (inputLabel m τ w) = w :=
  Function.rightInverse_invFun (characteristic_bijective hm hτ).surjective w

/-- The short-time potential given by characteristics, in the ordinary-log convention. -/
def characteristicPotential (U : ℂ → ℝ) (m : ℂ → ℂ) (τ w : ℂ) :=
  let p := inputLabel m τ w
  U p - (τ * m p ^ 2).re / 2

theorem characteristicPotential_at {L : ℝ≥0} {m : ℂ → ℂ} (hm : LipschitzWith L m)
    (U : ℂ → ℝ) {τ : ℂ} (hτ : ‖τ‖*L < 1) (p : ℂ) :
    characteristicPotential U m τ (characteristic m τ p) = U p - (τ * m p^2).re/2 := by
  simp only [characteristicPotential, inputLabel,
    Function.leftInverse_invFun (characteristic_bijective hm hτ).injective p]

theorem label_displacement {L : ℝ≥0} {m : ℂ → ℂ} (hm : LipschitzWith L m)
    (s τ q p : ℂ) :
    (1 - ‖s‖*L)*‖q-p‖ ≤ ‖characteristic m s q - characteristic m τ p‖ + ‖s-τ‖*‖m p‖ := by
  have h := (characteristic_dist hm s q p).1
  rw [dist_eq_norm, dist_eq_norm] at h
  refine h.trans ((norm_sub_le_norm_sub_add_norm_sub _ (characteristic m τ p) _).trans_eq ?_)
  congr 1
  rw [← norm_mul]
  congr 1
  unfold characteristic
  ring

private theorem characteristic_error {L : ℝ≥0} {m : ℂ → ℂ} {U : ℂ → ℝ}
    (hm : LipschitzWith L m) (hU : ∀ p, HasFDerivAt U (realDifferential (m p)) p)
    (s τ q p : ℂ) :
    |(U q - (s*m q^2).re/2) - (U p - (τ*m p^2).re/2) -
      ((m p)^2/2*(s-τ) + m p * (characteristic m s q - characteristic m τ p)).re| ≤
      (L + ‖s‖*L^2)/2 * ‖q-p‖^2 := by
  have e : (m p)^2/2*(s-τ) + m p*(characteristic m s q-characteristic m τ p) =
      m p*(q-p) - s*m q^2/2 + τ*m p^2/2 + s*(m q-m p)^2/2 := by
    unfold characteristic
    ring
  rw [e]
  simp only [add_re, sub_re, div_ofNat_re]
  have h := potential_remainder hm hU p (q-p)
  rw [add_sub_cancel] at h
  have hb : |(s*(m q-m p)^2).re| ≤ ‖s‖ * (L*‖q-p‖)^2 := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    gcongr
    simpa [dist_eq_norm] using hm.dist_le_mul q p
  calc
    _ = |(U q - U p - (m p*(q-p)).re) - (s*(m q-m p)^2).re/2| := by congr 1; ring
    _ ≤ L * ‖q-p‖^2 / 2 + ‖s‖ * (L*‖q-p‖)^2 / 2 := (abs_sub ..).trans (add_le_add h (by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right hb (by norm_num)))
    _ = _ := by ring

def characteristicDifferential (b : ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (realDifferential (b^2/2)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
  (realDifferential b).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

@[simp] theorem characteristicDifferential_apply (b : ℂ) (x : ℂ × ℂ) :
    characteristicDifferential b x = (b^2/2*x.1 + b*x.2).re := rfl

/-- Joint time and space derivative of the characteristic potential, allowing merely
Lipschitz Cauchy gradient. This is the differential calculation behind the PDE in §5. -/
theorem characteristic_derivative {L : ℝ≥0} {m : ℂ → ℂ} {U : ℂ → ℝ}
    (hm : LipschitzWith L m) (hU : ∀ p, HasFDerivAt U (realDifferential (m p)) p)
    (x : ℂ × ℂ) (ht : ‖x.1‖ * L < 1) :
    HasFDerivAt (fun y : ℂ × ℂ => characteristicPotential U m y.1 y.2)
      (characteristicDifferential (m (inputLabel m x.1 x.2))) x := by
  let p := inputLabel m x.1 x.2
  let a := (1 - ‖x.1‖*L)/2
  let K := (1+‖m p‖)/a
  let C := ((L : ℝ)+(‖x.1‖+1)*L^2)/2 * K^2
  have ha : 0 < a := half_pos (sub_pos.mpr ht)
  have hK : 0 < K := div_pos (by positivity) ha
  have hsmall : ∀ᶠ y : ℂ × ℂ in 𝓝 x, a < 1-‖y.1‖*L :=
    (show Continuous (fun y : ℂ × ℂ => 1-‖y.1‖*(L:ℝ)) by fun_prop).tendsto x |>.eventually (lt_mem_nhds (by dsimp [a]; linarith))
  have hclose : ∀ᶠ y : ℂ × ℂ in 𝓝 x, ‖y.1‖ < ‖x.1‖+1 :=
    (continuous_fst.norm.tendsto x).eventually_lt_const (by linarith)
  have bound : ∀ᶠ y : ℂ × ℂ in 𝓝 x,
      ‖characteristicPotential U m y.1 y.2 - characteristicPotential U m x.1 x.2 -
        characteristicDifferential (m p) (y-x)‖ ≤ C*‖y-x‖^2 := by
    filter_upwards [hsmall, hclose] with y hy hy'
    let q := inputLabel m y.1 y.2
    have hty : ‖y.1‖*L < 1 := by linarith
    have hq : ‖q-p‖ ≤ K * ‖y-x‖ := by
      have h := label_displacement hm y.1 x.1 q p
      rw [label_eq hm hty, label_eq hm ht] at h
      have h₁ := norm_fst_le (y-x)
      have h₂ := norm_snd_le (y-x)
      change ‖y.1-x.1‖ ≤ _ at h₁
      change ‖y.2-x.2‖ ≤ _ at h₂
      rw [show K * ‖y-x‖ = ((1+‖m p‖) * ‖y-x‖)/a by unfold K; ring, le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_right hy.le (norm_nonneg (q-p)),
        mul_le_mul_of_nonneg_right h₁ (norm_nonneg (m p))]
    have he := characteristic_error hm hU y.1 x.1 q p
    rw [label_eq hm hty, label_eq hm ht] at he
    refine he.trans ?_
    unfold C
    calc
      _ ≤ ((L : ℝ) + (‖x.1‖+1)*L^2)/2 * (K*‖y-x‖)^2 := by gcongr
      _ = _ := by ring
  rw [hasFDerivAt_iff_tendsto]
  have hlim : Tendsto (fun y : ℂ × ℂ => C*‖y-x‖) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y : ℂ × ℂ => C*‖y-x‖) by fun_prop).tendsto x
  apply squeeze_zero' _ _ hlim
  · exact .of_forall fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards [bound] with y hy
    by_cases h : y = x
    · simp [h]
    · rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
      simpa [sq, mul_comm, mul_left_comm, mul_assoc] using hy

/-- The Wirtinger derivative in a coordinate of the joint real differential. -/
def wirtingerComponent (D : (ℂ × ℂ) →L[ℝ] ℝ) (u v : ℂ × ℂ) : ℂ :=
  ((D u : ℂ) - I * D v)/2

/-- The Hamilton–Jacobi equation for the characteristic solution in the
squared-modulus convention S = 2V. -/
theorem characteristic_pde {L : ℝ≥0} {m : ℂ → ℂ} {U : ℂ → ℝ}
    (hm : LipschitzWith L m) (hU : ∀ p, HasFDerivAt U (realDifferential (m p)) p)
    (x : ℂ × ℂ) (ht : ‖x.1‖ * L < 1) :
    let S := fun y : ℂ × ℂ => 2 * characteristicPotential U m y.1 y.2
    let D := fderiv ℝ S x
    wirtingerComponent D (1,0) (I,0) = (wirtingerComponent D (0,1) (0,I))^2/2 := by
  let b := m (inputLabel m x.1 x.2)
  have hd := (characteristic_derivative hm hU x ht).const_smul (2 : ℝ)
  have he : fderiv ℝ (fun y : ℂ × ℂ => 2 * characteristicPotential U m y.1 y.2) x =
      (2:ℝ) • characteristicDifferential (m (inputLabel m x.1 x.2)) := hd.fderiv
  dsimp only
  rw [he]
  simp only [wirtingerComponent, ContinuousLinearMap.smul_apply, characteristicDifferential_apply,
    smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sq, Complex.div_ofNat_re,
    Complex.div_ofNat_im] <;> ring

/-- The transported complex gradient is globally Lipschitz on each short-time slice. -/
theorem characteristic_gradient_lipschitz {L : ℝ≥0} {m : ℂ → ℂ}
    (hm : LipschitzWith L m) {τ : ℂ} (ht : ‖τ‖*L < 1) :
    LipschitzWith (L / (1-‖τ‖₊*L)) (fun w => m (inputLabel m τ w)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have h := (characteristic_dist hm τ (inputLabel m τ z) (inputLabel m τ w)).1
  rw [label_eq hm ht, label_eq hm ht] at h
  have hτ : ‖τ‖₊*L ≤ 1 := by exact_mod_cast ht.le
  rw [NNReal.coe_div, NNReal.coe_sub hτ, NNReal.coe_one, NNReal.coe_mul, coe_nnnorm,
    div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr ht)]
  nlinarith [mul_le_mul_of_nonneg_left h L.coe_nonneg,
    mul_le_mul_of_nonneg_right (hm.dist_le_mul (inputLabel m τ z) (inputLabel m τ w))
      (sub_pos.mpr ht).le]

end ZeroEvolution

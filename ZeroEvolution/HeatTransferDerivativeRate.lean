/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.HeatTransferRates
import ZeroEvolution.HeatTransferInput
import ZeroEvolution.TightnessRadial

noncomputable section
open Filter Real Set Metric Polynomial
open scoped Topology
namespace ZeroEvolution

theorem augmented_radialMahler (A : ℂ) (m : ℕ) (P : ℂ[X]) :
    radialMahler (augmented A m P) 1 = (max 1 ‖A‖)^(2*m)*radialMahler P 1 := by
  have h (k : ℕ) : ((X-C A)^k).mahlerMeasure = (max 1 ‖A‖)^k := by
    induction k with
    | zero => simp [mahlerMeasure_one]
    | succ k ih => rw [pow_succ,mahlerMeasure_mul,ih,mahlerMeasure_X_sub_C,pow_succ]
  simp [radialMahler,augmented,mahlerMeasure_mul,h]

private theorem binomial_growth_with_weight {d m : ℕ → ℕ} (hd : Tendsto d atTop atTop) {q : ℝ}
    (hq : 0 < q) (hm : Tendsto (fun i => (m i:ℝ)/d i) atTop (𝓝 q))
    {C L a b : ℝ} (H : a+q*Real.log 4+q*L < 2*q*C+(1+2*q)*b) :
    ∀ᶠ i in atTop, (d i:ℝ)*a+Real.log ((m i).centralBinom : ℝ)+(m i:ℝ)*L ≤
      (2*(m i:ℝ))*C+((d i:ℝ)+2*(m i:ℝ))*b := by
  have mt : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have hn := hm.pos_mul_atTop hq ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
    apply hn.congr'
    filter_upwards [hd.eventually_gt_atTop 0] with i hi
    exact div_mul_cancel₀ _ (by exact_mod_cast hi.ne')
  have norm := centralBinom_log_rate (q := 1) (m := id) zero_lt_one (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne'])
  have hn := ((norm.comp mt).mul hm)
  simp only [one_mul] at hn
  have h₁ := ((tendsto_const_nhds (x := a)).add hn).add (hm.mul_const L)
  have h₂ := ((hm.const_mul 2).mul_const C).add (((hm.const_mul 2).const_add 1).mul_const b)
  have he := h₁.eventually_lt h₂ (by linarith)
  filter_upwards [he,mt.eventually_gt_atTop 0,hd.eventually_gt_atTop 0] with i hi hm₀ hd₀
  dsimp only [id_eq,Function.comp_apply] at hi
  have hm' : (m i:ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hd' : 0 < (d i:ℝ) := by exact_mod_cast hd₀
  rw [show Real.log ((m i).centralBinom:ℝ)/(m i:ℝ)*((m i:ℝ)/d i) =
    Real.log ((m i).centralBinom:ℝ)/d i by field_simp] at hi
  have H := mul_lt_mul_of_pos_right hi hd'
  have hleft : (a+Real.log ((m i).centralBinom:ℝ)/d i+((m i:ℝ)/d i)*L)*(d i:ℝ) =
      (d i:ℝ)*a+Real.log ((m i).centralBinom:ℝ)+(m i:ℝ)*L := by field_simp
  have hright : (2*((m i:ℝ)/d i)*C+(1+2*((m i:ℝ)/d i))*b)*(d i:ℝ) =
      (2*(m i:ℝ))*C+((d i:ℝ)+2*(m i:ℝ))*b := by field_simp
  rw [hleft,hright] at H
  exact H.le

/-- Transport a local rate for the normalized distant derivative to the
ordinary derivative in its original degree and Mahler normalization. -/
theorem distant_rate_to_augmented_derivative {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0) {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (w : ℂ) {h D a b : ℝ} (hh : 0 < h) (hD : 0 < D)
    (hs : LocalExponentialRate d (fun i => radialMahler (P (d i)) 1)
      (fun i => distantSequence h D w P (d i)) w a)
    (hb : let q := D^2/(2*h); let A := w+(D:ℂ); let x := w+(D:ℂ)/2
      a+q*Real.log 4+q*Real.log ‖x-A‖ < 2*q*Real.log (max 1 ‖A‖)+(1+2*q)*b) :
    let q : ℝ := D^2/(2*h); let m := fun i => ⌊q*(d i:ℝ)⌋₊
    let A := w+(D:ℂ); let x := w+(D:ℂ)/2
    let Q := fun i => augmented A (m i) (P (d i))
    LocalExponentialRate (fun i => d i+2*m i) (fun i => radialMahler (Q i) 1)
      (fun i z => (macDerivative (m i) (Q i)).eval z) x b := by
  dsimp only at hb ⊢
  let q := D^2/(2*h)
  let A : ℂ := w+D
  let x : ℂ := w+D/2
  let m (i : ℕ) := ⌊q*(d i)⌋₊
  let C := Real.log (max 1 ‖A‖)
  have hq : 0 < q := by dsimp [q];positivity
  have hne : x ≠ A := by
    intro hax
    have he : (D:ℂ)/2 = D := add_left_cancel hax
    have he' := congrArg Complex.re he
    simp at he';linarith
  have hnorm := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨L,hL,hL'⟩ := exists_between (show Real.log ‖x-A‖ <
      (2*q*C+(1+2*q)*b-a-q*Real.log 4)/q by rw [lt_div_iff₀ hq];change _ < _ at hb;dsimp [C,q,A,x]; linarith)
  have hm : Tendsto (fun i => (m i:ℝ)/d i) atTop (𝓝 q) :=
    (tendsto_nat_floor_mul_div_atTop hq.le).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
  have hlarge := binomial_growth_with_weight hd hq hm (C := C) (L := L) (a := a) (b := b)
    (by rw [lt_div_iff₀ hq] at hL';linarith)
  obtain ⟨r,hr,hbound⟩ := hs
  have hloc : ∀ᶠ z : ℂ in 𝓝 x, z ≠ A ∧ Real.log ‖z-A‖ < L := by
    apply Filter.Eventually.and (show ∀ᶠ z : ℂ in 𝓝 x, z ≠ A from isOpen_ne.mem_nhds hne)
    exact ((continuous_id.sub continuous_const).norm.continuousAt.log hnorm.ne').tendsto.eventually_lt_const hL
  obtain ⟨ρ,hρ,hlocal⟩ := nhds_basis_closedBall.eventually_iff.mp hloc
  refine ⟨min ρ (r/2),lt_min hρ (half_pos hr),?_⟩
  filter_upwards [hlarge,hbound] with i hi hi'
  intro z hz
  let v := 2*z-A
  have hv : v ∈ closedBall w r := by
    have hvw : v-w=2*(z-x) := by dsimp [v,x,A];ring
    have hz' : ‖z-x‖ ≤ r/2 := by simpa [mem_closedBall,dist_eq_norm] using closedBall_subset_closedBall (min_le_right ..) hz
    simp only [mem_closedBall,dist_eq_norm,hvw,norm_mul,Complex.norm_two];linarith
  have h₁ := hi' v hv
  let Q := augmented A (m i) (P (d i))
  have haux : distantSequence h D w P (d i) v =
      (macDerivative (m i) Q).eval z / ((m i).centralBinom*(z-A)^(m i)) := by
    have em : D^2*(d i)/(2*h)=q*d i := by dsimp [q];ring
    rw [distantSequence,em,show w+((D:ℂ)+(v-w))/2=z by dsimp [v,A];ring,
      show ((v-w)-(D:ℂ))/2=z-A by dsimp [v,A];ring,auxiliaryDerivative,sub_sub_cancel]
    rfl
  have hl := hlocal (closedBall_subset_closedBall (min_le_left ..) hz)
  have hnz := norm_pos_iff.mpr (sub_ne_zero.mpr hl.1)
  have hc : 0 < ((m i).centralBinom:ℝ) := by exact_mod_cast (m i).centralBinom_pos
  rw [haux,norm_div,norm_mul,norm_pow,Complex.norm_natCast,div_le_iff₀ (mul_pos hc (pow_pos hnz _))] at h₁
  apply h₁.trans
  rw [augmented_radialMahler]
  have hrw : (max 1 ‖A‖)^(2*m i) = Real.exp ((2*(m i:ℝ))*C) := by
    rw [← Real.exp_log (pow_pos (lt_max_of_lt_left zero_lt_one) (2*m i)),Real.log_pow];push_cast;rfl
  have hzw : ‖z-A‖^(m i) = Real.exp ((m i:ℝ)*Real.log ‖z-A‖) := by rw [← Real.log_pow,Real.exp_log (pow_pos hnz _)]
  rw [hrw,hzw,← Real.exp_log hc]
  push_cast
  calc _ = radialMahler (P (d i)) 1*Real.exp ((d i:ℝ)*a+Real.log ((m i).centralBinom:ℝ)+(m i:ℝ)*Real.log ‖z-A‖) := by
          rw [Real.exp_add,Real.exp_add];ring
       _ ≤ radialMahler (P (d i)) 1*Real.exp ((2*(m i:ℝ))*C+((d i:ℝ)+2*(m i:ℝ))*b) := by
          apply mul_le_mul_of_nonneg_left _ (radialMahler_pos (hp _) zero_lt_one).le
          exact Real.exp_le_exp.mpr ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hl.2.le (by positivity))).trans hi)
       _ = _ := by rw [Real.exp_add];ring

end ZeroEvolution

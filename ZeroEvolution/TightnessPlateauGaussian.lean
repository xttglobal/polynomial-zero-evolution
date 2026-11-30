/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessCircleCoefficients
import ZeroEvolution.HeatTransferGaussian
import ZeroEvolution.HeatScaling

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Metric Polynomial Real
open scoped Topology ENNReal
namespace ZeroEvolution

/-- Positive heat time samples real increments. Rotation of the vertical
formula `heat_vertical_gaussian` preserves the full Gaussian normalization. -/
theorem heat_horizontal_gaussian {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (Q : ℂ[X])
    (hd : Q.natDegree ≤ n) (w : ℂ) :
    (heat n h Q).eval w = ∫ y : ℝ, Q.eval (w+y) ∂(gaussianReal 0 (h/n).toNNReal) := by
  have hdegree : (scaleInput Complex.I Q).natDegree ≤ n := by
    apply natDegree_comp_le.trans
    simpa [natDegree_C_mul_X _ (inv_ne_zero Complex.I_ne_zero)] using hd
  have hv := heat_vertical_gaussian hh (scaleInput Complex.I Q) hdegree (Complex.I*w)
  rw [heat_scale, Complex.I_sq, neg_div_neg_eq, div_one] at hv
  simpa [scaleInput,eval_comp,Complex.I_mul_I,← mul_assoc,mul_add,add_comm] using hv

private theorem gaussian_variance_ratio {N : ℕ} (hn : 0 < N) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    gaussianPDFReal 0 (h/N).toNNReal y =
      sqrt N * exp (-((N:ℝ)-1)*y^2/(2*h)) * gaussianPDFReal 0 h.toNNReal y := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hf : sqrt (2*π*(h/N)) = sqrt (2*π*h)/sqrt N := by
    rw [← mul_div_assoc,Real.sqrt_div (by positivity)]
  have hpos : 0 < sqrt (2*π*h) := by positivity
  rw [gaussianPDFReal,gaussianPDFReal,Real.coe_toNNReal _ (div_pos hh hn').le,Real.coe_toNNReal _ hh.le,hf]
  simp only [sub_zero,inv_div]
  rw [show -(y^2)/(2*(h/N)) = -((N:ℝ)-1)*y^2/(2*h) + -(y^2)/(2*h) by field_simp; ring,
    exp_add]
  ring

/-- Finite inverse Gaussian estimate with a single real witness. The cost is
twice the square root of the initial degree, and one Gaussian variance remains
available for integration. -/
theorem inverse_heat_gaussian_witness {N : ℕ} (hn : 0 < N) {h : ℝ} (hh : 0 < h)
    (P : ℂ[X]) (hd : P.natDegree ≤ N) (w : ℂ) (hp : P.eval w ≠ 0) :
    ∃ y : ℝ, ‖P.eval w‖/(2*sqrt N) ≤
      exp (-((N:ℝ)-1)*y^2/(2*h))*‖(heat N (-h) P).eval (w+y)‖ := by
  let Q := heat N (-h) P
  let b := ‖P.eval w‖/(2*sqrt N)
  let g := fun y : ℝ => exp (-((N:ℝ)-1)*y^2/(2*h))
  let γ := gaussianReal 0 h.toNNReal
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hroot := sqrt_pos.mpr hn'
  have hd' : Q.natDegree ≤ N := by simpa [Q,heat_natDegree_preserved] using hd
  have hinv : heat N h Q = P := by simpa [Q] using heat_inverse (-(h:ℂ)) hd
  have he : P.eval w = (sqrt N:ℂ)*(∫ y : ℝ, (g y:ℂ)*Q.eval (w+y) ∂γ) := by
    rw [← hinv,heat_horizontal_gaussian hh.le Q hd' w,integral_gaussianReal_eq_integral_smul ((Real.toNNReal_pos.mpr (div_pos hh hn')).ne'),
      ← integral_const_mul,integral_gaussianReal_eq_integral_smul ((Real.toNNReal_pos.mpr hh).ne')]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [gaussian_variance_ratio hn hh y]
      simp only [g,Complex.real_smul, Complex.ofReal_mul]
      ring
  by_contra! h
  have hle : ‖P.eval w‖ ≤ sqrt N*b := by
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hroot]
    apply mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) hroot.le
    calc
      _ ≤ ∫ _ : ℝ, b ∂γ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const b)
        apply ae_of_all
        intro y
        change ‖(g y:ℂ)*Q.eval (w+y)‖ ≤ b
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact (h y).le
      _ = b := by simp [γ]
  dsimp [b] at hle
  have hv := norm_pos_iff.mpr hp
  field_simp at hle
  nlinarith

theorem inverse_heat_gaussian_log_witness {N : ℕ} (hn : 0 < N) {h : ℝ} (hh : 0 < h)
    (P : ℂ[X]) (hd : P.natDegree ≤ N) (w : ℂ) (hp : P.eval w ≠ 0) :
    ∃ y : ℝ, (heat N (-h) P).eval (w+y) ≠ 0 ∧ inputNormalizedLog N P P w ≤
      inputNormalizedLog N P (heat N (-h) P) (w+y) +
        (log (2*sqrt N) - ((N:ℝ)-1)*y^2/(2*h))/N := by
  obtain ⟨y,hy⟩ := inverse_heat_gaussian_witness hn hh P hd w hp
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have h₂ : 0 < 2*sqrt N := by positivity
  have hl := div_pos (norm_pos_iff.mpr hp) h₂
  have hq := pos_of_mul_pos_right (hl.trans_le hy) (exp_pos _).le
  refine ⟨y,norm_pos_iff.mp hq,?_⟩
  have hh' := log_le_log hl hy
  rw [log_div (norm_pos_iff.mpr hp).ne' h₂.ne',log_mul (exp_pos _).ne' hq.ne',log_exp] at hh'
  unfold inputNormalizedLog
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [neg_mul,neg_div] at hh'
  linarith

private theorem gaussian_log_prefactor :
    Tendsto (fun n : ℕ => log (2*sqrt n)/n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (tendsto_const_div_atTop_nhds_zero_nat (log 2)).add (hlog.div_const 2)
  simp only [zero_div,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_mul (by norm_num) (by positivity),log_sqrt (by positivity)]
  ring

/-- Recover the value zero of the circle potential on disks shrinking to the
origin along any chosen sequence of degrees. -/
theorem Prepares.circle_center_recovery {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ (α : ℕ → ℕ) (w : ℕ → ℂ), Tendsto α atTop atTop ∧ Tendsto w atTop (𝓝 0) ∧
      ∀ i, 2 ≤ φ (α i) ∧ (P (φ (α i))).eval (w i) ≠ 0 ∧
        -(1/((i:ℝ)+1)) ≤ inputNormalizedLog (φ (α i)) (P (φ (α i))) (P (φ (α i))) (w i) := by
  let δ := fun i : ℕ => 1/((i:ℝ)+1)
  have hδ i : 0 < δ i := by dsimp [δ]; positivity
  have hsmall i : δ i ≤ 1 := by dsimp [δ]; exact one_div_le_one_div_of_le zero_lt_one (by linarith [i.cast_nonneg (α := ℝ)]) |>.trans_eq (by simp)
  have hselect (i : ℕ) : ∃ n ≥ i, 2 ≤ φ n ∧ ENNReal.ofReal (exp (-δ i)) <
      compactModulus (φ n) (P (φ n)) (P (φ n)) (closedBall 0 (δ i)) := by
    have ht := (hp.circle_diskModulus_of_radius (hδ i) (hsmall i)).comp hφ
    have he : ENNReal.ofReal (exp (-δ i)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le |>.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (hδ i)))
    exact ((eventually_ge_atTop i).and ((hφ.eventually_ge_atTop 2).and (ht.eventually_const_lt he))).exists
  choose α hα hn hsup using hselect
  have hw (i : ℕ) := compactModulus_attained (φ (α i)) (P (φ (α i))) (P (φ (α i)))
    (isCompact_closedBall (0:ℂ) (δ i)) ⟨0,mem_closedBall_self (hδ i).le⟩
  choose w hball heval using hw
  refine ⟨α,w,tendsto_atTop_mono hα tendsto_id,?_,?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by simpa [δ,mem_closedBall] using hball i)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · intro i
    have hh := hsup i
    rw [heval i,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le] at hh
    let n := φ (α i)
    have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < φ (α i) by have := hn i; omega)
    have hm := radialMahler_pos (hp.1 n).1 zero_lt_one
    have hzero : (P n).eval (w i) ≠ 0 := by
      intro e
      change exp (-δ i) < (‖(P n).eval (w i)‖/radialMahler (P n) 1) ^ ((n:ℝ)⁻¹) at hh
      rw [e,norm_zero,zero_div,Real.zero_rpow (inv_ne_zero hN.ne')] at hh
      exact (exp_pos _).not_gt hh
    refine ⟨hn i,hzero,?_⟩
    change exp (-δ i) < (‖(P n).eval (w i)‖/radialMahler (P n) 1)^((n:ℝ)⁻¹) at hh
    rw [rpow_def_of_pos (div_pos (norm_pos_iff.mpr hzero) hm),exp_lt_exp,
      log_div (norm_pos_iff.mpr hzero).ne' hm.ne'] at hh
    simpa [inputNormalizedLog,div_eq_mul_inv,n,δ] using hh.le

private theorem normalized_log_upper {N : ℕ} (hn : 0 < N) {P Q : ℂ[X]} (hp : P ≠ 0)
    (hq : Q ≠ 0) (hd : Q.natDegree ≤ N) {r : ℝ} (hr : 1 ≤ r) {z : ℂ}
    (hz : ‖z‖ ≤ r) (he : Q.eval z ≠ 0) :
    inputNormalizedLog N P Q z ≤ logOffset N P Q + log 2 + log r := by
  have h := log_le_log (norm_pos_iff.mpr he) (offset_disk_upper hn hp hq hd hr hz)
  rw [log_mul (exp_pos _).ne' (radialMahler_pos hp zero_lt_one).ne',log_exp] at h
  rw [inputNormalizedLog,div_le_iff₀ (by exact_mod_cast hn : 0 < (N:ℝ))]
  linarith [mul_comm (N:ℝ) (logOffset N P Q + log 2 + log r)]

/-- Inverse Gaussian recovery for every heat log limit of every unit-circle
preparation. A real point realizes a nonnegative excess over its exact
quadratic penalty. -/
theorem Prepares.circle_inverse_gaussian_plateau {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1))
    {h : ℝ} (hh : 0 < h) {φ : ℕ → ℕ} (hφ : StrictMono φ) {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (φ i) (heat (φ i) (-h) (P (φ i)))) atTop (𝓝 η))
    (hs : Tendsto (fun i => logOffset (φ i) (P (φ i)) (heat (φ i) (-h) (P (φ i)))) atTop (𝓝 c)) :
    ∃ x : ℝ, (x^2/(2*h) : ℝ) ≤ canonicalPotential η (x:ℂ) + (c : EReal) := by
  obtain ⟨α,w,hα,h₀,hgood⟩ := hp.circle_center_recovery hφ.tendsto_atTop
  let N := φ ∘ α
  let Q := fun i => heat (N i) (-h) (P (N i))
  have hN := hφ.tendsto_atTop.comp hα
  have hn (i : ℕ) : 0 < N i := lt_of_lt_of_le (by decide : 0 < 2) (hgood i).1
  have hN' (i : ℕ) : (2:ℝ) ≤ N i := by exact_mod_cast (hgood i).1
  have hN₀ (i : ℕ) : (0:ℝ) < N i := by exact_mod_cast hn i
  have hq i : Q i ≠ 0 := heat_ne_zero _ (hp.1 _).1 _
  have hdeg i : (Q i).natDegree ≤ N i := by simp [Q,heat_natDegree_preserved,(hp.1 _).2]
  have hex i := inverse_heat_gaussian_log_witness (hn i) hh (P (N i)) (hp.1 _).2.le (w i) (hgood i).2.1
  choose y hy₀ hy using hex
  let A (i : ℕ) := ((N i:ℝ)-1)/(N i)
  let D (i : ℕ) := inputNormalizedLog (N i) (P (N i)) (Q i) (w i + y i)
  let e (i : ℕ) := -(1/((i:ℝ)+1)) - log (2*sqrt (N i))/N i
  have hfinite (i : ℕ) : e i + A i*(y i)^2/(2*h) ≤ D i := by
    have hb := (hgood i).2.2.trans (hy i)
    change -(1/((i:ℝ)+1)) ≤ D i + (log (2*sqrt (N i)) - ((N i:ℝ)-1)*(y i)^2/(2*h))/N i at hb
    dsimp [e,A]
    linarith only [hb,show (log (2*sqrt (N i)) - ((N i:ℝ)-1)*(y i)^2/(2*h))/N i =
      log (2*sqrt (N i))/N i - (((N i:ℝ)-1)/N i)*(y i)^2/(2*h) by ring]
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e,N,Function.comp_def] using tendsto_one_div_add_atTop_nhds_zero_nat.neg.sub (gaussian_log_prefactor.comp hN)
  have hA : Tendsto A atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_nhds_zero_nat.comp hN)
    simp only [sub_zero] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun i => by change 1-(N i:ℝ)⁻¹=((N i:ℝ)-1)/(N i); field_simp [(hN₀ i).ne']
  have hhalf i : (1/2:ℝ) ≤ A i := by
    dsimp only [A]
    rw [le_div_iff₀ (hN₀ i)]
    linarith [hN' i]
  let B := c + log 2 + 3
  let R := max (8*h) (|B|+1)
  have hbound : ∀ᶠ i in atTop, y i ∈ Icc (-R) R := by
    filter_upwards [(hs.comp hα).eventually_le_const (by linarith : c < c+1),
      h₀.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1),he.eventually_const_le (by norm_num : (-1:ℝ)<0)] with i hoff hnorm herr
    let r := 1+‖w i‖+|y i|
    have hr : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg (w i),abs_nonneg (y i)]
    have hrz : ‖w i+(y i:ℂ)‖ ≤ r := by
      apply (norm_add_le ..).trans
      simp [r,Real.norm_eq_abs] <;> linarith
    have h₁ := normalized_log_upper (P := P (N i)) (Q := Q i) (hn i) (hp.1 (N i)).1 (hq i) (hdeg i) hr hrz (hy₀ i)
    change D i ≤ logOffset (N i) (P (N i)) (Q i) + log 2 + log r at h₁
    change logOffset (N i) (P (N i)) (Q i) ≤ c+1 at hoff
    have hsq := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hhalf i) (sq_nonneg (y i))) (by positivity : 0 ≤ 2*h)
    have hc : (y i)^2/(4*h) ≤ B+|y i| := by
      have hlog := log_le_sub_one_of_pos (zero_lt_one.trans_le hr)
      dsimp [r] at hlog
      dsimp [B]
      linarith only [herr,hfinite i,h₁,hoff,hlog,hnorm,hsq,show (1/2:ℝ)*(y i)^2/(2*h)=(y i)^2/(4*h) by ring]
    have hab : |y i| ≤ R := by
      by_contra! hlt
      have hu : 8*h < |y i| := (le_max_left _ _).trans_lt hlt
      have hu' : B < |y i| := (le_abs_self _).trans_lt (by linarith [le_max_right (8*h) (|B|+1)])
      have hypos : 0 < |y i| := (show 0 < 8*h by positivity).trans hu
      have hsquare := mul_lt_mul_of_pos_right hu hypos
      have hh' := (div_le_iff₀ (by positivity : 0 < 4*h)).mp hc
      nlinarith [sq_abs (y i),mul_lt_mul_of_pos_right hu' (show 0<4*h by positivity)]
    exact abs_le.mp hab
  obtain ⟨x,_,β,hβ,hy⟩ := isCompact_Icc.tendsto_subseq' hbound.frequently
  refine ⟨x,?_⟩
  have hx : Tendsto (fun j => w (β j)+(y (β j):ℂ)) atTop (𝓝 (x:ℂ)) := by
    simpa using (h₀.comp hβ.tendsto_atTop).add ((Complex.continuous_ofReal.tendsto _).comp hy)
  have hlim : Tendsto (fun j => exp (e (β j)+A (β j)*(y (β j))^2/(2*h))) atTop
      (𝓝 (exp (x^2/(2*h)))) := by
    simpa [Function.comp_def] using (continuous_exp.tendsto _).comp
      ((he.comp hβ.tendsto_atTop).add (((hA.comp hβ.tendsto_atTop).mul (hy.pow 2)).div_const (2*h)))
  have hlev j : exp (e j+A j*(y j)^2/(2*h)) ≤ normalizedModulus (N j) (P (N j)) (Q j) (w j+(y j:ℂ)) := by
    have hpos := norm_pos_iff.mpr (hy₀ j)
    have hm := radialMahler_pos (hp.1 (N j)).1 zero_lt_one
    rw [normalizedModulus,rpow_def_of_pos (div_pos hpos hm),log_div hpos.ne' hm.ne',← div_eq_mul_inv]
    exact exp_le_exp.mpr (hfinite j)
  have hupper := polynomial_hartogs_limsup_weak (d := N ∘ β) (P := P ∘ N ∘ β) (Q := Q ∘ β)
    (fun _ => (hp.1 _).1) (fun _ => hq _) ((hw.comp hα).comp hβ.tendsto_atTop) ((hs.comp hα).comp hβ.tendsto_atTop) hx
  apply EReal.exp_le_exp_iff.mp
  rw [EReal.exp_coe,← ((ENNReal.continuous_ofReal.tendsto _).comp hlim).limsup_eq]
  exact (limsup_le_limsup (Eventually.of_forall fun j => ENNReal.ofReal_le_ofReal (hlev (β j)))
    (by isBoundedDefault) (by isBoundedDefault)).trans hupper

end ZeroEvolution

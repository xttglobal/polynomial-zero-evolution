/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessHartogs
import ZeroEvolution.ContactRepresentative
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Algebra.Polynomial.Reverse

noncomputable section
open Filter MeasureTheory Set Metric Real Polynomial
open scoped Topology ENNReal
namespace ZeroEvolution

/-- The sharp polynomial Bernstein–Walsh inequality for a closed disk.
The reversed polynomial controls growth on its exterior. -/
theorem disk_polynomial_growth (Q : ℂ[X]) (w : ℂ) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ y ∈ closedBall w r, ‖Q.eval y‖ ≤ M) (x : ℂ) :
    ‖Q.eval x‖ ≤ M * (max 1 (‖x-w‖/r))^Q.natDegree := by
  let B := (taylor w Q).comp (C (r:ℂ)*X)
  have hB (v : ℂ) : B.eval v = Q.eval ((r:ℂ)*v+w) := by simp [B,eval_comp,taylor_eval]
  have hdeg : B.natDegree ≤ Q.natDegree := by
    apply natDegree_comp_le.trans
    simp [natDegree_C_mul_X _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hrev (v : ℂ) (hv : v ≠ 0) : B.reverse.eval v⁻¹ * v^B.natDegree = B.eval v := by
    letI := invertibleOfNonzero hv
    simpa only [invOf_eq_inv,eval₂_id] using eval₂_reverse_mul_pow (RingHom.id ℂ) v B
  have hP : 0 ≤ M := (norm_nonneg _).trans (hM w (mem_closedBall_self hr.le))
  by_cases hx : ‖x-w‖/r ≤ 1
  · simpa [max_eq_left hx] using hM x (by
      simpa [mem_closedBall,dist_eq_norm] using (div_le_one hr).mp hx)
  let v := (x-w)/(r:ℂ)
  have hv : ‖v‖ = ‖x-w‖/r := by simp [v,abs_of_pos hr]
  have hv₁ : 1 < ‖v‖ := by rw [hv]; exact lt_of_not_ge hx
  have hv₀ : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv₁)
  have hR : ‖B.reverse.eval v⁻¹‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball B.reverse.differentiable.diffContOnCl
    · intro y hy
      rw [frontier_ball _ one_ne_zero] at hy
      have hy' : ‖y‖ = 1 := by simpa [mem_sphere] using hy
      have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy']; exact one_ne_zero)
      have he := congrArg norm (hrev y⁻¹ (inv_ne_zero hy₀))
      simp only [inv_inv,norm_mul,norm_pow,norm_inv,hy',inv_one,one_pow,mul_one,hB] at he
      apply he.trans_le (hM _ ?_)
      simp [mem_closedBall,dist_eq_norm,norm_mul,norm_inv,hy',abs_of_pos hr]
    · rw [closure_ball _ one_ne_zero]
      simp only [mem_closedBall,dist_zero_right,norm_inv]
      exact inv_le_one_of_one_le₀ hv₁.le
  have he : (r:ℂ)*v+w=x := by dsimp [v]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),sub_add_cancel]
  have hBx : B.eval v = Q.eval x := (hB v).trans (congrArg Q.eval he)
  rw [← hBx,← hrev v hv₀,norm_mul,norm_pow,max_eq_right (le_of_not_ge hx),← hv]
  exact mul_le_mul hR (pow_le_pow_right₀ hv₁.le hdeg) (by positivity) hP

/-- Maximum of the normalized modulus; the supremum in the extended
nonnegative reals also treats empty compact sets. -/
def compactModulus (N : ℕ) (P Q : ℂ[X]) (K : Set ℂ) : ℝ≥0∞ :=
  ⨆ x : K, ENNReal.ofReal (normalizedModulus N P Q x)

theorem compactModulus_attained (N : ℕ) (P Q : ℂ[X]) {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, compactModulus N P Q K = ENNReal.ofReal (normalizedModulus N P Q x) := by
  obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn hne
    ((ENNReal.continuous_ofReal.comp (normalizedModulus_continuous N P Q)).continuousOn)
  exact ⟨x,hx,hm.iSup_eq hx⟩

theorem normalizedModulus_disk_growth {P Q : ℂ[X]} (hp : P ≠ 0) {N : ℕ} (hd : Q.natDegree ≤ N)
    (w : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    ENNReal.ofReal (normalizedModulus N P Q x) ≤ compactModulus N P Q (closedBall w r) *
      ENNReal.ofReal (max 1 (‖x-w‖/r)) := by
  let A := max 1 (‖x-w‖/r)
  have hA : 1 ≤ A := le_max_left _ _
  have hp' := radialMahler_pos hp zero_lt_one
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall w r).exists_isMaxOn
    ⟨w,mem_closedBall_self hr.le⟩ Q.continuous.norm.continuousOn
  have hg := disk_polynomial_growth Q w hr (fun y hy => isMaxOn_iff.mp hmax y hy) x
  have hg' : ‖Q.eval x‖/radialMahler P 1 ≤ (‖Q.eval y‖/radialMahler P 1)*A^N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hd) (norm_nonneg _))) hp'.le
  have hreal : normalizedModulus N P Q x ≤ normalizedModulus N P Q y * A := by
    rcases N with _ | N
    · simpa [normalizedModulus] using hA
    apply (Real.rpow_le_rpow (by positivity) hg' (by positivity : 0 ≤ (((N+1 : ℕ):ℝ))⁻¹)).trans_eq
    unfold normalizedModulus
    rw [Real.mul_rpow (div_nonneg (norm_nonneg _) hp'.le) (pow_nonneg (zero_le_one.trans hA) _),
      Real.pow_rpow_inv_natCast (zero_le_one.trans hA) (Nat.succ_ne_zero _)]
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  have hy₀ : 0 ≤ normalizedModulus N P Q y := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hp'.le) _
  rw [ENNReal.ofReal_mul hy₀]
  apply mul_le_mul_left
  exact le_iSup (fun z : closedBall w r => ENNReal.ofReal (normalizedModulus N P Q z)) ⟨y,hy⟩

/-- Joint upper semicontinuity gives an upper bound on polynomial maxima
over every nonempty compact set. -/
theorem compactModulus_limsup_le {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {F : ℂ → ℝ≥0∞}
    (hu : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ {x : ℕ → ℂ} {z : ℂ}, Tendsto x atTop (𝓝 z) →
      limsup (fun i => ENNReal.ofReal (normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) (x i))) atTop ≤ F z)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty) :
    limsup (fun n => compactModulus (d n) (P n) (Q n) K) atTop ≤ ⨆ x : K, F x := by
  obtain ⟨φ,hφ,ht⟩ := exists_seq_tendsto_limsup (u := fun n => compactModulus (d n) (P n) (Q n) K) (f := atTop)
  choose X hX hsup using fun i => compactModulus_attained (d (φ i)) (P (φ i)) (Q (φ i)) hK hK'
  obtain ⟨z,hz,ψ,hψ,hz'⟩ := hK.tendsto_subseq hX
  have hlim : Tendsto (fun i => ENNReal.ofReal (normalizedModulus (d (φ (ψ i))) (P (φ (ψ i))) (Q (φ (ψ i))) (X (ψ i))))
      atTop (𝓝 (limsup (fun n => compactModulus (d n) (P n) (Q n) K) atTop)) := by
    simpa only [Function.comp_def,hsup] using hφ.comp hψ.tendsto_atTop
  rw [← hlim.limsup_eq]
  exact (hu (φ ∘ ψ) (ht.comp hψ.tendsto_atTop) hz').trans (le_iSup (fun x : K => F x) ⟨z,hz⟩)

/-- The least upper semicontinuous representative converts an a.e. modulus
inequality against a continuous majorant into a pointwise one. -/
theorem canonical_modulus_le_continuous {η : FiniteMeasure ℂ} {c : ℝ} {G : ℂ → ℝ≥0∞}
    (hG : Continuous G)
    (h : ∀ᵐ z : ℂ, ENNReal.ofReal (exp (normalizedPotential η z+c)) ≤ G z) (z : ℂ) :
    EReal.exp (canonicalPotential η z + (c : EReal)) ≤ G z := by
  let F := fun x => ENNReal.log (G x) - (c : EReal)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ha : ContinuousAt (fun y => ENNReal.log (G y) + ((-c:ℝ) : EReal)) x :=
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot (-c))) (Or.inr (EReal.coe_ne_top (-c)))).tendsto.comp
        (((ENNReal.continuous_log.comp hG).tendsto x).prodMk_nhds tendsto_const_nhds)
    simpa only [F,sub_eq_add_neg,EReal.coe_neg] using ha
  have hcap : canonicalPotential η z ≤ F z := by
    apply canonicalPotential_le_of_uscAt_majorant z hF.continuousAt.upperSemicontinuousAt
    filter_upwards [h] with x hx
    apply (EReal.addLECancellable_coe c).add_le_add_iff_right.mp
    change (normalizedPotential η x : EReal) + c ≤ ENNReal.log (G x) - c + c
    rw [EReal.sub_add_cancel,← EReal.coe_add]
    simpa only [ENNReal.log_ofReal_of_pos (exp_pos _),Real.log_exp] using ENNReal.log_le_log hx
  have hh := add_le_add hcap (le_refl (c : EReal))
  change _ ≤ ENNReal.log (G z) - c + c at hh
  rw [EReal.sub_add_cancel] at hh
  simpa using EReal.exp_le_exp_iff.mpr hh

/-- Local L¹ convergence bounds the canonical modulus on the entire closed
disk by the lower limit of the disk maxima, including boundary points. -/
theorem canonical_disk_le_liminf {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c : ℝ}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : ∀ n, (Q n).natDegree ≤ d n)
    (hL : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z+c)|) atTop (𝓝 0))
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x + (c : EReal))) ≤
      liminf (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop := by
  let M := fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)
  let B := liminf M atTop
  let A := fun z : ℂ => ENNReal.ofReal (max 1 (‖z-w‖/r))
  have hA : Continuous A := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hA₀ (z : ℂ) : A z ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_max_of_lt_left zero_lt_one)).ne'
  have hA₁ (z : ℂ) : A z ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨φ,hφ,ht⟩ := exists_seq_tendsto_liminf (u := M) (f := atTop)
  obtain ⟨ψ,hψ,hlim⟩ := polynomial_modulus_ae_of_local_L1 (d := d ∘ φ) (P := P ∘ φ) (Q := Q ∘ φ)
    (fun i => hp _) (fun i => hq _) (fun R hR => (hL R hR).comp ht)
  have hb : ∀ᵐ z : ℂ, ENNReal.ofReal (exp (normalizedPotential η z+c)) ≤ B*A z := by
    filter_upwards [hlim] with z hz
    apply le_of_tendsto_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hz)
      (ENNReal.Tendsto.mul_const (hφ.comp hψ.tendsto_atTop) (Or.inr (hA₁ z)))
    exact Eventually.of_forall fun i => normalizedModulus_disk_growth (hp _) (hd (φ (ψ i))) w hr z
  apply iSup_le
  intro x
  have hh := canonical_modulus_le_continuous (G := fun z => B*A z)
    (continuous_const.ennreal_mul hA (fun z => Or.inr (hA₁ z)) (fun z => Or.inl (hA₀ z))) hb x
  have hx : ‖(x:ℂ)-w‖/r ≤ 1 := (div_le_one hr).mpr (by rw [← dist_eq_norm]; exact mem_closedBall.mp x.property)
  have hxA : A x = 1 := by unfold A; rw [max_eq_left hx,ENNReal.ofReal_one]
  simpa only [hxA,mul_one,B,M] using hh

/-- The maxima on each positive-radius closed disk converge to the maximum
of the canonical modulus, even when some empirical roots escape to infinity. -/
theorem diskModulus_tendsto {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {σ : FiniteMeasure PoleSphere}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : ∀ n, (Q n).natDegree ≤ d n)
    (hs : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c)) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential (finitePoles σ) x + (c : EReal)))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact canonical_disk_le_liminf hp hq hd (fun R hR => inputNormalizedLog_local_L1_of_potentials hq
      (fun _ h => compactified_potential_local_L1 hs h) hc hR) w hr
  · refine compactModulus_limsup_le (F := fun z => EReal.exp (canonicalPotential (finitePoles σ) z + (c:EReal))) ?_ (isCompact_closedBall _ _) ⟨w,mem_closedBall_self hr.le⟩
    intro φ hφ x z hx
    exact polynomial_hartogs_limsup (d := d ∘ φ) (P := P ∘ φ) (Q := Q ∘ φ) (fun _ => hp _) (fun _ => hq _)
      (hs.comp hφ) (hc.comp hφ) hx

theorem diskModulus_tendsto_weak {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {η : FiniteMeasure ℂ}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : ∀ n, (Q n).natDegree ≤ d n)
    (hs : Tendsto (fun n => zeroMeasure (d n) (Q n)) atTop (𝓝 η))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c)) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x + (c : EReal)))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact canonical_disk_le_liminf hp hq hd (fun R hR => inputNormalizedLog_local_L1 hq hs hc hR) w hr
  · refine compactModulus_limsup_le (F := fun z => EReal.exp (canonicalPotential η z + (c:EReal))) ?_ (isCompact_closedBall _ _) ⟨w,mem_closedBall_self hr.le⟩
    intro φ hφ x z hx
    exact polynomial_hartogs_limsup_weak (d := d ∘ φ) (P := P ∘ φ) (Q := Q ∘ φ) (fun _ => hp _) (fun _ => hq _)
      (hs.comp hφ) (hc.comp hφ) hx

end ZeroEvolution

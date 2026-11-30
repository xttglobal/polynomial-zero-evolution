/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.DerivativeSmallBarrier
import ZeroEvolution.DerivativeFurtherRate
import ZeroEvolution.FinitePotentialValue
import ZeroEvolution.HeatTransferDerivativeCriterion

noncomputable section
open Filter Set Metric Real Polynomial MeasureTheory
open scoped Topology
namespace ZeroEvolution

private def circleLoop (r : ℝ) (hr : 0 < r) : EnclosingLoop 0 where
  path := fun t => circleMap 0 r (2*Real.pi*t)
  smooth := (contDiff_circleMap 0 r).comp (contDiff_const.mul contDiff_id)
  periodic := fun t => by
    dsimp only
    rw [mul_add,mul_one]
    exact periodic_circleMap 0 r _
  simple := by
    intro x hx y hy he
    have mem (t : ℝ) (ht : t ∈ Ico 0 1) : 2*Real.pi*t ∈ Ico 0 (2*Real.pi) :=
      ⟨mul_nonneg two_pi_pos.le ht.1,by simpa using mul_lt_mul_of_pos_left ht.2 two_pi_pos⟩
    exact mul_left_cancel₀ two_pi_pos.ne'
      (injOn_circleMap_of_abs_sub_le' hr.ne' (by simp : 2*Real.pi-0 ≤ 2*Real.pi) (mem x hx) (mem y hy) he)
  angle := fun t => 2*Real.pi*t
  angle_cont := continuous_const.mul continuous_id
  wind := by intro t; ring
  avoids := fun t => by simpa using (circleMap_ne_center (c := (0:ℂ)) (θ := 2*Real.pi*t) hr.ne')
  re_eq := fun t => by simp [circleMap_zero_re,norm_circleMap_zero,abs_of_pos hr]
  im_eq := fun t => by simp [circleMap_zero_im,norm_circleMap_zero,abs_of_pos hr]

theorem derivativeBarrier_zero (μ : FiniteMeasure ℂ) (hm : μ.mass=1) (w : ℂ) :
    derivativeBarrier μ w 0 = canonicalPotential μ w := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,h₁,h₂⟩ := EReal.exists_between_coe_real h
    obtain ⟨r,hr,hball⟩ := nhds_basis_ball.eventually_iff.mp ((canonicalPotential_upperSemicontinuous μ w) _ h₁)
    let γ := circleLoop (r/2) (half_pos hr)
    apply h₂.not_ge
    apply (iInf_le _ γ).trans
    apply iSup_le
    intro s
    have hmem : w+γ.path s ∈ ball w r := by
      change dist (w+circleMap 0 (r/2) _) w < r
      simpa only [dist_eq_norm,add_sub_cancel_left,norm_circleMap_zero,abs_of_pos (half_pos hr)] using half_lt_self hr
    simpa using (hball hmem).le
  · apply le_iInf
    intro γ
    simpa using canonicalPotential_le_loop_sup μ hm w γ

theorem Prepares.derivative_cluster_upper {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    {k d : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t))
    (hd : Tendsto d atTop atTop) {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (d i) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (d i) (P (d i)) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 c))
    (w : ℂ) : canonicalPotential η w+c ≤ derivativeBarrier μ w t := by
  have hw' := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw includePole_openEmbedding.continuous
  have H := derivative_cluster_le_barrier (w := w) (P := P ∘ d) (k := k ∘ d) (d := d)
    (fun i => (hp.1 (d i)).1) (fun i => (hp.1 (d i)).2.le) hd (ht.comp hd) (hp.2.comp hd)
    (fun i => macDerivative_ne_zero_of_le (hp.1 (d i)).1 (hp.1 (d i)).2 (hk (d i)))
    (σ := compactifyPoles η) hw' hc
  simpa using H

/-- A sublinear derivative loses no potential. Compare its Taylor
coefficients with those of a positive-fraction derivative on a smaller
disk, then let the fixed positive fraction decrease to zero. -/
theorem Prepares.derivative_zero_cluster (H : DerivativeBarrierLowerAtNonatoms)
    {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) (hm : μ.mass=1)
    (hs : SingularToHarmonicMeasure (μ : Measure ℂ)) {k d : ℕ → ℕ} (hk : ∀ n, k n ≤ n)
    (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 0)) (hd : StrictMono d)
    {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (d i) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (d i) (P (d i)) (macDerivative (k (d i)) (P (d i)))) atTop (𝓝 c)) :
    ∀ᵐ w : ℂ, canonicalPotential η w+c = canonicalPotential μ w := by
  filter_upwards [derivativeBarrier_lower_near_zero μ hm,canonicalPotential_ae μ] with w hsmall hfin
  apply le_antisymm ((hp.derivative_cluster_upper hk ht hd.tendsto_atTop hw hc w).trans_eq (derivativeBarrier_zero μ hm w))
  by_contra! h
  obtain ⟨a,hout,ha⟩ := EReal.exists_between_coe_real h
  obtain ⟨b,hab,hb⟩ := EReal.exists_between_coe_real ha
  let Q i := macDerivative (k (d i)) (P (d i))
  have hQ (i : ℕ) : Q i ≠ 0 := macDerivative_ne_zero_of_le (hp.1 (d i)).1 (hp.1 (d i)).2 (hk _)
  have hQd (i : ℕ) : (Q i).natDegree ≤ d i := by
    simp only [Q,macDerivative_natDegree,(hp.1 (d i)).2]; exact Nat.sub_le .. 
  have hr := rate_from_disk_limits (P := P ∘ d) (Q := Q) (fun i => (hp.1 (d i)).1) hd.tendsto_atTop hout
    (fun r hr => diskModulus_tendsto_weak (fun i => (hp.1 (d i)).1) hQ hQd hw hc w hr)
  obtain ⟨B,hB,hprop⟩ := LocalExponentialRate.further_derivatives (P := P ∘ d) (k := k ∘ d)
    (fun i => (radialMahler_pos (hp.1 (d i)).1 zero_lt_one).le) hr
  have hab' := EReal.coe_lt_coe_iff.mp hab
  obtain ⟨s,hbar,hs₀,hsmax⟩ := ((hsmall b hb).and (Ioo_mem_nhdsGT
    (show 0 < min 1 ((b-a)/B) from lt_min zero_lt_one (div_pos (sub_pos.mpr hab') hB)))).exists
  have hs₁ := hsmax.trans_le (min_le_left ..)
  have hrate := (lt_div_iff₀ hB).mp (hsmax.trans_le (min_le_right ..))
  let j (n : ℕ) := min (n-k n) ⌊s*n⌋₊
  obtain ⟨horder,hj,hsched⟩ := further_order_schedule hk ht hs₀ hs₁
  have hno := no_atom_of_finite_potential μ w (by rw [hfin]; exact EReal.coe_ne_bot _)
  have hh := derivative_barrier_le_local_rate H hp hs (fun n => k n+j n) horder hs₀ hs₁ hsched w hno hd
    (hprop (j ∘ d) s hs₀.le (.of_forall fun i => hj (d i)))
  exact (not_le_of_gt (by linarith : a+s*B<b)) (EReal.coe_le_coe_iff.mp (hbar.trans hh))

end ZeroEvolution


/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CircleDifferentiation
import ZeroEvolution.GridMeasures
import ZeroEvolution.GridRadius

noncomputable section
open Filter MeasureTheory Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

private theorem nn_fraction {j : ℕ → ℕ} {s : ℝ}
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s)) (hs : 0 ≤ s) :
    Tendsto (fun n => (j n : ℝ≥0) / n) atTop (𝓝 s.toNNReal) := by
  rw [← NNReal.tendsto_coe]
  simpa [Real.coe_toNNReal _ hs] using hj

theorem weighted_grid_limit {j : ℕ → ℕ} {s r : ℝ} (hs : 0 < s)
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s)) {c : ℕ → ℂ}
    (hc : Tendsto c atTop (𝓝 (r : ℂ))) :
    Tendsto (fun n : ℕ => (n : ℝ≥0)⁻¹ • counting (gridPoints (j n) (c n)))
      atTop (𝓝 (s.toNNReal • angular r)) := by
  have htop := degree_atTop_of_fraction hs hj
  apply ((nn_fraction hj hs.le).smul (grid_weak_limit htop hc)).congr'
  filter_upwards [htop.eventually_ne_atTop 0] with n hn
  rw [smul_smul]
  congr 1
  have hn' : (j n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hn', one_div]

@[simp] theorem counting_add (A B : Multiset ℂ) :
    counting (A+B) = counting A + counting B := by simp [counting]

@[simp] theorem counting_origin (a : ℕ) :
    counting (a • ({0} : Multiset ℂ)) = (a : ℝ≥0) • point 0 := by
  induction a with
  | zero => simp [counting]
  | succ a ih => rw [succ_nsmul, counting_add, ih, Nat.cast_succ, add_smul, one_smul]
                 simp [counting]

private theorem point_limit {a : ℕ → ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ha : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => (n : ℝ≥0)⁻¹ • counting (a n • ({0} : Multiset ℂ)))
      atTop (𝓝 (s.toNNReal • point 0)) := by
  simpa [smul_smul, div_eq_inv_mul] using (nn_fraction ha hs).smul (tendsto_const_nhds (x := point 0))

theorem fraction_one :
    Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [hn]

/-- The finitely many exceptional degrees use a nonzero constant in degree zero. -/
def baselineGrid (R : ℝ) (n : ℕ) : ℂ[X] := if n = 0 then 1 else X^n-C ((R : ℂ)^n)

theorem baseline_data {R : ℝ} (hR : 0 < R) (n : ℕ) :
    baselineGrid R n ≠ 0 ∧ (baselineGrid R n).natDegree = n ∧
    (baselineGrid R n).roots.Nodup ∧ ∀ z ∈ (baselineGrid R n).roots, ‖z‖ = R := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [baselineGrid]
  rw [baselineGrid, if_neg hn]
  have hn' := Nat.pos_of_ne_zero hn
  refine ⟨X_pow_sub_C_ne_zero hn' _, natDegree_X_pow_sub_C,
    (Complex.isPrimitiveRoot_exp n hn).nthRoots_nodup (pow_ne_zero _ (by exact_mod_cast hR.ne')), ?_⟩
  change ∀ z ∈ nthRoots n ((R : ℂ)^n), _
  rw [nthRoots_eq_gridPoints hn]
  intro z hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  simp [abs_of_pos hR]

theorem baseline_prepares {R : ℝ} (hR : 0 < R) : Prepares (baselineGrid R) (angular R) := by
  refine ⟨fun n => ⟨(baseline_data hR n).1, (baseline_data hR n).2.1⟩, ?_⟩
  apply (grid_weak_limit (r := R) tendsto_id tendsto_const_nhds).congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [zeroMeasure, baselineGrid, if_neg hn, id_eq]
  rw [← nthRoots_eq_gridPoints hn]
  rfl

theorem baseline_output {R t : ℝ} {k : ℕ → ℕ} (ht : 0 < t) (ht1 : t < 1)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n => zeroMeasure n (macDerivative (k n) (baselineGrid R n)))
      atTop (𝓝 ((1-t).toNNReal • point 0)) := by
  apply (point_limit (sub_nonneg.mpr ht1.le) (sub_fraction_limit fraction_one hk ht1)).congr'
  filter_upwards [eventually_gt_atTop 0, (degree_atTop_of_fraction ht hk).eventually_gt_atTop 0,
    hk.eventually_lt fraction_one ht1] with n hn hk0 hkn
  have hk' : k n ≤ n := by exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp hkn).le
  rw [zeroMeasure, macDerivative_roots, baselineGrid, if_neg hn.ne', iterate_derivative_sub,
    iterate_derivative_C hk0, sub_zero, iterate_derivative_X_pow_eq_C_mul, roots_C_mul_X_pow]
  exact_mod_cast (Nat.descFactorial_pos.mpr hk').ne'

/-- A phase whose order exceeds the product of the two grid sizes in degree n. -/
def gridPhase (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n+1)^2 : ℕ))

private theorem phase_eq (n : ℕ) : gridPhase n = unitAt (1 / (((n+1)^2 : ℕ) : ℝ)) := by
  unfold gridPhase unitAt
  congr 1
  push_cast
  ring

@[simp] theorem norm_gridPhase (n : ℕ) : ‖gridPhase n‖ = 1 := by rw [phase_eq, norm_unitAt]

private theorem phase_limit : Tendsto gridPhase atTop (𝓝 1) := by
  have htop : Tendsto (fun n : ℕ => (((n+1)^2 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 1)
  have h := (continuous_unitAt.tendsto 0).comp (tendsto_const_nhds.div_atTop htop (a := (1 : ℝ)))
  change Tendsto (fun n => gridPhase n) _ _
  simp_rw [phase_eq]
  simpa [Function.comp_def, show unitAt 0 = 1 by simp [unitAt]] using h

def twoGrids (R : ℝ) (n j : ℕ) : ℂ[X] :=
  if 0 < j ∧ j < n then
    CircleDifferentiation.gridPair j (n-j) ((R : ℂ)^j) (((R : ℂ)*gridPhase n)^(n-j))
  else baselineGrid R n

private theorem twoGrids_roots {R : ℝ} {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    (twoGrids R n j).roots = gridPoints j R + gridPoints (n-j) (R*gridPhase n) := by
  rw [twoGrids, if_pos ⟨hj,hjn⟩, CircleDifferentiation.gridPair, roots_mul]
  · change nthRoots _ _ + nthRoots _ _ = _
    rw [nthRoots_eq_gridPoints hj.ne', nthRoots_eq_gridPoints (Nat.sub_pos_of_lt hjn).ne']
  · exact mul_ne_zero (X_pow_sub_C_ne_zero hj _) (X_pow_sub_C_ne_zero (Nat.sub_pos_of_lt hjn) _)

theorem twoGrids_data {R : ℝ} (hR : 0 < R) (n j : ℕ) :
    twoGrids R n j ≠ 0 ∧ (twoGrids R n j).natDegree = n ∧
    (twoGrids R n j).roots.Nodup ∧ ∀ z ∈ (twoGrids R n j).roots, ‖z‖ = R := by
  by_cases hj : 0 < j ∧ j < n
  · obtain ⟨hj,hjn⟩ := hj
    have hd := Nat.sub_pos_of_lt hjn
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    let d := n-j
    have hp : gridPhase n ≠ 0 := Complex.exp_ne_zero _
    have h₁ := X_pow_sub_C_ne_zero hj ((R : ℂ)^j)
    have h₂ := X_pow_sub_C_ne_zero hd (((R : ℂ)*gridPhase n)^d)
    have hpoly : twoGrids R n j =
        (X^j-C ((R : ℂ)^j))*(X^d-C (((R : ℂ)*gridPhase n)^d)) := by
      simp [twoGrids, hj, hjn, CircleDifferentiation.gridPair, d]
    rw [hpoly, roots_mul (mul_ne_zero h₁ h₂), natDegree_mul h₁ h₂]
    refine ⟨mul_ne_zero h₁ h₂, ?_, ?_, ?_⟩
    · rw [natDegree_X_pow_sub_C, natDegree_X_pow_sub_C]
      omega
    · apply Multiset.nodup_add.mpr
      refine ⟨(Complex.isPrimitiveRoot_exp j hj.ne').nthRoots_nodup (pow_ne_zero _ hR'),
        (Complex.isPrimitiveRoot_exp d hd.ne').nthRoots_nodup (pow_ne_zero _ (mul_ne_zero hR' hp)), ?_⟩
      apply Multiset.disjoint_left.mpr
      intro z hz hz'
      have ha := (mem_nthRoots hj).mp hz
      have hb := (mem_nthRoots hd).mp hz'
      have eqj : (z/R)^j = 1 := by rw [div_pow, ha, div_self (pow_ne_zero _ hR')]
      have eqd : (z/R)^d = gridPhase n ^ d := by rw [div_pow, hb, mul_pow]; field_simp
      have he : gridPhase n ^ (d*j) = 1 := by
        rw [pow_mul, ← eqd, ← pow_mul, mul_comm, pow_mul, eqj, one_pow]
      have hle := Nat.le_of_dvd (Nat.mul_pos hd hj)
        ((Complex.isPrimitiveRoot_exp ((n+1)^2) (by positivity)).dvd_of_pow_eq_one _ he)
      have hprod : d*j ≤ n*n := Nat.mul_le_mul (Nat.sub_le ..) hjn.le
      nlinarith
    · change ∀ z ∈ nthRoots j _ + nthRoots d _, _
      rw [nthRoots_eq_gridPoints hj.ne', nthRoots_eq_gridPoints hd.ne']
      intro z hz
      rcases Multiset.mem_add.mp hz with hz | hz <;>
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz <;> simp [phase_eq, abs_of_pos hR]
  · simpa [twoGrids, hj] using baseline_data hR n


theorem eventual_lt_of_fraction {j k : ℕ → ℕ} {s t : ℝ} (hst : s < t)
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, j n < k n := by
  filter_upwards [hj.eventually_lt hk hst, eventually_gt_atTop 0] with n h hn
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).mp h

theorem twoGrids_prepares {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hs1 : s < 1)
    {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s)) :
    Prepares (fun n => twoGrids R n (j n)) (angular R) := by
  refine ⟨fun n => ⟨(twoGrids_data hR _ _).1, (twoGrids_data hR _ _).2.1⟩, ?_⟩
  have hd := sub_fraction_limit fraction_one hj hs1
  have hrot : Tendsto (fun n => (R : ℂ)*gridPhase n) atTop (𝓝 (R : ℂ)) := by
    simpa using phase_limit.const_mul (R : ℂ)
  have hlim := (weighted_grid_limit (r := R) hs hj tendsto_const_nhds).add
    (weighted_grid_limit (sub_pos.mpr hs1) hd hrot)
  have hw : s.toNNReal + (1-s).toNNReal = 1 := by
    apply NNReal.eq
    simp [hs.le, hs1.le, sub_nonneg]
  rw [← add_smul, hw, one_smul] at hlim
  apply hlim.congr'
  filter_upwards [(degree_atTop_of_fraction hs hj).eventually_gt_atTop 0,
    eventual_lt_of_fraction hs1 hj fraction_one] with n h₁ h₂
  rw [zeroMeasure, twoGrids_roots h₁ h₂, counting_add, smul_add]

private theorem twoGrids_derived_roots {R : ℝ} {n j k : ℕ} (hj : 0 < j)
    (hjn : j < n) (hd : n-j < k) (hk : k ≤ j) :
    (macDerivative k (twoGrids R n j)).roots = (j-k) • ({0} : Multiset ℂ) +
      gridPoints (n-j) ((R : ℂ) * gridPhase n * gridRadius n j k) := by
  rw [macDerivative_roots, twoGrids, if_pos ⟨hj,hjn⟩,
    CircleDifferentiation.gridPair_derivative_roots j (n-j) k _ _ (Nat.sub_pos_of_lt hjn) hd hk,
    show j+(n-j)=n by omega, ← nthRoots_eq_gridPoints (Nat.sub_pos_of_lt hjn).ne']
  congr 2
  rw [mul_pow ((R : ℂ) * gridPhase n), ← Complex.ofReal_pow, gridRadius_pow n j k hk hjn]
  push_cast
  ring

/-- The algebraic value of the limiting nonzero grid radius at unit input radius. -/
def survivingRadius (s t : ℝ) :=
  Real.exp ((s * Real.log s - (s-t)*Real.log (s-t) + (1-t)*Real.log (1-t))/(1-s))

theorem twoGrids_output {R s t : ℝ} {j k : ℕ → ℕ} (ht : 0 < t) (hts : t < s)
    (hs : s < 1) (hsmall : 1-s < t)
    (hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s))
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n => zeroMeasure n (macDerivative (k n) (twoGrids R n (j n)))) atTop
      (𝓝 ((s-t).toNNReal • point 0 + (1-s).toNNReal • angular ((R * survivingRadius s t : ℝ) : ℂ))) := by
  have hd := sub_fraction_limit fraction_one hj hs
  have hrad : Tendsto (fun n => (gridRadius n (j n) (k n) : ℂ)) atTop
      (𝓝 (survivingRadius s t : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (gridRadius_limit ht hts hs hj hk)
  have hc : Tendsto (fun n => (R : ℂ) * gridPhase n * gridRadius n (j n) (k n)) atTop
      (𝓝 ((R * survivingRadius s t : ℝ) : ℂ)) := by
    simpa using (phase_limit.const_mul (R : ℂ)).mul hrad
  have hlim := (point_limit (sub_pos.mpr hts).le (sub_fraction_limit hj hk hts)).add
    (weighted_grid_limit (sub_pos.mpr hs) hd hc)
  apply hlim.congr'
  filter_upwards [(degree_atTop_of_fraction (ht.trans hts) hj).eventually_gt_atTop 0,
    eventual_lt_of_fraction hs hj fraction_one, eventual_lt_of_fraction hsmall hd hk,
    eventual_lt_of_fraction hts hk hj] with n hj0 hjn hd' hkj
  rw [zeroMeasure, twoGrids_derived_roots hj0 hjn hd' hkj.le, counting_add, smul_add]

private theorem angular_zero {r : ℝ} (hr : 0 < r) : angular r {0} = 0 := by
  rw [angular, FiniteMeasure.map_apply _ (show Measurable (fun t => (r : ℂ) * unitAt t) from (continuous_const.mul continuous_unitAt).measurable)
    (measurableSet_singleton 0)]
  have hp : (fun t => (r : ℂ) * unitAt t) ⁻¹' {0} = ∅ := by
    ext t
    simp [unitAt, hr.ne', Complex.exp_ne_zero]
  simp [hp]

/-- Derivative half of Theorem 2. Every positive radius and every integer schedule at
the specified fraction admit two simple, exactly on-circle preparations and distinct
full-sequence weak limits. The statement includes degree zero. -/
theorem circle_derivative_nonuniqueness {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht1 : t < 1)
    (k : ℕ → ℕ) (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 t)) :
    ∃ (P Q : ℕ → ℂ[X]) (ν₁ ν₂ : FiniteMeasure ℂ),
      Prepares P (angular R) ∧ Prepares Q (angular R) ∧
      (∀ n, (P n).roots.Nodup ∧ (Q n).roots.Nodup ∧
        (∀ z ∈ (P n).roots, ‖z‖ = R) ∧ (∀ z ∈ (Q n).roots, ‖z‖ = R)) ∧
      Tendsto (fun n => zeroMeasure n (macDerivative (k n) (P n))) atTop (𝓝 ν₁) ∧
      Tendsto (fun n => zeroMeasure n (macDerivative (k n) (Q n))) atTop (𝓝 ν₂) ∧ ν₁ ≠ ν₂ := by
  obtain ⟨s, hs, hs1⟩ := exists_between (max_lt ht1 (by linarith : 1-t < 1))
  obtain ⟨hts,hst⟩ := max_lt_iff.mp hs
  let j (n : ℕ) := ⌊s*n⌋₊
  have hs0 := ht.trans hts
  have hj : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs0.le).comp tendsto_natCast_atTop_atTop
  refine ⟨baselineGrid R, fun n => twoGrids R n (j n), _, _, baseline_prepares hR,
    twoGrids_prepares hR hs0 hs1 hj, fun n => ?_, baseline_output ht ht1 hk,
    twoGrids_output ht hts hs1 (by linarith) hj hk, ?_⟩
  · have h₁ := (baseline_data hR n).2.2
    have h₂ := (twoGrids_data hR n (j n)).2.2
    exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩
  · intro he
    have hh := congrArg (fun μ : FiniteMeasure ℂ => μ {0}) he
    have hpt : point 0 {0} = 1 := by
      change ((Measure.dirac (0 : ℂ)) {0}).toNNReal = 1
      simp
    have hzero := angular_zero (r := R * survivingRadius s t) (mul_pos hR (Real.exp_pos _))
    simp only [FiniteMeasure.smul_apply, FiniteMeasure.coeFn_add, Pi.add_apply, hpt,
      hzero, smul_eq_mul, mul_one, mul_zero, add_zero] at hh
    have heq := congrArg NNReal.toReal hh
    simp [sub_nonneg.mpr ht1.le, sub_nonneg.mpr hts.le] at heq
    linarith

end ZeroEvolution

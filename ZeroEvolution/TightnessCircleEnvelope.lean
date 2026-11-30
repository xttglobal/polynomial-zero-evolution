/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessCircleCoefficients
import ZeroEvolution.HermiteLog
import ZeroEvolution.HeatTransferJets

noncomputable section
open Filter MeasureTheory Metric Real Polynomial Set
open scoped Topology ENNReal
namespace ZeroEvolution

/-- Extend a sparse mode schedule by floor(s n) between its original indices. -/
private theorem extend_mode_schedule {φ j : ℕ → ℕ} (hφ : StrictMono φ) {s : ℝ} (hs : s ∈ Icc 0 1)
    (hj : ∀ i, j i ≤ φ i) (hh : Tendsto (fun i => (j i : ℝ)/φ i) atTop (𝓝 s)) :
    ∃ J : ℕ → ℕ, (∀ i, J (φ i) = j i) ∧ (∀ n, J n ≤ n) ∧
      Tendsto (fun n => (J n : ℝ)/n) atTop (𝓝 s) := by
  classical
  let J (n : ℕ) := if h : ∃ i, φ i = n then j h.choose else ⌊s*n⌋₊
  have he (i : ℕ) : J (φ i) = j i := by
    have H : ∃ a, φ a = φ i := ⟨i,rfl⟩
    exact (dif_pos H).trans (congrArg j (hφ.injective H.choose_spec))
  refine ⟨J,he,?_,?_⟩
  · intro n
    by_cases h : ∃ i, φ i = n
    · obtain ⟨i,rfl⟩ := h
      rw [he]; exact hj i
    · simp only [J,dif_neg h]
      exact Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hs.2 (n.cast_nonneg (α := ℝ)))
  · have hf : Tendsto (fun n : ℕ => ((⌊s*n⌋₊ : ℕ):ℝ)/n) atTop (𝓝 s) :=
      (tendsto_nat_floor_mul_div_atTop hs.1).comp tendsto_natCast_atTop_atTop
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hh ε hε)
    filter_upwards [eventually_ge_atTop (φ k),Metric.tendsto_nhds.mp hf ε hε] with n hn hdef
    by_cases h : ∃ i, φ i = n
    · obtain ⟨i,rfl⟩ := h
      rw [he]; exact hk i (hφ.le_iff_le.mp hn)
    · simpa only [J,dif_neg h] using hdef

theorem hermite_mode_modulus_subsequence {φ j : ℕ → ℕ} (hφ : StrictMono φ) {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hs' : s ≤ 1) (hj : ∀ i, j i ≤ φ i)
    (hlim : Tendsto (fun i => (j i:ℝ)/φ i) atTop (𝓝 s)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i => ‖hermiteValue (φ i) h (j i) z‖ ^ ((φ i:ℝ)⁻¹)) atTop (𝓝 (exp (heatMode h s z))) := by
  obtain ⟨J,he,hJ,hJs⟩ := extend_mode_schedule hφ ⟨hs.le,hs'⟩ hj hlim
  have ht := ((hermiteLog_locally_uniform hs hh (Eventually.of_forall hJ) hJs).tendsto_at hz).comp hφ.tendsto_atTop
  simp only [Function.comp_def,he] at ht
  rw [heatMode,dif_pos (mul_pos hh hs)]
  apply ((continuous_exp.tendsto _).comp ht).congr'
  filter_upwards with i
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr (hermiteValue_ne_zero_of_im (hj i) hh.le hz))]
  simp [heatMode,mul_pos hh hs,div_eq_mul_inv]

private theorem small_mode_root_bound {N j : ℕ} (hj : j ≤ N) {h : ℝ} (hh : 0 < h) (z : ℂ) :
    ‖hermiteValue N h j z‖ ≤ (1+‖z‖+2*sqrt h)^j := by
  let K : ℂ[X] := heat N (-h) (X^j)
  let B := 1+‖z‖+2*sqrt h
  have hb : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg z,sqrt_nonneg h]
  have hfac : ∀ b ∈ K.roots, ‖z-b‖ ≤ B := by
    intro b hr
    have hroot := hermite_root_support hj hh.le (isRoot_of_mem_roots hr)
    have h₀ : h*j/N ≤ h := by
      rcases eq_or_ne N 0 with rfl | hn
      · simp [hh.le]
      · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : 0 < (N:ℝ))).mpr
        gcongr
    dsimp [B]
    linarith [norm_sub_le z b,hroot.2,(sqrt_le_sqrt h₀)]
  have hprod (S : Multiset ℂ) (ht : ∀ b ∈ S, ‖z-b‖ ≤ B) : ‖(S.map (z-·)).prod‖ ≤ B^S.card := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons b S ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
      exact mul_le_mul (ht b (Multiset.mem_cons_self _ _)) (ih (fun c hc => ht c (Multiset.mem_cons_of_mem hc))) (norm_nonneg _) (zero_le_one.trans hb)
  change ‖K.eval z‖ ≤ B^j
  rw [(IsAlgClosed.splits K).eval_eq_prod_roots_of_monic (hermite_monic _ _ _) z]
  apply (hprod _ hfac).trans_eq
  simp [← (IsAlgClosed.splits K).natDegree_eq_card_roots,K,heat_natDegree_preserved]

private theorem count_root_tendsto_one :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
    have hl : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
    apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])) (by positivity)) _
      (by simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (log 2)).add hl)
    filter_upwards [eventually_ge_atTop 1] with n h
    have h' : (1:ℝ) ≤ n := by exact_mod_cast h
    rw [← add_div,← log_mul (by norm_num) (by positivity : (n:ℝ) ≠ 0)]
    gcongr
    linarith
  have he (n : ℕ) : ((n:ℝ)+1)^((n:ℝ)⁻¹) = exp (log ((n:ℝ)+1)/n) := by
    rw [rpow_def_of_pos (by positivity),div_eq_mul_inv]
  simpa only [he, Function.comp_def, exp_zero] using (continuous_exp.tendsto _).comp hlog

private theorem heat_modes_eval {N : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ N) (h : ℝ) (z : ℂ) :
    (heat N (-h) P).eval z = ∑ j ∈ Finset.range (N+1), P.coeff j * hermiteValue N h j z := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd),heat_range_sum]
  simp [eval_finsetSum,heat_C_mul,hermiteValue]

/-- Cauchy bounds all coefficients by the same extremal value on the unit disk.
The finite sum over the evolved monomials costs a single factor N+1. -/
private theorem heat_mode_sum_bound {N : ℕ} {P : ℂ[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ N)
    (h : ℝ) (z : ℂ) {j : ℕ} (hj : ∀ k ≤ N, ‖hermiteValue N h k z‖ ≤ ‖hermiteValue N h j z‖) :
    ENNReal.ofReal (normalizedModulus N P (heat N (-h) P) z) ≤
      (ENNReal.ofReal (((N:ℝ)+1)^((N:ℝ)⁻¹)) * compactModulus N P P (closedBall 0 1)) *
      ENNReal.ofReal (‖hermiteValue N h j z‖^((N:ℝ)⁻¹)) := by
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn ⟨0,mem_closedBall_self zero_le_one⟩ P.continuous.norm.continuousOn
  have hcoef (k : ℕ) : ‖P.coeff k‖ ≤ ‖P.eval y‖ := by
    simpa using norm_taylor_coeff_le (w := 0) zero_lt_one
      (fun a ha => isMaxOn_iff.mp hmax a (sphere_subset_closedBall ha)) k
  have hraw : ‖(heat N (-h) P).eval z‖ ≤ ((N:ℝ)+1)*‖P.eval y‖*‖hermiteValue N h j z‖ := by
    rw [heat_modes_eval hd h z]
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => ‖P.eval y‖*‖hermiteValue N h j z‖) ?_).trans_eq
    · simp [mul_assoc]
    · intro k hk
      rw [norm_mul]
      exact mul_le_mul (hcoef _) (hj k (by simpa using hk)) (norm_nonneg _) (norm_nonneg _)
  have hm := radialMahler_pos hp zero_lt_one
  have hd' : ‖(heat N (-h) P).eval z‖/radialMahler P 1 ≤
      (((N:ℝ)+1)*(‖P.eval y‖/radialMahler P 1))*‖hermiteValue N h j z‖ := by
    exact (div_le_div_of_nonneg_right hraw hm.le).trans_eq (by ring)
  have h' := ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hm.le) hd' (by positivity : 0 ≤ (N:ℝ)⁻¹))
  apply h'.trans
  simp only [Real.mul_rpow (by positivity : 0 ≤ ((N:ℝ)+1)*(‖P.eval y‖/radialMahler P 1)) (norm_nonneg _),
    Real.mul_rpow (by positivity : 0 ≤ (N:ℝ)+1) (div_nonneg (norm_nonneg _) hm.le),
    ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_mul' (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hm.le) _)]
  gcongr
  exact le_iSup_of_le (⟨y,hy⟩ : closedBall (0:ℂ) 1) le_rfl

/-- Every weak preparation of the uniform circle obeys the upper envelope of
the evolved monomial heights. Only the preparation hypothesis is imposed on the
coefficients, and the degree attaining the finite bound may vary arbitrarily. -/
theorem Prepares.circle_heat_limsup_subsequence {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : z.im ≠ 0) {idx : ℕ → ℕ} (hidx : StrictMono idx) :
    limsup (fun i => ENNReal.ofReal (normalizedModulus (idx i) (P (idx i)) (heat (idx i) (-h) (P (idx i))) z)) atTop ≤
      ⨆ s : Icc (0:ℝ) 1, ENNReal.ofReal (exp (heatMode h s z)) := by
  let U := fun n => ENNReal.ofReal (normalizedModulus n (P n) (heat n (-h) (P n)) z)
  obtain ⟨φ,hφ,hL⟩ := (MapClusterPt.limsup (u := U ∘ idx) (f := atTop)).tendsto_subseq
  choose j hj₀ hj using fun n : ℕ => (Finset.range (n+1)).exists_max_image
    (fun k => ‖hermiteValue n h k z‖) ⟨0,by simp⟩
  have hj' n : j n ≤ n := by simpa using hj₀ n
  have hmem (i : ℕ) : (j (idx (φ i)) : ℝ)/idx (φ i) ∈ Icc 0 1 := by
    exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hj' _) (by positivity)⟩
  obtain ⟨s,hs,ψ,hψ,hs'⟩ := isCompact_Icc.tendsto_subseq hmem
  let ρ := (idx ∘ φ) ∘ ψ
  have hρ : StrictMono ρ := (hidx.comp hφ).comp hψ
  have hfrac : Tendsto (fun i => (j (ρ i):ℝ)/ρ i) atTop (𝓝 s) := hs'
  have hc : Tendsto (fun i => ENNReal.ofReal (((ρ i:ℝ)+1)^((ρ i:ℝ)⁻¹)) *
      compactModulus (ρ i) (P (ρ i)) (P (ρ i)) (closedBall 0 1)) atTop (𝓝 1) := by
    have hcount := (ENNReal.continuous_ofReal.tendsto _).comp (count_root_tendsto_one.comp hρ.tendsto_atTop)
    simpa using ENNReal.Tendsto.mul hcount (Or.inr (by simp)) (hp.circle_diskModulus.comp hρ.tendsto_atTop) (Or.inl (by simp))
  have hbound (i : ℕ) := heat_mode_sum_bound (hp.1 (ρ i)).1 (hp.1 (ρ i)).2.le h z
    (j := j (ρ i)) (fun k hk => hj (ρ i) k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hmajor : ∃ f : ℕ → ℝ, (∀ i, ‖hermiteValue (ρ i) h (j (ρ i)) z‖^((ρ i:ℝ)⁻¹) ≤ f i) ∧
      Tendsto f atTop (𝓝 (exp (heatMode h s z))) := by
    rcases eq_or_lt_of_le hs.1 with he | he
    · subst s
      let B := 1+‖z‖+2*sqrt h
      have hB : 0 < B := by dsimp [B]; positivity
      refine ⟨fun i => B^((j (ρ i):ℝ)/ρ i),?_,?_⟩
      · intro i
        apply (rpow_le_rpow (norm_nonneg _) (small_mode_root_bound (hj' _) hh z) (by positivity : 0 ≤ (ρ i:ℝ)⁻¹)).trans_eq
        rw [← rpow_natCast,← rpow_mul hB.le]
        rfl
      · simpa [heatMode] using (tendsto_const_nhds (x := B)).rpow hfrac (Or.inl hB.ne')
    · exact ⟨_,fun i => le_rfl,hermite_mode_modulus_subsequence hρ hh he hs.2 (fun i => hj' _) hfrac hz⟩
  obtain ⟨f,hf,ht⟩ := hmajor
  apply le_trans _ (le_iSup_of_le (⟨s,hs⟩ : Icc (0:ℝ) 1) le_rfl)
  have htop : Tendsto (fun i => (ENNReal.ofReal (((ρ i:ℝ)+1)^((ρ i:ℝ)⁻¹)) *
      compactModulus (ρ i) (P (ρ i)) (P (ρ i)) (closedBall 0 1)) * ENNReal.ofReal (f i)) atTop
      (𝓝 (ENNReal.ofReal (exp (heatMode h s z)))) := by
    simpa using ENNReal.Tendsto.mul hc (Or.inl (by simp))
      ((ENNReal.continuous_ofReal.tendsto _).comp ht) (Or.inr (by simp))
  exact le_of_tendsto_of_tendsto (hL.comp hψ.tendsto_atTop) htop
    (Eventually.of_forall fun i => (hbound i).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hf i)) _))

theorem Prepares.circle_heat_limsup {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) {h : ℝ}
    (hh : 0 < h) {z : ℂ} (hz : z.im ≠ 0) :
    limsup (fun n => ENNReal.ofReal (normalizedModulus n (P n) (heat n (-h) (P n)) z)) atTop ≤
      ⨆ s : Icc (0:ℝ) 1, ENNReal.ofReal (exp (heatMode h s z)) :=
  hp.circle_heat_limsup_subsequence hh hz strictMono_id

/-- Any continuous upper bound on the mode envelope off the real axis bounds
the complete canonical limiting heat profile on the plane. -/
theorem Prepares.circle_heat_canonical_le {P : ℕ → ℂ[X]} (hp : Prepares P (angular 1)) {h : ℝ}
    (hh : 0 < h) {φ : ℕ → ℕ} (hφ : StrictMono φ) {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (φ i) (heat (φ i) (-h) (P (φ i)))) atTop (𝓝 η))
    (hs : Tendsto (fun i => logOffset (φ i) (P (φ i)) (heat (φ i) (-h) (P (φ i)))) atTop (𝓝 c))
    {G : ℂ → ℝ≥0∞} (hG : Continuous G) (hbound : ∀ z : ℂ, z.im ≠ 0 → ∀ s ∈ Icc (0:ℝ) 1,
      ENNReal.ofReal (exp (heatMode h s z)) ≤ G z) (z : ℂ) :
    EReal.exp (canonicalPotential η z + (c : EReal)) ≤ G z := by
  let Q := fun i => heat (φ i) (-h) (P (φ i))
  have hq (i : ℕ) : Q i ≠ 0 := heat_ne_zero _ (hp.1 _).1 _
  obtain ⟨ψ,hψ,hl⟩ := polynomial_modulus_ae_of_local_L1 (d := φ) (P := P ∘ φ) (Q := Q)
    (fun i => (hp.1 _).1) hq (fun R hR => inputNormalizedLog_local_L1 hq hw hs hR)
  have hreal : ∀ᵐ z : ℂ, z.im ≠ 0 := by
    have hp' : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).tendsto_ae.eventually (volume.ae_ne (0:ℝ))
    exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.tendsto_ae.eventually hp'
  apply canonical_modulus_le_continuous hG _ z
  filter_upwards [hl,hreal] with x hx hi
  have hh' := hp.circle_heat_limsup_subsequence hh hi (hφ.comp hψ)
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hx).limsup_eq]
  exact hh'.trans (iSup_le fun s => hbound _ hi _ s.property)

end ZeroEvolution

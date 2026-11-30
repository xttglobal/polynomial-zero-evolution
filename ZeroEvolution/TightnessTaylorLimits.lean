/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.TightnessTaylor
import ZeroEvolution.TightnessAELimits
import ZeroEvolution.ContactMaxima

noncomputable section
open Filter MeasureTheory Set Metric Real Polynomial
open scoped Topology
namespace ZeroEvolution

/-- A compactness or collapse profile with the a.e. limits of the
normalized polynomial moduli along the entire indexed sequence. -/
def HasModulusLimit (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) (F : ℂ → ℝ) : Prop :=
  IsModulusProfile d P Q F ∧ ∀ᵐ z : ℂ,
    Tendsto (fun i => normalizedModulus (d i) (P i) (Q i) z) atTop (𝓝 (F z))

theorem HasModulusLimit.subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {F : ℂ → ℝ}
    (h : HasModulusLimit d P Q F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    HasModulusLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ) F :=
  ⟨h.1.subsequence hφ,h.2.mono fun _ hz => hz.comp hφ.tendsto_atTop⟩

/-- Select the three Taylor-piece profiles and keep all their pointwise limits on
one common subsequence. All three allow the zero profile. -/
theorem joint_taylor_modulus_limits {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (P n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n) (k : ℕ → ℕ) (w : ℂ) :
    ∃ (φ : ℕ → ℕ) (L T H : ℂ → ℝ), StrictMono φ ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorLow (P (φ i)) w (k (φ i))) L ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorTail (P (φ i)) w (k (φ i))) T ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))) H := by
  obtain ⟨α,hα,ha⟩ := joint_taylor_compactness hp hd hd₀ k w
  let low := fun n => taylorLow (P n) w (k n)
  let tail := fun n => taylorTail (P n) w (k n)
  let high := fun n => X^(k n)*taylorTail (P n) w (k n)
  have step (Q : ℕ → ℂ[X]) (hQ : Q = low ∨ Q = tail ∨ Q = high) (ψ : ℕ → ℕ)
      (hψ : StrictMono ψ) : ∃ (θ : ℕ → ℕ) (F : ℂ → ℝ), StrictMono θ ∧
        HasModulusLimit (d ∘ (α ∘ ψ) ∘ θ) (P ∘ (α ∘ ψ) ∘ θ) (Q ∘ (α ∘ ψ) ∘ θ) F := by
    have hsub := polynomial_alternative_subsequence (d := d ∘ α) (P := P ∘ α) (Q := Q ∘ α) hψ (ha Q hQ)
    exact extract_modulus_profile (d := d ∘ (α ∘ ψ)) (P := P ∘ (α ∘ ψ)) (Q := Q ∘ (α ∘ ψ))
      (fun i => hp _) ((hα.comp hψ).tendsto_atTop.eventually hd₀) hsub
  obtain ⟨a,L,ha,hL⟩ := step low (Or.inl rfl) id strictMono_id
  obtain ⟨b,T,hb,hT⟩ := step tail (Or.inr (Or.inl rfl)) a ha
  obtain ⟨c,H,hc,hH⟩ := step high (Or.inr (Or.inr rfl)) (a ∘ b) (ha.comp hb)
  exact ⟨(α ∘ a ∘ b) ∘ c,L,T,H,((hα.comp ha).comp hb).comp hc,hL.subsequence (hb.comp hc),
    hT.subsequence hc,hH⟩

/-- Contact with the original input along Taylor cuts of every preparation.
The four moduli converge on one subsequence and have the same pairwise maxima. -/
theorem Prepares.taylor_contact_subsequence {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hp : Prepares P μ) (k : ℕ → ℕ) (w : ℂ) :
    ∃ (φ : ℕ → ℕ) (L T H : ℂ → ℝ), StrictMono φ ∧
      HasModulusLimit φ (P ∘ φ) (fun i => taylorLow (P (φ i)) w (k (φ i))) L ∧
      HasModulusLimit φ (P ∘ φ) (fun i => taylorTail (P (φ i)) w (k (φ i))) T ∧
      HasModulusLimit φ (P ∘ φ) (fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))) H ∧
      ∀ᵐ x : ℂ, Tendsto (fun i => normalizedModulus (φ i) (P (φ i)) (P (φ i)) (x+w)) atTop
        (𝓝 (exp (normalizedPotential μ (x+w)))) ∧
        max (L x) (H x) = max (L x) (exp (normalizedPotential μ (x+w))) ∧
        max (L x) (H x) = max (H x) (exp (normalizedPotential μ (x+w))) := by
  obtain ⟨α,hα,hI⟩ := weak_input_modulus_ae (fun i => (hp.1 i).1) hp.2
  obtain ⟨β,L,T,H,hβ,hL,hT,hH⟩ := joint_taylor_modulus_limits (P := P ∘ α) (d := α)
    (fun i => (hp.1 _).1) (fun i => (hp.1 _).2.le) (hα.tendsto_atTop.eventually_gt_atTop 0) (k ∘ α) w
  let φ := α ∘ β
  have hφ : StrictMono φ := hα.comp hβ
  refine ⟨φ,L,T,H,hφ,hL,hT,hH,?_⟩
  have htran := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving.tendsto_ae.eventually hI
  filter_upwards [htran,hL.2,hH.2] with x hx hl hh
  have hi : Tendsto (fun i => normalizedModulus (φ i) (P (φ i)) (P (φ i)) (x+w)) atTop
      (𝓝 (exp (normalizedPotential μ (x+w)))) := hx.comp hβ.tendsto_atTop
  refine ⟨hi,?_⟩
  let ev (Q : ℕ → ℂ[X]) (y : ℂ) (i : ℕ) : ℂ := (Q i).eval y / (radialMahler (P (φ i)) 1 : ℂ)
  have he (Q : ℕ → ℂ[X]) (y : ℂ) (i : ℕ) :
      ‖ev Q y i‖ ^ ((φ i : ℝ)⁻¹) = normalizedModulus (φ i) (P (φ i)) (Q i) y := by
    simp only [ev, normalizedModulus,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (radialMahler_pos (hp.1 _).1 zero_lt_one).le]
  let lo := fun i => taylorLow (P (φ i)) w (k (φ i))
  let hiP := fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))
  have hpow : Tendsto (fun i => (φ i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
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

end ZeroEvolution

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.ContactThreeValues
import ZeroEvolution.ContactMaximumMeasure
import ZeroEvolution.ContactOrder

noncomputable section
open MeasureTheory Set Metric Filter Real Polynomial
open scoped Topology Laplacian
namespace ZeroEvolution

/-- A compactly tested local polynomial height converges to the Riesz charge
of its limiting potential. Constants in the normalization integrate to zero. -/
private theorem height_riesz_limit {F : ℕ → ℂ → ℝ} (m : FiniteMeasure ℂ) (a : ℝ)
    (hF : ∀ n R, IntegrableOn (F n) (closedBall (0:ℂ) R))
    (hfm : ∀ n, Measurable (F n))
    (hl : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0:ℂ) R, |F n z-(normalizedPotential m z+a)|) atTop (𝓝 0))
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    (∀ n, Integrable (fun z : ℂ => F n z*(Δ ψ) z)) ∧
      Tendsto (fun n => ∫ z : ℂ, F n z*(Δ ψ) z) atTop (𝓝 (2*π*(∫ z, ψ z ∂(m:Measure ℂ)))) := by
  let T := Δ ψ
  have ht := continuous_test_laplacian hψ
  have hts := compactSupport_test_laplacian hψ hs
  obtain ⟨R,_,hD,C,hC⟩ := compact_test_disk_bounds ht hts
  refine ⟨fun n => (compact_test_error ht hD hC (hfm n).aestronglyMeasurable (hF n R).abs (.of_forall fun _ => le_rfl)).1,?_⟩
  have hG (r : ℝ) : IntegrableOn (fun z => normalizedPotential m z+a) (closedBall (0:ℂ) r) := by
    letI : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) r)) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    exact (normalizedPotential_integrableOn m r).add (integrable_const a)
  have h := local_L1_test_limit hF hG (fun n => (hfm n).aestronglyMeasurable)
    ((measurable_normalizedPotential m).add_const _).aestronglyMeasurable hl ht hts
  have h₁ := integrable_potential_test m ht hts
  have h₂ := (ht.integrable_of_hasCompactSupport (μ := volume) hts).const_mul a
  simpa only [add_mul, integral_add h₁ h₂,integral_const_mul,integral_test_laplacian_eq_zero hψ hs,
    mul_zero,add_zero,normalizedPotential_riesz_identity m hψ hs] using h

/-- The Eremenko–Fuglede–Sodin charge bound for polynomial triples in the
form required for Taylor recovery. The maximum and the three fibers are
local logarithmic limits with one common scalar normalization. -/
theorem polynomial_maximum_charge_le_three {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (A B : ℕ → ℂ[X]) (ha : ∀ i, A i ≠ 0) (hb : ∀ i, B i ≠ 0) (hp : ∀ i, A i+B i ≠ 0)
    (hA : ∀ i, (A i).natDegree ≤ d i) (hB : ∀ i, (B i).natDegree ≤ d i)
    (s : ℕ → ℝ) (m u v μ : FiniteMeasure ℂ) (cM cA cB cP : ℝ)
    (hM : ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0:ℂ) R,
      |(log (max ‖(A i).eval z‖ ‖(B i).eval z‖)-s i)/d i-(normalizedPotential m z+cM)|) atTop (𝓝 0))
    (h₁ : ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0:ℂ) R,
      |(log ‖(A i).eval z‖-s i)/d i-(normalizedPotential u z+cA)|) atTop (𝓝 0))
    (h₂ : ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0:ℂ) R,
      |(log ‖(B i).eval z‖-s i)/d i-(normalizedPotential v z+cB)|) atTop (𝓝 0))
    (h₃ : ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0:ℂ) R,
      |(log ‖(A i+B i).eval z‖-s i)/d i-(normalizedPotential μ z+cP)|) atTop (𝓝 0)) :
    (m:Measure ℂ) ≤ (u:Measure ℂ)+(v:Measure ℂ)+(μ:Measure ℂ) := by
  apply measure_le_of_smooth_tests
  intro ψ hψ hs hn
  let L (n : ℕ) (f : ℂ → ℝ) (z : ℂ) := (f z-s n)/(d n:ℝ)
  let h (Q : ℕ → ℂ[X]) (n : ℕ) := L n (fun z => log ‖(Q n).eval z‖)
  let M (n : ℕ) := L n (fun z => log (max ‖(A n).eval z‖ ‖(B n).eval z‖))
  let P (n : ℕ) := A n+B n
  have hInt (n : ℕ) (R : ℝ) (f : ℂ → ℝ) (hf : IntegrableOn f (closedBall (0:ℂ) R)) :
      IntegrableOn (L n f) (closedBall (0:ℂ) R) := by
    letI : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    exact (hf.sub (integrable_const _)).div_const _
  have hQ (Q : ℕ → ℂ[X]) (n : ℕ) (R : ℝ) := hInt n R (fun z => log ‖(Q n).eval z‖) (log_norm_poly_integrable _ _)
  have hmQ (Q : ℕ → ℂ[X]) (n : ℕ) : Measurable (h Q n) := by dsimp only [h,L]; fun_prop
  have hmM (n : ℕ) : Measurable (M n) := by dsimp only [M,L]; fun_prop
  obtain ⟨hMI,hMT⟩ := height_riesz_limit (F := M) m cM
    (fun n R => hInt n R _ (log_max_integrable _ _ _)) hmM hM hψ hs
  obtain ⟨hAI,hAT⟩ := height_riesz_limit (F := h A) u cA (hQ A) (hmQ A) h₁ hψ hs
  obtain ⟨hBI,hBT⟩ := height_riesz_limit (F := h B) v cB (hQ B) (hmQ B) h₂ hψ hs
  obtain ⟨hPI,hPT⟩ := height_riesz_limit (F := h P) μ cP (hQ P) (hmQ P) h₃ hψ hs
  have hlim := ((hMT.sub hAT).sub hBT).sub hPT
  have hcorr (n : ℕ) : (∫ z : ℂ, (2*s n/(d n:ℝ))*(Δ ψ) z) = 0 := by
    rw [integral_const_mul,integral_test_laplacian_eq_zero hψ hs,mul_zero]
  have hl := threeValue_gap_asymptotic hd A B ha hb hp hA hB hψ hs hn (hlim.congr (fun n => by
    have hi := ((continuous_test_laplacian hψ).integrable_of_hasCompactSupport (μ := volume)
      (compactSupport_test_laplacian hψ hs)).const_mul (2*s n/(d n:ℝ))
    let T := Δ ψ
    have eqn : (fun z => threeValueGap (A n) (B n) z*T z/(d n:ℝ)) = fun z =>
      (M n z*T z-h A n z*T z-h B n z*T z-h P n z*T z)-(2*s n/(d n:ℝ))*T z := by
      funext z; dsimp only [L,h,M,P,threeValueGap]; ring
    symm
    rw [← integral_div,eqn]
    dsimp only [T]
    have e1 := integral_sub (hMI n) (hAI n)
    have e2 := integral_sub ((hMI n).sub (hAI n)) (hBI n)
    have e3 := integral_sub (((hMI n).sub (hAI n)).sub (hBI n)) (hPI n)
    have e4 := integral_sub ((((hMI n).sub (hAI n)).sub (hBI n)).sub (hPI n)) hi
    simp only [Pi.sub_apply] at e2 e3 e4
    rw [e4,hcorr n,sub_zero,e3,e2,e1]))
  have hi (ν : Measure ℂ) [IsFiniteMeasure ν] : Integrable ψ ν := hψ.continuous.integrable_of_hasCompactSupport hs
  rw [integral_add_measure (hi _) (hi _),integral_add_measure (hi _) (hi _)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*π)).mp
  linarith

end ZeroEvolution

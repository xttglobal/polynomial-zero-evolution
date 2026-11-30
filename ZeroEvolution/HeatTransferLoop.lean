/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set Real Complex
namespace ZeroEvolution

/-- A positively oriented, smoothly parametrized Jordan loop surrounding
the real pole p. The continuous lifted angle winds once about that pole. -/
structure EnclosingLoop (p : ℝ) where
  path : ℝ → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) path
  periodic : Function.Periodic path 1
  simple : InjOn path (Ico 0 1)
  angle : ℝ → ℝ
  angle_cont : Continuous angle
  wind : ∀ v, angle (v+1)=angle v+2*Real.pi
  avoids : ∀ v, path v ≠ p
  re_eq : ∀ v, (path v).re = p+‖path v-p‖*Real.cos (angle v)
  im_eq : ∀ v, (path v).im = ‖path v-p‖*Real.sin (angle v)

end ZeroEvolution

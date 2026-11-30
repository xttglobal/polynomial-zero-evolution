/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroEvolution.CanonicalPotential
import ZeroEvolution.HeatTransferLoop

noncomputable section
open MeasureTheory Real
namespace ZeroEvolution

/-- The Taylor coefficient barrier uses all smooth simple loops making one
positive turn about the origin in the coordinate translated to the center. -/
def derivativeBarrier (μ : FiniteMeasure ℂ) (w : ℂ) (t : ℝ) : EReal :=
  ⨅ γ : EnclosingLoop 0, ⨆ u : ℝ, canonicalPotential μ (w+γ.path u) - ((t*log ‖γ.path u‖:ℝ):EReal)

end ZeroEvolution

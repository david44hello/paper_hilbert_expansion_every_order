-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

public import Mathlib.Analysis.Calculus.FDeriv.Partial

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

public import Mathlib.Topology.MetricSpace.Contracting

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Helpers for the global diagonal system, part A

Functions of two real variables with continuous partial derivatives, integrals along segments, and the linear Volterra
system in characteristic coordinates.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter

open scoped Topology ContDiff

/-- The linear form `(h₁, h₂) ↦ a h₁ + b h₂`. -/
noncomputable def lin2 (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem lin2_apply (a b : ℝ) (z : ℝ × ℝ) : lin2 a b z = a * z.1 + b * z.2 := by simp [lin2]

theorem diag_strict {f fa fb : ℝ × ℝ → ℝ} (ha : ∀ a b, HasDerivAt (fun x => f (x, b)) (fa (a, b)) a)
    (hb : ∀ a b, HasDerivAt (fun x => f (a, x)) (fb (a, b)) b) (hca : Continuous fa) (hcb : Continuous fb) (z : ℝ × ℝ) :
    HasStrictFDerivAt f (lin2 (fa z) (fb z)) z := by
  have hcs : ∀ {g : ℝ × ℝ → ℝ}, Continuous g →
      Continuous fun v : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (g v) := by
    intro g hg
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hg
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z) (f := fun a b => f (a, b))
    (f₁ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (fa (a, b)))
    (f₂ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (fb (a, b)))
    (Eventually.of_forall fun v => (ha v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (hb v.1 v.2).hasFDerivAt)
    (hcs hca).continuousAt (hcs hcb).continuousAt
  have he : lin2 (fa z) (fb z) = (ContinuousLinearMap.toSpanSingleton ℝ (fa z)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (fb z)) := by
    ext <;> simp [lin2]
  rw [he]
  exact h

/-! ### Regularity for the Volterra system -/

end GasFollowsEuler

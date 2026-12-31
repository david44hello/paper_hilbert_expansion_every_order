-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoRef

public import GasFollowsEuler.Steps.TwoBulk

public import GasFollowsEuler.Steps.TwoCorrAuxB

public import GasFollowsEuler.Steps.TwoCorrAuxC

public import GasFollowsEuler.Steps.LinInverse

public import GasFollowsEuler.Steps.CorrLinear

public import GasFollowsEuler.Steps.CorrCancel

import Mathlib.Tactic

@[expose] public section

/-!
# The correction for admissible references (Section 10.1)

The radius `R(t)`, the correction `φ` with the cut-off at `δ₂ R(t)`, its bounds (10.6) and (10.7), and the two identities (6.15) and
(6.16) of Chapman and Enskog for this cut-off.

The print takes `R = A^{-b}` with `A = min {ε, 1/t}`. This function has a corner at `t = 1/ε`. We take `R = (ε⁻¹ + t)^b`, which is smooth
and lies between `A^{-b}` and `2^b A^{-b}`, so that `∂_t φ` exists at all times.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Definitions -/

/-- The exponent `b ∈ (0, 1/400]` with `100 b ≤ ϖ`. -/
noncomputable def RefList.b (c : RefList) : ℝ := c.ϖ / 400

/-- A solution of `𝓛_M χ = ζ` as in Part I, whose first derivatives are in addition Lipschitz continuous with the same weight. This is
the part of Lemma 6.3 on the second derivatives. -/
structure IsLinSolution₂ (m : ℝ) (ζ χ : Vec3 → ℝ) : Prop extends IsLinSolution m ζ χ where
  lip : ∃ C : ℝ, ∀ v w : Vec3, ‖w - v‖ ≤ 1 → ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ C * ‖w - v‖ * ang v ^ m

/-! ### The radius -/

/-! ### The two functions `χ₁`, `χ₄` -/

/-- Lemma 6.3 for the two functions, with the Lipschitz bound for the first derivatives. -/
theorem exists_linSolutions₂ (H : CitedInputs) {m : ℝ} (hm : 2 < m) :
    ∃ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution₂ m zeta₁ χ₁ ∧ IsLinSolution₂ m zeta₄ χ₄ := by
  obtain ⟨o₁, o₄⟩ := LinInv.orth_zeta
  obtain ⟨χ₁, h₁⟩ := LinInv.solution H hm (LinInv.src_zeta₁ (by linarith)) o₁
  obtain ⟨χ₄, h₄⟩ := LinInv.solution H hm (LinInv.src_zeta₄ (by linarith)) o₄
  exact ⟨χ₁, χ₄, ⟨h₁, CorrTwo.lip_of_solution H hm (LinInv.src_zeta₁ (by linarith)) h₁⟩,
    ⟨h₄, CorrTwo.lip_of_solution H hm (LinInv.src_zeta₄ (by linarith)) h₄⟩⟩

/-! ### Bounds for the correction -/

open CorrAux CorrTwo

end GasFollowsEuler

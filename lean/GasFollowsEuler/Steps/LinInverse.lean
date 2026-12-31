-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartB_NearBase

public import GasFollowsEuler.Steps.LinInverseAuxH

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- **Lemma 3.2** for the two functions in the first correction: the equations `𝓛_M χ₁ = ζ₁` and `𝓛_M χ₄ = ζ₄` have
solutions that are orthogonal to `1`, `v`, `|v|²` and grow with their derivatives at most like `⟨v⟩^m`, for each `m > 2`. -/
theorem exists_linSolutions (H : CitedInputs) {m : ℝ} (hm : 2 < m) :
    ∃ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution m zeta₁ χ₁ ∧ IsLinSolution m zeta₄ χ₄ := by
  obtain ⟨o₁, o₄⟩ := LinInv.orth_zeta
  obtain ⟨χ₁, h₁⟩ := LinInv.solution H hm (LinInv.src_zeta₁ (by linarith)) o₁
  obtain ⟨χ₄, h₄⟩ := LinInv.solution H hm (LinInv.src_zeta₄ (by linarith)) o₄
  exact ⟨χ₁, χ₄, h₁, h₄⟩

end GasFollowsEuler

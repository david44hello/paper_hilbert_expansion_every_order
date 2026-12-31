-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ConvergeAux

public import GasFollowsEuler.Steps.CenteredWave

public import Mathlib.Analysis.Calculus.FDeriv.Partial

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace GasFollowsEuler.SpaceAux

open MeasureTheory Set Filter BoltzmannRelaxation ConvergeAux

open scoped ENNReal Topology

/-! ### The position of a fluid particle of the reference -/

theorem stateDist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

theorem stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  linarith [abs_sub_le S.ρ S'.ρ S''.ρ, abs_sub_le S.u S'.u S''.u, abs_sub_le S.θ S'.θ S''.θ]

/-! ### The mass coordinate of the gas and the position in the reference -/

/-! ### The reference and the centered wave in space -/

theorem box_mono {m B m' B' : ℝ} (hm : m' ≤ m) (hB : B ≤ B') {S : State} (h : S.InBox m B) : S.InBox m' B' :=
  ⟨hm.trans h.1, h.2.1.trans hB, h.2.2.1.trans hB, hm.trans h.2.2.2.1, h.2.2.2.2.trans hB⟩

end GasFollowsEuler.SpaceAux

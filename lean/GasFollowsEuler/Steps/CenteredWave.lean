-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.WaveRef

import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The fourth root between two bounds -/

/-- The fourth root of `η / k`, cut off at `a` and `b`. -/
private noncomputable def cr (a b k η : ℝ) : ℝ := max a (min b ((max 0 η / k) ^ (1 / 4 : ℝ)))

/-! ### The states of the wave -/

/-- The state of the wave with the two speeds of sound. -/
private noncomputable def ws (L R : State) (c₁ c₃ : ℝ) : State :=
  isentropic L (c₁ + c₃ - midSound L R) (L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R))

end GasFollowsEuler

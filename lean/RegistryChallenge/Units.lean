-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Tactic
public import RegistryChallenge.Imports
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Flows

@[expose] public section
set_option autoImplicit false

/-! The flow in the units of the mean free path. -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The flow in the units of the mean free path: the function `U(ε t, ε x)`. Its Maxwellian is `flowGas (scaleFlow ε U)`. -/
def scaleFlow (ε : ℝ) (U : ℝ → ℝ → State) (t x : ℝ) : State := U (ε * t) (ε * x)

end GasFollowsEuler

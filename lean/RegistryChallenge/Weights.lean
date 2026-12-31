-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Mathlib.Tactic
public import RegistryChallenge.Imports
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Flows
public import RegistryChallenge.Units
public import RegistryChallenge.Approximate

@[expose] public section
set_option autoImplicit false

/-! The weights in the conditions on density and mean velocity. -/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The weights `1`, `c₁`, `c₂`, `c₃` in (A3). -/
noncomputable def wt : Option (Fin 3) → Vec3 → ℝ
  | none, _ => 1
  | some i, c => c i

end HilbertExpansion

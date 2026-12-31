-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomNearAux

public import BoltzmannRelaxation.Proofs.PartB_NearBase
import all BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Core



import Mathlib.Tactic

@[expose] public section

/-! # The linear homogeneous flow decays exponentially for data with a Gaussian weight and with zero moments -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `g` is orthogonal to `1`, `v` and `|v|²`. -/
def ZM (g : Vec3 → ℝ) : Prop :=
  (∫ v, g v) = 0 ∧ (∫ v, g v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * g v) = 0

end GasFollowsEuler.HomNear

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAuxScale

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

import all GasFollowsEuler.Steps.LinStability

import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.Tactic

@[expose] public section

/-! # Existence of homogeneous solutions for all times -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### `Q` depends only on the class of a function -/

/-! ### Local solutions -/

lemma HomSol.mono {p t₀ : ℝ} {I J : Set ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p t₀ J φ g₀)
    (hIJ : I ⊆ J) : HomSol p t₀ I φ g₀ :=
  ⟨h.meas, fun t ht => h.nonneg t (hIJ ht), fun T hT => h.bounded T (hIJ hT), h.init,
    h.mild.mono fun _ hv t ht => hv t (hIJ ht)⟩

end GasFollowsEuler.HomAux

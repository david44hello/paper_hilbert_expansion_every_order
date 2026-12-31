-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.CitedCarleman

public import GasFollowsEuler.Steps.CitedGainLoss

public import GasFollowsEuler.Steps.CitedRegularity

public import GasFollowsEuler.Steps.CitedMaxwellians

public import GasFollowsEuler.Steps.CitedAveraging

public import GasFollowsEuler.Flows
public import GasFollowsEuler.Steps.HomogeneousAuxScale
public import GasFollowsEuler.Steps.HomogeneousAuxLin
public import GasFollowsEuler.Steps.HomogeneousAuxRelax
public import GasFollowsEuler.Steps.HomogeneousAuxEx
import GasFollowsEuler.Steps.ErrMomentsAux
public import BoltzmannRelaxation.Proofs.PartA_Main
public import GasFollowsEuler.Steps.HomFreeAux

public import GasFollowsEuler.Steps.Uniqueness
import GasFollowsEuler.Steps.HomNearAuxD

@[expose] public section

/-!
# The theorems that the paper cites

The paper cites them from the literature. Here they are proved, so that the main theorems need no hypothesis of this kind.
-/

namespace GasFollowsEuler

/-- The published theorems on the collision operator and on velocity averaging that the paper uses. -/
theorem citedInputs : CitedInputs where
  carleman := carleman_representation
  gainLoss := gain_loss carleman_representation
  gainRegularity := gain_regularity
  maxwellians := boltzmann_equation_solutions
  averaging := velocity_averaging

end GasFollowsEuler

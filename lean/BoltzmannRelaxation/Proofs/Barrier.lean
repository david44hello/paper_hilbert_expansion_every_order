-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

@[expose] public section

/-!
# Estimates for the gain term with Carleman's representation
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology

lemma measurable_ang : Measurable ang := by
  unfold ang angR
  fun_prop

end BoltzmannRelaxation

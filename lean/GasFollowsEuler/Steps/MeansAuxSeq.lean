-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAuxQ

public import GasFollowsEuler.Steps.MeansAuxRigid

public import GasFollowsEuler.Steps.MeansAuxVel
public import GasFollowsEuler.Steps.MassCoord
public import GasFollowsEuler.Steps.Global

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: the gas near points `(t_n, a_n)` with `t_n → ∞`
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The gas at the time `t`, seen from the point `a`. -/
def sh (f : ℝ → Phase → ℝ) (t a : ℝ) : Phase → ℝ := fun z => f t (a + z.1, z.2)

section

variable {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref} {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma measurable_sh (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) (t a : ℝ) : Measurable (sh f t a) :=
  hf.sol.meas.comp (by fun_prop : Measurable fun z : Phase => (t, (a + z.1, z.2)))

end

end GasFollowsEuler.MeansAux

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface


public import GasFollowsEuler.Steps.WaveRefAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The centered wave in the mass coordinate, as a function of `η = y / t`: `(τ, u, θ)` is constant for `η ≤ -𝖼(L)` and for
`η ≥ 𝖼(R)`, and `η = -𝖼` in the first and `η = 𝖼` in the third wave, where `𝖼 = ρ c` is the speed of sound in this
coordinate. On an isentrope `ρ` is a multiple of `c³`, so that `𝖼` is a multiple of `c⁴`. -/
noncomputable def massWave (L R : State) (η : ℝ) : State :=
  let k := L.ρ / L.sound ^ 3
  let c₁ := max (midSound L R) (min L.sound ((max 0 (-η) / k) ^ (1 / 4 : ℝ)))
  let c₃ := max (midSound L R) (min R.sound ((max 0 η / k) ^ (1 / 4 : ℝ)))
  isentropic L (c₁ + c₃ - midSound L R) (L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R))

end GasFollowsEuler

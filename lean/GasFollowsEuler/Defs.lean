-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Proofs.PartA_H_K

public import Mathlib.Analysis.Calculus.ContDiff.Basic

public import Mathlib.Analysis.Calculus.Deriv.Basic

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Definitions for *A Planar Hard-Sphere Boltzmann Gas Follows Euler's Equations Until the First Shock*

The gas depends on one space variable `x ∈ ℝ` and on the velocity `v ∈ ℝ³`. The hard-sphere collision operator `Q`,
the Maxwellians and the weight `⟨v⟩` are those of the companion library `BoltzmannRelaxation`.
-/

namespace GasFollowsEuler

open MeasureTheory Set BoltzmannRelaxation

open scoped ENNReal

/-! ### Functions of the velocity -/

/-- The unit vector in the direction of the `x`-axis. -/
noncomputable def e1 : Vec3 := stdBasis 0

/-- The density `ρ = ∫ g dv`. -/
noncomputable def dens (g : Vec3 → ℝ) : ℝ := ∫ v, g v

/-- The flux of mass `ρ u = ∫ v₁ g dv`. -/
noncomputable def massFlux (g : Vec3 → ℝ) : ℝ := ∫ v, v 0 * g v

/-- The mean velocity `U = ρ⁻¹ ∫ v g dv`. -/
noncomputable def meanV (g : Vec3 → ℝ) : Vec3 := (dens g)⁻¹ • ∫ v, g v • v

/-- The temperature `θ = (3 ρ)⁻¹ ∫ |v - U|² g dv`. -/
noncomputable def tempV (g : Vec3 → ℝ) : ℝ := (3 * dens g)⁻¹ * ∫ v, ‖v - meanV g‖ ^ 2 * g v

/-- The Maxwellian `M_g` with the density, the mean velocity and the temperature of `g`. -/
noncomputable def locMax (g : Vec3 → ℝ) : Vec3 → ℝ := maxwellian (dens g) (meanV g) (tempV g)

/-- The density `h[a|b] = a log (a / b) - a + b` of the relative entropy. -/
noncomputable def relDensity (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

/-- The entropy production `𝔇(g) = ¼ ∫ |v - w| (g'g'_* - g g_*) log (g'g'_* / (g g_*))`. -/
noncomputable def entProd (g : Vec3 → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * dissipTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb

/-- The logarithmic mean of two positive numbers. It is `y` for `y = z`, and `0` if only one of them is zero. -/
noncomputable def logMean (y z : ℝ) : ℝ :=
  if y = z then y else if y ≤ 0 ∨ z ≤ 0 then 0 else (z - y) / (Real.log z - Real.log y)

/-- `Δφ = φ(v') + φ(w') - φ(v) - φ(w)`. -/
noncomputable def collDiff (φ : Vec3 → ℝ) (v w σ : Vec3) : ℝ :=
  φ (vPost v w σ) + φ (wPost v w σ) - φ v - φ w

/-- The integrand `(z - y - Λ d)² / Λ` of `𝔇_φ`, where `Λ` is the logarithmic mean of `y` and `z`. It is infinite if
only one of the two numbers is zero, and zero if both are. -/
noncomputable def sqTerm (y z d : ℝ) : ℝ≥0∞ :=
  if y = 0 ∧ z = 0 then 0
  else if y ≤ 0 ∨ z ≤ 0 then ⊤
  else ENNReal.ofReal ((z - y - logMean y z * d) ^ 2 / logMean y z)

/-- `𝔇_φ = ¼ ∫ |v - w| (g'g'_* - g g_* - θ⁻¹ Λ Δφ)² / Λ`, the entropy production with the completed square. -/
noncomputable def entProdCorr (θb : ℝ) (φ g : Vec3 → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * sqTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1))
      (collDiff φ v w σ.1 / θb) ∂sphereProb

/-- `𝖠_g = (4 θ)⁻¹ ∫ |v - w| g g_* (Δφ)²`. -/
noncomputable def quadForm (θb : ℝ) (φ g : Vec3 → ℝ) : ℝ :=
  (4 * θb)⁻¹ * ∫ q : (Vec3 × Vec3) × Sphere2,
    ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure

/-! ### Functions of `(x, v)` and solutions -/

/-- The phase space `ℝ × ℝ³` of a gas whose state depends on one space variable. -/
abbrev Phase := ℝ × Vec3

/-- The essential supremum of `⟨v⟩^p |g(x, v)|` over all `(x, v)`, written `sup_x ‖g(x, ·)‖_p` in the papers. -/
noncomputable def phaseNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) volume

/-- The relative entropy `H(f | g) = ∫∫ (f log (f / g) - f + g) dv dx`. For `f ≥ 0` and `g > 0` its integrand is not negative. -/
noncomputable def relEnt (f g : Phase → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (relDensity (f z) (g z))

/-- `f` is a solution of `∂_t f + v₁ ∂_x f = ε⁻¹ Q(f, f)` for the times in `I`, with the datum `f₀` at the time `t₀`:
it is measurable, not negative for the times in `I`, bounded in `‖·‖_p` on `[t₀, T]` for each `T` in `I`, and along almost every free path
`(t, x + (t - t₀) v₁, v)` it is the integral of its derivative `ε⁻¹ Q(f, f)`. -/
structure IsSolution (ε p t₀ : ℝ) (I : Set ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ∈ I, ∀ z, 0 ≤ f t z
  bounded : ∀ T ∈ I, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume] f₀
  mild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ I,
    IntervalIntegrable (fun s => Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2) volume t₀ t ∧
    f t (z.1 + (t - t₀) * z.2 0, z.2) =
      f t₀ z + ε⁻¹ * ∫ s in t₀..t, Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2

/-- `y` is the mass coordinate of the gas: `∂_x y = ρ`, `∂_t y = -ρ u` and `y(t₀, x₀) = 0`, in integrated form. -/
structure IsMassCoord (t₀ x₀ : ℝ) (I : Set ℝ) (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) : Prop where
  base : y t₀ x₀ = 0
  space : ∀ t ∈ I, ∀ x x' : ℝ, y t x' - y t x = ∫ r in x..x', dens (fun v => f t (r, v))
  time : ∀ᵐ x : ℝ, ∀ t ∈ I, y t x - y t₀ x = -∫ s in t₀..t, massFlux (fun v => f s (x, v))
  cont : ContinuousOn (Function.uncurry y) (I ×ˢ univ)

/-! ### States of the gas and the centered rarefaction wave -/

/-- A state of the gas: density, velocity in the direction of the `x`-axis, and temperature. -/
@[ext] structure State where
  ρ : ℝ
  u : ℝ
  θ : ℝ

namespace State

/-- The Maxwellian of a state. -/
noncomputable def gas (S : State) : Vec3 → ℝ := maxwellian S.ρ (S.u • e1) S.θ

/-- The speed of sound `c = (5 θ / 3)^{1/2}`. -/
noncomputable def sound (S : State) : ℝ := Real.sqrt (5 / 3 * S.θ)

/-- The state lies in the box of all states with density and temperature in `[m, B]` and velocity in `[-B, B]`. -/
def InBox (m B : ℝ) (S : State) : Prop :=
  m ≤ S.ρ ∧ S.ρ ≤ B ∧ |S.u| ≤ B ∧ m ≤ S.θ ∧ S.θ ≤ B

end State

/-- The speed of sound of the constant state between the two rarefaction waves that connect `L` with `R`. -/
noncomputable def midSound (L R : State) : ℝ := (L.sound + R.sound) / 2 - (R.u - L.u) / 6

/-- The state on the isentrope of `L` with the speed of sound `c` and the velocity `u`. -/
noncomputable def isentropic (L : State) (c u : ℝ) : State where
  ρ := L.ρ * (c / L.sound) ^ 3
  u := u
  θ := 3 / 5 * c ^ 2

/-- The constant state between the two waves. -/
noncomputable def midState (L R : State) : State :=
  isentropic L (midSound L R) (L.u + 3 * (L.sound - midSound L R))

/-- The equations of Euler with the adiabatic exponent `5/3` connect `L` at `-∞` with `R` at `+∞` by a rarefaction wave
of the first family, by one of the third family, or by both with a constant state between them, without vacuum: the
entropy is the same, and the state in the middle has a positive speed of sound that is at most the ones of `L` and `R`. -/
structure RarefactionConnected (L R : State) : Prop where
  ρL : 0 < L.ρ
  θL : 0 < L.θ
  ρR : 0 < R.ρ
  θR : 0 < R.θ
  entropy : L.θ * L.ρ ^ (-(2 / 3) : ℝ) = R.θ * R.ρ ^ (-(2 / 3) : ℝ)
  noVacuum : 0 < midSound L R
  first : midSound L R ≤ L.sound
  third : midSound L R ≤ R.sound

/-! ### The reference in the mass coordinate -/

/-- Specific volume, velocity and temperature of a flow as functions of the time and the mass coordinate. -/
structure Ref where
  τ : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  θ : ℝ → ℝ → ℝ

namespace Ref

/-- The state of the reference at `(t, y)`. -/
noncomputable def state (R : Ref) (t y : ℝ) : State := ⟨(R.τ t y)⁻¹, R.u t y, R.θ t y⟩

/-- The Maxwellian of the reference at `(t, y)`. -/
noncomputable def gas (R : Ref) (t y : ℝ) : Vec3 → ℝ := (R.state t y).gas

/-- The slope `𝖺 = ∂_y ū`. -/
noncomputable def a (R : Ref) (t y : ℝ) : ℝ := deriv (R.u t) y

/-- The slope `∂_y θ̄`. -/
noncomputable def b (R : Ref) (t y : ℝ) : ℝ := deriv (R.θ t) y

/-- The pressure `p̄ = θ̄ / τ̄`. -/
noncomputable def pres (R : Ref) (t y : ℝ) : ℝ := R.θ t y / R.τ t y

/-- The entropy `s̄ = log τ̄ + (3/2) log θ̄`. It does not depend on the time. -/
noncomputable def ent (R : Ref) (t y : ℝ) : ℝ := Real.log (R.τ t y) + 3 / 2 * Real.log (R.θ t y)

/-- The error `𝗋₀ = ∂_t ū + ∂_y p̄` in the equation for the velocity. -/
noncomputable def r₀ (R : Ref) (t y : ℝ) : ℝ := deriv (fun s => R.u s y) t + deriv (R.pres t) y

/-- The sum of the absolute values of the second derivatives of `k` in `(t, y)`. -/
noncomputable def second (k : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  |deriv (fun s => deriv (fun s' => k s' y) s) t| + |deriv (fun s => deriv (k s) y) t| + |deriv (deriv (k t)) y|

end Ref

/-- The numbers in the bounds for a reference. -/
structure RefConst where
  m : ℝ
  B : ℝ
  C : ℝ
  α : ℝ
  l₀ : ℝ
  Cl : ℝ → ℝ

/-- The numbers in the bounds for a reference are admissible. -/
structure RefConst.Good (c : RefConst) : Prop where
  m_pos : 0 < c.m
  m_le : c.m ≤ 1
  one_le_B : 1 ≤ c.B
  one_le_C : 1 ≤ c.C
  α_pos : 0 < c.α
  one_lt_l₀ : 1 < c.l₀
  Cl_nonneg : ∀ l, 0 ≤ c.Cl l

/-- `R` is a reference for the times `t₀ ≤ t ≤ T`: a smooth solution of the equations of Euler in the mass coordinate, up to
the error `𝗋₀` in the equation for the velocity. All its slopes are bounded by `A(t, y) ≥ 0`, and `𝗋` bounds `A²`, the error
`𝗋₀` and all second derivatives. These are the bounds in Lemma 2.2. The slope `∂_y ū` may have both signs, and the entropy
may depend on `y`. For a rarefaction wave `A` is the slope itself. -/
structure IsRef (c : RefConst) (t₀ T : ℝ) (R : Ref) (A r : ℝ → ℝ → ℝ) : Prop where
  smooth_τ : ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.τ) (t, y)
  smooth_u : ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.u) (t, y)
  smooth_θ : ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.θ) (t, y)
  box_τ : ∀ t ∈ Icc t₀ T, ∀ y, c.m ≤ R.τ t y ∧ R.τ t y ≤ c.B
  box_u : ∀ t ∈ Icc t₀ T, ∀ y, |R.u t y| ≤ c.B
  box_θ : ∀ t ∈ Icc t₀ T, ∀ y, c.m ≤ R.θ t y ∧ R.θ t y ≤ c.B
  mass : ∀ t ∈ Icc t₀ T, ∀ y, deriv (fun s => R.τ s y) t = R.a t y
  energy : ∀ t ∈ Icc t₀ T, ∀ y, deriv (fun s => R.θ s y) t = -(2 / 3) * R.pres t y * R.a t y
  A_meas : Measurable (Function.uncurry A)
  A_nonneg : ∀ t ∈ Icc t₀ T, ∀ y, 0 ≤ A t y
  slopes : ∀ t ∈ Icc t₀ T, ∀ y, |R.a t y| + |deriv (R.τ t) y| + |R.b t y| ≤ c.C * A t y
  A_le : ∀ t ∈ Icc t₀ T, ∀ y, A t y ≤ c.C / t
  A_int : ∀ t ∈ Icc t₀ T, ∀ l ≥ 1, (∫⁻ y, ENNReal.ofReal (A t y ^ l)) ≤ ENNReal.ofReal (c.Cl l * t ^ (1 - l))
  r_meas : Measurable (Function.uncurry r)
  r_lower : ∀ t ∈ Icc t₀ T, ∀ y,
    A t y ^ 2 + |R.r₀ t y| + Ref.second R.τ t y + Ref.second R.u t y + Ref.second R.θ t y ≤ r t y
  r₀_le : ∀ t ∈ Icc t₀ T, ∀ y, |R.r₀ t y| ≤ c.C * A t y
  r_le : ∀ t ∈ Icc t₀ T, ∀ y, r t y ≤ c.C
  r_int₁ : ∀ t ∈ Icc t₀ T, (∫⁻ y, ENNReal.ofReal (r t y)) ≤ ENNReal.ofReal c.C
  r_sup : ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t ∈ Icc t₀ T, ∀ y, r t y ≤ g t) ∧
    (∫⁻ t in Icc t₀ T, ENNReal.ofReal (g t)) ≤ ENNReal.ofReal (c.C * t₀ ^ (-c.α))
  r_int : ∀ l ≥ c.l₀, (∫⁻ t in Icc t₀ T, (∫⁻ y, ENNReal.ofReal (r t y ^ l)) ^ (1 / l)) ≤
    ENNReal.ofReal (c.Cl l * t₀ ^ (-c.α))

/-- The reference as a function of `(t, x, v)`, taken at the mass coordinate `y(t, x)` of the gas. -/
noncomputable def refGas (R : Ref) (y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) : ℝ := R.gas t (y t z.1) z.2

/-- The weighted relative entropy `𝓔(t) = ∫∫ θ̄ h[f | M̄] dv dx`. -/
noncomputable def weightedEnt (R : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (R.θ t (y t z.1) * relDensity (f t z) (refGas R y t z))

end GasFollowsEuler

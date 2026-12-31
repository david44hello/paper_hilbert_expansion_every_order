-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Defs

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Auxiliary notions for the proofs

The cited theorems of others as one named hypothesis, the macroscopic quantities in the balance of the entropy, the
linearized collision operator, the first correction of Chapman and Enskog with its cut-off, and the hypotheses on the
entropy and its production under which the norm of a solution is bounded.
-/

namespace GasFollowsEuler

open MeasureTheory Set BoltzmannRelaxation

open scoped ENNReal

/-! ### Theorems of others -/

/-- **Golse, Lions, Perthame and Sentis (1988), velocity averaging** on `(0, 1) × ℝ × ℝ³`: let `g_n` be measurable with
`0 ≤ g_n ≤ W`, let `g_n` solve `∂_t g_n + v₁ ∂_x g_n = 0` along almost every free path, and let `g_n` converge to `G`
weakly-`*` in `L^∞`. Then for every continuous `φ(v)` with compact support the averages `∫ g_n φ dv` converge to
`∫ G φ dv` in `L¹((1/4, 3/4) × (-L, L))`, for every `L`. -/
def GLPSLine : Prop :=
  ∀ W : ℝ, 0 ≤ W → ∀ (gn : ℕ → ℝ → Phase → ℝ) (G : ℝ → Phase → ℝ),
    (∀ n, Measurable (Function.uncurry (gn n))) → Measurable (Function.uncurry G) →
    (∀ n t z, 0 ≤ gn n t z ∧ gn n t z ≤ W) → (∀ t z, 0 ≤ G t z ∧ G t z ≤ W) →
    (∀ n, ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, gn n t (z.1 + t * z.2 0, z.2) = gn n 0 z) →
    (∀ ψ : ℝ × Phase → ℝ, IntegrableOn ψ (Ioo (0 : ℝ) 1 ×ˢ univ) volume →
      Filter.Tendsto (fun n => ∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), gn n q.1 q.2 * ψ q) Filter.atTop
        (nhds (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), G q.1 q.2 * ψ q))) →
    ∀ (φ : Vec3 → ℝ) (L : ℝ), Continuous φ → HasCompactSupport φ →
      Filter.Tendsto
        (fun n => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioo (-L) L,
          ENNReal.ofReal |∫ v : Vec3, (gn n q.1 (q.2, v) - G q.1 (q.2, v)) * φ v|)
        Filter.atTop (nhds 0)

/-- The published theorems of others that the proofs use: Zhu's form of Carleman's representation and Zhu's bound for the
gain term, the regularity of the gain term (Bouchut and Desvillettes), the characterization of Maxwellians and of
collision invariants (Cercignani, Illner and Pulvirenti), and velocity averaging. -/
structure CitedInputs : Prop where
  carleman : ZhuCarlemanZ5
  gainLoss : ZhuGainLossZ4
  gainRegularity : BDGainCompactness
  maxwellians : CIPChapter3
  averaging : GLPSLine

/-! ### Functions of the velocity with a bound for the norm -/

/-- `g ≥ 0` is measurable and `‖g‖_p ≤ W`. -/
structure VelAdm (p W : ℝ) (g : Vec3 → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ v, 0 ≤ g v
  bound : weightedSupENNVel p g ≤ ENNReal.ofReal W

/-- `‖g‖_{(k)} = ∫ ⟨v⟩^k |g| dv`. -/
noncomputable def wInt (k : ℝ) (g : Vec3 → ℝ) : ℝ := ∫ v, ang v ^ k * |g v|

/-! ### The macroscopic part of the balance of the entropy -/

/-- The mean velocity `u = ρ⁻¹ ∫ v₁ g dv` in the direction of the `x`-axis. -/
noncomputable def velU (g : Vec3 → ℝ) : ℝ := massFlux g / dens g

/-- The stress `σ = ∫ (v₁ - u)² g dv - ρ θ`. -/
noncomputable def stress (g : Vec3 → ℝ) : ℝ := (∫ v, (v 0 - velU g) ^ 2 * g v) - dens g * tempV g

/-- `∫ (v₁ - u) g log g dv`. -/
noncomputable def entFlux (g : Vec3 → ℝ) : ℝ := ∫ v, (v 0 - velU g) * (g v * Real.log (g v))

/-- The pressure `p(τ, s) = τ^{-5/3} e^{2s/3}` as a function of the specific volume and the entropy. -/
noncomputable def pressureFn (τ s : ℝ) : ℝ := τ ^ (-(5 / 3) : ℝ) * Real.exp (2 * s / 3)

/-- `p(τ, s | τ̄, s̄) = p(τ, s) - p̄ - p_τ (τ - τ̄) - p_s (s - s̄)` with `p_τ = -5p̄/(3τ̄)` and `p_s = 2p̄/3`. -/
noncomputable def relPressure (τ s τb sb : ℝ) : ℝ :=
  pressureFn τ s - pressureFn τb sb + 5 / 3 * (pressureFn τb sb / τb) * (τ - τb)
    - 2 / 3 * pressureFn τb sb * (s - sb)

/-- The entropy `s = log τ + (3/2) log θ` of the state of `g`. -/
noncomputable def gasEnt (g : Vec3 → ℝ) : ℝ := -Real.log (dens g) + 3 / 2 * Real.log (tempV g)

/-- `𝖯 = ρ (p(τ, s | τ̄, s̄) + (2/3) p̄ (s - s_f))`, where `ρ (s - s_f) = ∫ h[g | M_g] dv`, and `𝖯 = 5p̄/(3τ̄)` in vacuum. -/
noncomputable def macroP (τb sb : ℝ) (g : Vec3 → ℝ) : ℝ :=
  if dens g = 0 then 5 / 3 * (pressureFn τb sb / τb)
  else dens g * relPressure (dens g)⁻¹ (gasEnt g) τb sb
    + 2 / 3 * pressureFn τb sb * ∫ v, relDensity (g v) (locMax g v)

/-- The right side of the identity for the entropy relative to the reference, without the term `-θ̄ 𝔇`. -/
noncomputable def balance (R : Ref) (t y : ℝ) (g : Vec3 → ℝ) : ℝ :=
  -(R.a t y * macroP (R.τ t y) (R.ent t y) g) - dens g * R.a t y * stress g + dens g * R.b t y * entFlux g
    - (massFlux g - dens g * R.u t y) * R.r₀ t y

/-- The density `θ̄ h[f | M̄]` of the weighted entropy. -/
noncomputable def wEnt (R : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  R.θ t (y t z.1) * relDensity (f t z) (refGas R y t z)

/-- `𝖾 = ∫ h[g | M] dv`. -/
noncomputable def velEnt (g M : Vec3 → ℝ) : ℝ := ∫ v, relDensity (g v) (M v)

/-! ### The linearized operator and the first correction -/

/-- The Maxwellian with density one, mean velocity zero and temperature one. -/
noncomputable def stdGas : Vec3 → ℝ := maxwellian 1 0 1

/-- The linearized collision operator `𝓛_M k = -∫ |v - w| M(w) Δk dσ dw`, so that `2 Q(M, M k) = -M 𝓛_M k`. -/
noncomputable def linL (M k : Vec3 → ℝ) (v : Vec3) : ℝ :=
  -∫ w : Vec3, ∫ σ : Sphere2, ‖v - w‖ * M w * collDiff k v w σ.1 ∂sphereProb

/-- `k` is orthogonal to `1`, `v` and `|v|²` with the weight `M`. -/
def OrthInv (M k : Vec3 → ℝ) : Prop :=
  (∫ v, M v * k v = 0) ∧ (∀ i : Fin 3, ∫ v, M v * k v * v i = 0) ∧ (∫ v, M v * k v * ‖v‖ ^ 2 = 0)

/-- One of the two functions `χ₁`, `χ₄`: it solves `𝓛_M χ = ζ`, is orthogonal to the null space, and it and its
derivatives grow at most like `⟨v⟩^m`. -/
structure IsLinSolution (m : ℝ) (ζ χ : Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 χ
  eq : ∀ v, linL stdGas χ v = ζ v
  orth : OrthInv stdGas χ
  bound : ∃ C : ℝ, ∀ v, |χ v| ≤ C * ang v ^ m ∧ ‖fderiv ℝ χ v‖ ≤ C * ang v ^ m ∧ |fderiv ℝ χ v v| ≤ C * ang v ^ m

/-- `ζ₁ = v₁² - |v|²/3`. -/
noncomputable def zeta₁ (v : Vec3) : ℝ := v 0 ^ 2 - ‖v‖ ^ 2 / 3

/-- `ζ₄ = v₁ (|v|² - 5) / 2`. -/
noncomputable def zeta₄ (v : Vec3) : ℝ := v 0 * (‖v‖ ^ 2 - 5) / 2

/-- `χ^R(v) = ϑ₀(|v| / R) χ(v)` with a smooth function `ϑ₀` that is one on `[0, 1]` and zero on `[2, ∞)`. -/
noncomputable def cutAt (Rc : ℝ) (χ : Vec3 → ℝ) (v : Vec3) : ℝ := Real.smoothTransition (2 - ‖v‖ / Rc) * χ v

/-- The bound `R(t) = t₀^β e^{β (t - t₀)}` for the velocities. -/
noncomputable def cutRadius (β t₀ t : ℝ) : ℝ := t₀ ^ β * Real.exp (β * (t - t₀))

/-- `φ = -θ̄^{1/2} 𝖺 χ₁^R(c̃) - ∂_yθ̄ χ₄^R(c̃)` with `c̃ = θ̄^{-1/2} (v - ū e₁)`. -/
noncomputable def corrector (χ₁ χ₄ : Vec3 → ℝ) (Rc a b θ u : ℝ) (v : Vec3) : ℝ :=
  -(Real.sqrt θ * a * cutAt Rc χ₁ ((Real.sqrt θ)⁻¹ • (v - u • e1)))
    - b * cutAt Rc χ₄ ((Real.sqrt θ)⁻¹ • (v - u • e1))

/-- The first correction for the reference `R` at `(t, y)`. -/
noncomputable def corr (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ t y : ℝ) (v : Vec3) : ℝ :=
  corrector χ₁ χ₄ (cutRadius β t₀ t) (R.a t y) (R.b t y) (R.θ t y) (R.u t y) v

/-- The exponent `m = min {3, (p - 2) / 2}`. -/
noncomputable def growthExp (p : ℝ) : ℝ := min 3 ((p - 2) / 2)

/-! ### Hypotheses on the entropy and its production -/

/-- The total entropy production `∫_s^t ∫ 𝔇 dx dt'`. -/
noncomputable def totalProd (f : ℝ → Phase → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc s t, ∫⁻ x : ℝ, entProd (fun v => f r (x, v))

/-- The hypothesis on the entropy in Proposition 4.3: relative to Maxwellians with parameters in a fixed box, which may depend on `(t, x)`, the entropy
is at most `H₁`, and the entropy production in a time interval `J` is at most `H₁ + κ |J|`. -/
structure EntropyHyp (m B H₁ κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (S : ℝ → ℝ → State) : Prop where
  meas : Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2)
  box : ∀ t ∈ Icc t₀ T, ∀ x, (S t x).InBox m B
  ent : ∀ t ∈ Icc t₀ T, relEnt (f t) (fun z => (S t z.1).gas z.2) ≤ ENNReal.ofReal H₁
  prod : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → totalProd f s t ≤ ENNReal.ofReal (H₁ + κ * (t - s))

/-- The collision frequency along the free paths has on each time interval of the length `T₁` at least the integral `ℓ`. -/
def LossBound (T₁ ℓ t₀ T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (t₀ + T₁) T,
    ℓ ≤ ∫ s in (t - T₁)..t, nu (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2

/-- The splitting of a solution into a part that decays in time and one that decays fast in the velocity. -/
def TailSplit (p q W γ t₀ T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → Phase → ℝ, Measurable (Function.uncurry f₁) ∧ Measurable (Function.uncurry f₂) ∧
    (∀ t z, 0 ≤ f₁ t z ∧ 0 ≤ f₂ t z) ∧
    ∀ t ∈ Icc t₀ T, (∀ᵐ z : Phase ∂volume, f t z = f₁ t z + f₂ t z) ∧
      phaseNorm p (f₁ t) ≤ ENNReal.ofReal (W * Real.exp (-γ * (t - t₀))) ∧ phaseNorm q (f₂ t) ≤ ENNReal.ofReal W

/-- The distance of two states: the sum of the distances of the densities, the velocities and the temperatures. -/
noncomputable def stateDist (S S' : State) : ℝ := |S.ρ - S'.ρ| + |S.u - S'.u| + |S.θ - S'.θ|

/-! ### The errors in the balance -/

/-- `g` is the sum of a part with `‖·‖_p ≤ μ` and one with `‖·‖_13 ≤ W`. -/
def SplitAdm (p W μ : ℝ) (g : Vec3 → ℝ) : Prop :=
  ∃ g₁ g₂ : Vec3 → ℝ, VelAdm p μ g₁ ∧ VelAdm 13 W g₂ ∧ g =ᵐ[volume] fun v => g₁ v + g₂ v

/-- The derivative `∂_t φ + V ∂_y φ` of the correction, where `V(v)` is a function of the velocity. -/
noncomputable def corrDeriv (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ t y : ℝ) (V : Vec3 → ℝ) (v : Vec3) : ℝ :=
  deriv (fun s => corr R χ₁ χ₄ β t₀ s y v) t + V v * deriv (fun y' => corr R χ₁ χ₄ β t₀ t y' v) y

/-- `𝖱₁`, the difference of two terms that vanishes for `f = M̄`. -/
noncomputable def err₁ (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ t y : ℝ) (g : Vec3 → ℝ) : ℝ :=
  quadForm (R.θ t y) (corr R χ₁ χ₄ β t₀ t y) g - quadForm (R.θ t y) (corr R χ₁ χ₄ β t₀ t y) (R.gas t y)
    - (∫ v, g v * corrDeriv R χ₁ χ₄ β t₀ t y (fun v => v 0 * dens g - massFlux g) v)
    + ∫ v, R.gas t y v * corrDeriv R χ₁ χ₄ β t₀ t y (fun v => (R.τ t y)⁻¹ * (v 0 - R.u t y)) v

/-- `𝖱₂ = ∫ Q(f, f) φ dv - ρ 𝖺 σ + ρ ∂_yθ̄ ∫ (v₁ - u) f log f dv`. -/
noncomputable def err₂ (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ t y : ℝ) (g : Vec3 → ℝ) : ℝ :=
  (∫ v, Q g v * corr R χ₁ χ₄ β t₀ t y v) - dens g * R.a t y * stress g + dens g * R.b t y * entFlux g

/-- `𝖱₃ = -ρ (u - ū) 𝗋₀`. -/
noncomputable def err₃ (R : Ref) (t y : ℝ) (g : Vec3 → ℝ) : ℝ := -((massFlux g - dens g * R.u t y) * R.r₀ t y)

/-- The bound for the sum of all errors at a point, where `e = 𝖾(t, x)` and `A`, `r` are the bounds for the reference. -/
noncomputable def errBound (α β γ t₀ t A r e : ℝ) : ℝ :=
  t₀ ^ (8 * β) * (r * e ^ α + A ^ 2 * e + A ^ 2 * e ^ (1 / 2 : ℝ) + A ^ (5 / 2 : ℝ))
    + A * (Real.exp (-(α * γ * (t - t₀))) + cutRadius β t₀ t ^ (-α)) * e ^ α + (A + r) * cutRadius β t₀ t ^ (-α)

/-- `∫_s^t ∫ 𝔇_φ dx dt'`. -/
noncomputable def corrProd (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (s t : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ r in Icc s t, ∫⁻ x : ℝ,
    entProdCorr (R.θ r (y r x)) (corr R χ₁ χ₄ β t₀ r (y r x)) (fun v => f r (x, v))

end GasFollowsEuler

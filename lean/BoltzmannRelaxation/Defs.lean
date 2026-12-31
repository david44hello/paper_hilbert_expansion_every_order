-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.MeasureTheory.Constructions.HaarToSphere

public import Mathlib.MeasureTheory.Function.EssSup

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Core definitions

Concrete Mathlib definitions for the hard-sphere Boltzmann equation on the one-dimensional torus
`𝕋 = ℝ/ℤ` and three-dimensional torus `𝕋³ = (ℝ/ℤ)³` with velocity space `ℝ³`, following
*Hard-Sphere Boltzmann Gases Varying in One Direction Relax Exponentially Fast, However Far From
Equilibrium They Start* (version 1).

All external published or preprint inputs (Zhu `arXiv:2612.02164v1`, Golse--Lions--Perthame--Sentis
1988, Bouchut--Desvillettes 1998, Cercignani--Illner--Pulvirenti 1994, Deng--Hani--Ma
`arXiv:2503.01800`) are formulated as explicit typed hypotheses using these concrete definitions;
no custom `axiom` declarations are used anywhere in the project.
-/

namespace BoltzmannRelaxation

open MeasureTheory

open scoped ENNReal RealInnerProductSpace

/-! ### Spaces and measures -/

/-- Three-dimensional velocity space `ℝ³` with the Euclidean norm. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- One-dimensional unit torus `𝕋 = ℝ/ℤ` with Haar probability measure. -/
abbrev Torus1 := AddCircle (1 : ℝ)

/-- Three-dimensional unit torus `𝕋³ = (ℝ/ℤ)³` with product Haar probability measure. -/
abbrev Torus3 := Fin 3 → AddCircle (1 : ℝ)

/-- Unit sphere `𝕊² ⊂ ℝ³`. -/
noncomputable abbrev Sphere2 := Metric.sphere (0 : Vec3) 1

/-- Standard surface area measure on `𝕊²` (total mass `4π`, via `Measure.toSphere`). -/
noncomputable def sphereArea : Measure Sphere2 :=
  (volume : Measure Vec3).toSphere

/-- Uniform probability measure `dσ` on `𝕊²` (total mass `1`). -/
noncomputable def sphereProb : Measure Sphere2 :=
  (sphereArea Set.univ)⁻¹ • sphereArea

/-- Scalar Japanese bracket `⟨r⟩ = (1 + r²)^{1/2}`. -/
noncomputable def angR (r : ℝ) : ℝ :=
  Real.sqrt (1 + r ^ 2)

/-- Velocity Japanese bracket `⟨v⟩ = (1 + |v|²)^{1/2}`. -/
noncomputable def ang (v : Vec3) : ℝ :=
  angR ‖v‖

/-! ### Hard-sphere collision kinematics and operators -/

/-- Post-collisional velocity `v' = (v + w)/2 + (|v - w|/2) σ`. -/
noncomputable def vPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ

/-- Post-collisional partner velocity `w' = (v + w)/2 - (|v - w|/2) σ`. -/
noncomputable def wPost (v w σ : Vec3) : Vec3 :=
  (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ

/-- Hard-sphere gain operator `Q⁺(g, h)(v) = ∫_{ℝ³ × 𝕊²} |v - w| g(v') h(w') dw dσ`. -/
noncomputable def Qplus (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ∫ σ : Sphere2,
    ‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb

/-- Extended-real gain integral `Q⁺(g, h)(v) ∈ [0, ∞]` for nonnegative functions. -/
noncomputable def QplusENN (g h : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ * (g (vPost v w σ.1) * h (wPost v w σ.1))) ∂sphereProb

/-- Collision frequency `ν_g(v) = ∫_{ℝ³} |v - w| g(w) dw`. -/
noncomputable def nu (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ w : Vec3, ‖v - w‖ * g w

/-- Hard-sphere collision operator `Q(g, g) = Q⁺(g, g) - g ν_g`. -/
noncomputable def Q (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  Qplus g g v - g v * nu g v

/-- Symmetric bilinear collision operator `Q(g, h) = ½(Q⁺(g,h) + Q⁺(h,g) - g ν_h - h ν_g)`. -/
noncomputable def Qbilin (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (Qplus g h v + Qplus h g v - g v * nu h v - h v * nu g v)

/-! ### Explicit measurable orthonormal frame on `ω^⊥` for the Carleman formula -/

/-- Standard basis vector `e_i ∈ ℝ³`. -/
noncomputable def stdBasis (i : Fin 3) : Vec3 :=
  EuclideanSpace.single i (1 : ℝ)

/-- Cross product on `Vec3`. -/
noncomputable def cross3 (a b : Vec3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

/-- First orthonormal basis vector in `ω^⊥` for `ω ∈ 𝕊²`. -/
noncomputable def orthoE1 (ω : Vec3) : Vec3 :=
  let ref : Vec3 := if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0
  let proj : Vec3 := ref - (inner ℝ ref ω) • ω
  (‖proj‖)⁻¹ • proj

/-- Second orthonormal basis vector in `ω^⊥` for `ω ∈ 𝕊²`. -/
noncomputable def orthoE2 (ω : Vec3) : Vec3 :=
  cross3 ω (orthoE1 ω)

/-- Unit vector in `𝕊² ∩ ω^⊥` parameterized by angle `θ ∈ (0, 2π]`. -/
noncomputable def orthoDir (ω : Sphere2) (θ : ℝ) : Vec3 :=
  Real.cos θ • orthoE1 ω.1 + Real.sin θ • orthoE2 ω.1

/-! ### Weighted norms, Maxwellians, moments, entropy, and dissipation -/

/-- Weighted essential supremum norm `‖g‖_p` on `𝕋 × ℝ³` as an `ℝ≥0∞`. -/
noncomputable def weightedSupENN1D (p : ℝ) (g : Torus1 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|)) volume

/-- Weighted essential supremum norm `‖g‖_p` on `𝕋³ × ℝ³` as an `ℝ≥0∞`. -/
noncomputable def weightedSupENN3D (p : ℝ) (g : Torus3 × Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun xv : Torus3 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g xv|)) volume

/-- Weighted essential supremum norm `‖g‖_p` on `ℝ³` as an `ℝ≥0∞`. -/
noncomputable def weightedSupENNVel (p : ℝ) (g : Vec3 → ℝ) : ℝ≥0∞ :=
  essSup (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) volume

/-- Real-valued weighted supremum norm `‖g‖_p` on `ℝ³`. -/
noncomputable def weightedNormVel (p : ℝ) (g : Vec3 → ℝ) : ℝ :=
  (weightedSupENNVel p g).toReal

/-- Global Maxwellian with mass `m₀ > 0`, mean velocity `u ∈ ℝ³`, and temperature `temp > 0`. -/
noncomputable def maxwellian (m0 : ℝ) (u : Vec3) (temp : ℝ) (v : Vec3) : ℝ :=
  m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * temp))

/-- Total mass of a planar distribution `g : 𝕋 × ℝ³ → ℝ`. -/
noncomputable def mass1D (g : Torus1 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, g xv

/-- Total momentum of a planar distribution `g : 𝕋 × ℝ³ → ℝ`. -/
noncomputable def momentum1D (g : Torus1 × Vec3 → ℝ) : Vec3 :=
  ∫ xv : Torus1 × Vec3, g xv • xv.2

/-- Total kinetic energy `∫ |v|² g dx dv` of a planar distribution `g : 𝕋 × ℝ³ → ℝ`. -/
noncomputable def energy1D (g : Torus1 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, ‖xv.2‖ ^ 2 * g xv

/-- Relative entropy `H(g | M) = ∫ (g log(g / M) - g + M) dv dx` on `𝕋 × ℝ³`. -/
noncomputable def relEntropy1D (g : Torus1 × Vec3 → ℝ) (M : Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus1 × Vec3, (g xv * Real.log (g xv / M xv.2) - g xv + M xv.2)

/-- Entropy-dissipation integrand `(y - z) log(y / z) ∈ [0, ∞]`, equal to `0` if `y = z = 0`
and `⊤` if exactly one of `y, z` vanishes (Lemma 3.1 / `lem:H`). -/
noncomputable def dissipTerm (y z : ℝ) : ℝ≥0∞ :=
  if y = 0 ∧ z = 0 then 0
  else if y ≤ 0 ∨ z ≤ 0 then ⊤
  else ENNReal.ofReal ((y - z) * Real.log (y / z))

/-- Entropy dissipation functional `𝔇(g) ∈ [0, ∞]` on `𝕋 × ℝ³` (eq. (3.1)). -/
noncomputable def dissipation1D (g : Torus1 × Vec3 → ℝ) : ℝ≥0∞ :=
  (1 / 4 : ℝ≥0∞) *
    ∫⁻ x : Torus1, ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        dissipTerm (g (x, v) * g (x, w))
          (g (x, vPost v w σ.1) * g (x, wPost v w σ.1))
      ∂sphereProb

/-! ### Mild solutions on `𝕋 × ℝ³` and `𝕋³ × ℝ³` -/

/-- Characteristic shift on `𝕋`: `x ↦ x + t v₁`. -/
def shift1D (t : ℝ) (xv : Torus1 × Vec3) : Torus1 × Vec3 :=
  (xv.1 + ((t * xv.2 0 : ℝ) : Torus1), xv.2)

/-- Characteristic shift on `𝕋³`: `x ↦ x + t v`. -/
def shift3D (t : ℝ) (xv : Torus3 × Vec3) : Torus3 × Vec3 :=
  (fun i => xv.1 i + ((t * xv.2 i : ℝ) : Torus1), xv.2)

/-- A nonnegative mild solution of the planar hard-sphere Boltzmann equation
`∂_t f + v₁ ∂_x f = Q(f, f)` on `[0, ∞) × 𝕋 × ℝ³`, bounded in `‖·‖_p` on bounded time intervals
(Section 2.1). -/
structure IsMildPlanarSol (p : ℝ) (f : ℝ → Torus1 × Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ≥ 0, ∀ xv, 0 ≤ f t xv
  bounded_on_Icc : ∀ T ≥ 0, ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, weightedSupENN1D p (f t) ≤ ENNReal.ofReal M
  mild_eq : ∀ᵐ xv : Torus1 × Vec3 ∂volume, ∀ t ≥ 0,
    IntervalIntegrable
      (fun s => Q (fun u => f s ((shift1D s xv).1, u)) xv.2) volume 0 t ∧
    f t (shift1D t xv) =
      f 0 xv + ∫ s in (0 : ℝ)..t, Q (fun u => f s ((shift1D s xv).1, u)) xv.2

/-- Standing assumptions on planar initial data `f₀` and its associated Maxwellian `M`
(Section 2.1): `p > 6`, `f₀ ≥ 0` measurable, positive mass, `‖f₀‖_p < ∞`, and `M` is the
Maxwellian with the mass, momentum, and energy of `f₀`. -/
structure PlanarDatum (p : ℝ) (f0 : Torus1 × Vec3 → ℝ)
    (m0 : ℝ) (u : Vec3) (temp : ℝ) : Prop where
  hp : 6 < p
  meas : Measurable f0
  nonneg : ∀ xv, 0 ≤ f0 xv
  hm0 : 0 < m0
  htemp : 0 < temp
  finite_norm : weightedSupENN1D p f0 < ⊤
  eq_mass : mass1D f0 = m0
  eq_momentum : momentum1D f0 = m0 • u
  eq_energy : energy1D f0 = m0 * (‖u‖ ^ 2 + 3 * temp)

/-! ### Barrier function `Ψ_R` (Section 4, eq. (4.2)) -/

/-- The Gaussian-tail barrier `Ψ_R(v)` of Section 4 (eq. (4.2)):
`Ψ_R(v) = C_* ⟨v⟩⁻¹²` for `|v| ≤ R`, and
`Ψ_R(v) = C_* ⟨R⟩⁻¹² (|v|/R)⁻³ exp(-6(|v|²/R² - 1))` for `|v| > R`. -/
noncomputable def barrierPsi (Cstar R : ℝ) (v : Vec3) : ℝ :=
  if ‖v‖ ≤ R then
    Cstar * ang v ^ (-12 : ℝ)
  else
    Cstar * angR R ^ (-12 : ℝ) * (‖v‖ / R) ^ (-3 : ℝ) *
      Real.exp (-6 * (‖v‖ ^ 2 / R ^ 2 - 1))

/-! ### Theorems of Zhu (`arXiv:2612.02164v1`), as statements -/

/-- **Zhu (`arXiv:2612.02164v1`), eq. (4.1) (Carleman representation, eq. (3.5) of the companion paper):**
For all nonnegative measurable `g, h : ℝ³ → ℝ` and every `v ∈ ℝ³`,
`Q⁺(g, h)(v) = (1/π) ∫_{𝕊²} ∫_{𝕊² ∩ ω^⊥} ∫₀^∞ ∫₀^∞ s g(v + sω) r h(v + re) dr ds de dω`
as extended-real integrals. -/
def ZhuCarlemanZ5 : Prop :=
  ∀ (g h : Vec3 → ℝ), Measurable g → Measurable h →
    (∀ v, 0 ≤ g v) → (∀ v, 0 ≤ h v) →
    ∀ v : Vec3,
      QplusENN g h v =
        ENNReal.ofReal (1 / Real.pi) *
          ∫⁻ ω : Sphere2,
            (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ∫⁻ s in Set.Ioi (0 : ℝ),
                ∫⁻ r in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (s * g (v + s • ω.1) * (r * h (v + r • orthoDir ω θ))))
            ∂sphereArea

/-- **Zhu (`arXiv:2612.02164v1`), Lemma 4.1 (eq. (3.3) of the companion paper):**
For every `p > 6`, there exist `η ∈ (0, 1/2)` and `C_p > 0` depending only on `p` such that
for every nonnegative measurable `F : ℝ³ → ℝ` with `‖⟨·⟩^p F‖_∞ < ∞` and every `v ∈ ℝ³`,
`⟨v⟩^p Q⁺(F, F)(v) ≤ ‖⟨·⟩^p F‖_∞ [(1 - η) ν_F(v) + C_p ∫_{⟨w⟩ ≥ η ⟨v⟩} |w₁ - v₁| F(w) dw]`. -/
def ZhuGainLossZ4 : Prop :=
  ∀ p : ℝ, 6 < p →
    ∃ η Cp : ℝ, 0 < η ∧ η < (1 / 2 : ℝ) ∧ 0 < Cp ∧
      ∀ (F : Vec3 → ℝ), Measurable F → (∀ v, 0 ≤ F v) →
        weightedSupENNVel p F < ⊤ →
        ∀ v : Vec3,
          ang v ^ p * Qplus F F v ≤
            weightedNormVel p F *
              ((1 - η) * nu F v +
                Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w},
                  |w 0 - v 0| * F w)

/-! ### Three-dimensional moments, lifting, and spatial flux norm (Sections 5–6) -/

/-- Total mass of a three-dimensional distribution `h : 𝕋³ × ℝ³ → ℝ`. -/
noncomputable def mass3D (h : Torus3 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus3 × Vec3, h xv

/-- Total momentum of a three-dimensional distribution `h : 𝕋³ × ℝ³ → ℝ`. -/
noncomputable def momentum3D (h : Torus3 × Vec3 → ℝ) : Vec3 :=
  ∫ xv : Torus3 × Vec3, h xv • xv.2

/-- Total kinetic energy `∫ |v|² h dx dv` of a three-dimensional distribution `h : 𝕋³ × ℝ³ → ℝ`. -/
noncomputable def energy3D (h : Torus3 × Vec3 → ℝ) : ℝ :=
  ∫ xv : Torus3 × Vec3, ‖xv.2‖ ^ 2 * h xv

/-- `M_h = maxwellian m0 u temp` has the same mass, momentum, and energy as `h₀` on `𝕋³ × ℝ³`. -/
structure HasMoments3D (h0 : Torus3 × Vec3 → ℝ) (m0 : ℝ) (u : Vec3) (temp : ℝ) : Prop where
  hm0 : 0 < m0
  htemp : 0 < temp
  eq_mass : mass3D h0 = m0
  eq_momentum : momentum3D h0 = m0 • u
  eq_energy : energy3D h0 = m0 * (‖u‖ ^ 2 + 3 * temp)

/-! ### Further published theorems, as statements -/

/-- **Bouchut–Desvillettes (1998), Theorem 2.1 (`α = 1`):**
For hard spheres in dimension three, `Q⁺(g, g)` gains one derivative in `v`: there is an
absolute constant `C > 0` such that for every nonnegative measurable `g : ℝ³ → ℝ` with
`∫ (1 + |v|)⁴ g(v)² dv < ∞` and every velocity shift `h ∈ ℝ³`,
`‖Q⁺(g, g)(· + h) - Q⁺(g, g)‖_{L²(ℝ³)}² ≤ C |h|² (∫ (1 + |v|)⁴ g(v)² dv)²`. -/
def BDGainCompactness : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (g : Vec3 → ℝ), Measurable g → (∀ v, 0 ≤ g v) →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) < ⊤ →
      ∀ h : Vec3,
        (∫⁻ v : Vec3, ENNReal.ofReal ((Qplus g g (v + h) - Qplus g g v) ^ 2)) ≤
          ENNReal.ofReal (C * ‖h‖ ^ 2) *
            (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) ^ 2

/-- **Cercignani–Illner–Pulvirenti (1994), Chapter 3** (used in `prop:L1` Step 3 & `lem:grad`(ii)):
(i) Every measurable `g > 0` with finite mass and energy satisfying `g(v)g(w) = g(v')g(w')` a.e.
is a.e. a Maxwellian;
(ii) Every measurable collision invariant `u(v') + u(w') = u(v) + u(w)` a.e. is a.e. of the form
`a + ⟨b, v⟩ + c |v|²`. -/
structure CIPChapter3 : Prop where
  maxwellian_of_boltzmann_eq :
    ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 < g v) →
      Integrable g → Integrable (fun v => ‖v‖ ^ 2 * g v) →
      (∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
        g vwσ.1.1 * g vwσ.1.2 = g (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) * g (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1)) →
      ∃ (m0 : ℝ) (u : Vec3) (temp : ℝ), 0 < m0 ∧ 0 < temp ∧ g =ᵐ[volume] maxwellian m0 u temp
  collision_invariant :
    ∀ u : Vec3 → ℝ, Measurable u →
      (∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
        u (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) + u (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1) =
          u vwσ.1.1 + u vwσ.1.2) →
      ∃ (a c : ℝ) (b : Vec3), ∀ᵐ v : Vec3 ∂volume,
        u v = a + inner ℝ b v + c * ‖v‖ ^ 2

/-! ### Newtonian hard-sphere particle system and Deng–Hani–Ma input (Section 7) -/

end BoltzmannRelaxation

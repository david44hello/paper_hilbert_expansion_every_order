-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import GasFollowsEuler.Steps.ExpandingRefAux

import Mathlib.Tactic

@[expose] public section

/-!
# Admissible references (Section 9.3)

A reference whose slope is at most a constant times `A(t) = min {ε, 1 / t}` with a small number `ε` that does not depend on
the initial time, for all times `t ≥ 0`. The reference `IsRef` of Part I needs `t₀ ≥ 1`, and its errors are small if `t₀` is
large. Here all errors are small if `ε` is small. On every compact
time interval an admissible reference, translated in time, is a reference of Part I with some constants. These constants are
not uniform, and so this serves only for the statements that some quantity is finite and for identities.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The bound for the slope -/

/-- `A(t) = min {ε, 1 / t}` for `t > 0` and `A(0) = ε`. -/
noncomputable def slopeA (ε t : ℝ) : ℝ := ε / max 1 (ε * t)

/-! ### Norms in the mass coordinate and the function `𝗋` -/

/-- `sup_y |k(y)|`, with values in `[0, ∞]`. -/
noncomputable def supY (k : ℝ → ℝ) : ℝ≥0∞ := ⨆ y, ENNReal.ofReal |k y|

/-- The norm of `k` in `L²(dy)`, with values in `[0, ∞]`. -/
noncomputable def normY (k : ℝ → ℝ) : ℝ≥0∞ := (∫⁻ y, ENNReal.ofReal (k y ^ 2)) ^ (1 / 2 : ℝ)

/-- `𝗋`, the sum of `𝖺²` and of the absolute values of all second derivatives of `τ̄`, `ū` and `θ̄` in `(t, y)`. Different from the
bound `r` in `IsRef`, the function `𝗋₀` is not a part of it. -/
noncomputable def Ref.rr (R : Ref) (t y : ℝ) : ℝ :=
  R.a t y ^ 2 + Ref.second R.τ t y + Ref.second R.u t y + Ref.second R.θ t y

theorem Ref.second_nonneg' (k : ℝ → ℝ → ℝ) (t y : ℝ) : 0 ≤ Ref.second k t y := by unfold Ref.second; positivity

/-- The reference with the origin of the time moved to `-s`. -/
def Ref.shift (R : Ref) (s : ℝ) : Ref := ⟨fun t => R.τ (t + s), fun t => R.u (t + s), fun t => R.θ (t + s)⟩

/-! ### Admissible references -/

/-- *The list* in Section 9.3: a compact set `𝖪` of states, here a box with specific volume and temperature in `[m, B]` and velocity
in `[-B, B]`, the number `ϖ`, and the constants `C_*` and `C_{*,l}`. -/
structure RefList where
  m : ℝ
  B : ℝ
  ϖ : ℝ
  C : ℝ
  Cl : ℝ → ℝ

/-- The numbers in the list are admissible. -/
structure RefList.Good (c : RefList) : Prop where
  m_pos : 0 < c.m
  m_le : c.m ≤ 1
  one_le_B : 1 ≤ c.B
  ϖ_pos : 0 < c.ϖ
  ϖ_le : c.ϖ ≤ 1
  one_le_C : 1 ≤ c.C
  Cl_nonneg : ∀ l, 0 ≤ c.Cl l

/-- The condition (H1) for the times in `J`: it holds for the smooth wave. -/
structure RefH1 (C ε : ℝ) (J : Set ℝ) (R : Ref) : Prop where
  slope : ∀ t ∈ J, ∀ y, R.rr t y ≤ C * ε * R.a t y
  sup : ∀ t ∈ J, ∀ y, R.rr t y ≤ C * slopeA ε t ^ (3 / 2 : ℝ)
  norm : ∀ t ∈ J, normY (R.rr t) ≤ ENNReal.ofReal (C * slopeA ε t ^ (5 / 4 : ℝ))

/-- The condition (H2) for the times in `J`: it holds for expanding flows. -/
structure RefH2 (C ϖ ε : ℝ) (J : Set ℝ) (R : Ref) : Prop where
  slope : ∀ t ∈ J, ∀ y, R.rr t y ^ 2 ≤ C * ε ^ 3 * R.a t y
  time : ∀ t ∈ J, t ≤ (ε ^ 2)⁻¹
  int : (∫⁻ t in J, (supY (R.rr t) + normY (R.rr t))) ≤ ENNReal.ofReal (C * ε ^ (ϖ / 2))

/-- **An admissible reference** with the slope `ε` for the times in `J` (Section 9.3). In the paper `J = [0, T_r)`, here `J` is any
interval of times `t ≥ 0`. The three equations are (6.3), where the equation for the velocity is the definition of `𝗋₀`. -/
structure IsAdmRef (c : RefList) (δ₁ ε : ℝ) (J : Set ℝ) (R : Ref) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  conn : J.OrdConnected
  nonneg : ∀ t ∈ J, 0 ≤ t
  smooth_τ : ∀ t ∈ J, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.τ) (t, y)
  smooth_u : ∀ t ∈ J, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.u) (t, y)
  smooth_θ : ∀ t ∈ J, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.θ) (t, y)
  box_τ : ∀ t ∈ J, ∀ y, c.m ≤ R.τ t y ∧ R.τ t y ≤ c.B
  box_u : ∀ t ∈ J, ∀ y, |R.u t y| ≤ c.B
  box_θ : ∀ t ∈ J, ∀ y, c.m ≤ R.θ t y ∧ R.θ t y ≤ c.B
  entropy : ∃ sb : ℝ, ∀ t ∈ J, ∀ y, R.ent t y = sb
  mass : ∀ t ∈ J, ∀ y, deriv (fun s => R.τ s y) t = R.a t y
  energy : ∀ t ∈ J, ∀ y, deriv (fun s => R.θ s y) t = -(2 / 3) * R.pres t y * R.a t y
  a_nonneg : ∀ t ∈ J, ∀ y, 0 ≤ R.a t y
  a_le : ∀ t ∈ J, ∀ y, R.a t y ≤ c.C * slopeA ε t
  slopes : ∀ t ∈ J, ∀ y, |deriv (R.τ t) y| + |R.b t y| + |R.r₀ t y| ≤ c.C * R.a t y
  a_int : ∀ t ∈ J, ∀ l ≥ 1, (∫⁻ y, ENNReal.ofReal (R.a t y ^ l)) ≤ ENNReal.ofReal (c.Cl l * slopeA ε t ^ (l - 1))
  rr_le : ∀ t ∈ J, ∀ y, R.rr t y ≤ c.C
  rr_int : ∀ t ∈ J, (∫⁻ y, ENNReal.ofReal (R.rr t y)) ≤ ENNReal.ofReal c.C
  cond : RefH1 c.C ε J R ∨ RefH2 c.C c.ϖ ε J R
  r₀_norm : (∫⁻ t in J, normY (R.r₀ t)) ≤ ENNReal.ofReal (c.C * ε ^ (-(1 / 2) : ℝ))
  r₀_sup : (∫⁻ t in J, supY (R.r₀ t)) ≤ ENNReal.ofReal δ₁

/-- What the pointwise bounds of Section 10 use of the reference near one point `(t, y)`: the equations and the bounds (a) at this
point, and `𝗋² ≤ C ε 𝖺`, which follows from (H1) and from (H2). Nothing is supposed about other points, so that Section 12 can use
the pointwise bounds for the two waves beside a contact discontinuity. -/
structure AdmAt (c : RefList) (ε : ℝ) (R : Ref) (t y : ℝ) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  t_nonneg : 0 ≤ t
  smooth_τ : ContDiffAt ℝ 2 (Function.uncurry R.τ) (t, y)
  smooth_u : ContDiffAt ℝ 2 (Function.uncurry R.u) (t, y)
  smooth_θ : ContDiffAt ℝ 2 (Function.uncurry R.θ) (t, y)
  box_τ : c.m ≤ R.τ t y ∧ R.τ t y ≤ c.B
  box_u : |R.u t y| ≤ c.B
  box_θ : c.m ≤ R.θ t y ∧ R.θ t y ≤ c.B
  mass : deriv (fun s => R.τ s y) t = R.a t y
  energy : deriv (fun s => R.θ s y) t = -(2 / 3) * R.pres t y * R.a t y
  a_nonneg : 0 ≤ R.a t y
  a_le : R.a t y ≤ c.C * slopeA ε t
  slopes : |deriv (R.τ t) y| + |R.b t y| + |R.r₀ t y| ≤ c.C * R.a t y
  rr_sq : R.rr t y ^ 2 ≤ c.C ^ 3 * ε * R.a t y

namespace IsAdmRef

variable {c : RefList} {δ₁ ε : ℝ} {J : Set ℝ} {R : Ref}

/-- A part of the time interval. -/
theorem mono (h : IsAdmRef c δ₁ ε J R) {J' : Set ℝ} (hJ : J' ⊆ J) (hc : J'.OrdConnected) : IsAdmRef c δ₁ ε J' R where
  ε_pos := h.ε_pos
  ε_le := h.ε_le
  conn := hc
  nonneg := fun t ht => h.nonneg t (hJ ht)
  smooth_τ := fun t ht => h.smooth_τ t (hJ ht)
  smooth_u := fun t ht => h.smooth_u t (hJ ht)
  smooth_θ := fun t ht => h.smooth_θ t (hJ ht)
  box_τ := fun t ht => h.box_τ t (hJ ht)
  box_u := fun t ht => h.box_u t (hJ ht)
  box_θ := fun t ht => h.box_θ t (hJ ht)
  entropy := by
    obtain ⟨sb, hs⟩ := h.entropy
    exact ⟨sb, fun t ht => hs t (hJ ht)⟩
  mass := fun t ht => h.mass t (hJ ht)
  energy := fun t ht => h.energy t (hJ ht)
  a_nonneg := fun t ht => h.a_nonneg t (hJ ht)
  a_le := fun t ht => h.a_le t (hJ ht)
  slopes := fun t ht => h.slopes t (hJ ht)
  a_int := fun t ht => h.a_int t (hJ ht)
  rr_le := fun t ht => h.rr_le t (hJ ht)
  rr_int := fun t ht => h.rr_int t (hJ ht)
  cond := by
    rcases h.cond with h1 | h2
    · exact Or.inl ⟨fun t ht => h1.slope t (hJ ht), fun t ht => h1.sup t (hJ ht), fun t ht => h1.norm t (hJ ht)⟩
    · exact Or.inr ⟨fun t ht => h2.slope t (hJ ht), fun t ht => h2.time t (hJ ht), (lintegral_mono_set hJ).trans h2.int⟩
  r₀_norm := (lintegral_mono_set hJ).trans h.r₀_norm
  r₀_sup := (lintegral_mono_set hJ).trans h.r₀_sup

end IsAdmRef

end GasFollowsEuler

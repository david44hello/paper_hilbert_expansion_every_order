-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.TwoBulk

public import GasFollowsEuler.Steps.FlowRefAux

import Mathlib.Tactic

@[expose] public section

/-!
# The mixed reference (Section 8.1)

The density and the temperature of the reference are taken at the mass coordinate `y(t, x)` of the gas, but its velocity is
taken at the point `x` itself. All statements are in the units of the mean free path: the flow varies on the length `1/ε`, and
the time runs from `0` to `T/ε`. The entropy `s̄(y)` of the reference may be another function than the entropy of the flow, and
the flow may have contact discontinuities (Section 12.5): this is why `IsMixRef` asks only for the properties that
Lemmas 8.2 and 8.3 use.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Definitions -/

/-- The data of a mixed reference: the pressure `p̄(t, y)` as a function of the mass coordinate, an entropy `s̄(y)` that does not
depend on the time, the velocity `u^E(t, x)` of the flow at the point `x`, and the mass coordinate `y^E(t, x)` of the flow. -/
structure MixRef where
  p : ℝ → ℝ → ℝ
  s : ℝ → ℝ
  u : ℝ → ℝ → ℝ
  yE : ℝ → ℝ → ℝ

namespace MixRef

/-- The temperature `θ̄ = p̄^{2/5} e^{2 s̄ / 5}` with the pressure `p̄` and the entropy `s̄`. -/
noncomputable def θ (M : MixRef) (t y : ℝ) : ℝ := M.p t y ^ (2 / 5 : ℝ) * Real.exp (2 * M.s y / 5)

/-- The density `ρ̄ = p̄ / θ̄`. -/
noncomputable def ρ (M : MixRef) (t y : ℝ) : ℝ := M.p t y / M.θ t y

/-- `𝖻 = -(3/5) ∂_t p̄ / p̄`, so that `∂_t p̄ = -(5/3) p̄ 𝖻`. For a flow `𝖻(t, y^E(t, x)) = ∂_x u^E(t, x)`. -/
noncomputable def b (M : MixRef) (t y : ℝ) : ℝ := -(3 / 5) * deriv (fun r => M.p r y) t / M.p t y

/-- `π = ∂_y p̄`. -/
noncomputable def dp (M : MixRef) (t y : ℝ) : ℝ := deriv (M.p t) y

/-- The slope `∂_y θ̄`. -/
noncomputable def dθ (M : MixRef) (t y : ℝ) : ℝ := deriv (M.θ t) y

/-- `∂_x u^E`. -/
noncomputable def ux (M : MixRef) (t x : ℝ) : ℝ := deriv (M.u t) x

/-- The state of the mixed reference at the time `t` and the point `x`, if `y'` is the mass coordinate of the gas there. -/
noncomputable def state (M : MixRef) (t x y' : ℝ) : State := ⟨M.ρ t y', M.u t x, M.θ t y'⟩

/-- `M̂(t, x, v)`, the Maxwellian of the mixed reference. Here `y` is the mass coordinate of the gas. -/
noncomputable def gas (M : MixRef) (y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) : ℝ := (M.state t z.1 (y t z.1)).gas z.2

/-- The density `θ̄ h[f | M̂]` of the entropy. -/
noncomputable def entDens (M : MixRef) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  M.θ t (y t z.1) * relDensity (f t z) (M.gas y t z)

/-- The entropy `𝓔(t) = ∫∫ θ̄ h[f | M̂] dv dx` relative to the mixed reference, with the weight `θ̄`. -/
noncomputable def ent (M : MixRef) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (M.entDens y f t z)

/-- `𝗓 = min {1, ε |𝖸|}`, where `y'` is the mass coordinate of the gas at `(t, x)`. -/
noncomputable def z (M : MixRef) (ε t x y' : ℝ) : ℝ := min 1 (ε * |y' - M.yE t x|)

end MixRef

/-- The pairs `(x, y')` in (8.8): `|x| ≤ C₀/ε`, or `x > 0` and `y' ≤ C₀/ε`, or `x < 0` and `y' ≥ -C₀/ε`. A point `(t, x)` belongs to the set
`S` if `(x, y(t, x))` is such a pair. Outside of `S` the points `x` and `y(t, x)` lie on the same side of the region where the
flow varies. -/
def MixNear (C₀ ε x y' : ℝ) : Prop := |x| ≤ C₀ / ε ∨ (0 < x ∧ y' ≤ C₀ / ε) ∨ (x < 0 ∧ -(C₀ / ε) ≤ y')

/-! ### The macroscopic quantities of the gas -/

/-- The momentum flux `P = ∫ (v₁ - u)² g dv` in the direction of the `x`-axis. -/
noncomputable def momP (g : Vec3 → ℝ) : ℝ := ∫ v, (v 0 - velU g) ^ 2 * g v

/-- The number `c₀ = (3/2) log(2π) + 3/2` in (6.7). -/
noncomputable def entC₀ : ℝ := 3 / 2 * Real.log (2 * Real.pi) + 3 / 2

/-- `ρ s_f`, the entropy per volume: `∫ g log g dv = -ρ (s_f + c₀)`, see (6.7). -/
noncomputable def entMass (g : Vec3 → ℝ) : ℝ := -(∫ v, g v * Real.log (g v)) - entC₀ * dens g

/-- `ρ ∂_yθ̄ ∫ (v₁ - u) g log g dv`, the flux of the entropy in Lemma 8.2. In Section 13 it is called `𝖳₁`. -/
noncomputable def mixFlux (M : MixRef) (t y' : ℝ) (g : Vec3 → ℝ) : ℝ := dens g * M.dθ t y' * entFlux g

/-- The macroscopic terms `𝖡` in (8.5):
`-(P - p̄) ∂_xu^E - ρ (u - u^E)² ∂_xu^E + θ̄ 𝖻 ((2/3) ρ (s_f - s̄) + (5/3) (ρ - ρ̄)) + ρ (u - u^E) (π^E - π)`. The functions with a bar, `𝖻` and `π`
are taken at `(t, y')`, where `y'` is the mass coordinate of the gas at `(t, x)`. -/
noncomputable def mixB (M : MixRef) (t x y' : ℝ) (g : Vec3 → ℝ) : ℝ :=
  -((momP g - M.p t y') * M.ux t x) - dens g * (velU g - M.u t x) ^ 2 * M.ux t x
    + M.θ t y' * M.b t y' * (2 / 3 * (entMass g - dens g * M.s y') + 5 / 3 * (dens g - M.ρ t y'))
    + dens g * (velU g - M.u t x) * (M.dp t (M.yE t x) - M.dp t y')

/-! ### The properties of the reference -/

/-- `M` is a mixed reference on `[0, T]` in the units of the mean free path, where the flow varies on the length `1/ε`: the bounds for the
pressure, the entropy and the velocity, the equations (8.2), and `𝖻`, `π` are at most `C ε`, Lipschitz continuous in `y` with the constant `C ε²`,
and zero for `|y| ≥ C₀/ε`; the functions `∂_xu^E` and `π^E` are zero for `|x| ≥ C₀/ε`. The entropy `s̄` is any bounded function of class
`C¹` that is constant for large `y` and for large `-y`. No bound for its derivative enters in the constants. -/
structure IsMixRef (C C₀ ε T : ℝ) (M : MixRef) : Prop where
  one_le_C : 1 ≤ C
  C₀_pos : 0 < C₀
  ε_pos : 0 < ε
  smooth_p : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 1 (Function.uncurry M.p) (t, y)
  smooth_s : ContDiff ℝ 1 M.s
  smooth_u : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 1 (Function.uncurry M.u) (t, x)
  box_p : ∀ t ∈ Icc 0 T, ∀ y, C⁻¹ ≤ M.p t y ∧ M.p t y ≤ C
  box_s : ∀ y, |M.s y| ≤ C
  box_u : ∀ t ∈ Icc 0 T, ∀ x, |M.u t x| ≤ C
  b_le : ∀ t ∈ Icc 0 T, ∀ y, |M.b t y| ≤ C * ε
  dp_le : ∀ t ∈ Icc 0 T, ∀ y, |M.dp t y| ≤ C * ε
  b_lip : ∀ t ∈ Icc 0 T, ∀ y y', |M.b t y - M.b t y'| ≤ C * ε ^ 2 * |y - y'|
  dp_lip : ∀ t ∈ Icc 0 T, ∀ y y', |M.dp t y - M.dp t y'| ≤ C * ε ^ 2 * |y - y'|
  far_y : ∀ t ∈ Icc 0 T, ∀ y, C₀ / ε ≤ |y| → M.b t y = 0 ∧ M.dp t y = 0
  far_x : ∀ t ∈ Icc 0 T, ∀ x, C₀ / ε ≤ |x| → M.b t (M.yE t x) = 0 ∧ M.dp t (M.yE t x) = 0
  u_x : ∀ t ∈ Icc 0 T, ∀ x, M.ux t x = M.b t (M.yE t x)
  u_t : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun r => M.u r x) t + M.u t x * M.ux t x = -M.dp t (M.yE t x)
  far_s : ∃ L : ℝ, (∀ y y', L ≤ y → L ≤ y' → M.s y = M.s y') ∧ ∀ y y', y ≤ -L → y' ≤ -L → M.s y = M.s y'

/-- The flow in the units of the mean free path: the function `U(ε t, ε x)`. Its Maxwellian is `flowGas (scaleFlow ε U)`. -/
def scaleFlow (ε : ℝ) (U : ℝ → ℝ → State) (t x : ℝ) : State := U (ε * t) (ε * x)

/-- `M` is the mixed reference of the smooth flow `U` on `[0, T]` in Sections 8 and 13, for the mean free path `ε`: the entropy `s̄` is the one of the
flow in its mass coordinate, so that `M` at the point `y^E(t, x)` is the state of the flow at `x`. In addition the slopes of
`ρ̄` and `θ̄` are at most `C ε`, the second derivatives at most `C ε²`, and all of them are zero for `|y| ≥ C₀/ε`. -/
structure IsFlowMix (C C₀ ε T : ℝ) (U : ℝ → ℝ → State) (M : MixRef) : Prop extends IsMixRef C C₀ ε (T / ε) M where
  flow : ∀ t ∈ Icc 0 (T / ε), ∀ x, M.state t x (M.yE t x) = scaleFlow ε U t x
  yE_zero : M.yE 0 0 = 0
  yE_x : ∀ t ∈ Icc 0 (T / ε), ∀ x, HasDerivAt (M.yE t) (scaleFlow ε U t x).ρ x
  yE_t : ∀ t ∈ Icc 0 (T / ε), ∀ x,
    HasDerivWithinAt (fun r => M.yE r x) (-((scaleFlow ε U t x).ρ * (scaleFlow ε U t x).u)) (Icc 0 (T / ε)) t
  slopes : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (M.ρ t) y| ≤ C * ε ∧ |M.dθ t y| ≤ C * ε
  far : ∀ t ∈ Icc 0 (T / ε), ∀ y, C₀ / ε ≤ |y| → deriv (M.ρ t) y = 0 ∧ M.dθ t y = 0
  left : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≤ -(C₀ / ε), scaleFlow ε U t x = S) ∧
    ∀ y ≤ -(C₀ / ε), M.ρ t y = S.ρ ∧ M.θ t y = S.θ
  right : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≥ C₀ / ε, scaleFlow ε U t x = S) ∧
    ∀ y ≥ C₀ / ε, M.ρ t y = S.ρ ∧ M.θ t y = S.θ
  smooth₂_p : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry M.p) (t, y)
  smooth₂_s : ContDiff ℝ 2 M.s
  second : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun r => M.b r y) t| + |deriv (M.b t) y| +
    |deriv (fun r => M.dθ r y) t| + |deriv (M.dθ t) y| ≤ C * ε ^ 2

/-! ### Tools for the existence -/

/-- The partial derivatives of a function of two variables that is smooth near a point. -/
theorem mix_partials {k : ℝ → ℝ → ℝ} {t y : ℝ} {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry k) (t, y)) :
    ContDiffAt ℝ n (Function.uncurry fun r z => deriv (fun r' => k r' z) r) (t, y) ∧
      ContDiffAt ℝ n (Function.uncurry fun r z => deriv (k r) z) (t, y) := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ (Function.uncurry k)) (t, y) := h.fderiv_right (by exact_mod_cast le_rfl)
  have h2 : ∀ᶠ q in 𝓝 (t, y), DifferentiableAt ℝ (Function.uncurry k) q := by
    have h3 := h.eventually (by simp)
    filter_upwards [h3] with q hq
    exact hq.differentiableAt (by simp)
  constructor
  · refine (h1.clm_apply (contDiffAt_const (c := ((1, 0) : ℝ × ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [h2] with q hq
    have h4 : HasDerivAt (fun r' : ℝ => ((r', q.2) : ℝ × ℝ)) (1, 0) q.1 := (hasDerivAt_id' q.1).prodMk (hasDerivAt_const _ _)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun r' : ℝ => ((r', q.2) : ℝ × ℝ)) q.1 hq.hasFDerivAt h4).deriv
  · refine (h1.clm_apply (contDiffAt_const (c := ((0, 1) : ℝ × ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [h2] with q hq
    have h4 : HasDerivAt (fun r' : ℝ => ((q.1, r') : ℝ × ℝ)) (0, 1) q.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' q.2)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun r' : ℝ => ((q.1, r') : ℝ × ℝ)) q.2 hq.hasFDerivAt h4).deriv

/-- The two sections of a function that is differentiable at a point. -/
theorem mix_sections {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : DifferentiableAt ℝ (Function.uncurry k) (t, y)) :
    DifferentiableAt ℝ (fun r => k r y) t ∧ DifferentiableAt ℝ (k t) y :=
  ⟨h.comp (f := fun r : ℝ => ((r, y) : ℝ × ℝ)) t (by fun_prop), h.comp (f := fun r : ℝ => ((t, r) : ℝ × ℝ)) y (by fun_prop)⟩

/-- The derivative in the time is determined by the values on the closed interval, also at its ends. -/
theorem mix_time_unique {T t c : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {g k : ℝ → ℝ} (hg : DifferentiableAt ℝ g t)
    (he : ∀ r ∈ Icc 0 T, g r = k r) (hk : HasDerivWithinAt k c (Icc 0 T) t) : deriv g t = c := by
  have h1 : HasDerivWithinAt g c (Icc 0 T) t := hk.congr (fun r hr => he r hr) (he t ht)
  exact (uniqueDiffOn_Icc hT t ht).eq_deriv _ hg.hasDerivAt.hasDerivWithinAt h1

/-- A function that is continuous on the strip and zero for large `|y|` is bounded. -/
theorem mix_bounded {T L : ℝ} {k : ℝ → ℝ → ℝ} (h : ∀ t ∈ Icc 0 T, ∀ y, ContinuousAt (Function.uncurry k) (t, y))
    (h0 : ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → k t y = 0) : ∃ K ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, |k t y| ≤ K :=
  flowAux_bdd (f := Function.uncurry k) (T := T) (L := L) (fun q hq => (h q.1 hq.1 q.2).continuousWithinAt)
    ⟨0, fun t ht x hx => h0 t ht x (le_abs.mpr (Or.inr (by linarith)))⟩
    ⟨0, fun t ht x hx => h0 t ht x (le_abs.mpr (Or.inl hx))⟩

/-! ### First consequences -/

section

variable {C C₀ ε T : ℝ} {M : MixRef}

theorem IsMixRef.C_pos (h : IsMixRef C C₀ ε T M) : 0 < C := by linarith [h.one_le_C]

theorem IsMixRef.p_pos (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : 0 < M.p t y :=
  (inv_pos.mpr h.C_pos).trans_le (h.box_p t ht y).1

theorem IsMixRef.θ_pos (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : 0 < M.θ t y :=
  mul_pos (Real.rpow_pos_of_pos (h.p_pos ht y) _) (Real.exp_pos _)

theorem IsMixRef.ρ_pos (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : 0 < M.ρ t y :=
  div_pos (h.p_pos ht y) (h.θ_pos ht y)

/-- The pressure is `ρ̄ θ̄`. -/
theorem IsMixRef.pres (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : M.ρ t y * M.θ t y = M.p t y :=
  div_mul_cancel₀ _ (h.θ_pos ht y).ne'

/-- The entropy is `s̄ = -log ρ̄ + (3/2) log θ̄`. -/
theorem IsMixRef.entropy (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    M.s y = -Real.log (M.ρ t y) + 3 / 2 * Real.log (M.θ t y) := by
  have hp := h.p_pos ht y
  have hθ := h.θ_pos ht y
  have h1 : Real.log (M.θ t y) = 2 / 5 * Real.log (M.p t y) + 2 * M.s y / 5 := by
    unfold MixRef.θ
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.exp_pos _).ne', Real.log_rpow hp, Real.log_exp]
  unfold MixRef.ρ
  rw [Real.log_div hp.ne' hθ.ne', h1]
  ring

/-- The states of the reference lie in a box that depends only on `C`. -/
theorem IsMixRef.box (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (x y : ℝ) :
    (M.state t x y).InBox (C * Real.exp C)⁻¹ (C * Real.exp C) := by
  have hC := h.one_le_C
  have hC0 := h.C_pos
  have hp := h.p_pos ht y
  obtain ⟨p1, p2⟩ := h.box_p t ht y
  obtain ⟨s1, s2⟩ := abs_le.mp (h.box_s y)
  have hE : 1 ≤ Real.exp C := Real.one_le_exp hC0.le
  -- a power of the pressure and an exponential
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, |e| ≤ C → (C * Real.exp C)⁻¹ ≤ M.p t y ^ a * Real.exp e ∧
      M.p t y ^ a * Real.exp e ≤ C * Real.exp C := by
    intro a ha e he
    obtain ⟨e1, e2⟩ := abs_le.mp he
    have q1 : M.p t y ^ a ≤ C := by
      calc M.p t y ^ a ≤ C ^ a := Real.rpow_le_rpow hp.le p2 ha.1
        _ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC ha.2
        _ = C := Real.rpow_one C
    have q2 : C⁻¹ ≤ M.p t y ^ a := by
      calc C⁻¹ = (C⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (C⁻¹) ^ a := Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hC0) (inv_le_one_of_one_le₀ hC) ha.2
        _ ≤ M.p t y ^ a := Real.rpow_le_rpow (inv_pos.mpr hC0).le p1 ha.1
    constructor
    · rw [mul_inv, ← Real.exp_neg]
      exact mul_le_mul q2 (Real.exp_le_exp.mpr e1) (Real.exp_pos _).le (Real.rpow_nonneg hp.le _)
    · exact mul_le_mul q1 (Real.exp_le_exp.mpr e2) (Real.exp_pos _).le hC0.le
  have hθ := key (2 / 5) ⟨by norm_num, by norm_num⟩ (2 * M.s y / 5) (by rw [abs_le]; constructor <;> linarith)
  have hρ := key (3 / 5) ⟨by norm_num, by norm_num⟩ (-(2 * M.s y / 5)) (by rw [abs_le]; constructor <;> linarith)
  have hρe : M.ρ t y = M.p t y ^ (3 / 5 : ℝ) * Real.exp (-(2 * M.s y / 5)) := by
    unfold MixRef.ρ MixRef.θ
    rw [Real.exp_neg, div_eq_iff (by positivity)]
    have h2 : M.p t y ^ (3 / 5 : ℝ) * M.p t y ^ (2 / 5 : ℝ) = M.p t y := by
      rw [← Real.rpow_add hp]; norm_num
    have h3 := (Real.exp_pos (2 * M.s y / 5)).ne'
    calc M.p t y = M.p t y ^ (3 / 5 : ℝ) * M.p t y ^ (2 / 5 : ℝ) := h2.symm
      _ = _ := by field_simp
  refine ⟨?_, ?_, ?_, hθ.1, hθ.2⟩
  · change _ ≤ M.ρ t y; rw [hρe]; exact hρ.1
  · change M.ρ t y ≤ _; rw [hρe]; exact hρ.2
  · exact (h.box_u t ht x).trans (by nlinarith)

/-- (8.2), the first equation: `∂_t p̄ = -(5/3) p̄ 𝖻`. -/
theorem IsMixRef.p_t (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    HasDerivAt (fun r => M.p r y) (-(5 / 3) * M.p t y * M.b t y) t := by
  have h1 : DifferentiableAt ℝ (fun r => M.p r y) t := by
    have h2 := (h.smooth_p t ht y).differentiableAt one_ne_zero
    exact h2.comp (f := fun r : ℝ => ((r, y) : ℝ × ℝ)) t (by fun_prop)
  refine h1.hasDerivAt.congr_deriv ?_
  have hp := (h.p_pos ht y).ne'
  unfold MixRef.b
  field_simp

/-- (8.3): `∂_t θ̄ = -(2/3) θ̄ 𝖻`. -/
theorem IsMixRef.θ_t (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    HasDerivAt (fun r => M.θ r y) (-(2 / 3) * M.θ t y * M.b t y) t := by
  have hp := h.p_pos ht y
  have h1 := ((h.p_t ht y).rpow_const (p := (2 / 5 : ℝ)) (Or.inl hp.ne')).mul_const (Real.exp (2 * M.s y / 5))
  refine h1.congr_deriv ?_
  unfold MixRef.θ
  rw [Real.rpow_sub_one hp.ne']
  field_simp

/-- The temperature of the reference is of class `C¹`. -/
theorem IsMixRef.smooth_θ (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry M.θ) (t, y) := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => M.p q.1 q.2 ^ (2 / 5 : ℝ)) (t, y) :=
    (h.smooth_p t ht y).rpow_const_of_ne (h.p_pos ht y).ne'
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.exp (2 * M.s q.2 / 5)) (t, y) := by
    have h3 : ContDiff ℝ 1 fun q : ℝ × ℝ => Real.exp (2 * M.s q.2 / 5) :=
      (((contDiff_const.mul (h.smooth_s.comp contDiff_snd)).div_const 5)).exp
    exact h3.contDiffAt
  exact h1.mul h2

/-- For `t` in the time interval and `y` far away nothing depends on `y`: `∂_yθ̄` is zero outside of a bounded interval, which does not
depend on the time. -/
theorem IsMixRef.dθ_far (h : IsMixRef C C₀ ε T M) : ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ y, L ≤ |y| → M.dθ t y = 0 := by
  obtain ⟨L, h1, h2⟩ := h.far_s
  have hc : 0 < C₀ / ε := div_pos h.C₀_pos h.ε_pos
  refine ⟨max L (C₀ / ε) + 1, fun t ht y hy => ?_⟩
  -- the pressure and the entropy have no slope at `y`
  have hy1 : max L (C₀ / ε) < |y| := by linarith
  have hyC : C₀ / ε ≤ |y| := (le_max_right _ _).trans hy1.le
  have hs : HasDerivAt M.s 0 y := by
    have hopen : ∀ᶠ z in 𝓝 y, M.s z = M.s y := by
      rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy1
        filter_upwards [lt_mem_nhds hy1] with z hz
        exact h1 z y ((le_max_left _ _).trans hz.le) ((le_max_left _ _).trans hy1.le)
      · rw [abs_of_nonpos hy0] at hy1
        have hy2 : y < -max L (C₀ / ε) := by linarith
        filter_upwards [gt_mem_nhds hy2] with z hz
        have := le_max_left L (C₀ / ε)
        exact h2 z y (by linarith) (by linarith)
    exact (hasDerivAt_const y (M.s y)).congr_of_eventuallyEq hopen
  have hp : HasDerivAt (M.p t) 0 y := by
    have h3 : DifferentiableAt ℝ (M.p t) y := by
      have h4 := (h.smooth_p t ht y).differentiableAt one_ne_zero
      exact h4.comp (f := fun r : ℝ => ((t, r) : ℝ × ℝ)) y (by fun_prop)
    have h5 := h3.hasDerivAt
    rwa [show deriv (M.p t) y = 0 from (h.far_y t ht y hyC).2] at h5
  have h6 := (hp.rpow_const (p := (2 / 5 : ℝ)) (Or.inl (h.p_pos ht y).ne')).mul ((hs.const_mul 2).div_const 5).exp
  have h7 : HasDerivAt (M.θ t) 0 y := by
    refine h6.congr_deriv ?_
    simp
  exact h7.deriv

/-- `∂_yθ̄` is bounded. -/
theorem IsMixRef.dθ_bdd (h : IsMixRef C C₀ ε T M) (hT : 0 ≤ T) : ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ y, |M.dθ t y| ≤ K := by
  obtain ⟨L, hL⟩ := h.dθ_far
  obtain ⟨K, -, hK⟩ := mix_bounded (T := T) (L := L) (k := M.dθ) (fun t ht y =>
    (mix_partials (n := 0) (k := M.θ) (h.smooth_θ ht y)).2.continuousAt) hL
  exact ⟨K, hK⟩

/-- A shorter time interval. -/
theorem IsMixRef.mono (h : IsMixRef C C₀ ε T M) {T' : ℝ} (hT : T' ≤ T) : IsMixRef C C₀ ε T' M := by
  have hs : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT
  exact
    { h with
      smooth_p := fun t ht => h.smooth_p t (hs ht)
      smooth_u := fun t ht => h.smooth_u t (hs ht)
      box_p := fun t ht => h.box_p t (hs ht)
      box_u := fun t ht => h.box_u t (hs ht)
      b_le := fun t ht => h.b_le t (hs ht)
      dp_le := fun t ht => h.dp_le t (hs ht)
      b_lip := fun t ht => h.b_lip t (hs ht)
      dp_lip := fun t ht => h.dp_lip t (hs ht)
      far_y := fun t ht => h.far_y t (hs ht)
      far_x := fun t ht => h.far_x t (hs ht)
      u_x := fun t ht => h.u_x t (hs ht)
      u_t := fun t ht => h.u_t t (hs ht) }

/-- Outside of the set `S` the functions `∂_xu^E`, `π^E`, `𝖻` and `π` are zero. -/
theorem IsMixRef.not_near (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) {x y' : ℝ} (hS : ¬ MixNear C₀ ε x y') :
    M.ux t x = 0 ∧ M.dp t (M.yE t x) = 0 ∧ M.b t y' = 0 ∧ M.dp t y' = 0 := by
  unfold MixNear at hS
  push Not at hS
  obtain ⟨h1, h2, h3⟩ := hS
  have hc : 0 < C₀ / ε := div_pos h.C₀_pos h.ε_pos
  obtain ⟨f1, f2⟩ := h.far_x t ht x h1.le
  have hy : C₀ / ε ≤ |y'| := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have := h3 hx
      exact le_abs.mpr (Or.inr (by linarith))
    · rw [hx, abs_zero] at h1; linarith
    · exact le_abs.mpr (Or.inl (h2 hx).le)
  obtain ⟨g1, g2⟩ := h.far_y t ht y' hy
  exact ⟨by rw [h.u_x t ht x, f1], f2, g1, g2⟩

/-- The differences of `∂_xu^E` and `𝖻`, and of `π^E` and `π`, are at most `C ε 𝗓`. -/
theorem IsMixRef.diff_le (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (x y' : ℝ) :
    |M.ux t x - M.b t y'| ≤ 2 * C * ε * M.z ε t x y' ∧ |M.dp t (M.yE t x) - M.dp t y'| ≤ 2 * C * ε * M.z ε t x y' := by
  have hε := h.ε_pos
  have hC := h.C_pos
  have key : ∀ k : ℝ → ℝ, (∀ y, |k y| ≤ C * ε) → (∀ y y', |k y - k y'| ≤ C * ε ^ 2 * |y - y'|) →
      |k (M.yE t x) - k y'| ≤ 2 * C * ε * M.z ε t x y' := by
    intro k k1 k2
    unfold MixRef.z
    rcases le_total 1 (ε * |y' - M.yE t x|) with h1 | h1
    · rw [min_eq_left h1, mul_one]
      calc _ ≤ |k (M.yE t x)| + |k y'| := abs_sub _ _
        _ ≤ C * ε + C * ε := add_le_add (k1 _) (k1 _)
        _ = _ := by ring
    · rw [min_eq_right h1]
      refine (k2 _ _).trans ?_
      rw [abs_sub_comm]
      have : 0 ≤ C * ε ^ 2 * |y' - M.yE t x| := by positivity
      calc _ ≤ 2 * (C * ε ^ 2 * |y' - M.yE t x|) := by linarith
        _ = _ := by ring
  refine ⟨?_, key (M.dp t) (h.dp_le t ht) (h.dp_lip t ht)⟩
  rw [h.u_x t ht x]
  exact key (M.b t) (h.b_le t ht) (h.b_lip t ht)

theorem MixRef.z_nonneg (hε : 0 ≤ ε) (t x y' : ℝ) : 0 ≤ M.z ε t x y' := le_min zero_le_one (by positivity)

end

/-- The function `θ̄ h[f | M̂]` is not negative. -/
theorem IsMixRef.entDens_nonneg {C C₀ ε T : ℝ} {M : MixRef} (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T)
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {z : Phase} (hf : 0 ≤ f t z) : 0 ≤ M.entDens y f t z := by
  refine mul_nonneg (h.θ_pos ht _).le ?_
  have hM : 0 < M.gas y t z := maxwellian_pos (h.ρ_pos ht _) (h.θ_pos ht _) _ _
  generalize M.gas y t z = k at hM
  unfold relDensity
  rcases eq_or_lt_of_le hf with h0 | h0
  · rw [← h0]; simp [hM.le]
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hM h0)
    rw [Real.log_div hM.ne' h0.ne'] at h1
    rw [Real.log_div h0.ne' hM.ne']
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    have h3 : f t z * (k / f t z - 1) = k - f t z := by field_simp
    nlinarith

/-! ### The mixed reference of a smooth flow -/

/-- The mixed reference in other units. -/
noncomputable def scaleMix (ε : ℝ) (M : MixRef) : MixRef where
  p t y := M.p (ε * t) (ε * y)
  s y := M.s (ε * y)
  u t x := M.u (ε * t) (ε * x)
  yE t x := ε⁻¹ * M.yE (ε * t) (ε * x)

private theorem scaleMix_b (ε : ℝ) (M : MixRef) (t y : ℝ) : (scaleMix ε M).b t y = ε * M.b (ε * t) (ε * y) := by
  have h1 : deriv (fun r => M.p (ε * r) (ε * y)) t = ε * deriv (fun r => M.p r (ε * y)) (ε * t) :=
    deriv_comp_mul_left ε (fun r => M.p r (ε * y)) t
  unfold MixRef.b scaleMix
  simp only
  rw [h1]; ring

private theorem scaleMix_dp (ε : ℝ) (M : MixRef) (t y : ℝ) : (scaleMix ε M).dp t y = ε * M.dp (ε * t) (ε * y) :=
  deriv_comp_mul_left ε (M.p (ε * t)) y

private theorem scaleMix_dθ (ε : ℝ) (M : MixRef) (t y : ℝ) : (scaleMix ε M).dθ t y = ε * M.dθ (ε * t) (ε * y) :=
  deriv_comp_mul_left ε (M.θ (ε * t)) y

private theorem scaleMix_dρ (ε : ℝ) (M : MixRef) (t y : ℝ) :
    deriv ((scaleMix ε M).ρ t) y = ε * deriv (M.ρ (ε * t)) (ε * y) :=
  deriv_comp_mul_left ε (M.ρ (ε * t)) y

private theorem scaleMix_ux (ε : ℝ) (M : MixRef) (t x : ℝ) : (scaleMix ε M).ux t x = ε * M.ux (ε * t) (ε * x) :=
  deriv_comp_mul_left ε (M.u (ε * t)) x

private theorem mix_abs_scale {ε a A : ℝ} (hε : 0 < ε) (h : |a| ≤ A * 1) : |ε * a| ≤ A * ε := by
  rw [abs_mul, abs_of_pos hε, mul_comm A]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

private theorem scaleMix_isFlowMix {C C₀ T ε : ℝ} {U : ℝ → ℝ → State} {M : MixRef} (hε : 0 < ε)
    (h : IsFlowMix C C₀ 1 T U M) : IsFlowMix C C₀ ε T U (scaleMix ε M) := by
  have hmem : ∀ t ∈ Icc 0 (T / ε), ε * t ∈ Icc 0 (T / 1) := by
    intro t ht
    refine ⟨mul_nonneg hε.le ht.1, ?_⟩
    have h1 := (le_div_iff₀ hε).mp ht.2
    rw [div_one, mul_comm]; exact h1
  have hfar : ∀ y, C₀ / ε ≤ |y| → C₀ / 1 ≤ |ε * y| := by
    intro y hy
    have h1 := (div_le_iff₀ hε).mp hy
    rw [div_one, abs_mul, abs_of_pos hε, mul_comm]; exact h1
  have hyE : ∀ t x, ε * (scaleMix ε M).yE t x = M.yE (ε * t) (ε * x) := fun t x => by
    simp only [scaleMix]; rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  have hsf : ∀ t x, scaleFlow 1 U (ε * t) (ε * x) = scaleFlow ε U t x := fun t x => by simp [scaleFlow]
  have hmap : ContDiff ℝ 2 (fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) := by fun_prop
  have hlip : ∀ k : ℝ → ℝ, (∀ y y', |k y - k y'| ≤ C * 1 ^ 2 * |y - y'|) → ∀ y y',
      |ε * k (ε * y) - ε * k (ε * y')| ≤ C * ε ^ 2 * |y - y'| := by
    intro k hk y y'
    have h1 := hk (ε * y) (ε * y')
    rw [← mul_sub, abs_mul, abs_of_pos hε] at h1 ⊢
    calc ε * |k (ε * y) - k (ε * y')| ≤ ε * (C * 1 ^ 2 * (ε * |y - y'|)) := by gcongr
      _ = _ := by ring
  refine
    { one_le_C := h.one_le_C, C₀_pos := h.C₀_pos, ε_pos := hε, smooth_p := ?_, smooth_s := ?_, smooth_u := ?_, box_p := ?_,
      box_s := fun y => h.box_s _, box_u := fun t ht x => h.box_u _ (hmem t ht) _, b_le := ?_, dp_le := ?_, b_lip := ?_,
      dp_lip := ?_, far_y := ?_, far_x := ?_, u_x := ?_, u_t := ?_, far_s := ?_, flow := ?_, yE_zero := ?_, yE_x := ?_,
      yE_t := ?_, slopes := ?_, far := ?_, left := ?_, right := ?_, smooth₂_p := ?_, smooth₂_s := ?_, second := ?_ }
  · exact fun t ht y => (h.smooth_p _ (hmem t ht) (ε * y)).comp (t, y) (hmap.contDiffAt.of_le (by norm_num))
  · exact h.smooth_s.comp (by fun_prop)
  · exact fun t ht y => (h.smooth_u _ (hmem t ht) (ε * y)).comp (t, y) (hmap.contDiffAt.of_le (by norm_num))
  · exact fun t ht y => h.box_p _ (hmem t ht) _
  · intro t ht y; rw [scaleMix_b]; exact mix_abs_scale hε (h.b_le _ (hmem t ht) _)
  · intro t ht y; rw [scaleMix_dp]; exact mix_abs_scale hε (h.dp_le _ (hmem t ht) _)
  · intro t ht y y'; rw [scaleMix_b, scaleMix_b]; exact hlip _ (h.b_lip _ (hmem t ht)) y y'
  · intro t ht y y'; rw [scaleMix_dp, scaleMix_dp]; exact hlip _ (h.dp_lip _ (hmem t ht)) y y'
  · intro t ht y hy
    obtain ⟨h1, h2⟩ := h.far_y _ (hmem t ht) _ (hfar y hy)
    rw [scaleMix_b, scaleMix_dp, h1, h2, mul_zero]; exact ⟨rfl, rfl⟩
  · intro t ht x hx
    obtain ⟨h1, h2⟩ := h.far_x _ (hmem t ht) _ (hfar x hx)
    rw [scaleMix_b, scaleMix_dp, hyE, h1, h2, mul_zero]; exact ⟨rfl, rfl⟩
  · intro t ht x
    rw [scaleMix_ux, scaleMix_b, hyE, h.u_x _ (hmem t ht)]
  · intro t ht x
    have h1 : deriv (fun r => (scaleMix ε M).u r x) t = ε * deriv (fun r => M.u r (ε * x)) (ε * t) :=
      deriv_comp_mul_left ε (fun r => M.u r (ε * x)) t
    have h2 := h.u_t _ (hmem t ht) (ε * x)
    rw [h1, scaleMix_ux, scaleMix_dp, hyE]
    change _ + M.u (ε * t) (ε * x) * _ = _
    linear_combination ε * h2
  · obtain ⟨L, h1, h2⟩ := h.far_s
    refine ⟨L / ε, fun y y' hy hy' => ?_, fun y y' hy hy' => ?_⟩
    · rw [div_le_iff₀ hε] at hy hy'
      exact h1 _ _ (by linarith) (by linarith)
    · rw [← neg_div, le_div_iff₀ hε] at hy hy'
      exact h2 _ _ (by linarith) (by linarith)
  · intro t ht x
    have h1 := h.flow _ (hmem t ht) (ε * x)
    rw [hsf] at h1
    rw [← h1]
    change State.mk (M.ρ (ε * t) (ε * _)) _ (M.θ (ε * t) (ε * _)) = _
    rw [hyE]; rfl
  · change ε⁻¹ * M.yE (ε * 0) (ε * 0) = 0
    rw [mul_zero, h.yE_zero, mul_zero]
  · intro t ht x
    have h1 := h.yE_x _ (hmem t ht) (ε * x)
    rw [hsf] at h1
    have h2 : HasDerivAt (fun x : ℝ => ε * x) (ε * 1) x := (hasDerivAt_id' x).const_mul ε
    refine ((h1.comp x h2).const_mul ε⁻¹).congr_deriv ?_
    field_simp
  · intro t ht x
    have h1 := h.yE_t _ (hmem t ht) (ε * x)
    rw [hsf] at h1
    have h2 : HasDerivWithinAt (fun r : ℝ => ε * r) (ε * 1) (Icc 0 (T / ε)) t := ((hasDerivAt_id' t).const_mul ε).hasDerivWithinAt
    refine ((HasDerivWithinAt.comp (h₂ := fun r => M.yE r (ε * x)) t h1 h2 hmem).const_mul ε⁻¹).congr_deriv ?_
    field_simp
  · intro t ht y
    obtain ⟨h1, h2⟩ := h.slopes _ (hmem t ht) (ε * y)
    rw [scaleMix_dρ, scaleMix_dθ]
    exact ⟨mix_abs_scale hε h1, mix_abs_scale hε h2⟩
  · intro t ht y hy
    obtain ⟨h1, h2⟩ := h.far _ (hmem t ht) _ (hfar y hy)
    rw [scaleMix_dρ, scaleMix_dθ, h1, h2, mul_zero]; exact ⟨rfl, rfl⟩
  · obtain ⟨S, hS⟩ := h.left
    refine ⟨S, fun t ht => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
    · rw [← hsf]
      refine (hS _ (hmem t ht)).1 _ ?_
      rw [← neg_div, le_div_iff₀ hε] at hx; rw [div_one]; linarith
    · refine (hS _ (hmem t ht)).2 (ε * y) ?_
      rw [← neg_div, le_div_iff₀ hε] at hy; rw [div_one]; linarith
  · obtain ⟨S, hS⟩ := h.right
    refine ⟨S, fun t ht => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
    · rw [← hsf]
      refine (hS _ (hmem t ht)).1 _ ?_
      have hx' := (div_le_iff₀ hε).mp hx
      rw [div_one]; linarith
    · refine (hS _ (hmem t ht)).2 (ε * y) ?_
      have hy' := (div_le_iff₀ hε).mp hy
      rw [div_one]; linarith
  · intro t ht y
    exact ContDiffAt.comp (g := Function.uncurry M.p) (f := fun q : ℝ × ℝ => ((ε * q.1, ε * q.2) : ℝ × ℝ)) (t, y)
      (h.smooth₂_p _ (hmem t ht) (ε * y)) hmap.contDiffAt
  · exact h.smooth₂_s.comp (by fun_prop)
  · intro t ht y
    have h1 := h.second _ (hmem t ht) (ε * y)
    have e1 : deriv (fun r => (scaleMix ε M).b r y) t = ε * (ε * deriv (fun r => M.b r (ε * y)) (ε * t)) := by
      have : (fun r => (scaleMix ε M).b r y) = fun r => ε * M.b (ε * r) (ε * y) := funext fun r => scaleMix_b ε M r y
      rw [this, deriv_const_mul_field]
      congr 1
      exact deriv_comp_mul_left ε (fun r => M.b r (ε * y)) t
    have e2 : deriv ((scaleMix ε M).b t) y = ε * (ε * deriv (M.b (ε * t)) (ε * y)) := by
      have : (scaleMix ε M).b t = fun r => ε * M.b (ε * t) (ε * r) := funext fun r => scaleMix_b ε M t r
      rw [this, deriv_const_mul_field]
      congr 1
      exact deriv_comp_mul_left ε (M.b (ε * t)) y
    have e3 : deriv (fun r => (scaleMix ε M).dθ r y) t = ε * (ε * deriv (fun r => M.dθ r (ε * y)) (ε * t)) := by
      have : (fun r => (scaleMix ε M).dθ r y) = fun r => ε * M.dθ (ε * r) (ε * y) := funext fun r => scaleMix_dθ ε M r y
      rw [this, deriv_const_mul_field]
      congr 1
      exact deriv_comp_mul_left ε (fun r => M.dθ r (ε * y)) t
    have e4 : deriv ((scaleMix ε M).dθ t) y = ε * (ε * deriv (M.dθ (ε * t)) (ε * y)) := by
      have : (scaleMix ε M).dθ t = fun r => ε * M.dθ (ε * t) (ε * r) := funext fun r => scaleMix_dθ ε M t r
      rw [this, deriv_const_mul_field]
      congr 1
      exact deriv_comp_mul_left ε (M.dθ (ε * t)) y
    have hsq : ∀ a : ℝ, |ε * (ε * a)| = ε ^ 2 * |a| := fun a => by
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hε hε)]; ring
    rw [e1, e2, e3, e4, hsq, hsq, hsq, hsq]
    calc _ = ε ^ 2 * (|deriv (fun r => M.b r (ε * y)) (ε * t)| + |deriv (M.b (ε * t)) (ε * y)| +
          |deriv (fun r => M.dθ r (ε * y)) (ε * t)| + |deriv (M.dθ (ε * t)) (ε * y)|) := by ring
      _ ≤ ε ^ 2 * (C * 1 ^ 2) := by gcongr
      _ = _ := by ring

/-- The mass coordinate of the flow is the inverse function of `X(t, ·)`. -/
private theorem flowUnit_inverse {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U)
    (hG : FlowUnit T m B K U G X) : ∃ Y : ℝ × ℝ → ℝ, Y (0, 0) = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun x' => Y (t, x')) (U t x).ρ x ∧
        HasDerivWithinAt (fun r => Y (r, x)) (-((U t x).ρ * (U t x).u)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, ∀ x, X t (Y (t, x)) = x) ∧
      ∃ K₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ y, (K₁ ≤ y → |L₀| ≤ X t y) ∧ (y ≤ -K₁ → X t y ≤ -|L₀|) := by
  have hT := hG.T_pos
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨Y, hY0, hY⟩ := flowAux_massCoord hU
  have hYx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun x' => Y (t, x')) (U t x).ρ x := fun t ht x =>
    (flowAux_partials ht (hY t ht x)).2.congr_deriv (by simp)
  have hYt : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => Y (r, x)) (-((U t x).ρ * (U t x).u)) (Icc 0 T) t := fun t ht x =>
    (flowAux_partials ht (hY t ht x)).1.congr_deriv (by simp)
  -- `X(t, ·)` grows at least like `m y`
  have hXd : ∀ t ∈ Icc 0 T, Differentiable ℝ (X t) := fun t ht y => (hG.space t ht y).differentiableAt
  have hgrow : ∀ t ∈ Icc 0 T, ∀ y y', y ≤ y' → m * (y' - y) ≤ X t y' - X t y := by
    intro t ht y y' hy
    refine mul_sub_le_image_sub_of_le_deriv (hXd t ht) (fun z => ?_) hy
    rw [(hG.space t ht z).deriv]; exact (hG.box_τ t ht z).1
  have hsurj : ∀ t ∈ Icc 0 T, Function.Surjective (X t) := by
    intro t ht
    refine (hXd t ht).continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop (f₁ := fun y => m * y + X t 0) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with y hy
        have := hgrow t ht 0 y hy; linarith
      · exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hG.m_pos)
    · refine tendsto_atBot_mono' atBot (f₁ := fun y => m * y + X t 0) ?_ ?_
      · filter_upwards [eventually_le_atBot 0] with y hy
        have := hgrow t ht y 0 hy; linarith
      · exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hG.m_pos)
  -- `Y(t, X(t, y)) = y`, first at the time zero
  have hstate : ∀ t ∈ Icc 0 T, ∀ y, G.τ t y = (U t (X t y)).ρ⁻¹ ∧ G.u t y = (U t (X t y)).u := by
    intro t ht y
    have h1 := hG.state t ht y
    rw [← h1]; exact ⟨(inv_inv _).symm, rfl⟩
  have hYX0 : ∀ y, Y (0, X 0 y) = y := by
    have h1 : ∀ y, HasDerivAt (fun y => Y (0, X 0 y) - y) 0 y := by
      intro y
      have h2 := ((hYx 0 h0T (X 0 y)).comp y (hG.space 0 h0T y)).sub (hasDerivAt_id' y)
      refine h2.congr_deriv ?_
      rw [(hstate 0 h0T y).1, mul_inv_cancel₀ (hU.pos 0 h0T _).1.ne', sub_self]
    intro y
    have h3 := is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) y 0
    simp only [hG.base, hY0, sub_zero] at h3
    linarith
  have hYX : ∀ t ∈ Icc 0 T, ∀ y, Y (t, X t y) = y := by
    intro t ht y
    have h1 : ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun r => Y (r, X r y)) 0 (Icc 0 T) r := by
      intro r hr
      have h2 : HasDerivWithinAt (fun r => ((r, X r y) : ℝ × ℝ)) (1, G.u r y) (Icc 0 T) r :=
        (hasDerivWithinAt_id r _).prodMk (hG.time r hr y)
      have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun r => ((r, X r y) : ℝ × ℝ)) r (hY r hr (X r y)) h2
        (fun q hq => ⟨hq, mem_univ _⟩)
      refine h3.congr_deriv ?_
      simp [(hstate r hr y).2]
    have h4 := constant_of_has_deriv_right_zero (f := fun r => Y (r, X r y)) (a := 0) (b := T)
      (fun r hr => (h1 r hr).continuousWithinAt)
      (fun r hr => (h1 r ⟨hr.1, hr.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)) t ht
    rw [h4, hYX0]
  have hXY : ∀ t ∈ Icc 0 T, ∀ x, X t (Y (t, x)) = x := by
    intro t ht x
    obtain ⟨y, rfl⟩ := hsurj t ht x
    rw [hYX t ht]
  refine ⟨Y, hY0, fun t ht x => ⟨hYx t ht x, hYt t ht x⟩, hXY, ?_⟩
  -- far away
  have hc : ∀ c : ℝ, ∃ K₂ : ℝ, ∀ t ∈ Icc 0 T, ‖Y (t, c)‖ ≤ K₂ := fun c =>
    isCompact_Icc.exists_bound_of_continuousOn (fun t ht => (hYt t ht c).continuousWithinAt)
  obtain ⟨K₂, hK₂⟩ := hc |L₀|
  obtain ⟨K₃, hK₃⟩ := hc (-|L₀|)
  refine ⟨max K₂ K₃, fun t ht y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have h1 := (abs_le.mp (hK₂ t ht)).2
    have h2 := hgrow t ht (Y (t, |L₀|)) y (h1.trans ((le_max_left _ _).trans hy))
    rw [hXY t ht] at h2
    have h3 := mul_nonneg hG.m_pos.le (sub_nonneg.mpr (h1.trans ((le_max_left _ _).trans hy)))
    linarith
  · have h1 := (abs_le.mp (hK₃ t ht)).1
    have h4 : y ≤ Y (t, -|L₀|) := by have := le_max_right K₂ K₃; linarith
    have h2 := hgrow t ht y (Y (t, -|L₀|)) h4
    rw [hXY t ht] at h2
    have h3 := mul_nonneg hG.m_pos.le (sub_nonneg.mpr h4)
    linarith

/-- The equations of the flow at the point `x`, in terms of the flow in its mass coordinate. -/
private theorem flowUnit_velocity {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U)
    (hG : FlowUnit T m B K U G X) : ∃ gu : ℝ × ℝ → ℝ, (∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 2 gu (t, x)) ∧
      (∀ t ∈ Icc 0 T, ∀ x, gu (t, x) = (U t x).u) ∧
      ∀ t ∈ Icc 0 T, ∀ y, deriv (fun x => gu (t, x)) (X t y) = G.a t y / G.τ t y ∧
        deriv (fun r => gu (r, X t y)) t + G.u t y * deriv (fun x => gu (t, x)) (X t y) = -deriv (G.pres t) y := by
  have hT := hG.T_pos
  obtain ⟨gu, cu, eu, -⟩ := flowAux_extend hT hU.smooth_u
  simp only at eu
  refine ⟨gu, cu, eu, fun t ht y => ?_⟩
  have hgu : ∀ r ∈ Icc 0 T, ∀ y, gu (r, X r y) = G.u r y := by
    intro r hr y
    rw [eu r hr, ← hG.state r hr y]; rfl
  have hD := ((cu t ht (X t y)).differentiableAt (by norm_num)).hasFDerivAt
  set L := fderiv ℝ gu (t, X t y) with hL
  have hLs : ∀ a b : ℝ, L (a, b) = L (1, 0) * a + L (0, 1) * b := fun a b => flowAux_clm L (a, b)
  have e1 : deriv (fun x => gu (t, x)) (X t y) = L (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((t, x) : ℝ × ℝ)) (X t y) hD
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
  have e2 : deriv (fun r => gu (r, X t y)) t = L (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => ((r, X t y) : ℝ × ℝ)) t hD
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).deriv
  have hτ : 0 < G.τ t y := hG.m_pos.trans_le (hG.box_τ t ht y).1
  -- the derivative in `y`
  have h1 : HasDerivAt (fun y' => gu (t, X t y')) (L (0, G.τ t y)) y :=
    HasFDerivAt.comp_hasDerivAt (f := fun y' : ℝ => ((t, X t y') : ℝ × ℝ)) y hD
      ((hasDerivAt_const _ _).prodMk (hG.space t ht y))
  have h2 : G.a t y = L (0, 1) * G.τ t y := by
    have h3 : (fun y' => gu (t, X t y')) = G.u t := funext fun y' => hgu t ht y'
    rw [h3] at h1
    have h4 := h1.deriv
    rw [hLs, mul_zero, zero_add] at h4
    exact h4
  -- the derivative in the time
  have h5 : HasDerivWithinAt (fun r => gu (r, X r y)) (L (1, G.u t y)) (Icc 0 T) t :=
    HasFDerivAt.comp_hasDerivWithinAt (f := fun r : ℝ => ((r, X r y) : ℝ × ℝ)) t hD
      ((hasDerivWithinAt_id t _).prodMk (hG.time t ht y))
  have h6 : deriv (fun r => G.u r y) t = L (1, G.u t y) :=
    mix_time_unique hT ht (mix_sections ((hG.smooth_u t ht y).differentiableAt (by norm_num))).1
      (fun r hr => (hgu r hr y).symm) h5
  have h7 := hG.momentum t ht y
  unfold Ref.r₀ at h7
  rw [h6, hLs] at h7
  rw [e1, e2]
  refine ⟨by rw [h2]; field_simp, by linarith⟩

/-- The mixed reference for the mean free path one: the flow in its own units. -/
private theorem flowMix_unit {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ C ≥ (1 : ℝ), ∃ C₀ > (0 : ℝ), ∃ M : MixRef, IsFlowMix C C₀ 1 T U M := by
  obtain ⟨m, B, K, G, X, hG⟩ := flowUnit_exists hU
  have hT := hG.T_pos
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hm := hG.m_pos
  have hB : 0 < B := by linarith [hG.one_le_B]
  obtain ⟨Y, hY0, hYd, hXY, K₁, hfar⟩ := flowUnit_inverse hU hG
  obtain ⟨gu, cu, eu, hgu⟩ := flowUnit_velocity hU hG
  obtain ⟨M, hMdef⟩ : ∃ M : MixRef, M = ⟨fun t y => G.θ t y / G.τ t y,
    fun y => Real.log (G.τ 0 y) + 3 / 2 * Real.log (G.θ 0 y), fun t x => gu (t, x), fun t x => Y (t, x)⟩ := ⟨_, rfl⟩
  have Mp : M.p = fun t y => G.θ t y / G.τ t y := by rw [hMdef]
  have Ms : M.s = fun y => Real.log (G.τ 0 y) + 3 / 2 * Real.log (G.θ 0 y) := by rw [hMdef]
  have Mu : M.u = fun t x => gu (t, x) := by rw [hMdef]
  have My : M.yE = fun t x => Y (t, x) := by rw [hMdef]
  have hτ : ∀ t ∈ Icc 0 T, ∀ y, 0 < G.τ t y := fun t ht y => hm.trans_le (hG.box_τ t ht y).1
  have hθ : ∀ t ∈ Icc 0 T, ∀ y, 0 < G.θ t y := fun t ht y => hm.trans_le (hG.box_θ t ht y).1
  have hp : ∀ t ∈ Icc 0 T, ∀ y, 0 < M.p t y := fun t ht y => by rw [Mp]; exact div_pos (hθ t ht y) (hτ t ht y)
  -- smoothness
  have sp : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry M.p) (t, y) := by
    intro t ht y; rw [Mp]
    exact (hG.smooth_θ t ht y).div (hG.smooth_τ t ht y) (hτ t ht y).ne'
  have ss : ContDiff ℝ 2 M.s := by
    rw [contDiff_iff_contDiffAt]
    intro y; rw [Ms]
    have h1 : ContDiffAt ℝ 2 (fun z : ℝ => ((0, z) : ℝ × ℝ)) y := by fun_prop
    have h2 : ContDiffAt ℝ 2 (fun z => G.τ 0 z) y :=
      ContDiffAt.comp (g := Function.uncurry G.τ) (f := fun z : ℝ => ((0, z) : ℝ × ℝ)) y (hG.smooth_τ 0 h0T y) h1
    have h3 : ContDiffAt ℝ 2 (fun z => G.θ 0 z) y :=
      ContDiffAt.comp (g := Function.uncurry G.θ) (f := fun z : ℝ => ((0, z) : ℝ × ℝ)) y (hG.smooth_θ 0 h0T y) h1
    exact (h2.log (hτ 0 h0T y).ne').add (contDiffAt_const.mul (h3.log (hθ 0 h0T y).ne'))
  have sθ : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry M.θ) (t, y) := by
    intro t ht y
    have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => M.p q.1 q.2 ^ (2 / 5 : ℝ)) (t, y) :=
      (sp t ht y).rpow_const_of_ne (hp t ht y).ne'
    have h2 : ContDiff ℝ 2 fun q : ℝ × ℝ => Real.exp (2 * M.s q.2 / 5) :=
      (((contDiff_const.mul (ss.comp contDiff_snd)).div_const 5)).exp
    exact h1.mul h2.contDiffAt
  have hMθ : ∀ t ∈ Icc 0 T, ∀ y, 0 < M.θ t y := fun t ht y =>
    mul_pos (Real.rpow_pos_of_pos (hp t ht y) _) (Real.exp_pos _)
  have sρ : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry M.ρ) (t, y) := fun t ht y =>
    (sp t ht y).div (sθ t ht y) (hMθ t ht y).ne'
  have sb : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 1 (Function.uncurry M.b) (t, y) := by
    intro t ht y
    have h1 := (mix_partials (n := 1) (k := M.p) (sp t ht y)).1
    exact (contDiffAt_const.mul h1).div ((sp t ht y).of_le (by norm_num)) (hp t ht y).ne'
  have sdp : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 1 (Function.uncurry M.dp) (t, y) := fun t ht y =>
    (mix_partials (n := 1) (k := M.p) (sp t ht y)).2
  have sdθ : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 1 (Function.uncurry M.dθ) (t, y) := fun t ht y =>
    (mix_partials (n := 1) (k := M.θ) (sθ t ht y)).2
  -- the derivatives of the flow in its mass coordinate
  have dτ : ∀ t ∈ Icc 0 T, ∀ y, HasDerivAt (fun r => G.τ r y) (G.a t y) t := by
    intro t ht y
    have h1 := (mix_sections ((hG.smooth_τ t ht y).differentiableAt (by norm_num))).1.hasDerivAt
    rwa [hG.mass t ht y] at h1
  have dθt : ∀ t ∈ Icc 0 T, ∀ y, HasDerivAt (fun r => G.θ r y) (-(2 / 3) * (G.θ t y / G.τ t y) * G.a t y) t := by
    intro t ht y
    have h1 := (mix_sections ((hG.smooth_θ t ht y).differentiableAt (by norm_num))).1.hasDerivAt
    rwa [hG.energy t ht y] at h1
  -- the entropy does not depend on the time
  have hent : ∀ t ∈ Icc 0 T, ∀ y, M.s y = Real.log (G.τ t y) + 3 / 2 * Real.log (G.θ t y) := by
    intro t ht y
    have h1 : ∀ r ∈ Icc 0 T, HasDerivAt (fun r => Real.log (G.τ r y) + 3 / 2 * Real.log (G.θ r y)) 0 r := by
      intro r hr
      have h2 := ((dτ r hr y).log (hτ r hr y).ne').add (((dθt r hr y).log (hθ r hr y).ne').const_mul (3 / 2))
      refine h2.congr_deriv ?_
      have := (hτ r hr y).ne'
      have := (hθ r hr y).ne'
      field_simp
      ring
    have h4 := constant_of_has_deriv_right_zero (f := fun r => Real.log (G.τ r y) + 3 / 2 * Real.log (G.θ r y)) (a := 0) (b := T)
      (fun r hr => (h1 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (h1 r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt) t ht
    rw [Ms, h4]
  -- the states of the reference
  have eθ : ∀ t ∈ Icc 0 T, ∀ y, M.θ t y = G.θ t y := by
    intro t ht y
    have h1 := hτ t ht y
    have h2 := hθ t ht y
    have h3 : M.θ t y = Real.exp (Real.log (G.θ t y / G.τ t y) * (2 / 5) + 2 * (Real.log (G.τ t y) + 3 / 2 * Real.log (G.θ t y)) / 5) := by
      unfold MixRef.θ
      rw [hent t ht y, Mp, Real.rpow_def_of_pos (div_pos h2 h1), ← Real.exp_add]
    rw [h3, Real.log_div h2.ne' h1.ne']
    have h4 : (Real.log (G.θ t y) - Real.log (G.τ t y)) * (2 / 5) +
        2 * (Real.log (G.τ t y) + 3 / 2 * Real.log (G.θ t y)) / 5 = Real.log (G.θ t y) := by ring
    rw [h4, Real.exp_log h2]
  have eρ : ∀ t ∈ Icc 0 T, ∀ y, M.ρ t y = (G.τ t y)⁻¹ := by
    intro t ht y
    have h1 := (hτ t ht y).ne'
    have h2 := (hθ t ht y).ne'
    unfold MixRef.ρ
    rw [eθ t ht y, Mp]; field_simp
  have eb : ∀ t ∈ Icc 0 T, ∀ y, M.b t y = G.a t y / G.τ t y := by
    intro t ht y
    have h1 := (hτ t ht y).ne'
    have h2 := (hθ t ht y).ne'
    have h3 := ((dθt t ht y).div (dτ t ht y) h1).deriv
    unfold MixRef.b
    rw [Mp]
    change -(3 / 5) * deriv (fun r => G.θ r y / G.τ r y) t / (G.θ t y / G.τ t y) = _
    have h4 : deriv (fun r => G.θ r y / G.τ r y) t = _ := h3
    rw [h4]; field_simp; ring
  have edp : ∀ t y, M.dp t y = deriv (G.pres t) y := by
    intro t y
    unfold MixRef.dp
    rw [Mp]; rfl
  have hst : ∀ t ∈ Icc 0 T, ∀ x, M.state t x (M.yE t x) = U t x := by
    intro t ht x
    have h1 := hG.state t ht (Y (t, x))
    rw [hXY t ht x] at h1
    unfold MixRef.state
    rw [eρ t ht, eθ t ht, Mu, My]
    simp only
    rw [eu t ht x, ← h1]
    unfold Ref.state
    rfl
  -- the velocity
  have eux : ∀ t ∈ Icc 0 T, ∀ x, M.ux t x = M.b t (M.yE t x) := by
    intro t ht x
    have h1 := (hgu t ht (Y (t, x))).1
    rw [hXY t ht x] at h1
    unfold MixRef.ux
    rw [eb t ht, Mu, My]; exact h1
  have eut : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun r => M.u r x) t + M.u t x * M.ux t x = -M.dp t (M.yE t x) := by
    intro t ht x
    have h1 := (hgu t ht (Y (t, x))).2
    rw [hXY t ht x] at h1
    have h2 : G.u t (Y (t, x)) = gu (t, x) := by
      have h3 := hG.state t ht (Y (t, x))
      rw [hXY t ht x] at h3
      rw [eu t ht x, ← h3]; rfl
    rw [h2] at h1
    rw [edp]
    unfold MixRef.ux
    rw [Mu, My]; exact h1
  -- far away all slopes are zero
  have hK := hG.one_le_K
  have fb : ∀ t ∈ Icc 0 T, ∀ y, K < |y| → M.b t y = 0 ∧ M.dp t y = 0 ∧ M.dθ t y = 0 ∧ deriv (M.ρ t) y = 0 := by
    intro t ht y hy
    have h1 := hG.far₁ t ht y hy
    have a1 := abs_nonneg (G.a t y)
    have a2 := abs_nonneg (deriv (G.τ t) y)
    have a3 := abs_nonneg (G.b t y)
    have b1 : G.a t y = 0 := abs_eq_zero.mp (by linarith)
    have b2 : deriv (G.τ t) y = 0 := abs_eq_zero.mp (by linarith)
    have b3 : deriv (G.θ t) y = 0 := abs_eq_zero.mp (by change |G.b t y| = 0; linarith)
    have d1 := (mix_sections ((hG.smooth_τ t ht y).differentiableAt (by norm_num))).2.hasDerivAt
    have d2 := (mix_sections ((hG.smooth_θ t ht y).differentiableAt (by norm_num))).2.hasDerivAt
    rw [b2] at d1
    rw [b3] at d2
    refine ⟨by rw [eb t ht, b1, zero_div], ?_, ?_, ?_⟩
    · rw [edp]
      have h2 := (d2.div d1 (hτ t ht y).ne').deriv
      rw [zero_mul, mul_zero, sub_zero, zero_div] at h2
      exact h2
    · change deriv (M.θ t) y = 0
      rw [show M.θ t = G.θ t from funext fun y => eθ t ht y]; exact b3
    · rw [show M.ρ t = fun y => (G.τ t y)⁻¹ from funext fun y => eρ t ht y]
      have h2 := (d1.inv (hτ t ht y).ne').deriv
      rw [neg_zero, zero_div] at h2
      exact h2
  have near_far : ∀ y : ℝ, K + 1 ≤ |y| → ∀ᶠ z in 𝓝 y, K < |z| := fun y hy =>
    continuous_abs.continuousAt.eventually (lt_mem_nhds (by linarith : K < |y|))
  have zero_y : ∀ k : ℝ → ℝ, (∀ y, K < |y| → k y = 0) → ∀ y, K + 1 ≤ |y| → deriv k y = 0 := by
    intro k hk y hy
    have h1 : k =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [near_far y hy] with z hz using hk z hz
    rw [h1.deriv_eq, deriv_const]
  have zero_t : ∀ k : ℝ → ℝ → ℝ, (∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 1 (Function.uncurry k) (t, y)) →
      (∀ t ∈ Icc 0 T, ∀ y, K < |y| → k t y = 0) → ∀ t ∈ Icc 0 T, ∀ y, K + 1 ≤ |y| → deriv (fun r => k r y) t = 0 := by
    intro k hs hk t ht y hy
    exact mix_time_unique hT ht (mix_sections ((hs t ht y).differentiableAt one_ne_zero)).1
      (fun r hr => hk r hr y (by linarith)) (hasDerivWithinAt_const t _ (0 : ℝ))
  -- the bounds
  have bd : ∀ k : ℝ → ℝ → ℝ, (∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 1 (Function.uncurry k) (t, y)) →
      (∀ t ∈ Icc 0 T, ∀ y, K < |y| → k t y = 0) → ∃ A ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ y,
        |k t y| ≤ A ∧ |deriv (fun r => k r y) t| ≤ A ∧ |deriv (k t) y| ≤ A := by
    intro k hs hk
    obtain ⟨A₁, hA₁, h1⟩ := mix_bounded (T := T) (L := K + 1) (k := k) (fun t ht y => (hs t ht y).continuousAt)
      (fun t ht y hy => hk t ht y (by linarith))
    obtain ⟨A₂, hA₂, h2⟩ := mix_bounded (T := T) (L := K + 1) (k := fun t y => deriv (fun r => k r y) t)
      (fun t ht y => (mix_partials (n := 0) (k := k) (hs t ht y)).1.continuousAt) (zero_t k hs hk)
    obtain ⟨A₃, hA₃, h3⟩ := mix_bounded (T := T) (L := K + 1) (k := fun t y => deriv (k t) y)
      (fun t ht y => (mix_partials (n := 0) (k := k) (hs t ht y)).2.continuousAt)
      (fun t ht y hy => zero_y (k t) (hk t ht) y hy)
    exact ⟨A₁ + A₂ + A₃, by linarith, fun t ht y => ⟨by linarith [h1 t ht y], by linarith [h2 t ht y], by linarith [h3 t ht y]⟩⟩
  obtain ⟨A₁, hA₁, hb1⟩ := bd M.b sb (fun t ht y hy => (fb t ht y hy).1)
  obtain ⟨A₂, hA₂, hb2⟩ := bd M.dp sdp (fun t ht y hy => (fb t ht y hy).2.1)
  obtain ⟨A₃, hA₃, hb3⟩ := bd M.dθ sdθ (fun t ht y hy => (fb t ht y hy).2.2.1)
  obtain ⟨A₄, hA₄, hb4⟩ := mix_bounded (T := T) (L := K + 1) (k := fun t y => deriv (M.ρ t) y)
    (fun t ht y => (mix_partials (n := 1) (k := M.ρ) (sρ t ht y)).2.continuousAt)
    (fun t ht y hy => (fb t ht y (by linarith)).2.2.2)
  -- the numbers
  set ℓ := |Real.log m| + |Real.log B| with hℓ
  have hlog : ∀ a, m ≤ a → a ≤ B → |Real.log a| ≤ ℓ := by
    intro a h1 h2
    have h3 := Real.log_le_log hm h1
    have h4 := Real.log_le_log (hm.trans_le h1) h2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log B)]
    · linarith [le_abs_self (Real.log B), abs_nonneg (Real.log m)]
  have hℓ0 : 0 ≤ ℓ := by positivity
  set C := 1 + B / m + 3 * ℓ + B + 2 * A₁ + A₂ + 2 * A₃ + A₄ with hC
  have hBm : 0 < B / m := div_pos hB hm
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have lipC : ∀ k : ℝ → ℝ, ∀ A ≤ C, Differentiable ℝ k → (∀ y, |deriv k y| ≤ A) → ∀ y y', |k y - k y'| ≤ C * 1 ^ 2 * |y - y'| := by
    intro k A hA hk hd y y'
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := k) (C := A) (s := univ) (x := y') (y := y) (fun z _ => hk z)
      (fun z _ => hd z) convex_univ (mem_univ _) (mem_univ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [one_pow, mul_one]
    exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  set C₀ := max (|L₀| + 1) (max (K + 1) K₁) with hC₀
  have c1 : |L₀| + 1 ≤ C₀ := le_max_left _ _
  have c2 : K + 1 ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have c3 : K₁ ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Sl, hSl⟩ := hU.left
  obtain ⟨Sr, hSr⟩ := hU.right
  have hSl' : ∀ t ∈ Icc 0 T, ∀ x ≤ -|L₀|, U t x = Sl := fun t ht x hx => hSl t ht x (by linarith [le_abs_self L₀])
  have hSr' : ∀ t ∈ Icc 0 T, ∀ x ≥ |L₀|, U t x = Sr := fun t ht x hx => hSr t ht x (by linarith [le_abs_self L₀])
  have stl : ∀ t ∈ Icc 0 T, ∀ y ≤ -C₀, M.ρ t y = Sl.ρ ∧ M.θ t y = Sl.θ := by
    intro t ht y hy
    have h1 := hG.state t ht y
    rw [hSl' t ht _ ((hfar t ht y).2 (by linarith))] at h1
    rw [eρ t ht, eθ t ht, ← h1]; exact ⟨rfl, rfl⟩
  have str : ∀ t ∈ Icc 0 T, ∀ y ≥ C₀, M.ρ t y = Sr.ρ ∧ M.θ t y = Sr.θ := by
    intro t ht y hy
    have h1 := hG.state t ht y
    rw [hSr' t ht _ ((hfar t ht y).1 (by linarith))] at h1
    rw [eρ t ht, eθ t ht, ← h1]; exact ⟨rfl, rfl⟩
  have ufar : ∀ t ∈ Icc 0 T, ∀ x, C₀ ≤ |x| → M.ux t x = 0 ∧ deriv (fun r => M.u r x) t = 0 := by
    intro t ht x hx
    have hside : ∃ S : State, (∀ᶠ z in 𝓝 x, ∀ r ∈ Icc 0 T, U r z = S) := by
      have hx' : |L₀| < |x| := by linarith
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx'
        exact ⟨Sr, by filter_upwards [lt_mem_nhds hx'] with z hz r hr using hSr' r hr z hz.le⟩
      · rw [abs_of_nonpos h0] at hx'
        have hx2 : x < -|L₀| := by linarith
        exact ⟨Sl, by filter_upwards [gt_mem_nhds hx2] with z hz r hr using hSl' r hr z hz.le⟩
    obtain ⟨S, hS⟩ := hside
    constructor
    · unfold MixRef.ux
      have h1 : M.u t =ᶠ[𝓝 x] fun _ => S.u := by
        filter_upwards [hS] with z hz
        rw [Mu]; simp only; rw [eu t ht z, hz t ht]
      rw [h1.deriv_eq, deriv_const]
    · rw [Mu]
      exact mix_time_unique hT ht (mix_sections (k := fun t x => gu (t, x)) ((cu t ht x).differentiableAt (by norm_num))).1
        (k := fun _ => S.u) (fun r hr => by
          show gu (r, x) = S.u
          rw [eu r hr x, hS.self_of_nhds r hr]) (hasDerivWithinAt_const t _ _)
  refine ⟨C, hC1, C₀, by linarith [abs_nonneg L₀], M, ?_⟩
  have hsf : scaleFlow 1 U = U := by funext t x; simp [scaleFlow]
  have hdiv : C₀ / 1 = C₀ := div_one _
  have m1 : ∀ A, A ≤ C → ∀ a : ℝ, |a| ≤ A → |a| ≤ C * 1 := fun A hA a ha => by rw [mul_one]; exact ha.trans hA
  refine
    { one_le_C := hC1, C₀_pos := by linarith [abs_nonneg L₀], ε_pos := one_pos, smooth_p := ?_, smooth_s := ss.of_le (by norm_num),
      smooth_u := ?_, box_p := ?_, box_s := ?_, box_u := ?_, b_le := ?_, dp_le := ?_, b_lip := ?_,
      dp_lip := ?_, far_y := ?_, far_x := ?_, u_x := ?_, u_t := ?_, far_s := ?_, flow := ?_, yE_zero := ?_, yE_x := ?_,
      yE_t := ?_, slopes := ?_, far := ?_, left := ?_, right := ?_, smooth₂_p := ?_, smooth₂_s := ss, second := ?_ }
  all_goals try simp only [hsf, div_one]
  · exact fun t ht y => (sp t ht y).of_le (by norm_num)
  · intro t ht x; rw [Mu]; exact (cu t ht x).of_le (by norm_num)
  · intro t ht y
    obtain ⟨h1, h2⟩ := hG.box_τ t ht y
    obtain ⟨h3, h4⟩ := hG.box_θ t ht y
    have hle : B / m ≤ C := by rw [hC]; linarith
    rw [Mp]
    constructor
    · calc C⁻¹ ≤ (B / m)⁻¹ := inv_anti₀ hBm hle
        _ = m / B := inv_div _ _
        _ ≤ _ := div_le_div₀ (hm.le.trans h3) h3 (hτ t ht y) h2
    · exact (div_le_div₀ hB.le h4 hm h1).trans hle
  · intro y
    have h1 := hlog _ (hG.box_τ 0 h0T y).1 (hG.box_τ 0 h0T y).2
    have h2 := hlog _ (hG.box_θ 0 h0T y).1 (hG.box_θ 0 h0T y).2
    rw [Ms]
    calc |Real.log (G.τ 0 y) + 3 / 2 * Real.log (G.θ 0 y)| ≤ |Real.log (G.τ 0 y)| + |3 / 2 * Real.log (G.θ 0 y)| := abs_add_le _ _
      _ = |Real.log (G.τ 0 y)| + 3 / 2 * |Real.log (G.θ 0 y)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      _ ≤ C := by rw [hC]; linarith
  · intro t ht x
    have h3 := hG.state t ht (Y (t, x))
    rw [hXY t ht x] at h3
    have h2 : M.u t x = G.u t (Y (t, x)) := by rw [Mu]; simp only; rw [eu t ht x, ← h3]; rfl
    rw [h2]
    refine (hG.box_u t ht _).trans ?_
    rw [hC]; linarith
  · exact fun t ht y => m1 A₁ (by rw [hC]; linarith) _ (hb1 t ht y).1
  · exact fun t ht y => m1 A₂ (by rw [hC]; linarith) _ (hb2 t ht y).1
  · exact fun t ht => lipC (M.b t) A₁ (by rw [hC]; linarith)
      (fun y => (mix_sections ((sb t ht y).differentiableAt one_ne_zero)).2) (fun y => (hb1 t ht y).2.2)
  · exact fun t ht => lipC (M.dp t) A₂ (by rw [hC]; linarith)
      (fun y => (mix_sections ((sdp t ht y).differentiableAt one_ne_zero)).2) (fun y => (hb2 t ht y).2.2)
  · intro t ht y hy
    have h1 := fb t ht y (by linarith)
    exact ⟨h1.1, h1.2.1⟩
  · intro t ht x hx
    obtain ⟨h1, h2⟩ := ufar t ht x hx
    have h3 := eut t ht x
    rw [h1, h2] at h3
    exact ⟨by rw [← eux t ht x]; exact h1, by linarith⟩
  · exact eux
  · exact eut
  · refine ⟨C₀, fun y y' hy hy' => ?_, fun y y' hy hy' => ?_⟩
    · obtain ⟨h1, h2⟩ := str 0 h0T y hy
      obtain ⟨h3, h4⟩ := str 0 h0T y' hy'
      rw [eρ 0 h0T] at h1 h3
      rw [eθ 0 h0T] at h2 h4
      rw [Ms]; simp only
      rw [inv_injective (h1.trans h3.symm), h2, h4]
    · obtain ⟨h1, h2⟩ := stl 0 h0T y hy
      obtain ⟨h3, h4⟩ := stl 0 h0T y' hy'
      rw [eρ 0 h0T] at h1 h3
      rw [eθ 0 h0T] at h2 h4
      rw [Ms]; simp only
      rw [inv_injective (h1.trans h3.symm), h2, h4]
  · exact hst
  · rw [My]; exact hY0
  · intro t ht x; rw [My]; exact (hYd t ht x).1
  · intro t ht x; rw [My]; exact (hYd t ht x).2
  · exact fun t ht y => ⟨m1 A₄ (by rw [hC]; linarith) _ (hb4 t ht y), m1 A₃ (by rw [hC]; linarith) _ (hb3 t ht y).1⟩
  · intro t ht y hy
    have h1 := fb t ht y (by linarith)
    exact ⟨h1.2.2.2, h1.2.2.1⟩
  · exact ⟨Sl, fun t ht => ⟨fun x hx => hSl' t ht x (by linarith), stl t ht⟩⟩
  · exact ⟨Sr, fun t ht => ⟨fun x hx => hSr' t ht x (by linarith), str t ht⟩⟩
  · exact sp
  · intro t ht y
    have h1 := (hb1 t ht y).2
    have h2 := (hb3 t ht y).2
    rw [one_pow, mul_one, hC]
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The mixed reference of a smooth flow exists** for every mean free path, and its constants `C`, `C₀` depend only on the flow. -/
theorem exists_flowMix {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ C ≥ (1 : ℝ), ∃ C₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ M : MixRef, IsFlowMix C C₀ ε T U M := by
  obtain ⟨C, hC, C₀, hC₀, M, hM⟩ := flowMix_unit hU
  exact ⟨C, hC, C₀, hC₀, fun ε hε => ⟨scaleMix ε M, scaleMix_isFlowMix hε.1 hM⟩⟩

end GasFollowsEuler

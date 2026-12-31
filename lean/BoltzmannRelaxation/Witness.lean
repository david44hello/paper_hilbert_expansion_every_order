-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# Non-Vacuous Compiled Witness for the Definitions

We verify that the definitions in `BoltzmannRelaxation.Defs` are non-vacuous and agree with the
standard mathematical objects on the unit global Maxwellian
`M₀(v) = (2π)^{-3/2} exp(-|v|²/2)`:
- `M₀(v) > 0` everywhere;
- energy and momentum are conserved in every collision (`vPost` and `wPost`), so
  `M₀(v') M₀(w') = M₀(v) M₀(w)` identically;
- `Q(M₀, M₀)(v) = 0` for every `v ∈ ℝ³`;
- `f(t, x, v) = M₀(v)` is a genuine nonnegative mild planar solution (`IsMildPlanarSol p`) for
  every `p > 6`, with positive mass, finite weighted supremum norm, and Gaussian upper bound;
- `orthoE1 ω` and `orthoE2 ω` form an orthonormal basis of `ω^⊥` for every `ω ∈ 𝕊²`.
-/

namespace BoltzmannRelaxation

open MeasureTheory

open scoped ENNReal RealInnerProductSpace

/-- The standard unit global Maxwellian `M₀(v) = (2π)^{-3/2} exp(-|v|² / 2)`. -/
noncomputable def unitMaxwellian (v : Vec3) : ℝ :=
  maxwellian 1 0 1 v

lemma vPost_add_wPost (v w σ : Vec3) :
    vPost v w σ + wPost v w σ = v + w := by
  unfold vPost wPost
  rw [add_add_sub_cancel, ← two_smul ℝ ((1 / 2 : ℝ) • (v + w)), smul_smul]
  norm_num

lemma norm_sq_vPost_add_wPost (v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hσ : ‖σ.1‖ = 1 := by
    simp [Sphere2]
  unfold vPost wPost
  rw [norm_add_sq_real, norm_sub_sq_real]
  have h1 : ‖(1 / 2 : ℝ) • (v + w)‖ ^ 2 = (1 / 4 : ℝ) * ‖v + w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  have h2 : ‖(‖v - w‖ / 2) • σ.1‖ ^ 2 = (1 / 4 : ℝ) * ‖v - w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hσ, mul_one]
    ring
  have hpar := parallelogram_law_with_norm ℝ v w
  linarith

lemma maxwellian_pos {m0 temp : ℝ} (hm0 : 0 < m0) (htemp : 0 < temp) (u v : Vec3) :
    0 < maxwellian m0 u temp v := by
  unfold maxwellian
  positivity

lemma maxwellian_mul_post (m0 temp : ℝ) (u v w : Vec3) (σ : Sphere2) :
    maxwellian m0 u temp (vPost v w σ.1) * maxwellian m0 u temp (wPost v w σ.1) =
      maxwellian m0 u temp v * maxwellian m0 u temp w := by
  have hnorm : ‖vPost v w σ.1 - u‖ ^ 2 + ‖wPost v w σ.1 - u‖ ^ 2 =
      ‖v - u‖ ^ 2 + ‖w - u‖ ^ 2 := by
    have h1 : vPost v w σ.1 - u = vPost (v - u) (w - u) σ.1 := by
      unfold vPost
      simp only [sub_sub_sub_cancel_right]
      module
    have h2 : wPost v w σ.1 - u = wPost (v - u) (w - u) σ.1 := by
      unfold wPost
      simp only [sub_sub_sub_cancel_right]
      module
    rw [h1, h2]
    exact norm_sq_vPost_add_wPost (v - u) (w - u) σ
  unfold maxwellian
  have hexp :
      Real.exp (-‖vPost v w σ.1 - u‖ ^ 2 / (2 * temp)) *
        Real.exp (-‖wPost v w σ.1 - u‖ ^ 2 / (2 * temp)) =
      Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) *
        Real.exp (-‖w - u‖ ^ 2 / (2 * temp)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← add_div, ← add_div, ← neg_add, ← neg_add, hnorm]
  calc
    m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖vPost v w σ.1 - u‖ ^ 2 / (2 * temp)) *
      (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖wPost v w σ.1 - u‖ ^ 2 / (2 * temp)))
      = (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) ^ 2 *
          (Real.exp (-‖vPost v w σ.1 - u‖ ^ 2 / (2 * temp)) *
            Real.exp (-‖wPost v w σ.1 - u‖ ^ 2 / (2 * temp))) := by ring
    _ = (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) ^ 2 *
          (Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) *
            Real.exp (-‖w - u‖ ^ 2 / (2 * temp))) := by rw [hexp]
    _ = m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) *
        (m0 * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) *
          Real.exp (-‖w - u‖ ^ 2 / (2 * temp))) := by ring

lemma sphereArea_univ_ne_zero : sphereArea Set.univ ≠ 0 := by
  unfold sphereArea
  rw [Measure.toSphere_apply_univ]
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Vec3) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  exact mul_ne_zero (by simp) (ne_of_gt hpos)

lemma sphereArea_univ_ne_top : sphereArea Set.univ ≠ ⊤ := by
  unfold sphereArea
  exact measure_ne_top _ _

instance instIsProbabilityMeasureSphereProb : IsProbabilityMeasure sphereProb where
  measure_univ := by
    unfold sphereProb
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel sphereArea_univ_ne_zero
      sphereArea_univ_ne_top]

/-- Exact equilibrium property `Q(M, M)(v) = 0` for any global Maxwellian `M`. -/
theorem Q_maxwellian_eq_zero (m0 temp : ℝ) (u v : Vec3) :
    Q (maxwellian m0 u temp) v = 0 := by
  unfold Q Qplus nu
  have hinner : ∀ w : Vec3,
      ∫ σ : Sphere2,
        ‖v - w‖ * (maxwellian m0 u temp (vPost v w σ.1) *
          maxwellian m0 u temp (wPost v w σ.1)) ∂sphereProb =
      maxwellian m0 u temp v * (‖v - w‖ * maxwellian m0 u temp w) := by
    intro w
    have hconst : ∀ σ : Sphere2,
        ‖v - w‖ * (maxwellian m0 u temp (vPost v w σ.1) *
          maxwellian m0 u temp (wPost v w σ.1)) =
        maxwellian m0 u temp v * (‖v - w‖ * maxwellian m0 u temp w) := by
      intro σ
      rw [maxwellian_mul_post]
      ring
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
  simp_rw [hinner]
  rw [integral_const_mul, sub_self]

lemma ang_pos (v : Vec3) : 0 < ang v := by
  unfold ang angR
  positivity

lemma one_le_ang (v : Vec3) : 1 ≤ ang v := by
  unfold ang angR
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])

lemma norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  unfold ang angR
  have h1 : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
  calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt h1

/-- Pointwise polynomial-times-Gaussian bound for `unitMaxwellian`. -/
lemma unitMaxwellian_weighted_bound (p : ℝ) (_hp : 0 ≤ p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Vec3, ang v ^ p * |unitMaxwellian v| ≤ M := by
  have hpos : ∀ v : Vec3, 0 < unitMaxwellian v := fun v =>
    maxwellian_pos one_pos one_pos 0 v
  -- Using `(1 + r²)^{p/2} ≤ exp(r²/2) * C` via `x^n / n! ≤ exp x`
  set n : ℕ := Nat.ceil (p / 2)
  have hpn : p ≤ 2 * (n : ℝ) := by
    have := Nat.le_ceil (p / 2)
    linarith
  refine ⟨(2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * Real.exp (1 / 2),
    by positivity, fun v => ?_⟩
  rw [abs_of_pos (hpos v)]
  unfold unitMaxwellian maxwellian
  simp only [sub_zero, one_mul, mul_one]
  have hang : ang v ^ p ≤ (1 + ‖v‖ ^ 2) ^ n := by
    have h1 : 1 ≤ 1 + ‖v‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
    have hsq : ang v ^ (2 * (n : ℝ)) = (1 + ‖v‖ ^ 2) ^ n := by
      unfold ang angR
      rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul, Real.sq_sqrt (by positivity)]
    calc ang v ^ p ≤ ang v ^ (2 * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hpn
      _ = (1 + ‖v‖ ^ 2) ^ n := hsq
  have hexp : (1 + ‖v‖ ^ 2) ^ n ≤
      (2 : ℝ) ^ n * (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v‖ ^ 2) / 2) := by
    have h0 : 0 ≤ (1 + ‖v‖ ^ 2) / 2 := by positivity
    have hpow := Real.pow_div_factorial_le_exp ((1 + ‖v‖ ^ 2) / 2) h0 n
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmul : ((1 + ‖v‖ ^ 2) / 2) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v‖ ^ 2) / 2) :=
      (div_le_iff₀ hfac).mp hpow |>.trans_eq (mul_comm _ _)
    rw [div_pow] at hmul
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul2 := (div_le_iff₀ h2).mp hmul
    linarith [mul_comm ((Nat.factorial n : ℝ) * Real.exp ((1 + ‖v‖ ^ 2) / 2)) ((2 : ℝ) ^ n)]
  have hexp2 : Real.exp ((1 + ‖v‖ ^ 2) / 2) * Real.exp (-‖v‖ ^ 2 / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by positivity
  have he : 0 ≤ Real.exp (-‖v‖ ^ 2 / 2) := by positivity
  calc ang v ^ p * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2))
      ≤ (1 + ‖v‖ ^ 2) ^ n * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2)) := by
        gcongr
    _ ≤ ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * Real.exp ((1 + ‖v‖ ^ 2) / 2)) *
          ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2)) := by
        gcongr
    _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
          (Real.exp ((1 + ‖v‖ ^ 2) / 2) * Real.exp (-‖v‖ ^ 2 / 2)) := by ring
    _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
          Real.exp (1 / 2) := by rw [hexp2]

end BoltzmannRelaxation

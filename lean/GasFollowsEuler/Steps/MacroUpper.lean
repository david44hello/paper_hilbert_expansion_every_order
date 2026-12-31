-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

import GasFollowsEuler.Steps.ErrThinAux

import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology RealInnerProductSpace

/-! ### Two numbers -/

private lemma mu_phi {r : ℝ} (hr : 0 < r) : (√r - 1) ^ 2 ≤ r * Real.log r - r + 1 := by
  have hs : 0 < √r := Real.sqrt_pos.mpr hr
  have h1 := Real.one_sub_inv_le_log_of_pos hs
  rw [Real.log_sqrt hr.le] at h1
  have h2 := Real.mul_self_sqrt hr.le
  have h3 : r * (1 - (√r)⁻¹) = r - √r := by
    have : r * (√r)⁻¹ = √r := by
      nth_rewrite 1 [← h2]; field_simp
    rw [mul_sub, this, mul_one]
  have h4 := mul_le_mul_of_nonneg_left h1 hr.le
  rw [h3] at h4
  nlinarith

private lemma mu_psi {T : ℝ} (hT : 0 < T) : (√T - 1) ^ 2 ≤ T - 1 - Real.log T := by
  have hs : 0 < √T := Real.sqrt_pos.mpr hT
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hT.le] at h1
  have h2 := Real.mul_self_sqrt hT.le
  nlinarith

private lemma mu_sq {r : ℝ} (hr : 0 < r) : (r - 1) ^ 2 ≤ 2 * (r + 1) * (√r - 1) ^ 2 := by
  have h2 := Real.mul_self_sqrt hr.le
  have h3 : (r - 1) ^ 2 = (√r + 1) ^ 2 * (√r - 1) ^ 2 := by
    have : r - 1 = (√r + 1) * (√r - 1) := by nlinarith
    rw [this]; ring
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (√r - 1)]

/-- The entropy of the density and the temperature, as a function of `r = ρ / ρ̄` and `T = θ / θ̄`. -/
private noncomputable def muE (r T : ℝ) : ℝ := (r * Real.log r - r + 1) + 3 / 2 * (r * (T - 1 - Real.log T))

private lemma muE_nonneg {r T : ℝ} (hr : 0 < r) (hT : 0 < T) : 0 ≤ muE r T := by
  have h1 := (sq_nonneg _).trans (mu_phi hr)
  have h2 := (sq_nonneg _).trans (mu_psi hT)
  unfold muE; positivity

private lemma mu_scalar {r T K : ℝ} (hr : 0 < r) (hT : 0 < T) (hrK : r ≤ K) (hTK : r * T ≤ K) :
    (r - 1) * (r * T - 1) ≤ (16 + 2 * (K + 1) * (2 * K + 1) + 2 * (2 * K + 1)) * muE r T := by
  have hK : 0 < K := hr.trans_le hrK
  have h1 := mu_phi hr
  have h2 := mu_psi hT
  have h1' := (sq_nonneg _).trans h1
  have h2' := (sq_nonneg _).trans h2
  set φ := r * Real.log r - r + 1 with hφ
  set ψ := T - 1 - Real.log T with hψ
  have hE : muE r T = φ + 3 / 2 * (r * ψ) := rfl
  have hE0 := muE_nonneg hr hT
  rcases lt_or_ge r (1 / 2) with h | h
  · -- the gas is thin
    have h3 : √r ≤ 3 / 4 := by
      rw [show (3 / 4 : ℝ) = √((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have h4 : 1 / 16 ≤ φ := by nlinarith
    have h5 : (r - 1) * (r * T - 1) ≤ 1 := by
      have : 0 < r * T := mul_pos hr hT
      nlinarith
    have h6 : 1 ≤ 16 * muE r T := by
      rw [hE]; have : 0 ≤ r * ψ := mul_nonneg hr.le h2'
      linarith
    have h7 : 0 ≤ (2 * (K + 1) * (2 * K + 1) + 2 * (2 * K + 1)) * muE r T := by positivity
    linarith
  · have hT2 : T ≤ 2 * K := by nlinarith
    have h3 : (r - 1) ^ 2 ≤ 2 * (K + 1) * φ := by
      refine (mu_sq hr).trans ?_
      gcongr
    have h4 : (T - 1) ^ 2 ≤ 2 * (2 * K + 1) * ψ := by
      refine (mu_sq hT).trans ?_
      gcongr
    have h5 : (r - 1) * (r * T - 1) ≤ (r - 1) ^ 2 * (2 * K + 1) + (T - 1) ^ 2 := by
      nlinarith [sq_nonneg (r - 1 - (T - 1)), sq_nonneg (r - 1), sq_nonneg (T - 1),
        mul_le_mul_of_nonneg_left hT2 (sq_nonneg (r - 1))]
    have h6 : ψ ≤ 2 * (r * ψ) := by nlinarith
    have h7 : (r - 1) ^ 2 * (2 * K + 1) ≤ 2 * (K + 1) * φ * (2 * K + 1) := by gcongr
    have h8 : 2 * (2 * K + 1) * ψ ≤ 2 * (2 * K + 1) * (2 * (r * ψ)) := by gcongr
    have hrψ : 0 ≤ r * ψ := mul_nonneg hr.le h2'
    rw [hE]
    have h9 : 0 ≤ (K + 1) * (2 * K + 1) * (r * ψ) := by positivity
    have h10 : 0 ≤ (2 * K + 1) * φ := by positivity
    have h11 : 0 ≤ (2 * K + 1) * (r * ψ) := by positivity
    nlinarith

/-! ### The macroscopic part -/

private lemma mu_pressure {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) :
    pressureFn τ (Real.log τ + 3 / 2 * Real.log θ) = θ / τ := by
  unfold pressureFn
  rw [show 2 * (Real.log τ + 3 / 2 * Real.log θ) / 3 = Real.log τ * (2 / 3) + Real.log θ by ring, Real.exp_add,
    Real.exp_log hθ, ← Real.rpow_def_of_pos hτ, ← mul_assoc, ← Real.rpow_add hτ]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

private lemma mu_relPressure {ρ ϑ τ θ : ℝ} (hρ : 0 < ρ) (hϑ : 0 < ϑ) (hτ : 0 < τ) (hθ : 0 < θ) :
    ρ * relPressure ρ⁻¹ (-Real.log ρ + 3 / 2 * Real.log ϑ) τ (Real.log τ + 3 / 2 * Real.log θ) =
      θ / τ * (τ⁻¹ * (2 / 3 * muE (ρ * τ) (ϑ / θ) + (ρ * τ - 1) * (ρ * τ * (ϑ / θ) - 1))) := by
  have h1 := mu_pressure (inv_pos.mpr hρ) hϑ
  rw [Real.log_inv] at h1
  unfold relPressure muE
  rw [h1, mu_pressure hτ hθ, Real.log_mul hρ.ne' hτ.ne', Real.log_div hϑ.ne' hθ.ne']
  field_simp
  ring

/-! ### Moments -/

private lemma mu_sq_shift {g : Vec3 → ℝ} {ρ : ℝ} {U : Vec3} (a : Vec3) (i0 : Integrable g)
    (i1 : Integrable fun v : Vec3 => g v • v) (i2 : Integrable fun v : Vec3 => ‖v - U‖ ^ 2 * g v)
    (h0 : (∫ v, g v) = ρ) (h1 : (∫ v : Vec3, g v • v) = ρ • U) :
    Integrable (fun v : Vec3 => ‖v - a‖ ^ 2 * g v) ∧
      (∫ v : Vec3, ‖v - a‖ ^ 2 * g v) = (∫ v : Vec3, ‖v - U‖ ^ 2 * g v) + ρ * ‖U - a‖ ^ 2 := by
  have j1 : Integrable (fun v : Vec3 => ⟪U - a, g v • v⟫) := i1.const_inner _
  have e1 : (∫ v : Vec3, ⟪U - a, g v • v⟫) = ρ * ⟪U - a, U⟫ := by
    rw [integral_inner i1, h1, inner_smul_right]
  have hpt : (fun v : Vec3 => ‖v - a‖ ^ 2 * g v) = fun v : Vec3 =>
      (‖v - U‖ ^ 2 * g v + 2 * ⟪U - a, g v • v⟫) + (‖U - a‖ ^ 2 - 2 * ⟪U - a, U⟫) * g v := by
    ext v
    have h2 : v - a = (v - U) + (U - a) := by abel
    rw [h2, norm_add_sq_real, inner_smul_right, real_inner_comm, inner_sub_right]
    ring
  have j2 := (i2.add (j1.const_mul 2)).add (i0.const_mul (‖U - a‖ ^ 2 - 2 * ⟪U - a, U⟫))
  rw [hpt]
  refine ⟨j2, ?_⟩
  have e2 : (∫ v : Vec3, (‖v - U‖ ^ 2 * g v + 2 * ⟪U - a, g v • v⟫) + (‖U - a‖ ^ 2 - 2 * ⟪U - a, U⟫) * g v) =
      (∫ v : Vec3, (‖v - U‖ ^ 2 * g v + 2 * ⟪U - a, g v • v⟫)) + ∫ v, (‖U - a‖ ^ 2 - 2 * ⟪U - a, U⟫) * g v :=
    integral_add (i2.add (j1.const_mul 2)) (i0.const_mul _)
  have e3 : (∫ v : Vec3, (‖v - U‖ ^ 2 * g v + 2 * ⟪U - a, g v • v⟫)) =
      (∫ v : Vec3, ‖v - U‖ ^ 2 * g v) + ∫ v : Vec3, 2 * ⟪U - a, g v • v⟫ :=
    integral_add i2 (j1.const_mul 2)
  rw [e2, e3, integral_const_mul, integral_const_mul, e1, h0]
  ring

private lemma mu_max_meas (ρ θ : ℝ) (u : Vec3) : Measurable (maxwellian ρ u θ) := by
  unfold maxwellian; fun_prop

/-- The moments of a Maxwellian. -/
private lemma mu_max_moments {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) :
    Integrable (maxwellian ρ u θ) ∧ Integrable (fun v => ang v ^ 2 * maxwellian ρ u θ v) ∧
      (∫ v, ang v ^ 2 * maxwellian ρ u θ v) = ρ * (1 + 3 * θ + ‖u‖ ^ 2) := by
  have hpos := maxwellian_pos hρ hθ u
  have h0 := integral_maxwellian (ρ := ρ) hθ u
  have h2 := integral_maxwellian_norm_sub_sq (ρ := ρ) hθ u
  have i0 : Integrable (maxwellian ρ u θ) := by
    by_contra h
    rw [integral_undef h] at h0
    exact hρ.ne h0
  have i2 : Integrable (fun v : Vec3 => ‖v - u‖ ^ 2 * maxwellian ρ u θ v) := by
    by_contra h
    rw [integral_undef h] at h2
    have : 0 < 3 * ρ * θ := by positivity
    linarith
  have i1 : Integrable (fun v : Vec3 => maxwellian ρ u θ v • v) := by
    refine ((i2.add (i0.const_mul (1 + ‖u‖)))).mono' ((mu_max_meas ρ θ u).smul measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]
    rw [norm_smul, Real.norm_of_nonneg (hpos v).le, ← add_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hpos v).le
    have h3 : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v - u) u
    nlinarith [sq_nonneg (‖v - u‖ - 1)]
  obtain ⟨i3, e3⟩ := mu_sq_shift 0 i0 i1 i2 h0 (integral_maxwellian_smul hθ u)
  simp only [sub_zero] at i3 e3
  have hpt : (fun v => ang v ^ 2 * maxwellian ρ u θ v) = fun v => maxwellian ρ u θ v + ‖v‖ ^ 2 * maxwellian ρ u θ v := by
    ext v; rw [ang_sq]; ring
  rw [hpt]
  exact ⟨i0, i0.add i3, by rw [integral_add i0 i3, h0, e3, h2]; ring⟩

/-- The moments of a function with a bound for the norm. -/
private lemma mu_moments {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable g ∧ Integrable (fun v : Vec3 => g v • v) ∧ Integrable (fun v => ang v ^ 2 * g v) ∧
      Integrable (fun v => g v * Real.log (g v)) := by
  obtain ⟨_, _, H⟩ := ErrAux.thin_moment hp hW
  obtain ⟨_, _, H'⟩ := ErrAux.log_moment hp hW
  obtain ⟨i0, i1, i2, -⟩ := H g hg
  obtain ⟨i3, -⟩ := H' g hg
  refine ⟨i0, ?_, i2, ?_⟩
  · refine i1.mono' (hg.meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hg.nonneg v), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_ang v) (hg.nonneg v)
  · refine i3.mono' (hg.meas.mul (Real.measurable_log.comp hg.meas)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)

/-- The mean velocity and the temperature. -/
private lemma mu_centered {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : 0 < dens g) :
    0 < tempV g ∧ (∫ v : Vec3, g v • v) = dens g • meanV g ∧ Integrable (fun v : Vec3 => ‖v - meanV g‖ ^ 2 * g v) ∧
      (∫ v : Vec3, ‖v - meanV g‖ ^ 2 * g v) = 3 * dens g * tempV g := by
  obtain ⟨_, _, H⟩ := ErrAux.thin_means hp hW
  have hT := (H g hg hd).1
  have he : (∫ v : Vec3, ‖v - meanV g‖ ^ 2 * g v) = 3 * dens g * tempV g := by
    unfold tempV; field_simp
  refine ⟨hT, ?_, ?_, he⟩
  · unfold meanV; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  · by_contra h
    rw [integral_undef h] at he
    have : 0 < 3 * dens g * tempV g := by positivity
    linarith

/-! ### The splitting of the entropy -/

private lemma mu_log {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u v : Vec3) :
    Real.log (maxwellian ρ u θ v) = Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ)
      - ‖v - u‖ ^ 2 / (2 * θ) := by
  unfold maxwellian
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

/-- The entropy relative to `M̄` is the one relative to `M_g` and the one of `M_g` relative to `M̄`. -/
private lemma mu_split {p W τ θ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hτ : 0 < τ) (hθ : 0 < θ) (a : Vec3) {g : Vec3 → ℝ}
    (hg : VelAdm p W g) (hd : 0 < dens g) :
    velEnt g (maxwellian τ⁻¹ a θ) = (∫ v, relDensity (g v) (locMax g v)) + τ⁻¹ * muE (dens g * τ) (tempV g / θ)
      + dens g * ‖meanV g - a‖ ^ 2 / (2 * θ) := by
  obtain ⟨i0, i1, -, il⟩ := mu_moments hp hW hg
  obtain ⟨hT, h1, i2, e2⟩ := mu_centered hp hW hg hd
  have hρb : 0 < τ⁻¹ := inv_pos.mpr hτ
  have h0 : (∫ v, g v) = dens g := rfl
  obtain ⟨i3, e3⟩ := mu_sq_shift a i0 i1 i2 h0 h1
  obtain ⟨m0, -⟩ := mu_max_moments hd hT (meanV g)
  obtain ⟨n0, -⟩ := mu_max_moments hρb hθ a
  set ρ := dens g with hρ
  set U := meanV g with hU
  set ϑ := tempV g with hϑ
  have hloc : locMax g = maxwellian ρ U ϑ := rfl
  rw [hloc]
  set A := Real.log ρ - Real.log τ⁻¹ - 3 / 2 * Real.log ϑ + 3 / 2 * Real.log θ with hA
  -- the relative entropy is integrable
  have hrel : Integrable (fun v => relDensity (g v) (maxwellian ρ U ϑ v)) := by
    have hpt : (fun v => relDensity (g v) (maxwellian ρ U ϑ v)) = fun v => ((g v * Real.log (g v) -
        (Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log ϑ) + 1) * g v) +
          (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v)) + maxwellian ρ U ϑ v := by
      ext v
      unfold relDensity
      have hM := maxwellian_pos hd hT U v
      rcases (hg.nonneg v).eq_or_lt with h | h
      · rw [← h]; ring
      · rw [Real.log_div h.ne' hM.ne', mu_log hd hT]; field_simp; ring
    rw [hpt]
    exact ((il.sub (i0.const_mul _)).add (i2.const_mul _)).add m0
  have hpt : (fun v => relDensity (g v) (maxwellian τ⁻¹ a θ v)) = fun v =>
      (((relDensity (g v) (maxwellian ρ U ϑ v) + A * g v) - (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v)) +
        (2 * θ)⁻¹ * (‖v - a‖ ^ 2 * g v)) + (maxwellian τ⁻¹ a θ v - maxwellian ρ U ϑ v) := by
    ext v
    unfold relDensity
    have hM := maxwellian_pos hd hT U v
    have hN := maxwellian_pos hρb hθ a v
    rcases (hg.nonneg v).eq_or_lt with h | h
    · rw [← h]; ring
    · rw [Real.log_div h.ne' hM.ne', Real.log_div h.ne' hN.ne', mu_log hd hT, mu_log hρb hθ, hA]; field_simp; ring
  have k1 := hrel.add (i0.const_mul A)
  have k2 := k1.sub (i2.const_mul (2 * ϑ)⁻¹)
  have k3 := k2.add (i3.const_mul (2 * θ)⁻¹)
  unfold velEnt
  rw [hpt]
  have s1 : (∫ v, (((relDensity (g v) (maxwellian ρ U ϑ v) + A * g v) - (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v)) +
        (2 * θ)⁻¹ * (‖v - a‖ ^ 2 * g v)) + (maxwellian τ⁻¹ a θ v - maxwellian ρ U ϑ v)) =
      (∫ v, ((relDensity (g v) (maxwellian ρ U ϑ v) + A * g v) - (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v)) +
        (2 * θ)⁻¹ * (‖v - a‖ ^ 2 * g v)) + ∫ v, (maxwellian τ⁻¹ a θ v - maxwellian ρ U ϑ v) :=
    integral_add k3 (n0.sub m0)
  have s2 : (∫ v, ((relDensity (g v) (maxwellian ρ U ϑ v) + A * g v) - (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v)) +
        (2 * θ)⁻¹ * (‖v - a‖ ^ 2 * g v)) =
      (∫ v, (relDensity (g v) (maxwellian ρ U ϑ v) + A * g v) - (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v)) +
        ∫ v, (2 * θ)⁻¹ * (‖v - a‖ ^ 2 * g v) := integral_add k2 (i3.const_mul _)
  have s3 : (∫ v, (relDensity (g v) (maxwellian ρ U ϑ v) + A * g v) - (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v)) =
      (∫ v, (relDensity (g v) (maxwellian ρ U ϑ v) + A * g v)) - ∫ v, (2 * ϑ)⁻¹ * (‖v - U‖ ^ 2 * g v) :=
    integral_sub k1 (i2.const_mul _)
  have s4 : (∫ v, (relDensity (g v) (maxwellian ρ U ϑ v) + A * g v)) =
      (∫ v, relDensity (g v) (maxwellian ρ U ϑ v)) + ∫ v, A * g v := integral_add hrel (i0.const_mul _)
  rw [s1, s2, s3, s4, integral_sub n0 m0, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_maxwellian hθ, integral_maxwellian hT, e3, e2, h0, hA]
  unfold muE
  rw [Real.log_mul hd.ne' hτ.ne', Real.log_div hT.ne' hθ.ne', Real.log_inv]
  field_simp
  ring

/-- In vacuum the entropy is the density of `M̄`. -/
private lemma mu_vacuum {p W ρ θ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hθ : 0 < θ) (a : Vec3) {g : Vec3 → ℝ}
    (hg : VelAdm p W g) (hd : dens g = 0) : velEnt g (maxwellian ρ a θ) = ρ := by
  obtain ⟨i0, -⟩ := mu_moments hp hW hg
  have h1 := (integral_eq_zero_iff_of_nonneg hg.nonneg i0).mp hd
  refine Eq.trans ?_ (integral_maxwellian (ρ := ρ) hθ a)
  unfold velEnt
  refine integral_congr_ae ?_
  filter_upwards [h1] with v hv
  rw [hv]; simp [relDensity]

/-! ### The bound -/

private lemma mu_core {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ (W τ u θ : ℝ) (g : Vec3 → ℝ), c.m ≤ τ → τ ≤ c.B → c.m ≤ θ → θ ≤ c.B → VelAdm p W g →
      (∫ v, ang v ^ 2 * g v) ≤ K →
        macroP τ (Real.log τ + 3 / 2 * Real.log θ) g ≤ C * velEnt g (⟨τ⁻¹, u, θ⟩ : State).gas := by
  have hm := hc.m_pos
  have hB : 0 < c.B := one_pos.trans_le hc.one_le_B
  have hBm : 1 ≤ c.B / c.m := by rw [le_div_iff₀ hm]; linarith [hc.m_le, hc.one_le_B]
  set K₁ := K * c.B * (1 + 1 / c.m) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set C₀ := 16 + 2 * (K₁ + 1) * (2 * K₁ + 1) + 2 * (2 * K₁ + 1) with hC₀
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; nlinarith [mul_pos hK₁0 hK₁0]
  refine ⟨c.B / c.m * (2 + C₀), by nlinarith, fun W τ u θ g h1 h2 h3 h4 hg' hK2 => ?_⟩
  have hτ : 0 < τ := hm.trans_le h1
  have hθ : 0 < θ := hm.trans_le h3
  have hW : 1 ≤ max 1 W := le_max_left _ _
  have hg : VelAdm p (max 1 W) g :=
    ⟨hg'.meas, hg'.nonneg, hg'.bound.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  have hpb : θ / τ ≤ c.B / c.m := div_le_div₀ hB.le h4 hm h1
  have hpb0 : 0 < θ / τ := by positivity
  change _ ≤ _ * velEnt g (maxwellian τ⁻¹ (u • e1) θ)
  by_cases hz : dens g = 0
  · rw [mu_vacuum hp hW hθ _ hg hz, macroP, if_pos hz, mu_pressure hτ hθ]
    have h5 : 5 / 3 * (θ / τ / τ) = (θ / τ * (5 / 3)) * τ⁻¹ := by field_simp
    rw [h5]
    have := inv_pos.mpr hτ
    gcongr
    linarith
  have hd : 0 < dens g := lt_of_le_of_ne (integral_nonneg hg.nonneg) (Ne.symm hz)
  obtain ⟨i0, i1, i2, -⟩ := mu_moments hp hW hg
  obtain ⟨hT, e1, i3, e3⟩ := mu_centered hp hW hg hd
  obtain ⟨i4, e4⟩ := mu_sq_shift 0 i0 i1 i3 rfl e1
  simp only [sub_zero] at i4 e4
  have e5 : (∫ v, ang v ^ 2 * g v) = dens g + ∫ v : Vec3, ‖v‖ ^ 2 * g v := by
    have hpt : (fun v => ang v ^ 2 * g v) = fun v => g v + ‖v‖ ^ 2 * g v := by
      ext v; rw [ang_sq]; ring
    rw [hpt, integral_add i0 i4]; rfl
  have h5 : dens g + 3 * dens g * tempV g ≤ K := by
    have : 0 ≤ (∫ v, g v) * ‖meanV g‖ ^ 2 := mul_nonneg (integral_nonneg hg.nonneg) (sq_nonneg _)
    linarith
  have hρT : 0 < dens g * tempV g := by positivity
  -- the numbers `r` and `T`
  have hr : 0 < dens g * τ := by positivity
  have hTT : 0 < tempV g / θ := by positivity
  have hrK : dens g * τ ≤ K₁ := by
    have a1 : dens g * τ ≤ K * c.B := by gcongr; linarith
    have a2 : 0 ≤ K * c.B * (1 / c.m) := by positivity
    rw [hK₁]; linarith
  have hTK : dens g * τ * (tempV g / θ) ≤ K₁ := by
    have a1 : dens g * τ * (tempV g / θ) = dens g * tempV g * τ * (1 / θ) := by ring
    have a2 : dens g * tempV g * τ * (1 / θ) ≤ K * c.B * (1 / c.m) := by gcongr; linarith
    have a3 : 0 ≤ K * c.B := by positivity
    rw [hK₁, a1]; linarith
  have hS := mu_scalar hr hTT hrK hTK
  have hE := muE_nonneg hr hTT
  rw [mu_split hp hW hτ hθ _ hg hd, macroP, if_neg hz, gasEnt, mu_relPressure hd hT hτ hθ, mu_pressure hτ hθ]
  rw [← hC₀] at hS
  set E := muE (dens g * τ) (tempV g / θ)
  set H := ∫ v, relDensity (g v) (locMax g v)
  have hH : 0 ≤ H := integral_nonneg fun v => relEntropy_integrand_nonneg (hg.nonneg v) (maxwellian_pos hd hT _ v)
  have hV : 0 ≤ dens g * ‖meanV g - u • GasFollowsEuler.e1‖ ^ 2 / (2 * θ) := by positivity
  have hτi := inv_pos.mpr hτ
  have b1 : θ / τ * (τ⁻¹ * (2 / 3 * E + (dens g * τ - 1) * (dens g * τ * (tempV g / θ) - 1))) + 2 / 3 * (θ / τ) * H ≤
      θ / τ * ((2 + C₀) * (H + τ⁻¹ * E)) := by
    have b2 : τ⁻¹ * (2 / 3 * E + (dens g * τ - 1) * (dens g * τ * (tempV g / θ) - 1)) ≤ τ⁻¹ * (2 / 3 * E + C₀ * E) := by
      gcongr
    have b3 : 0 ≤ τ⁻¹ * E := by positivity
    have b4 : τ⁻¹ * (2 / 3 * E + (dens g * τ - 1) * (dens g * τ * (tempV g / θ) - 1)) + 2 / 3 * H ≤
        (2 + C₀) * (H + τ⁻¹ * E) := by nlinarith
    calc _ = θ / τ * (τ⁻¹ * (2 / 3 * E + (dens g * τ - 1) * (dens g * τ * (tempV g / θ) - 1)) + 2 / 3 * H) := by ring
      _ ≤ _ := by gcongr
  refine b1.trans ?_
  have b5 : 0 ≤ (2 + C₀) * (H + τ⁻¹ * E) := by positivity
  calc θ / τ * ((2 + C₀) * (H + τ⁻¹ * E)) ≤ c.B / c.m * ((2 + C₀) * (H + τ⁻¹ * E)) := by gcongr
    _ = c.B / c.m * (2 + C₀) * (H + τ⁻¹ * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Lemma 5.2:** near the reference `𝖯 ≤ C 𝖾` with a constant that does not depend on a bound for the norm. If only the norm is
bounded, the constant depends on this bound. -/
theorem macroP_le_velEnt {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) :
    ∃ κ₀ > (0 : ℝ), ∃ C₅ ≥ (1 : ℝ),
      (∀ (W τ u θ : ℝ) (g : Vec3 → ℝ), c.m ≤ τ → τ ≤ c.B → |u| ≤ c.B → c.m ≤ θ → θ ≤ c.B → VelAdm p W g →
        wInt 2 (fun v => g v - (⟨τ⁻¹, u, θ⟩ : State).gas v) ≤ κ₀ →
          macroP τ (Real.log τ + 3 / 2 * Real.log θ) g ≤ C₅ * velEnt g (⟨τ⁻¹, u, θ⟩ : State).gas) ∧
      ∀ W ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (τ u θ : ℝ) (g : Vec3 → ℝ), c.m ≤ τ → τ ≤ c.B → |u| ≤ c.B → c.m ≤ θ → θ ≤ c.B →
        VelAdm p W g → macroP τ (Real.log τ + 3 / 2 * Real.log θ) g ≤ C * velEnt g (⟨τ⁻¹, u, θ⟩ : State).gas := by
  have hm := hc.m_pos
  have hB : 0 < c.B := one_pos.trans_le hc.one_le_B
  have hK : 1 ≤ 1 + c.m⁻¹ * (1 + 3 * c.B + c.B ^ 2) := by
    have : 0 ≤ c.m⁻¹ * (1 + 3 * c.B + c.B ^ 2) := by positivity
    linarith
  obtain ⟨C₅, hC₅, h5⟩ := mu_core hc hp hK
  refine ⟨1, one_pos, C₅, hC₅, fun W τ u θ g h1 h2 h3 h4 h6 hg hw => ?_, fun W hW => ?_⟩
  · refine h5 W τ u θ g h1 h2 h4 h6 hg ?_
    have hτ : 0 < τ := hm.trans_le h1
    have hθ : 0 < θ := hm.trans_le h4
    have hρ := inv_pos.mpr hτ
    have hg' : VelAdm p (max 1 W) g :=
      ⟨hg.meas, hg.nonneg, hg.bound.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
    obtain ⟨-, -, i2, -⟩ := mu_moments hp (le_max_left 1 W) hg'
    obtain ⟨-, j2, k2⟩ := mu_max_moments hρ hθ (u • e1)
    have e : wInt 2 (fun v => g v - (⟨τ⁻¹, u, θ⟩ : State).gas v) =
        ∫ v, ang v ^ 2 * |g v - maxwellian τ⁻¹ (u • e1) θ v| := by
      unfold wInt State.gas
      simp only [ErrAux.ang_rpow_two]
    rw [e] at hw
    have i3 := ErrAux.integrable_abs_sub (w := fun v => ang v ^ 2) (fun v => sq_nonneg _) i2 j2
    have hle : (∫ v, ang v ^ 2 * g v) ≤
        ∫ v, (ang v ^ 2 * |g v - maxwellian τ⁻¹ (u • e1) θ v| + ang v ^ 2 * maxwellian τ⁻¹ (u • e1) θ v) := by
      refine integral_mono i2 (i3.add j2) fun v => ?_
      have := le_abs_self (g v - maxwellian τ⁻¹ (u • e1) θ v)
      have h7 := mul_le_mul_of_nonneg_left this (sq_nonneg (ang v))
      simp only
      linarith
    rw [integral_add i3 j2, k2] at hle
    have h8 : ‖u • e1‖ ^ 2 ≤ c.B ^ 2 := by
      rw [norm_smul, show ‖e1‖ = 1 from stdBasis_norm 0, mul_one, Real.norm_eq_abs]
      gcongr
    have h9 : τ⁻¹ * (1 + 3 * θ + ‖u • e1‖ ^ 2) ≤ c.m⁻¹ * (1 + 3 * c.B + c.B ^ 2) := by gcongr
    linarith
  · obtain ⟨K, hK, H⟩ := ErrAux.thin_moment hp hW
    obtain ⟨C, hC, h6⟩ := mu_core hc hp hK
    exact ⟨C, hC, fun τ u θ g h1 h2 _ h4 h7 hg => h6 W τ u θ g h1 h2 h4 h7 hg (H g hg).2.2.2.2.2⟩

end GasFollowsEuler

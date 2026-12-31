-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCutoffAuxD

public import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part G: the algebra of the formal computation

The macroscopic quantities of a velocity distribution, the identity for `balance`, and the derivatives of the
coefficients of `ψ = θ̄ log M̄`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Moments of a velocity distribution -/

theorem ec_g_int {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) {φ : Vec3 → ℝ}
    (hφm : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ v, |φ v| ≤ C * ang v ^ 2) :
    Integrable (fun v => φ v * g v) volume := by
  refine ((integrable_ang_rpow_neg (α := p - 2) (by linarith)).const_mul (C * W)).mono'
    (hφm.mul hg.meas).aestronglyMeasurable ?_
  filter_upwards [ec_ae_vel hW hg.bound] with v hv
  rw [Real.norm_eq_abs, abs_mul]
  calc |φ v| * |g v| ≤ (C * ang v ^ 2) * (W * ang v ^ (-p)) :=
        mul_le_mul (hφ v) hv (abs_nonneg _) (mul_nonneg hC (sq_nonneg _))
    _ = C * W * (ang v ^ (2 : ℝ) * ang v ^ (-p)) := by rw [Real.rpow_two]; ring
    _ = C * W * ang v ^ (-(p - 2)) := by rw [← Real.rpow_add (ang_pos _)]; congr 2; ring

theorem ec_moments {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable g volume ∧ Integrable (fun v : Vec3 => v 0 * g v) volume ∧
      Integrable (fun v : Vec3 => v 0 ^ 2 * g v) volume ∧ Integrable (fun v : Vec3 => g v * Real.log (g v)) volume ∧
      Integrable (fun v : Vec3 => v 0 * (g v * Real.log (g v))) volume := by
  have h1 : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
  obtain ⟨C, hC, hCb⟩ := ec_ent_bound (K := W) hp
  have hLm : Measurable fun v => g v * Real.log (g v) := hg.meas.mul (Real.measurable_log.comp hg.meas)
  have hLb : ∀ᵐ v ∂volume, |g v * Real.log (g v)| ≤ C * ang v ^ (-5 : ℝ) := by
    filter_upwards [ec_ae_vel hW hg.bound] with v hv
    rw [abs_of_nonneg (hg.nonneg v)] at hv
    exact hCb v _ (hg.nonneg v) hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := ec_g_int hp hW hg (φ := fun _ => 1) measurable_const zero_le_one
      (fun v => by rw [abs_one, one_mul]; exact h1 v)
    simpa using this
  · exact ec_g_int hp hW hg (by fun_prop) zero_le_one (fun v => by
      rw [one_mul]; exact (ec_coord_le v 0).trans (by nlinarith [one_le_ang v]))
  · exact ec_g_int hp hW hg (by fun_prop) zero_le_one (fun v => by
      rw [one_mul, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ec_coord_le v 0) 2)
  · refine (ec_int4.const_mul C).mono' hLm.aestronglyMeasurable ?_
    filter_upwards [hLb] with v hv
    exact hv.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) v) hC)
  · refine (ec_int4.const_mul C).mono' ((by fun_prop : Measurable fun v : Vec3 => v 0).mul hLm).aestronglyMeasurable ?_
    filter_upwards [hLb] with v hv
    rw [Real.norm_eq_abs, abs_mul]
    calc |v 0| * |g v * Real.log (g v)| ≤ ang v * (C * ang v ^ (-5 : ℝ)) :=
          mul_le_mul (ec_coord_le v 0) hv (abs_nonneg _) (ang_pos v).le
      _ = C * ang v ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring

/-- `log` of a Maxwellian. -/
theorem ec_log_max {m0 temp : ℝ} (hm : 0 < m0) (ht : 0 < temp) (u v : Vec3) :
    Real.log (maxwellian m0 u temp v) =
      Real.log m0 - 3 / 2 * Real.log (2 * Real.pi) - 3 / 2 * Real.log temp - ‖v - u‖ ^ 2 / (2 * temp) := by
  unfold maxwellian
  have h1 : 0 < 2 * Real.pi := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), Real.log_mul h1.ne' ht.ne']
  ring

theorem ec_relDensity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    relDensity a b = a * Real.log a - a * Real.log b - a + b := by
  unfold relDensity
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp
  · rw [Real.log_div hapos.ne' hb.ne']; ring

theorem ec_ae_zero {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (h0 : dens g = 0) :
    g =ᵐ[volume] 0 :=
  (integral_eq_zero_iff_of_nonneg hg.nonneg (ec_moments hp hW hg).1).mp h0

/-- `∫ h[g | M_g] dv = ∫ g log g dv + ρ (s + c₀)`. -/
theorem ec_relEnt {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (hρ : 0 < dens g) :
    0 < tempV g ∧ ∫ v, relDensity (g v) (locMax g v) = (∫ v, g v * Real.log (g v)) +
      dens g * (gasEnt g + 3 / 2 * Real.log (2 * Real.pi) + 3 / 2) := by
  obtain ⟨i1, _, _, i4, _⟩ := ec_moments hp hW hg
  set ρ := dens g with hρd
  set U := meanV g with hU
  have h1 : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
  have iE : Integrable (fun v : Vec3 => ‖v - U‖ ^ 2 * g v) volume := by
    refine ec_g_int hp hW hg (by fun_prop) (C := 2 + 2 * ‖U‖ ^ 2) (by positivity) fun v => ?_
    rw [abs_of_nonneg (sq_nonneg _), ang_sq]
    have h2 := norm_sub_le v U
    have h3 : ‖v - U‖ ^ 2 ≤ (‖v‖ + ‖U‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖v‖ - ‖U‖), sq_nonneg (‖v‖ * ‖U‖), sq_nonneg ‖U‖, sq_nonneg ‖v‖]
  have hE0 : 0 < ∫ v, ‖v - U‖ ^ 2 * g v := by
    have hnn : ∀ v : Vec3, 0 ≤ ‖v - U‖ ^ 2 * g v := fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
    refine lt_of_le_of_ne (integral_nonneg hnn) fun h => ?_
    have h2 := (integral_eq_zero_iff_of_nonneg hnn iE).mp h.symm
    have h3 : g =ᵐ[volume] 0 := by
      have hne : ∀ᵐ v : Vec3 ∂volume, v ≠ U := by simp [ae_iff, measure_singleton]
      filter_upwards [h2, hne] with v hv1 hv2
      have h4 : ‖v - U‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv2))
      exact (mul_eq_zero.mp hv1).resolve_left h4
    have h4 : dens g = 0 := by unfold dens; rw [integral_congr_ae h3]; simp
    exact hρ.ne' h4
  have hθ : 0 < tempV g := by
    unfold tempV; exact mul_pos (inv_pos.mpr (by positivity)) hE0
  have hE : (∫ v, ‖v - U‖ ^ 2 * g v) = 3 * ρ * tempV g := by
    have h2 : tempV g = (3 * ρ)⁻¹ * ∫ v, ‖v - U‖ ^ 2 * g v := rfl
    rw [h2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨hθ, ?_⟩
  set θ := tempV g with hθd
  have iM : Integrable (maxwellian ρ U θ) volume := by
    obtain ⟨K, hK0, hK⟩ := maxwellian_weighted_bound 4 ρ θ U (by norm_num) hρ hθ
    refine (ec_int4.const_mul K).mono' (by unfold maxwellian; fun_prop) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (maxwellian_pos hρ hθ _ _).le, Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _), mul_comm]
    exact hK v
  set A := Real.log ρ - 3 / 2 * Real.log (2 * Real.pi) - 3 / 2 * Real.log θ with hA
  have hpt : (fun v => relDensity (g v) (locMax g v)) = fun v => ((g v * Real.log (g v) + (-(A + 1)) * g v) +
      (1 / (2 * θ)) * (‖v - U‖ ^ 2 * g v)) + maxwellian ρ U θ v := by
    funext v
    have hlm : locMax g v = maxwellian ρ U θ v := rfl
    rw [hlm, ec_relDensity (hg.nonneg v) (maxwellian_pos hρ hθ _ _), ec_log_max hρ hθ]
    rw [hA]; ring
  have j1 : Integrable (fun v => g v * Real.log (g v) + (-(A + 1)) * g v) volume := i4.add (i1.const_mul _)
  have j2 : Integrable (fun v => (g v * Real.log (g v) + (-(A + 1)) * g v) +
      (1 / (2 * θ)) * (‖v - U‖ ^ 2 * g v)) volume := j1.add (iE.const_mul _)
  rw [hpt, integral_add j2 iM, integral_add j1 (iE.const_mul _), integral_add i4 (i1.const_mul _),
    integral_const_mul, integral_const_mul, hE, integral_maxwellian hθ]
  have hd : ∫ v, g v = ρ := rfl
  rw [hd, hA]
  unfold gasEnt
  field_simp
  ring

theorem ec_pressure {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) :
    pressureFn τ (Real.log τ + 3 / 2 * Real.log θ) = θ / τ := by
  unfold pressureFn
  have h1 : Real.exp (2 * (Real.log τ + 3 / 2 * Real.log θ) / 3) = τ ^ (2 / 3 : ℝ) * θ := by
    rw [show 2 * (Real.log τ + 3 / 2 * Real.log θ) / 3 = Real.log τ * (2 / 3) + Real.log θ by ring, Real.exp_add,
      Real.exp_log hθ, ← Real.rpow_def_of_pos hτ]
  rw [h1, ← mul_assoc, ← Real.rpow_add hτ]
  norm_num
  rw [Real.rpow_neg_one]; field_simp

/-- The identity for `balance`: the algebra of the formal computation. -/
theorem ec_balance_id {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) {F : Ref} {r Y : ℝ}
    (hτ : 0 < F.τ r Y) (hθ : 0 < F.θ r Y) {ut Py : ℝ} (hr₀ : F.r₀ r Y = ut + Py) :
    balance F r Y g =
      ((-(2 / 3) * F.pres r Y * F.a r Y) * (F.ent r Y + 3 / 2 * Real.log (2 * Real.pi) - 1) + F.u r Y * ut) * dens g
        - ut * massFlux g - F.a r Y * (dens g * (∫ v : Vec3, v 0 ^ 2 * g v) - massFlux g ^ 2)
        + (-(2 / 3) * F.pres r Y * F.a r Y) * (∫ v, g v * Real.log (g v))
        + F.b r Y * (dens g * (∫ v : Vec3, v 0 * (g v * Real.log (g v))) -
            massFlux g * ∫ v, g v * Real.log (g v))
        + (-(5 / 3) * F.pres r Y * F.a r Y / F.τ r Y) - massFlux g * Py
        + dens g * (Py * F.u r Y + F.pres r Y * F.a r Y) := by
  have hpe : pressureFn (F.τ r Y) (F.ent r Y) = F.pres r Y := ec_pressure hτ hθ
  unfold balance
  rw [hr₀]
  have hd0 : 0 ≤ dens g := integral_nonneg hg.nonneg
  rcases eq_or_lt_of_le hd0 with h0 | hρ
  · -- vacuum
    have hz := ec_ae_zero hp hW hg h0.symm
    have z1 : massFlux g = 0 := by
      unfold massFlux
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with v hv; rw [hv]; simp
    have z2 : (∫ v, g v * Real.log (g v)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with v hv; rw [hv]; simp
    rw [z1, z2, ← h0]
    unfold macroP
    rw [if_pos h0.symm, hpe]
    ring
  · obtain ⟨i1, i2, i3, i4, i5⟩ := ec_moments hp hW hg
    obtain ⟨hθg, hH⟩ := ec_relEnt hp hW hg hρ
    set ρ := dens g with hρd
    set m := massFlux g with hm
    set L := ∫ v, g v * Real.log (g v) with hL
    set P2 := ∫ v : Vec3, v 0 ^ 2 * g v with hP2
    set E1 := ∫ v : Vec3, v 0 * (g v * Real.log (g v)) with hE1
    have hS : stress g = P2 - m ^ 2 / ρ - ρ * tempV g := by
      unfold stress velU
      have e1 : (fun v : Vec3 => (v 0 - massFlux g / dens g) ^ 2 * g v) =
          fun v => (v 0 ^ 2 * g v + (-(2 * (m / ρ))) * (v 0 * g v)) + (m / ρ) ^ 2 * g v := by
        funext v; rw [← hm, ← hρd]; ring
      have j1 : Integrable (fun v : Vec3 => v 0 ^ 2 * g v + (-(2 * (m / ρ))) * (v 0 * g v)) volume :=
        i3.add (i2.const_mul _)
      rw [e1, integral_add j1 (i1.const_mul _), integral_add i3 (i2.const_mul _), integral_const_mul,
        integral_const_mul]
      have d1 : ∫ v, g v = ρ := rfl
      have d2 : ∫ v : Vec3, v 0 * g v = m := rfl
      rw [d1, d2, ← hρd]
      field_simp; ring
    have hEF : entFlux g = E1 - m / ρ * L := by
      unfold entFlux velU
      have e1 : (fun v : Vec3 => (v 0 - massFlux g / dens g) * (g v * Real.log (g v))) =
          fun v => v 0 * (g v * Real.log (g v)) - (m / ρ) * (g v * Real.log (g v)) := by
        funext v; rw [← hm, ← hρd]; ring
      rw [e1, integral_sub i5 (i4.const_mul _), integral_const_mul]
    have hpg : pressureFn ρ⁻¹ (gasEnt g) = ρ * tempV g := by
      have h1 := ec_pressure (inv_pos.mpr hρ) hθg
      rw [Real.log_inv] at h1
      unfold gasEnt
      rw [← hρd, h1]; field_simp
    unfold macroP
    rw [← hρd, if_neg hρ.ne', hH, hS, hEF]
    unfold relPressure
    rw [hpg, hpe]
    have hτ' := hτ.ne'
    have hρ' := hρ.ne'
    field_simp
    ring

end GasFollowsEuler

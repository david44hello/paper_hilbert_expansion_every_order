-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMacroAux

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.ErrMomentsAux

import Mathlib.Tactic

@[expose] public section

/-!
# The stress of a gas near a reference (the last part of the proof of Lemma 8.3)

The stress is computed relative to the Maxwellian of Lemma 7.6 in the units of the bulk: the part over the ball `|w| ≤ R`, which the entropy
production bounds, and the fast particles, which only the entropy bounds.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The function `c₁² - |c|²/3` for `c = v - a`. -/
noncomputable def stressZ (a v : Vec3) : ℝ := (v 0 - a 0) ^ 2 - ‖v - a‖ ^ 2 / 3

theorem coord_sq_le (c : Vec3) (i : Fin 3) : c i ^ 2 ≤ ‖c‖ ^ 2 := by
  have h1 := PiLp.norm_apply_le c i
  rw [Real.norm_eq_abs] at h1
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem stressZ_le (a v : Vec3) : |stressZ a v| ≤ ‖v - a‖ ^ 2 := by
  have h1 := coord_sq_le (v - a) 0
  rw [PiLp.sub_apply] at h1
  have h2 := sq_nonneg (v 0 - a 0)
  have h3 := sq_nonneg ‖v - a‖
  unfold stressZ
  rw [abs_le]; constructor <;> linarith

theorem shift_sq_le (a v : Vec3) : ‖v - a‖ ^ 2 ≤ 2 * (1 + ‖a‖ ^ 2) * ang v ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v a) 2
  rw [ang_sq]
  nlinarith [sq_nonneg (‖v‖ - ‖a‖), mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖a‖), sq_nonneg ‖a‖, sq_nonneg ‖v‖]

theorem shift_coord_le (a v : Vec3) (i : Fin 3) : |v i - a i| ≤ 2 * (1 + ‖a‖ ^ 2) * ang v ^ 2 := by
  have h1 := PiLp.norm_apply_le (v - a) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
  have h2 := norm_sub_le v a
  have h3 := norm_le_ang v
  have h4 := one_le_ang_sq v
  have h5 : ang v ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
  have h6 : ‖a‖ ≤ 1 + ‖a‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - 1)]
  have h7 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have h8 : (1 + ‖a‖ ^ 2) ≤ (1 + ‖a‖ ^ 2) * ang v ^ 2 := le_mul_of_one_le_right (by linarith) h4
  have h9 : ang v ^ 2 ≤ (1 + ‖a‖ ^ 2) * ang v ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
  linarith

theorem stressZ_meas (a : Vec3) : Measurable (stressZ a) := by unfold stressZ; fun_prop

/-- The components of the mean velocity. -/
theorem meanV_apply {g : Vec3 → ℝ} (hg : VelFin g) (i : Fin 3) : meanV g i = (dens g)⁻¹ * ∫ v : Vec3, v i * g v := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  have i2 := EntAux.smul_int hp (by linarith) h
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm i2
  have h3 : (∫ v, g v • v) i = ∫ v : Vec3, (g v • v) i := h1.symm
  unfold meanV
  rw [PiLp.smul_apply, h3, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [mul_comm]

/-- The first moment relative to a velocity `a`. -/
theorem shift_moment {g : Vec3 → ℝ} (hg : VelFin g) (hρ : 0 < dens g) (a : Vec3) (i : Fin 3) :
    ∫ v : Vec3, (v i - a i) * g v = dens g * (meanV g i - a i) := by
  have i1 := velFin_int hg (φ := fun _ => 1) measurable_const zero_le_one one_ang
  have i2 := velFin_int hg (φ := fun v => v i) (by fun_prop) zero_le_one (fun v => abs_coord_ang v i)
  have e1 : (fun v : Vec3 => (v i - a i) * g v) = fun v => v i * g v - a i * (1 * g v) := by funext v; ring
  rw [e1, integral_sub i2 (i1.const_mul _), integral_const_mul, meanV_apply hg i]
  simp only [one_mul]
  change _ - a i * dens g = _
  field_simp

/-- The stress relative to another velocity. -/
theorem stress_shift {g : Vec3 → ℝ} (hg : VelFin g) (hρ : 0 < dens g) (a : Vec3) :
    ∫ v, stressZ a v * g v = stress g + dens g * stressZ a (meanV g) := by
  have hm0 : meanV g 0 = velU g := by
    rw [meanV_apply hg 0]; unfold velU massFlux; rw [div_eq_inv_mul]
  have i1 := velFin_int hg (φ := fun _ => 1) measurable_const zero_le_one one_ang
  have i2 := velFin_int hg (φ := fun v => v 0) (by fun_prop) zero_le_one (fun v => abs_coord_ang v 0)
  have hsq : ∀ b : ℝ, Integrable fun v : Vec3 => (v 0 - b) ^ 2 * g v := fun b =>
    velFin_int hg (by fun_prop) (by positivity : 0 ≤ 2 * (1 + ‖b • e1‖ ^ 2)) (fun v => by
      rw [abs_of_nonneg (sq_nonneg _)]
      refine le_trans ?_ (shift_sq_le (b • e1) v)
      have h1 := coord_sq_le (v - b • e1) 0
      rw [PiLp.sub_apply, PiLp.smul_apply, ec_e1_zero, smul_eq_mul, mul_one] at h1
      exact h1)
  have i4 := velFin_int hg (φ := fun v => ‖v - a‖ ^ 2) (C := 2 * (1 + ‖a‖ ^ 2)) (by fun_prop) (by positivity) (fun v => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact shift_sq_le a v)
  have e1 : (fun v => stressZ a v * g v) = fun v => (v 0 - a 0) ^ 2 * g v - 1 / 3 * (‖v - a‖ ^ 2 * g v) := by
    funext v; unfold stressZ; ring
  rw [e1, integral_sub (hsq _) (i4.const_mul _), integral_const_mul, energy_split hg hρ a]
  have e2 : (∫ v : Vec3, (v 0 - a 0) ^ 2 * g v) = (∫ v : Vec3, (v 0 - velU g) ^ 2 * g v) + dens g * (velU g - a 0) ^ 2 := by
    have h2 : (fun v : Vec3 => (v 0 - a 0) ^ 2 * g v) =
        fun v => ((v 0 - velU g) ^ 2 * g v + 2 * (velU g - a 0) * (v 0 * g v)) + ((a 0) ^ 2 - velU g ^ 2) * (1 * g v) := by
      funext v; ring
    have h3 : dens g * velU g = ∫ v : Vec3, v 0 * g v := by unfold velU massFlux; field_simp
    have j1 : Integrable fun v : Vec3 => (v 0 - velU g) ^ 2 * g v + 2 * (velU g - a 0) * (v 0 * g v) :=
      (hsq _).add (i2.const_mul _)
    rw [h2, integral_add j1 (i1.const_mul _), integral_add (hsq _) (i2.const_mul _),
      integral_const_mul, integral_const_mul, ← h3]
    simp only [one_mul]
    change _ + _ + _ * dens g = _
    ring
  rw [e2]
  unfold stress stressZ
  rw [hm0]; ring

/-! ### The fast particles in the units of the bulk -/

/-- The part of an integral over the velocities outside of the ball `|w| ≤ R` in the units of the bulk. -/
theorem far_scaled {g : Vec3 → ℝ} (hρ : 0 < dens g) (hr : 0 < bulkRadius g) (R : ℝ) (φ : Vec3 → ℝ) :
    dens g * (∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, φ (bulkCenter g + bulkRadius g • w) * bulkScale g w) =
      ∫ v in {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}, φ v * g v := by
  have hm : MeasurableSet {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl, ← integral_indicator hm]
  have h1 := integral_rescale (f := g) hρ (bulkCenter g) hr
    ({v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}.indicator φ)
  have h2 : (fun v => {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}.indicator (fun v => φ v * g v) v) =
      fun v => {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}.indicator φ v * g v := by
    funext v; exact (indicator_mul_left _ _ _)
  rw [h2, h1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h3 : ‖bulkCenter g + bulkRadius g • w - bulkCenter g‖ = bulkRadius g * ‖w‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  by_cases hw : R < ‖w‖
  · have a1 : w ∈ (Metric.closedBall (0 : Vec3) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hw
    have a2 : bulkCenter g + bulkRadius g • w ∈ {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖} := by
      rw [mem_setOf_eq, h3]; exact mul_lt_mul_of_pos_left hw hr
    simp only [indicator_of_mem a1, indicator_of_mem a2]
    rfl
  · have a1 : w ∉ (Metric.closedBall (0 : Vec3) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_not]; exact not_lt.mp hw
    have a2 : bulkCenter g + bulkRadius g • w ∉ {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖} := by
      rw [mem_setOf_eq, h3, not_lt]; exact mul_le_mul_of_nonneg_left (not_lt.mp hw) hr.le
    simp only [indicator_of_notMem a1, indicator_of_notMem a2, zero_mul]

/-- A bound for an integral over the fast particles by the energy of the fast particles. -/
theorem far_le {g : Vec3 → ℝ} (hg : VelFin g) {R R' c : ℝ} (hc : 0 ≤ c) {φ : Vec3 → ℝ} (hφm : Measurable φ)
    (hφ : ∀ v, |φ v| ≤ c * ang v ^ 2) (hR : ∀ v : Vec3, bulkRadius g * R < ‖v - bulkCenter g‖ → R' ≤ ‖v‖) :
    |∫ v in {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}, φ v * g v| ≤ c * ∫ v in {v : Vec3 | R' ≤ ‖v‖}, ang v ^ 2 * g v := by
  have i1 := velFin_int hg (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  have i2 := velFin_int hg hφm hc hφ
  have hm : MeasurableSet {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hnn : ∀ v, 0 ≤ ang v ^ 2 * g v := fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
  calc _ ≤ ∫ v in {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}, |φ v * g v| := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ v in {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}, c * (ang v ^ 2 * g v) := by
        refine setIntegral_mono_on i2.abs.integrableOn (i1.const_mul c).integrableOn hm fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (hg.nonneg v), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hφ v) (hg.nonneg v)
    _ = c * ∫ v in {v : Vec3 | bulkRadius g * R < ‖v - bulkCenter g‖}, ang v ^ 2 * g v := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set i1.integrableOn (Eventually.of_forall hnn)
        (Eventually.of_forall fun v hv => hR v hv)) hc

/-! ### The Maxwellians near `M^♮` -/

/-- The first moments of the fast particles of a Maxwellian near `M^♮`. -/
theorem nat_tail : ∃ K ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ 1 / 2 → natDist a U θ ≤ natTemp / 2 →
    ∀ R ≥ (0 : ℝ), ∀ i : Fin 3, |∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, (w i - U i) * maxwellian a U θ w| ≤ K * Real.exp (-(κ * R ^ 2)) := by
  have ht := natTemp_pos
  set t := natTemp
  set A := 3 / 2 * (Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp ((4 * t)⁻¹) with hA
  have hA0 : 0 < A := by have := Real.pi_pos; positivity
  set κ := (6 * t)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  have hGi := ErrAux.integrable_ang_exp 2 (a := κ / 2) (by positivity)
  set I := ∫ v : Vec3, ang v ^ (2 : ℝ) * Real.exp (-(κ / 2 * ang v ^ 2)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (Real.exp_pos _).le
  set c := 4 * A * Real.exp (κ / 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 + c * I, by nlinarith [mul_nonneg hc0.le hI0], κ / 2, by positivity, fun a U θ h1 h2 R hR i => ?_⟩
  unfold natDist at h1 h2
  have a1 := abs_nonneg (a - 1)
  have a2 := norm_nonneg U
  have a3 := abs_nonneg (θ - t)
  have b1 : a ≤ 3 / 2 := by have := (abs_le.mp (by linarith : |a - 1| ≤ 1 / 2)).2; linarith
  have b1' : 0 < a := by have := (abs_le.mp (by linarith : |a - 1| ≤ 1 / 2)).1; linarith
  have b2 : ‖U‖ ≤ 1 / 2 := by linarith
  obtain ⟨b3, b4⟩ := abs_le.mp (by linarith : |θ - t| ≤ t / 2)
  have hθ0 : 0 < θ := by linarith
  -- a Gaussian bound
  have hM : ∀ w, maxwellian a U θ w ≤ A * Real.exp (-(κ * ‖w‖ ^ 2)) := by
    intro w
    have e1 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ (Real.pi * t) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
    have e2 : ‖w‖ ^ 2 / 2 - 1 / 4 ≤ ‖w - U‖ ^ 2 := by
      have h3 : ‖w‖ ≤ ‖w - U‖ + ‖U‖ := by
        calc ‖w‖ = ‖(w - U) + U‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h4 := pow_le_pow_left₀ (norm_nonneg w) h3 2
      nlinarith [sq_nonneg (‖w - U‖ - ‖U‖), norm_nonneg (w - U)]
    have e3 : -‖w - U‖ ^ 2 / (2 * θ) ≤ (4 * t)⁻¹ + -(κ * ‖w‖ ^ 2) := by
      have h3 : -‖w - U‖ ^ 2 / (2 * θ) ≤ (1 / 4 - ‖w‖ ^ 2 / 2) / (2 * θ) := by gcongr; linarith
      have h4 : (1 / 4 - ‖w‖ ^ 2 / 2) / (2 * θ) = 1 / 4 / (2 * θ) - ‖w‖ ^ 2 / 2 / (2 * θ) := by ring
      have h5 : 1 / 4 / (2 * θ) ≤ (4 * t)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : (4 * t)⁻¹ * (2 * θ) = θ / (2 * t) := by field_simp; ring
        rw [this, le_div_iff₀ (by positivity)]; linarith
      have h6 : κ * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 / 2 / (2 * θ) := by
        rw [le_div_iff₀ (by positivity), hκ]
        have : (6 * t)⁻¹ * ‖w‖ ^ 2 * (2 * θ) = ‖w‖ ^ 2 / 2 * (2 * θ / (3 * t)) := by field_simp; ring
        rw [this]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one (by positivity)]; linarith
      rw [h4] at h3; linarith
    unfold maxwellian
    calc a * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖w - U‖ ^ 2 / (2 * θ)) ≤
          3 / 2 * (Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp ((4 * t)⁻¹ + -(κ * ‖w‖ ^ 2)) := by
            gcongr
      _ = _ := by rw [Real.exp_add, hA]; ring
  have hpt : ∀ w ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, |(w i - U i) * maxwellian a U θ w| ≤
      c * Real.exp (-(κ / 2 * R ^ 2)) * (ang w ^ (2 : ℝ) * Real.exp (-(κ / 2 * ang w ^ 2))) := by
    intro w hw
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    have h3 := shift_coord_le U w i
    have h4 : 2 * (1 + ‖U‖ ^ 2) ≤ 4 := by nlinarith
    have hMp := maxwellian_pos b1' hθ0 U w
    rw [abs_mul, abs_of_pos hMp, Real.rpow_two]
    have h5 : |w i - U i| ≤ 4 * ang w ^ 2 := h3.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
    have h6 : R ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hR hw.le 2
    calc |w i - U i| * maxwellian a U θ w ≤ 4 * ang w ^ 2 * (A * Real.exp (-(κ * ‖w‖ ^ 2))) :=
          mul_le_mul h5 (hM w) hMp.le (by positivity)
      _ ≤ 4 * ang w ^ 2 * (A * Real.exp (κ / 2 + -(κ / 2 * R ^ 2) + -(κ / 2 * ang w ^ 2))) := by
          gcongr
          rw [ang_sq]
          nlinarith [mul_le_mul_of_nonneg_left h6 hκ0.le]
      _ = _ := by rw [Real.exp_add, Real.exp_add, hc]; ring
  have hΩ : MeasurableSet (Metric.closedBall (0 : Vec3) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hJ := hGi.const_mul (c * Real.exp (-(κ / 2 * R ^ 2)))
  calc |∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, (w i - U i) * maxwellian a U θ w| ≤
        ∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, c * Real.exp (-(κ / 2 * R ^ 2)) * (ang w ^ (2 : ℝ) * Real.exp (-(κ / 2 * ang w ^ 2))) := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le hJ.integrableOn ?_
          filter_upwards [ae_restrict_mem hΩ] with w hw
          rw [Real.norm_eq_abs]; exact hpt w hw
    _ ≤ ∫ w, c * Real.exp (-(κ / 2 * R ^ 2)) * (ang w ^ (2 : ℝ) * Real.exp (-(κ / 2 * ang w ^ 2))) :=
        setIntegral_le_integral hJ (Eventually.of_forall fun w => by
          have := Real.rpow_nonneg (ang_pos w).le 2; positivity)
    _ = c * I * Real.exp (-(κ / 2 * R ^ 2)) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The first moments of a function with (7.8), relative to the mean velocity of the Maxwellian: only the fast particles contribute. -/
theorem same_first {h : Vec3 → ℝ} (hh : VelFin h) {R a θ : ℝ} {U : Vec3} (ha : 0 < a) (hθ : 0 < θ)
    (hS : SameMoments R h (maxwellian a U θ)) (i : Fin 3) :
    ∫ w : Vec3, (w i - U i) * h w = (∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, (w i - U i) * h w) -
      ∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, (w i - U i) * maxwellian a U θ w := by
  obtain ⟨s1, s2, -⟩ := hS
  have hM : VelFin (maxwellian a U θ) := by
    obtain ⟨K, hK0, hK⟩ := maxwellian_weighted_bound 7 a θ U (by norm_num) ha hθ
    refine ⟨7, by norm_num, K, by unfold maxwellian; fun_prop, fun v => (maxwellian_pos ha hθ _ _).le, ?_⟩
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_pos (maxwellian_pos ha hθ _ _)]
    exact hK v
  have hB : MeasurableSet (Metric.closedBall (0 : Vec3) R) := Metric.isClosed_closedBall.measurableSet
  have hφ : Measurable fun w : Vec3 => w i - U i := by fun_prop
  have i1 := velFin_int hh hφ (by positivity) (fun w => shift_coord_le U w i)
  have i2 := velFin_int hM hφ (by positivity) (fun w => shift_coord_le U w i)
  have c1 := integral_add_compl hB i1
  have c2 := integral_add_compl hB i2
  -- the first moment of the Maxwellian
  have hm0 : ∫ w : Vec3, (w i - U i) * maxwellian a U θ w = 0 := by
    have hdM : dens (maxwellian a U θ) = a := integral_maxwellian hθ U
    rw [shift_moment hM (by rw [hdM]; exact ha) U i]
    have hmv : meanV (maxwellian a U θ) = U := by
      unfold meanV
      rw [hdM, integral_maxwellian_smul hθ, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [hmv, sub_self, mul_zero]
  -- the same moments on the ball
  have hd1 : Integrable fun w => h w - maxwellian a U θ w := by
    have j1 := velFin_int hh (φ := fun _ => 1) measurable_const zero_le_one one_ang
    have j2 := velFin_int hM (φ := fun _ => 1) measurable_const zero_le_one one_ang
    simp only [one_mul] at j1 j2
    exact j1.sub j2
  have hd2 : Integrable fun w => (h w - maxwellian a U θ w) • w := by
    obtain ⟨p, hp, W, hW, hadm⟩ := hh.adm
    obtain ⟨p', hp', W', hW', hadm'⟩ := hM.adm
    have j1 := (EntAux.smul_int hp (by linarith) hadm).sub (EntAux.smul_int hp' (by linarith) hadm')
    refine j1.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply, sub_smul]
  have hball : (∫ w in Metric.closedBall (0 : Vec3) R, (w i - U i) * h w) =
      ∫ w in Metric.closedBall (0 : Vec3) R, (w i - U i) * maxwellian a U θ w := by
    rw [← sub_eq_zero, ← integral_sub i1.integrableOn i2.integrableOn]
    have e1 : (fun w : Vec3 => (w i - U i) * h w - (w i - U i) * maxwellian a U θ w) =
        fun w => ((h w - maxwellian a U θ w) • w) i - U i * (h w - maxwellian a U θ w) := by
      funext w; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have j3 : IntegrableOn (fun w => ((h w - maxwellian a U θ w) • w) i) (Metric.closedBall (0 : Vec3) R) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hd2.integrableOn
    rw [e1, integral_sub j3 (hd1.const_mul _).integrableOn, integral_const_mul, s1, mul_zero, sub_zero]
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hd2.integrableOn (s := Metric.closedBall (0 : Vec3) R))
    have h2 : (∫ w in Metric.closedBall (0 : Vec3) R, ((h w - maxwellian a U θ w) • w) i) =
        (∫ w in Metric.closedBall (0 : Vec3) R, (h w - maxwellian a U θ w) • w) i := h1
    rw [h2, s2]; rfl
  rw [← c1, hball]
  rw [hm0] at c2
  linarith

/-- The stress of a gas whose bulk is in a bounded set: the part over the ball `|w| ≤ R` in the units of the bulk, the entropy, and a number
that is smaller than every power of `R`. -/
theorem stress_split {m B Kp : ℝ} (hm : 0 < m) (hKp : 1 ≤ Kp) :
    ∃ K₆ ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∃ R₂ ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      Kp⁻¹ ≤ dens g → dens g ≤ Kp → Kp⁻¹ ≤ bulkRadius g → bulkRadius g ≤ Kp → ‖bulkCenter g‖ ≤ Kp → ‖meanV g‖ ≤ Kp →
      ∀ R ≥ R₂, ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ 1 / 2 → natDist a U θ ≤ natTemp / 2 →
        SameMoments R (bulkScale g) (maxwellian a U θ) →
          |stress g| ≤ K₆ * (|∫ w in Metric.closedBall (0 : Vec3) R, stressZ U w * bulkScale g w| + velEnt g S.gas +
            Real.exp (-(κ * R ^ 2))) := by
  obtain ⟨K₃, hK₃, htail⟩ := tail_le (B := B) hm
  obtain ⟨KM, hKM, κM, hκM, hnat⟩ := nat_tail
  have hKp0 : 0 < Kp := by linarith
  have hK30 : 0 < K₃ := by linarith
  have hKM0 : 0 < KM := by linarith
  set c₁ := 2 * (1 + (2 * Kp) ^ 2) with hc₁
  have hc10 : 0 < c₁ := by positivity
  set κ := min (K₃⁻¹ * ((2 * Kp)⁻¹) ^ 2) κM with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) hκM
  set K₆ := 1 + Kp ^ 3 + (1 + 9 * Kp) * c₁ * K₃ + 9 * Kp ^ 3 * KM with hK₆
  have q1 : 0 < Kp ^ 3 := by positivity
  have q2 : 0 < (1 + 9 * Kp) * c₁ * K₃ := by positivity
  have q3 : 0 < 9 * Kp ^ 3 * KM := by positivity
  refine ⟨K₆, by linarith, κ, hκ0, 2 * Kp ^ 2 + 1, by nlinarith [sq_nonneg Kp], ?_⟩
  intro S hS g hg r1 r2 r3 r4 r5 r6 R hR a U θ n1 n2 hSM
  have hρ : 0 < dens g := (inv_pos.mpr hKp0).trans_le r1
  have hr : 0 < bulkRadius g := (inv_pos.mpr hKp0).trans_le r3
  have hR0 : 0 < R := by nlinarith [sq_nonneg Kp]
  have e0 := (velEnt_facts hm hS hg).2.1
  set r := bulkRadius g with hrd
  set Ub := bulkCenter g with hUb
  set h := bulkScale g with hh
  set e := velEnt g S.gas
  have hhfin : VelFin h := (isNormal_bulkScale hg hρ).fin
  -- the parameters of the Maxwellian
  have hnd := n1
  unfold natDist at n1 n2
  have p1 := abs_nonneg (a - 1)
  have p2 := norm_nonneg U
  have p3 := abs_nonneg (θ - natTemp)
  have hU : ‖U‖ ≤ 1 / 2 := by linarith
  have ha0 : 0 < a := by have := (abs_le.mp (by linarith : |a - 1| ≤ 1 / 2)).1; linarith
  have hθ0 : 0 < θ := by have := (abs_le.mp (by linarith : |θ - natTemp| ≤ natTemp / 2)).1; have := natTemp_pos; linarith
  set b := Ub + r • U with hb
  have hrU : ‖r • U‖ ≤ Kp := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖U‖ ≤ Kp * (1 / 2) := mul_le_mul r4 hU p2 hKp0.le
      _ ≤ Kp := by linarith
  have hbn : ‖b‖ ≤ 2 * Kp := (norm_add_le _ _).trans (by linarith)
  have hcb : 2 * (1 + ‖b‖ ^ 2) ≤ c₁ := by
    have := pow_le_pow_left₀ (norm_nonneg b) hbn 2; rw [hc₁]; linarith
  have hdiff : ∀ w : Vec3, Ub + r • w - b = r • (w - U) := fun w => by rw [hb, smul_sub]; abel
  -- the energy of the fast particles
  set R' := R / (2 * Kp) with hR'
  have hR'0 : 0 ≤ R' := by positivity
  have hfar : ∀ v : Vec3, r * R < ‖v - Ub‖ → R' ≤ ‖v‖ := by
    intro v hv
    have h1 := norm_sub_le v Ub
    have h2 : Kp⁻¹ * R ≤ r * R := mul_le_mul_of_nonneg_right r3 hR0.le
    have h3 : Kp⁻¹ * R = 2 * R' := by rw [hR']; field_simp
    have h4 : Kp ≤ R' := by
      rw [hR', le_div_iff₀ (by positivity)]; nlinarith
    linarith
  set τ := ∫ v in {v : Vec3 | R' ≤ ‖v‖}, ang v ^ 2 * g v with hτ
  set E := Real.exp (-(κ * R ^ 2)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hτle : τ ≤ K₃ * (e + E) := by
    refine (htail S hS g hg R' hR'0).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK30.le)
    have h1 : κ ≤ K₃⁻¹ * ((2 * Kp)⁻¹) ^ 2 := min_le_left _ _
    have h2 : K₃⁻¹ * R' ^ 2 = K₃⁻¹ * ((2 * Kp)⁻¹) ^ 2 * R ^ 2 := by rw [hR']; field_simp
    rw [h2]
    exact neg_le_neg (mul_le_mul_of_nonneg_right h1 (sq_nonneg R))
  have hτ0 : 0 ≤ τ := by
    refine setIntegral_nonneg (measurableSet_le measurable_const measurable_norm) fun v _ => ?_
    exact mul_nonneg (sq_nonneg _) (hg.nonneg v)
  -- the integral of `Z g`
  have hZscale : ∀ w, stressZ b (Ub + r • w) = r ^ 2 * stressZ U w := by
    intro w
    have h1 := hdiff w
    have h2 : (Ub + r • w) 0 - b 0 = r * (w 0 - U 0) := by
      have h3 := congrArg (fun v : Vec3 => v 0) h1
      simpa [PiLp.sub_apply, PiLp.smul_apply] using h3
    unfold stressZ
    rw [h1, h2, norm_smul, Real.norm_of_nonneg hr.le]; ring
  have iZ : Integrable fun w => stressZ U w * h w :=
    velFin_int hhfin (stressZ_meas U) (by positivity) (fun w => (stressZ_le U w).trans (shift_sq_le U w))
  have hBm : MeasurableSet (Metric.closedBall (0 : Vec3) R) := Metric.isClosed_closedBall.measurableSet
  set I := ∫ w in Metric.closedBall (0 : Vec3) R, stressZ U w * h w with hI
  have hZ : ∫ v, stressZ b v * g v = dens g * r ^ 2 * I + ∫ v in {v : Vec3 | r * R < ‖v - Ub‖}, stressZ b v * g v := by
    have h1 := integral_rescale (f := g) hρ Ub hr (stressZ b)
    have h2 := far_scaled hρ hr R (stressZ b)
    rw [h1, ← h2]
    have h3 : (fun w => stressZ b (Ub + r • w) * rescale Ub r g w) = fun w => r ^ 2 * (stressZ U w * h w) := by
      funext w; rw [hZscale]; change _ * h w = _; ring
    have h4 : (fun w => stressZ b (bulkCenter g + bulkRadius g • w) * bulkScale g w) = fun w => r ^ 2 * (stressZ U w * h w) := h3
    rw [h3, h4, integral_const_mul, integral_const_mul, ← integral_add_compl hBm iZ]; ring
  have hZfar : |∫ v in {v : Vec3 | r * R < ‖v - Ub‖}, stressZ b v * g v| ≤ c₁ * τ :=
    far_le hg hc10.le (stressZ_meas b) (fun v => ((stressZ_le b v).trans (shift_sq_le b v)).trans
      (mul_le_mul_of_nonneg_right hcb (sq_nonneg _))) hfar
  -- the mean velocity
  have hd : ∀ i : Fin 3, dens g * |meanV g i - b i| ≤ c₁ * τ + Kp ^ 2 * KM * E := by
    intro i
    have hφm : Measurable fun v : Vec3 => v i - b i := by fun_prop
    have h1 := shift_moment hg hρ b i
    have h2 := integral_rescale (f := g) hρ Ub hr (fun v => v i - b i)
    have h3 := far_scaled hρ hr R (fun v => v i - b i)
    have hcoord : ∀ w : Vec3, (Ub + r • w) i - b i = r * (w i - U i) := by
      intro w
      have h4 := congrArg (fun v : Vec3 => v i) (hdiff w)
      simpa [PiLp.sub_apply, PiLp.smul_apply] using h4
    have h4 := same_first hhfin ha0 hθ0 hSM i
    have h5 : ∫ v : Vec3, (v i - b i) * g v = dens g * r * ∫ w : Vec3, (w i - U i) * h w := by
      rw [h2]
      have h6 : (fun w : Vec3 => ((Ub + r • w) i - b i) * rescale Ub r g w) = fun w => r * ((w i - U i) * h w) := by
        funext w; rw [hcoord]; change _ * h w = _; ring
      rw [h6, integral_const_mul]; ring
    have h6 : ∫ v in {v : Vec3 | r * R < ‖v - Ub‖}, (v i - b i) * g v =
        dens g * r * ∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, (w i - U i) * h w := by
      rw [← h3]
      have h7 : (fun w : Vec3 => ((bulkCenter g + bulkRadius g • w) i - b i) * bulkScale g w) = fun w => r * ((w i - U i) * h w) := by
        funext w
        have h8 := hcoord w
        change ((Ub + r • w) i - b i) * h w = _
        rw [h8]; ring
      rw [h7, integral_const_mul]; ring
    have h7 : |∫ v in {v : Vec3 | r * R < ‖v - Ub‖}, (v i - b i) * g v| ≤ c₁ * τ :=
      far_le hg hc10.le hφm (fun v => (shift_coord_le b v i).trans (mul_le_mul_of_nonneg_right hcb (sq_nonneg _))) hfar
    have h8 := hnat a U θ hnd (by unfold natDist; exact n2) R hR0.le i
    have h9 : Real.exp (-(κM * R ^ 2)) ≤ E := by
      rw [hE]; exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg R)))
    have h10 : dens g * (meanV g i - b i) = (∫ v in {v : Vec3 | r * R < ‖v - Ub‖}, (v i - b i) * g v) -
        dens g * r * ∫ w in (Metric.closedBall (0 : Vec3) R)ᶜ, (w i - U i) * maxwellian a U θ w := by
      rw [← h1, h5, h4, h6]; ring
    have h11 : dens g * |meanV g i - b i| = |dens g * (meanV g i - b i)| := by rw [abs_mul, abs_of_pos hρ]
    rw [h11, h10]
    refine (abs_sub _ _).trans (add_le_add h7 ?_)
    rw [abs_mul, abs_of_pos (mul_pos hρ hr)]
    calc _ ≤ Kp * Kp * (KM * E) := mul_le_mul (mul_le_mul r2 r4 hr.le hKp0.le)
          (h8.trans (mul_le_mul_of_nonneg_left h9 hKM0.le)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hdn : ‖meanV g - b‖ ≤ 3 * Kp := (norm_sub_le _ _).trans (by linarith)
  have hZm : dens g * |stressZ b (meanV g)| ≤ 3 * Kp * (3 * (c₁ * τ + Kp ^ 2 * KM * E)) := by
    have h1 : ‖meanV g - b‖ ^ 2 ≤ 3 * Kp * (|meanV g 0 - b 0| + |meanV g 1 - b 1| + |meanV g 2 - b 2|) := by
      have h2 : ‖meanV g - b‖ ^ 2 = (meanV g 0 - b 0) ^ 2 + (meanV g 1 - b 1) ^ 2 + (meanV g 2 - b 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h3 : ∀ i : Fin 3, (meanV g i - b i) ^ 2 ≤ 3 * Kp * |meanV g i - b i| := by
        intro i
        have h4 := PiLp.norm_apply_le (meanV g - b) i
        rw [PiLp.sub_apply, Real.norm_eq_abs] at h4
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (h4.trans hdn) (abs_nonneg _)
      rw [h2]; linarith [h3 0, h3 1, h3 2]
    calc dens g * |stressZ b (meanV g)| ≤ dens g * (3 * Kp * (|meanV g 0 - b 0| + |meanV g 1 - b 1| + |meanV g 2 - b 2|)) :=
          mul_le_mul_of_nonneg_left ((stressZ_le _ _).trans h1) hρ.le
      _ = 3 * Kp * (dens g * |meanV g 0 - b 0| + dens g * |meanV g 1 - b 1| + dens g * |meanV g 2 - b 2|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hd 0, hd 1, hd 2]) (by positivity)
  -- all together
  have hst : stress g = dens g * r ^ 2 * I + (∫ v in {v : Vec3 | r * R < ‖v - Ub‖}, stressZ b v * g v) -
      dens g * stressZ b (meanV g) := by
    have h1 := stress_shift hg hρ b
    rw [hZ] at h1; linarith
  have hI0 : 0 ≤ |I| := abs_nonneg I
  have f1 : |dens g * r ^ 2 * I| ≤ Kp ^ 3 * |I| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < dens g * r ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ hI0
    calc dens g * r ^ 2 ≤ Kp * Kp ^ 2 := mul_le_mul r2 (pow_le_pow_left₀ hr.le r4 2) (sq_nonneg _) hKp0.le
      _ = _ := by ring
  have f2 : |dens g * stressZ b (meanV g)| = dens g * |stressZ b (meanV g)| := by rw [abs_mul, abs_of_pos hρ]
  rw [hst]
  calc _ ≤ |dens g * r ^ 2 * I| + |∫ v in {v : Vec3 | r * R < ‖v - Ub‖}, stressZ b v * g v| + |dens g * stressZ b (meanV g)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Kp ^ 3 * |I| + c₁ * τ + 3 * Kp * (3 * (c₁ * τ + Kp ^ 2 * KM * E)) := by rw [f2]; exact add_le_add (add_le_add f1 hZfar) hZm
    _ = Kp ^ 3 * |I| + (1 + 9 * Kp) * c₁ * τ + 9 * Kp ^ 3 * KM * E := by ring
    _ ≤ Kp ^ 3 * |I| + (1 + 9 * Kp) * c₁ * (K₃ * (e + E)) + 9 * Kp ^ 3 * KM * E := by gcongr
    _ = Kp ^ 3 * |I| + (1 + 9 * Kp) * c₁ * K₃ * (e + E) + 9 * Kp ^ 3 * KM * E := by ring
    _ ≤ K₆ * |I| + (K₆ * e + ((1 + 9 * Kp) * c₁ * K₃ + 9 * Kp ^ 3 * KM) * E) := by
        have g1 : Kp ^ 3 * |I| ≤ K₆ * |I| := mul_le_mul_of_nonneg_right (by linarith) hI0
        have g2 : (1 + 9 * Kp) * c₁ * K₃ * e ≤ K₆ * e := mul_le_mul_of_nonneg_right (by linarith) e0
        linarith
    _ ≤ K₆ * |I| + (K₆ * e + K₆ * E) := by
        have g3 : ((1 + 9 * Kp) * c₁ * K₃ + 9 * Kp ^ 3 * KM) * E ≤ K₆ * E := mul_le_mul_of_nonneg_right (by linarith) hE0.le
        linarith
    _ = _ := by ring

/-- `e^{-κ R²} ≤ C R⁻⁴⁰`. -/
theorem exp_sq_le {κ : ℝ} (hκ : 0 < κ) : ∃ K ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ), Real.exp (-(κ * R ^ 2)) ≤ K * (R ^ 40)⁻¹ := by
  refine ⟨1 + (Nat.factorial 20 : ℝ) / κ ^ 20, by have : 0 ≤ (Nat.factorial 20 : ℝ) / κ ^ 20 := by positivity
                                                  linarith, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 := Real.pow_div_factorial_le_exp (κ * R ^ 2) (by positivity) 20
  have h2 : 0 < (κ * R ^ 2) ^ 20 / (Nat.factorial 20 : ℝ) := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (κ * R ^ 2))⁻¹ ≤ ((κ * R ^ 2) ^ 20 / (Nat.factorial 20 : ℝ))⁻¹ := inv_anti₀ h2 h1
    _ = (Nat.factorial 20 : ℝ) / κ ^ 20 * (R ^ 40)⁻¹ := by rw [mul_pow, ← pow_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end GasFollowsEuler

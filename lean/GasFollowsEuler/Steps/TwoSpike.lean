-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoTail

public import GasFollowsEuler.Steps.TwoGain

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Tactic

@[expose] public section

/-!
# Dense beams (Lemma 7.2)

The entropy production bounds `∫ ν_g g |log g| dv` for all normal functions, however large `g` is at single points.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Step 1 -/

private lemma ts_ang_meas : Measurable ang := by unfold ang angR; fun_prop

private lemma ts_int_flux {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v => ‖v‖ * Real.log (ang v) * g v := by
  refine hg.integrable_log_ang.mono' (((measurable_norm.mul (Real.measurable_log.comp ts_ang_meas)).mul
    hg.meas).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  have hl : 0 ≤ Real.log (ang v) := Real.log_nonneg (one_le_ang v)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg v) hl) (hg.nonneg v))]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hl) (hg.nonneg v)
  exact (norm_le_ang v).trans (le_self_pow₀ (one_le_ang v) (by norm_num))

private lemma ts_int_log {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v => Real.log (ang v) * g v := by
  refine hg.integrable_log_ang.mono' (((Real.measurable_log.comp ts_ang_meas)).mul
    hg.meas).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hl : 0 ≤ Real.log (ang v) := Real.log_nonneg (one_le_ang v)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (hg.nonneg v))]
  refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg v)
  exact le_mul_of_one_le_left hl (one_le_pow₀ (one_le_ang v))

/-- `∫ |v| log⟨v⟩ g dv ≤ C (1 + 𝔇(g))`. -/
private lemma ts_flux_le :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      ENNReal.ofReal (∫ v, ‖v‖ * Real.log (ang v) * g v) ≤ ENNReal.ofReal C * (1 + entProd g) := by
  obtain ⟨C, hC, hN⟩ := fast_particles
  obtain ⟨c, hc, h⟩ := hN 0
  refine ⟨4 + 2 * C + 2 * c, by linarith, fun g hg => ?_⟩
  have h1 := h g hg 2 le_rfl
  rw [pow_zero, inv_one, mul_one] at h1
  have hm : MeasurableSet {v : Vec3 | (2 : ℝ) ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
  have hl : ∀ v : Vec3, 0 ≤ Real.log (ang v) := fun v => Real.log_nonneg (one_le_ang v)
  have h2 : ENNReal.ofReal (∫ v, ‖v‖ * Real.log (ang v) * g v) = ∫⁻ v, ENNReal.ofReal (‖v‖ * Real.log (ang v) * g v) :=
    ofReal_integral_eq_lintegral_ofReal (ts_int_flux hg.fin)
      (ae_of_all _ fun v => mul_nonneg (mul_nonneg (norm_nonneg v) (hl v)) (hg.nonneg v))
  have h3 : (∫⁻ v in {v : Vec3 | (2 : ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log (ang v) * g v)) ≤
      ENNReal.ofReal 2 * ∫⁻ v in {v : Vec3 | (2 : ℝ) ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hm fun v (hv : (2 : ℝ) ≤ ‖v‖) => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log (ang v) ≤ 2 * Real.log ‖v‖ := by
      have h4 : ang v ≤ ‖v‖ ^ 2 := by
        have := ang_sq v
        nlinarith [ang_pos v, sq_nonneg (‖v‖ ^ 2 - 1), sq_nonneg (‖v‖ - 2), sq_nonneg (‖v‖ ^ 2 - 4)]
      calc Real.log (ang v) ≤ Real.log (‖v‖ ^ 2) := Real.log_le_log (ang_pos v) h4
        _ = 2 * Real.log ‖v‖ := by rw [Real.log_pow]; norm_num
    calc ‖v‖ * Real.log (ang v) * g v ≤ ‖v‖ * (2 * Real.log ‖v‖) * g v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (norm_nonneg v)) (hg.nonneg v)
      _ = _ := by ring
  have hmass : (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg.nonneg)]
    have : ∫ v, g v = 1 := hg.mass
    rw [this, ENNReal.ofReal_one]
  have h4 : (∫⁻ v in {v : Vec3 | (2 : ℝ) ≤ ‖v‖}ᶜ, ENNReal.ofReal (‖v‖ * Real.log (ang v) * g v)) ≤ ENNReal.ofReal 4 := by
    calc _ ≤ ∫⁻ v in {v : Vec3 | (2 : ℝ) ≤ ‖v‖}ᶜ, ENNReal.ofReal 4 * ENNReal.ofReal (g v) := by
          refine setLIntegral_mono' hm.compl fun v hv => ?_
          have hv' : ‖v‖ < 2 := not_le.mp hv
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hg.nonneg v))
          have h5 : ang v ≤ 3 := by nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
          have h6 : Real.log (ang v) ≤ 2 := (Real.log_le_sub_one_of_pos (ang_pos v)).trans (by linarith)
          nlinarith [norm_nonneg v, hl v]
      _ ≤ ∫⁻ v, ENNReal.ofReal 4 * ENNReal.ofReal (g v) := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]
  rw [h2, ← lintegral_add_compl _ hm]
  calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C * entProd g + ENNReal.ofReal c) + ENNReal.ofReal 4 :=
        add_le_add (h3.trans (mul_le_mul_right h1 _)) h4
    _ = ENNReal.ofReal (2 * C) * entProd g + ENNReal.ofReal (4 + 2 * c) := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), add_assoc,
          ← ENNReal.ofReal_add (by linarith) (by norm_num), add_comm (2 * c) 4]
    _ ≤ ENNReal.ofReal (4 + 2 * C + 2 * c) * entProd g + ENNReal.ofReal (4 + 2 * C + 2 * c) :=
        add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _) (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by ring

/-- `m₁ ∫ log⟨v⟩ g ≤ ∫ |v| log⟨v⟩ g`, the inequality of Chebyshev. -/
private lemma ts_chebyshev {g : Vec3 → ℝ} (hg : IsNormal g) :
    firstMoment g * ∫ v, Real.log (ang v) * g v ≤ ∫ v, ‖v‖ * Real.log (ang v) * g v := by
  set m := firstMoment g with hm
  have hm0 : 0 ≤ m := firstMoment_nonneg hg.nonneg
  set l := Real.log (angR m) with hl
  have hi1 := ts_int_flux hg.fin
  have hi2 := ts_int_log hg.fin
  have hi3 := tb_norm_int hg.fin
  have hpos : 0 ≤ ∫ v, (‖v‖ - m) * (Real.log (ang v) - l) * g v := by
    refine integral_nonneg fun v => mul_nonneg ?_ (hg.nonneg v)
    rcases le_total m ‖v‖ with h | h
    · refine mul_nonneg (by linarith) (sub_nonneg.mpr (Real.log_le_log (angR_pos m) ?_))
      exact Real.sqrt_le_sqrt (by nlinarith)
    · refine mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (Real.log_le_log (ang_pos v) ?_))
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v])
  have he : ∫ v, (‖v‖ - m) * (Real.log (ang v) - l) * g v =
      (∫ v, ‖v‖ * Real.log (ang v) * g v) - m * (∫ v, Real.log (ang v) * g v) - l * (m - m * 1) := by
    have h1 : (fun v => (‖v‖ - m) * (Real.log (ang v) - l) * g v) =
        fun v => ((‖v‖ * Real.log (ang v) * g v - m * (Real.log (ang v) * g v)) - l * (‖v‖ * g v - m * g v)) := by
      funext v; ring
    have hmass : ∫ v, g v = 1 := hg.mass
    have j1 : Integrable fun v => ‖v‖ * Real.log (ang v) * g v - m * (Real.log (ang v) * g v) := hi1.sub (hi2.const_mul m)
    have j2 : Integrable fun v => ‖v‖ * g v - m * g v := hi3.sub (hg.integrable.const_mul m)
    have hm' : ∫ v, ‖v‖ * g v = m := rfl
    rw [h1, integral_sub j1 (j2.const_mul l), integral_sub hi1 (hi2.const_mul m), integral_const_mul, integral_const_mul,
      integral_sub hi3 (hg.integrable.const_mul m), integral_const_mul, hmass, hm']
  rw [he] at hpos
  linarith

/-- For `0 ≤ x < 1` and `t ≥ 1`: `x |log x| ≤ 12 x log t + 2 t^{-6}`. -/
private lemma ts_small_point {x t : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (ht : 1 ≤ t) :
    x * |Real.log x| ≤ 12 * (Real.log t * x) + 2 * (t ^ 6)⁻¹ := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp only [zero_mul, mul_zero, zero_add]; positivity
  have ht0 : 0 < t := by linarith
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlx : Real.log x ≤ 0 := Real.log_nonpos hx hx1.le
  rw [abs_of_nonpos hlx]
  rcases le_or_gt ((t ^ 12)⁻¹) x with h | h
  · have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    have h2 : 0 ≤ 2 * (t ^ 6)⁻¹ := by positivity
    nlinarith
  · set y := Real.sqrt x with hy
    have hy0 : 0 < y := Real.sqrt_pos.mpr hx0
    have hyx : y ^ 2 = x := Real.sq_sqrt hx
    have hyt : y ≤ (t ^ 6)⁻¹ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, h.le.trans (le_of_eq ?_)⟩
      rw [inv_pow, ← pow_mul]
    have hlog : -Real.log x * y ≤ 2 := by
      have h3 := Real.add_one_le_exp (-Real.log y)
      rw [Real.exp_neg, Real.exp_log hy0] at h3
      have h4 : -Real.log y * y ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h3 hy0.le
        rw [inv_mul_cancel₀ hy0.ne'] at this
        nlinarith
      rw [← hyx, Real.log_pow]
      push_cast
      linarith
    have h5 : x * -Real.log x ≤ 2 * (t ^ 6)⁻¹ := by
      calc x * -Real.log x = y * (-Real.log x * y) := by rw [← hyx]; ring
        _ ≤ y * 2 := mul_le_mul_of_nonneg_left hlog hy0.le
        _ ≤ _ := by linarith
    have : 0 ≤ 12 * (Real.log t * x) := by positivity
    linarith

theorem ts_small :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v in {v | g v < 1}, ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|))) ≤ ENNReal.ofReal C * (1 + entProd g) := by
  obtain ⟨C₁, hC₁, h₁⟩ := ts_flux_le
  obtain ⟨C₂, hC₂, h₂⟩ := firstMoment_le
  have hi5 : Integrable fun v : Vec3 => ang v ^ (-(5 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  have hi6 : Integrable fun v : Vec3 => ang v ^ (-(6 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  set K₅ := ∫ v : Vec3, ang v ^ (-(5 : ℝ)) with hK₅
  set K₆ := ∫ v : Vec3, ang v ^ (-(6 : ℝ)) with hK₆
  have hK5 : 0 ≤ K₅ := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hK6 : 0 ≤ K₆ := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  refine ⟨24 * C₁ + 2 * K₅ + 2 * K₆ * C₂, by nlinarith [mul_nonneg hK6 (by linarith : (0 : ℝ) ≤ C₂)], fun g hg => ?_⟩
  set m := firstMoment g with hm
  have hm0 : 0 ≤ m := firstMoment_nonneg hg.nonneg
  set A := ∫ v, ‖v‖ * Real.log (ang v) * g v with hA
  have hl : ∀ v : Vec3, 0 ≤ Real.log (ang v) := fun v => Real.log_nonneg (one_le_ang v)
  have hA0 : 0 ≤ A := integral_nonneg fun v => mul_nonneg (mul_nonneg (norm_nonneg v) (hl v)) (hg.nonneg v)
  set G : Vec3 → ℝ := fun v => (12 * (‖v‖ * Real.log (ang v) * g v) + 12 * m * (Real.log (ang v) * g v)) +
    (2 * ang v ^ (-(5 : ℝ)) + 2 * m * ang v ^ (-(6 : ℝ))) with hG
  have hGi : Integrable G := (((ts_int_flux hg.fin).const_mul 12).add ((ts_int_log hg.fin).const_mul (12 * m))).add
    ((hi5.const_mul 2).add (hi6.const_mul (2 * m)))
  have hGint : ∫ v, G v ≤ 24 * A + 2 * K₅ + 2 * K₆ * m := by
    have he : ∫ v, G v = (12 * A + 12 * m * ∫ v, Real.log (ang v) * g v) + (2 * K₅ + 2 * m * K₆) := by
      have j1 : Integrable fun v => 12 * (‖v‖ * Real.log (ang v) * g v) + 12 * m * (Real.log (ang v) * g v) :=
        ((ts_int_flux hg.fin).const_mul 12).add ((ts_int_log hg.fin).const_mul (12 * m))
      have j2 : Integrable fun v : Vec3 => 2 * ang v ^ (-(5 : ℝ)) + 2 * m * ang v ^ (-(6 : ℝ)) :=
        (hi5.const_mul 2).add (hi6.const_mul (2 * m))
      simp only [hG]
      rw [integral_add j1 j2,
        integral_add ((ts_int_flux hg.fin).const_mul 12) ((ts_int_log hg.fin).const_mul (12 * m)),
        integral_add (hi5.const_mul 2) (hi6.const_mul (2 * m))]
      simp only [integral_const_mul]
      rfl
    have := ts_chebyshev hg
    rw [he]
    linarith
  have hr5 : ∀ v : Vec3, ang v ^ (-(5 : ℝ)) = (ang v ^ 5)⁻¹ := fun v => by
    rw [Real.rpow_neg (ang_pos v).le]; norm_cast
  have hr6 : ∀ v : Vec3, ang v ^ (-(6 : ℝ)) = (ang v ^ 6)⁻¹ := fun v => by
    rw [Real.rpow_neg (ang_pos v).le]; norm_cast
  have hG0 : ∀ v, 0 ≤ G v := fun v => by
    have := hg.nonneg v
    have := hl v
    have h5 := Real.rpow_nonneg (ang_pos v).le (-(5 : ℝ))
    have h6 := Real.rpow_nonneg (ang_pos v).le (-(6 : ℝ))
    simp only [hG]; positivity
  have hpt : ∀ v, g v < 1 → nu g v * (g v * |Real.log (g v)|) ≤ G v := by
    intro v hv
    have h1 := ts_small_point (hg.nonneg v) hv (one_le_ang v)
    have h2 := hg.nu_upper v
    have h3 : ‖v‖ * (ang v ^ 6)⁻¹ ≤ (ang v ^ 5)⁻¹ := by
      have ha := ang_pos v
      calc ‖v‖ * (ang v ^ 6)⁻¹ ≤ ang v * (ang v ^ 6)⁻¹ := mul_le_mul_of_nonneg_right (norm_le_ang v) (by positivity)
        _ = (ang v ^ 5)⁻¹ := by field_simp
    calc nu g v * (g v * |Real.log (g v)|) ≤ (‖v‖ + m) * (12 * (Real.log (ang v) * g v) + 2 * (ang v ^ 6)⁻¹) :=
          mul_le_mul h2 h1 (mul_nonneg (hg.nonneg v) (abs_nonneg _)) (add_nonneg (norm_nonneg v) hm0)
      _ ≤ G v := by
          simp only [hG, hr5, hr6]
          nlinarith
  have hms : MeasurableSet {v | g v < 1} := measurableSet_lt hg.meas measurable_const
  calc _ ≤ ∫⁻ v in {v | g v < 1}, ENNReal.ofReal (G v) :=
        setLIntegral_mono' hms fun v hv => ENNReal.ofReal_le_ofReal (hpt v hv)
    _ ≤ ∫⁻ v, ENNReal.ofReal (G v) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ v, G v) := (ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0)).symm
    _ ≤ ENNReal.ofReal (24 * A + 2 * K₅ + 2 * K₆ * m) := ENNReal.ofReal_le_ofReal hGint
    _ = ENNReal.ofReal 24 * ENNReal.ofReal A + ENNReal.ofReal (2 * K₅) + ENNReal.ofReal (2 * K₆) * ENNReal.ofReal m := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 24) (by norm_num), ENNReal.ofReal_mul (p := 2 * K₆) (by positivity)]
    _ ≤ ENNReal.ofReal 24 * (ENNReal.ofReal C₁ * (1 + entProd g)) + ENNReal.ofReal (2 * K₅) * (1 + entProd g) +
          ENNReal.ofReal (2 * K₆) * (ENNReal.ofReal C₂ * (1 + entProd g)) :=
        add_le_add (add_le_add (mul_le_mul_right (h₁ g hg) _) (le_mul_of_one_le_right zero_le le_self_add))
          (mul_le_mul_right (h₂ g hg) _)
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 24) (by norm_num), ENNReal.ofReal_mul (p := 2 * K₆) (by positivity)]
        ring

/-! ### Step 2 -/

/-- A property that holds for almost every velocity holds for the velocities after almost every collision. -/
theorem ts_ae_post {P : Vec3 → Prop} (hP : ∀ᵐ v, P v) :
    ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, q.1.1 ≠ q.1.2 →
      P (vPost q.1.1 q.1.2 q.2.1) ∧ P (wPost q.1.1 q.1.2 q.2.1) := by
  set N : Set Vec3 := toMeasurable volume {v | ¬ P v} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [hN, measure_toMeasurable]; exact hP
  have hNP : ∀ v, v ∉ N → P v := fun v hv => by
    by_contra h
    exact hv (subset_toMeasurable _ _ h)
  have hNae : ∀ᵐ v : Vec3, v ∉ N := measure_eq_zero_iff_ae_notMem.mp hN0
  set F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun _ _ c d => N.indicator 1 c + N.indicator 1 d with hF
  have h1N : Measurable (N.indicator (1 : Vec3 → ℝ≥0∞)) := measurable_one.indicator hNm
  have hFm : Measurable fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => F p.1.1 p.1.2 p.2.1 p.2.2 :=
    (h1N.comp (measurable_fst.comp measurable_snd)).add (h1N.comp (measurable_snd.comp measurable_snd))
  have hex := collision_exchange_lintegral F hFm
  have hz : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) = 0 := by
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [hNae] with v hv
    rw [Pi.zero_apply, lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [hNae] with w hw
    simp [hF, hv, hw]
  rw [hz] at hex
  have hgm : Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ * F q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) :=
    (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖).mul
      ((h1N.comp measurable_vPost_triple).add (h1N.comp measurable_wPost_triple))
  have hint : (∫⁻ q, ENNReal.ofReal ‖q.1.1 - q.1.2‖ * F q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1)
      ∂collMeasure) = 0 := by
    rw [collMeasure, lintegral_prod _ hgm.aemeasurable, lintegral_prod _ hgm.lintegral_prod_right'.aemeasurable]
    exact hex
  filter_upwards [(lintegral_eq_zero_iff hgm).mp hint] with q hq hne
  have h2 : ENNReal.ofReal ‖q.1.1 - q.1.2‖ ≠ 0 := by
    simpa [sub_eq_zero] using hne
  have h3 : F q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) = 0 :=
    (mul_eq_zero.mp hq).resolve_left h2
  simp only [hF, add_eq_zero] at h3
  refine ⟨hNP _ fun h => ?_, hNP _ fun h => ?_⟩
  · have := h3.1
    rw [indicator_of_mem h] at this
    exact one_ne_zero this
  · have := h3.2
    rw [indicator_of_mem h] at this
    exact one_ne_zero this

/-- The pointwise inequality of Step 2: with `l = log (A / B)` for numbers `A ≥ a`, `B ≥ b`. -/
private lemma ts_point {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) (hB : 0 < B) (haA : a ≤ A) (hbB : b ≤ B) :
    ENNReal.ofReal ((Real.log A - Real.log B) * (a - b) + (a + b)) ≤ dissipTerm a b + ENNReal.ofReal (A + B) := by
  set l := Real.log A - Real.log B with hl
  have hel : Real.exp l = A / B := by rw [hl, Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  have hel' : Real.exp (-l) = B / A := by rw [hl, neg_sub, Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  have h1 := relDensityENN_young_add ha hb l
  have h2 := relDensityENN_young_add hb ha (-l)
  rw [hel] at h1
  rw [hel'] at h2
  have h3 : A / B * b ≤ A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]; exact mul_le_mul_of_nonneg_left hbB hA.le
  have h4 : B / A * a ≤ B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]; exact mul_le_mul_of_nonneg_left haA hB.le
  calc ENNReal.ofReal (l * (a - b) + (a + b)) = ENNReal.ofReal ((l * a + b) + (-l * b + a)) := by congr 1; ring
    _ ≤ ENNReal.ofReal (l * a + b) + ENNReal.ofReal (-l * b + a) := ENNReal.ofReal_add_le
    _ ≤ (relDensityENN a b + ENNReal.ofReal A) + (relDensityENN b a + ENNReal.ofReal B) :=
        add_le_add (h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h3)))
          (h2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h4)))
    _ = _ := by
        rw [← relDensityENN_add_swap ha hb, ENNReal.ofReal_add hA.le hB.le]; ring

private noncomputable def tsE (v : Vec3) : ℝ := Real.exp (-‖v‖ ^ 2)

private lemma tsE_pos (v : Vec3) : 0 < tsE v := Real.exp_pos _

private lemma tsE_velFin : ∃ c > (0 : ℝ), ∀ v : Vec3, tsE v = c * maxwellian 1 0 (1 / 2) v := by
  refine ⟨((2 * Real.pi * (1 / 2)) ^ (-(3 : ℝ) / 2))⁻¹, by positivity, fun v => ?_⟩
  have h : (0 : ℝ) < (2 * Real.pi * (1 / 2)) ^ (-(3 : ℝ) / 2) := by positivity
  rw [maxwellian, tsE, sub_zero, one_mul, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]
  norm_num

private lemma tsE_ang : Integrable fun v : Vec3 => ang v * tsE v := by
  obtain ⟨c, hc, h⟩ := tsE_velFin
  have h1 := (tb_maxw_velFin one_pos (by norm_num : (0 : ℝ) < 1 / 2) 0).integrable_ang_cube.const_mul c
  have hm : Measurable fun v : Vec3 => ang v * tsE v := by unfold ang angR tsE; fun_prop
  refine h1.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (ang_pos v) (tsE_pos v)), h v]
  have h2 : ang v ≤ ang v ^ 3 := le_self_pow₀ (one_le_ang v) (by norm_num)
  have h3 : 0 ≤ c * maxwellian 1 0 (1 / 2) v := by rw [← h v]; exact (tsE_pos v).le
  calc ang v * (c * maxwellian 1 0 (1 / 2) v) ≤ ang v ^ 3 * (c * maxwellian 1 0 (1 / 2) v) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

/-- `∫∫ |v - w| G G_* ≤ ∫∫ |v - w| g g_* + C (1 + m₁)` for `0 ≤ G ≤ g + e^{-|v|²}`. -/
private lemma ts_level_int :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → ∀ G : Vec3 → ℝ, (∀ v, 0 ≤ G v) → (∀ v, G v ≤ g v + tsE v) →
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (G v * G w))) ≤
        (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w))) + ENNReal.ofReal (C * (1 + firstMoment g)) := by
  have hEi := tsE_ang
  set E₁ := ∫ v : Vec3, ang v * tsE v with hE₁
  have hE0 : 0 ≤ E₁ := integral_nonneg fun v => (mul_pos (ang_pos v) (tsE_pos v)).le
  refine ⟨4 * E₁ + 2 * E₁ * E₁ + 1, by nlinarith, fun g hg G hG0 hG => ?_⟩
  set m := firstMoment g with hm
  have hm0 : 0 ≤ m := firstMoment_nonneg hg.nonneg
  have hEm : Measurable tsE := by unfold tsE; fun_prop
  have ham : Measurable ang := by unfold ang angR; fun_prop
  -- the integral of `⟨v⟩ g`
  have hagi : Integrable fun v => ang v * g v := by
    refine hg.fin.integrable_ang_cube.mono' (ham.mul hg.meas).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (hg.nonneg v))]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_ang v) (by norm_num)) (hg.nonneg v)
  have hag : ∫ v, ang v * g v ≤ 1 + m := by
    have h1 : ∫ v, (1 * g v + ‖v‖ * g v) = 1 + m := by
      rw [integral_add (hg.integrable.const_mul 1) (tb_norm_int hg.fin), integral_const_mul]
      have : ∫ v, g v = 1 := hg.mass
      rw [this]; norm_num; rfl
    rw [← h1]
    refine integral_mono hagi ((hg.integrable.const_mul 1).add (tb_norm_int hg.fin)) fun v => ?_
    change ang v * g v ≤ 1 * g v + ‖v‖ * g v
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg v)
    nlinarith [ang_sq v, ang_pos v, norm_nonneg v]
  have hprod : ∀ a b : Vec3 → ℝ, Measurable a → Measurable b → (∀ v, 0 ≤ a v) → (∀ v, 0 ≤ b v) →
      Integrable (fun v => ang v * a v) → Integrable (fun v => ang v * b v) →
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (a v * b w))) ≤
        ENNReal.ofReal (2 * (∫ v, ang v * a v) * ∫ v, ang v * b v) := by
    intro a b hma hmb ha hb hia hib
    calc _ ≤ ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (2 * (ang v * a v)) * ENNReal.ofReal (ang w * b w) := by
          refine lintegral_mono fun v => lintegral_mono fun w => ?_
          rw [← ENNReal.ofReal_mul (by have := ha v; have := ang_pos v; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖v - w‖ * (a v * b w) ≤ (2 * ang v * ang w) * (a v * b w) :=
                mul_le_mul_of_nonneg_right (by have := norm_sub_le_two_ang_mul v w; linarith) (mul_nonneg (ha v) (hb w))
            _ = _ := by ring
      _ = ENNReal.ofReal (2 * ∫ v, ang v * a v) * ENNReal.ofReal (∫ v, ang v * b v) := by
          have h1 : ∀ v, (∫⁻ w : Vec3, ENNReal.ofReal (2 * (ang v * a v)) * ENNReal.ofReal (ang w * b w)) =
              ENNReal.ofReal (2 * (ang v * a v)) * ENNReal.ofReal (∫ v, ang v * b v) := fun v => by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ofReal_integral_eq_lintegral_ofReal hib
              (ae_of_all _ fun w => mul_nonneg (ang_pos w).le (hb w))]
          simp only [h1]
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← integral_const_mul,
            ofReal_integral_eq_lintegral_ofReal (hia.const_mul 2)
              (ae_of_all _ fun w => mul_nonneg (by norm_num) (mul_nonneg (ang_pos w).le (ha w)))]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (integral_nonneg fun v => mul_nonneg (ang_pos v).le (ha v)))]
  -- the main part
  have hge := hprod g tsE hg.meas hEm hg.nonneg (fun v => (tsE_pos v).le) hagi hEi
  have heg := hprod tsE g hEm hg.meas (fun v => (tsE_pos v).le) hg.nonneg hEi hagi
  have hee := hprod tsE tsE hEm hEm (fun v => (tsE_pos v).le) (fun v => (tsE_pos v).le) hEi hEi
  have hmeas : ∀ a b : Vec3 → ℝ, Measurable a → Measurable b →
      Measurable fun q : Vec3 × Vec3 => ENNReal.ofReal (‖q.1 - q.2‖ * (a q.1 * b q.2)) := fun a b ha hb =>
    ((measurable_fst.sub measurable_snd).norm.mul ((ha.comp measurable_fst).mul (hb.comp measurable_snd))).ennreal_ofReal
  have hiter : ∀ a b : Vec3 → ℝ, Measurable a → Measurable b →
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (a v * b w))) =
        ∫⁻ q : Vec3 × Vec3, ENNReal.ofReal (‖q.1 - q.2‖ * (a q.1 * b q.2)) := fun a b ha hb =>
    (lintegral_prod _ (hmeas a b ha hb).aemeasurable).symm
  rw [hiter _ _ hg.meas hEm] at hge
  rw [hiter _ _ hEm hg.meas] at heg
  rw [hiter _ _ hEm hEm] at hee
  have hsum : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (G v * G w))) ≤
      ((∫⁻ q : Vec3 × Vec3, ENNReal.ofReal (‖q.1 - q.2‖ * (g q.1 * g q.2))) +
        ∫⁻ q : Vec3 × Vec3, ENNReal.ofReal (‖q.1 - q.2‖ * (g q.1 * tsE q.2))) +
      ((∫⁻ q : Vec3 × Vec3, ENNReal.ofReal (‖q.1 - q.2‖ * (tsE q.1 * g q.2))) +
        ∫⁻ q : Vec3 × Vec3, ENNReal.ofReal (‖q.1 - q.2‖ * (tsE q.1 * tsE q.2))) := by
    have m1 := hmeas g g hg.meas hg.meas
    have m2 := hmeas g tsE hg.meas hEm
    have m3 := hmeas tsE g hEm hg.meas
    have m4 := hmeas tsE tsE hEm hEm
    have m12 : Measurable fun q : Vec3 × Vec3 => ENNReal.ofReal (‖q.1 - q.2‖ * (g q.1 * g q.2)) +
      ENNReal.ofReal (‖q.1 - q.2‖ * (g q.1 * tsE q.2)) := m1.add m2
    have m1234 : Measurable fun q : Vec3 × Vec3 => (ENNReal.ofReal (‖q.1 - q.2‖ * (g q.1 * g q.2)) +
      ENNReal.ofReal (‖q.1 - q.2‖ * (g q.1 * tsE q.2))) + (ENNReal.ofReal (‖q.1 - q.2‖ * (tsE q.1 * g q.2)) +
      ENNReal.ofReal (‖q.1 - q.2‖ * (tsE q.1 * tsE q.2))) := m12.add (m3.add m4)
    rw [← lintegral_add_left m1, ← lintegral_add_left m3, ← lintegral_add_left m12]
    refine le_trans ?_ (le_of_eq (lintegral_prod _ m1234.aemeasurable).symm)
    refine lintegral_mono fun v => lintegral_mono fun w => ?_
    have hn := norm_nonneg (v - w)
    have g1 := hg.nonneg v; have g2 := hg.nonneg w; have e1 := (tsE_pos v).le; have e2 := (tsE_pos w).le
    change _ ≤ (ENNReal.ofReal _ + ENNReal.ofReal _) + (ENNReal.ofReal _ + ENNReal.ofReal _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hGG : G v * G w ≤ (g v + tsE v) * (g w + tsE w) := mul_le_mul (hG v) (hG w) (hG0 w) (by positivity)
    calc ‖v - w‖ * (G v * G w) ≤ ‖v - w‖ * ((g v + tsE v) * (g w + tsE w)) := mul_le_mul_of_nonneg_left hGG hn
      _ = _ := by ring
  have hag0 : 0 ≤ ∫ v, ang v * g v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (hg.nonneg v)
  refine hsum.trans ?_
  rw [hiter _ _ hg.meas hg.meas, add_assoc]
  refine add_le_add le_rfl ((add_le_add hge (add_le_add heg hee)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_left hag hE0, mul_nonneg hE0 hE0, mul_nonneg (mul_nonneg hE0 hE0) hm0]

/-- The function `𝗊 = Q⁺(g, g)` is measurable. -/
theorem ts_Qplus_meas {g : Vec3 → ℝ} (hg : Measurable g) : Measurable (Qplus g g) := by
  have h1 : Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) :=
    (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      ((hg.comp measurable_vPost_triple).mul (hg.comp measurable_wPost_triple))
  have h2 : Measurable fun q : Vec3 × Vec3 => ∫ σ : Sphere2,
      ‖q.1 - q.2‖ * (g (vPost q.1 q.2 σ.1) * g (wPost q.1 q.2 σ.1)) ∂sphereProb :=
    (h1.stronglyMeasurable.integral_prod_right').measurable
  exact (h2.stronglyMeasurable.integral_prod_right').measurable

theorem ts_nu_meas {g : Vec3 → ℝ} (hg : Measurable g) : Measurable (nu g) := by
  have h3 : Measurable (Function.uncurry fun v w : Vec3 => ‖v - w‖ * g w) :=
    (measurable_fst.sub measurable_snd).norm.mul (hg.comp measurable_snd)
  exact (h3.stronglyMeasurable.integral_prod_right).measurable

theorem ts_diss_meas : Measurable fun q : ℝ × ℝ => dissipTerm q.1 q.2 := by
  unfold dissipTerm
  refine Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const ?_
  exact Measurable.ite ((measurableSet_le measurable_fst measurable_const).union
    (measurableSet_le measurable_snd measurable_const)) measurable_const (by fun_prop)

/-- `x ↦ log⁺ x`. -/
private lemma ts_nu_log_int {g : Vec3 → ℝ} (hg : IsNormal g) :
    Integrable fun v => nu g v * (g v * |Real.log (g v)|) := by
  have h1 : Integrable fun v => (1 + firstMoment g) * ‖ang v ^ 2 * (g v * Real.log (g v))‖ :=
    hg.fin.integrable_mul_log.norm.const_mul _
  refine h1.mono' ((ts_nu_meas hg.meas).mul (hg.meas.mul
    (continuous_abs.measurable.comp (Real.measurable_log.comp hg.meas)))).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hn := tb_nu_nonneg hg.nonneg v
  have h2 : 0 ≤ g v * |Real.log (g v)| := mul_nonneg (hg.nonneg v) (abs_nonneg _)
  have hm0 := firstMoment_nonneg hg.nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn h2), Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (hg.nonneg v), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ang v ^ 2)]
  have h4 := hg.nu_upper v
  have h5 := one_le_ang v
  have h6 : ang v ≤ ang v ^ 2 := le_self_pow₀ h5 (by norm_num)
  have h7 : nu g v ≤ (1 + firstMoment g) * ang v ^ 2 := by nlinarith [norm_le_ang v]
  calc nu g v * (g v * |Real.log (g v)|) ≤ (1 + firstMoment g) * ang v ^ 2 * (g v * |Real.log (g v)|) :=
        mul_le_mul_of_nonneg_right h7 h2
    _ = _ := by ring

/-- The inequality (7.5), with the logarithm `L` of a function `G ≥ g` that is bounded from both sides. -/
private lemma ts_lower :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≠ ⊤ → ∃ G : Vec3 → ℝ, Measurable G ∧ (∀ v, 0 < G v) ∧
      (∀ v, G v ≤ g v + tsE v) ∧ (∀ᵐ v, g v ≤ G v) ∧ Integrable (fun v => Real.log (G v) * Q g v) ∧
      -(∫ v, Real.log (G v) * Q g v) ≤ (entProd g).toReal + C * (1 + firstMoment g) := by
  obtain ⟨C, hC, hlev⟩ := ts_level_int
  refine ⟨C, hC, fun g hg hD => ?_⟩
  obtain ⟨B₀, hB₀, hgB₀⟩ := hg.fin.ae_le
  obtain ⟨p, hp, W, hadm⟩ := hg.fin
  set B := max B₀ 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hgB : ∀ᵐ v, g v ≤ B := by filter_upwards [hgB₀] with v hv using hv.trans (le_max_left _ _)
  have hE1 : ∀ v : Vec3, tsE v ≤ 1 := fun v => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])
  set G : Vec3 → ℝ := fun v => max (min (g v) B) (tsE v) with hG
  have hEm : Measurable tsE := by unfold tsE; fun_prop
  have hGm : Measurable G := (hg.meas.min measurable_const).max hEm
  have hG0 : ∀ v, 0 < G v := fun v => lt_of_lt_of_le (tsE_pos v) (le_max_right _ _)
  have hGle : ∀ v, G v ≤ g v + tsE v := fun v =>
    max_le ((min_le_left _ _).trans (by linarith [tsE_pos v])) (by linarith [hg.nonneg v])
  have hGB : ∀ v, G v ≤ B := fun v => max_le (min_le_right _ _) ((hE1 v).trans hB1)
  have hgG : ∀ᵐ v, g v ≤ G v := by
    filter_upwards [hgB] with v hv
    have : min (g v) B = g v := min_eq_left hv
    exact this.symm.le.trans (le_max_left _ _)
  set L : Vec3 → ℝ := fun v => Real.log (G v) with hL
  have hLm : Measurable L := Real.measurable_log.comp hGm
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hLb : ∀ v, |L v| ≤ (Real.log B + 1) * ang v ^ 2 := by
    intro v
    have h1 : L v ≤ Real.log B := Real.log_le_log (hG0 v) (hGB v)
    have h2 : -‖v‖ ^ 2 ≤ L v := by
      have := Real.log_le_log (tsE_pos v) (le_max_right (min (g v) B) (tsE v))
      rwa [tsE, Real.log_exp] at this
    have h3 := ang_sq v
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖v‖, mul_nonneg hlB (sq_nonneg ‖v‖)]
  have hbd : weightedSupENNVel p g ≤ ENNReal.ofReal (max W 0) :=
    hadm.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨i1, i2, heq⟩ := integral_mul_Q_eq_quarter hp (le_max_right W 0) (by linarith : 0 ≤ Real.log B + 1)
    hg.meas hLm hg.nonneg hbd hLb
  refine ⟨G, hGm, hG0, hGle, hgG, i1, ?_⟩
  obtain ⟨j1, j2, -, -⟩ := integrable_mul_Qplus_and_loss hp (le_max_right W 0) (le_max_right W 0) zero_le_one
    hg.meas hg.meas (measurable_const (a := (1 : ℝ))) hg.nonneg hg.nonneg hbd hbd
    (fun v => by rw [abs_one, one_mul]; exact one_le_pow₀ (one_le_ang v))
  simp only [abs_one, mul_one] at j1 j2
  set Y := ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) ∂collMeasure with hY
  have hY0 : 0 ≤ Y := integral_nonneg fun q => mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))
  have hY' : ∫ q : (Vec3 × Vec3) × Sphere2,
      ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure = Y :=
    (collision_exchange_integral (fun a b _ _ => g a * g b)
      ((hg.meas.comp (measurable_fst.comp measurable_fst)).mul (hg.meas.comp (measurable_snd.comp measurable_fst))) j2).symm
  set X : (Vec3 × Vec3) × Sphere2 → ℝ := fun q => ‖q.1.1 - q.1.2‖ *
        (L q.1.1 + L q.1.2 - L (vPost q.1.1 q.1.2 q.2.1) - L (wPost q.1.1 q.1.2 q.2.1)) *
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2) with hX
  set F : (Vec3 × Vec3) × Sphere2 → ℝ := fun q => -X q + (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) +
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) with hF
  have hFi : Integrable F collMeasure := i2.neg.add (j2.add j1)
  have hFint : ∫ q, F q ∂collMeasure = -(4 * ∫ v, L v * Q g v) + 2 * Y := by
    have k1 : Integrable (fun q => -X q) collMeasure := i2.neg
    have k2 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) +
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) collMeasure := j2.add j1
    simp only [hF]
    rw [integral_add k1 k2, integral_add j2 j1, hY', integral_neg, heq]
    change -(∫ q, X q ∂collMeasure) + (Y + Y) = -(4 * (1 / 4 * ∫ q, X q ∂collMeasure)) + 2 * Y
    ring
  -- the bound of the positive part
  have hdm : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) := by
    refine Measurable.mul (by fun_prop) (ts_diss_meas.comp (Measurable.prodMk ?_ ?_))
    · exact (hg.meas.comp (measurable_fst.comp measurable_fst)).mul (hg.meas.comp (measurable_snd.comp measurable_fst))
    · exact (hg.meas.comp measurable_vPost_triple).mul (hg.meas.comp measurable_wPost_triple)
  have hdiss : (∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure) =
      4 * entProd g := by
    rw [collMeasure, lintegral_prod _ hdm.aemeasurable, lintegral_prod _ hdm.lintegral_prod_right'.aemeasurable, entProd,
      ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hpre : ∀ a : Vec3 → ℝ, Measurable a → (∀ v, 0 ≤ a v) →
      (∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (a q.1.1 * a q.1.2)) ∂collMeasure) =
        ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (a v * a w)) := by
    intro a ha _
    have hm1 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (a q.1.1 * a q.1.2)) :=
      ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        ((ha.comp (measurable_fst.comp measurable_fst)).mul (ha.comp (measurable_snd.comp measurable_fst)))).ennreal_ofReal
    rw [collMeasure, lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun v => lintegral_congr fun w => ?_
    change (∫⁻ _σ : Sphere2, ENNReal.ofReal (‖v - w‖ * (a v * a w)) ∂sphereProb) = _
    rw [lintegral_const, measure_univ, mul_one]
  have hpost : (∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
      (G (vPost q.1.1 q.1.2 q.2.1) * G (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) =
      ∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (G q.1.1 * G q.1.2)) ∂collMeasure := by
    have hm1 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (G q.1.1 * G q.1.2)) :=
      ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        ((hGm.comp (measurable_fst.comp measurable_fst)).mul (hGm.comp (measurable_snd.comp measurable_fst)))).ennreal_ofReal
    have hm2 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
        (G (vPost q.1.1 q.1.2 q.2.1) * G (wPost q.1.1 q.1.2 q.2.1))) :=
      ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        ((hGm.comp measurable_vPost_triple).mul (hGm.comp measurable_wPost_triple))).ennreal_ofReal
    rw [collMeasure, lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm1.lintegral_prod_right'.aemeasurable,
      lintegral_prod _ hm2.aemeasurable, lintegral_prod _ hm2.lintegral_prod_right'.aemeasurable]
    have := collision_exchange_lintegral (fun a b _ _ => ENNReal.ofReal (G a * G b))
      ((hGm.comp (measurable_fst.comp measurable_fst)).mul (hGm.comp (measurable_snd.comp measurable_fst))).ennreal_ofReal
    simp only [← ENNReal.ofReal_mul (norm_nonneg _)] at this
    exact this.symm
  have hY1 : ENNReal.ofReal Y = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (g v * g w)) := by
    rw [← hpre g hg.meas hg.nonneg, hY, ofReal_integral_eq_lintegral_ofReal j2
      (ae_of_all _ fun q => mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _)))]
  have hJ := hlev g hg G (fun v => (hG0 v).le) hGle
  rw [← hY1, ← hpre G hGm fun v => (hG0 v).le] at hJ
  have hfst : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, g q.1.1 ≤ G q.1.1 ∧ g q.1.2 ≤ G q.1.2 := by
    have h1 : ∀ᵐ x : Vec3 × Vec3, g x.1 ≤ G x.1 ∧ g x.2 ≤ G x.2 :=
      (Measure.quasiMeasurePreserving_fst.ae hgG).and (Measure.quasiMeasurePreserving_snd.ae hgG)
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hbound : (∫⁻ q, ENNReal.ofReal (F q) ∂collMeasure) ≤
      4 * entProd g + 2 * (ENNReal.ofReal Y + ENNReal.ofReal (C * (1 + firstMoment g))) := by
    calc _ ≤ ∫⁻ q : (Vec3 × Vec3) × Sphere2, (ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
          dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) +
          (ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (G q.1.1 * G q.1.2)) + ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
            (G (vPost q.1.1 q.1.2 q.2.1) * G (wPost q.1.1 q.1.2 q.2.1))))) ∂collMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfst, ts_ae_post hgG] with q h1 h2
          by_cases hne : q.1.1 = q.1.2
          · have : F q = 0 := by simp only [hF, hX, hne, sub_self, norm_zero, zero_mul, neg_zero, add_zero]
            rw [this, ENNReal.ofReal_zero]
            exact zero_le
          · have h3 := h2 hne
            have hn := norm_nonneg (q.1.1 - q.1.2)
            have hp := ts_point (mul_nonneg (hg.nonneg q.1.1) (hg.nonneg q.1.2))
              (mul_nonneg (hg.nonneg (vPost q.1.1 q.1.2 q.2.1)) (hg.nonneg (wPost q.1.1 q.1.2 q.2.1)))
              (mul_pos (hG0 q.1.1) (hG0 q.1.2)) (mul_pos (hG0 (vPost q.1.1 q.1.2 q.2.1)) (hG0 (wPost q.1.1 q.1.2 q.2.1)))
              (mul_le_mul h1.1 h1.2 (hg.nonneg _) (hG0 _).le) (mul_le_mul h3.1 h3.2 (hg.nonneg _) (hG0 _).le)
            rw [Real.log_mul (hG0 _).ne' (hG0 _).ne', Real.log_mul (hG0 _).ne' (hG0 _).ne'] at hp
            rw [← ENNReal.ofReal_add (mul_nonneg hn (mul_pos (hG0 _) (hG0 _)).le)
              (mul_nonneg hn (mul_pos (hG0 _) (hG0 _)).le), ← mul_add, ENNReal.ofReal_mul hn, ← mul_add]
            refine le_trans (le_of_eq ?_) (mul_le_mul_right hp _)
            rw [← ENNReal.ofReal_mul hn]
            congr 1
            simp only [hF, hX, hL]
            ring
      _ = 4 * entProd g + 2 * ∫⁻ q : (Vec3 × Vec3) × Sphere2,
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (G q.1.1 * G q.1.2)) ∂collMeasure := by
          have m1 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (G q.1.1 * G q.1.2)) :=
            ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
              ((hGm.comp (measurable_fst.comp measurable_fst)).mul
                (hGm.comp (measurable_snd.comp measurable_fst)))).ennreal_ofReal
          rw [lintegral_add_left hdm, hdiss, lintegral_add_left m1, hpost, two_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hJ _)
  have hm0 := firstMoment_nonneg hg.nonneg
  have hC0 : 0 ≤ C * (1 + firstMoment g) := by positivity
  have hreal : ∫ q, F q ∂collMeasure ≤ 4 * (entProd g).toReal + 2 * (Y + C * (1 + firstMoment g)) := by
    have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFi
    have h2 : 0 ≤ (∫⁻ q, ENNReal.ofReal (-F q) ∂collMeasure).toReal := ENNReal.toReal_nonneg
    have hne : 4 * entProd g + 2 * (ENNReal.ofReal Y + ENNReal.ofReal (C * (1 + firstMoment g))) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hD, ENNReal.mul_ne_top (by simp)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)⟩
    have h3 := ENNReal.toReal_mono hne hbound
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hD) (ENNReal.mul_ne_top (by simp)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hY0,
      ENNReal.toReal_ofReal hC0] at h3
    norm_num at h3
    linarith
  rw [hFint] at hreal
  linarith

/-- Step 2, (7.6). -/
theorem ts_entropy (hsm : ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v in {v | g v < 1}, ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|))) ≤ ENNReal.ofReal C * (1 + entProd g)) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v, ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0))) ≤
        (∫⁻ v, ENNReal.ofReal (Qplus g g v * max (Real.log (Qplus g g v)) 0)) + ENNReal.ofReal C * (1 + entProd g) := by
  obtain ⟨C₁, hC₁, h₁⟩ := ts_lower
  obtain ⟨C₂, hC₂, h₂⟩ := firstMoment_le
  obtain ⟨C₃, hC₃, h₃⟩ := hsm
  have hEm : Measurable tsE := by unfold tsE; fun_prop
  have hEi : Integrable tsE := by
    refine tsE_ang.mono' hEm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (tsE_pos v)]
    exact le_mul_of_one_le_left (tsE_pos v).le (one_le_ang v)
  set E₀ := ∫ v, tsE v with hE₀
  have hE0 : 0 ≤ E₀ := integral_nonneg fun v => (tsE_pos v).le
  refine ⟨1 + C₁ + C₁ * C₂ + C₃ + 1 + E₀, by nlinarith, fun g hg => ?_⟩
  by_cases hD : entProd g = ⊤
  · rw [hD, add_top, ENNReal.mul_top (by simp; nlinarith), add_top]
    exact le_top
  set q : Vec3 → ℝ := Qplus g g with hq
  have hq0 : ∀ v, 0 ≤ q v := fun v => integral_nonneg fun w => integral_nonneg fun σ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))
  have hqm : Measurable q := ts_Qplus_meas hg.meas
  by_cases hS : (∫⁻ v, ENNReal.ofReal (q v * max (Real.log (q v)) 0)) = ⊤
  · rw [hS, top_add]; exact le_top
  obtain ⟨G, hGm, hG0, hGle, hgG, hLQ, hlow⟩ := h₁ g hg hD
  have hm0 := firstMoment_nonneg hg.nonneg
  -- the integrable functions
  have hS30 : ∀ v, 0 ≤ q v * max (Real.log (q v)) 0 := fun v => mul_nonneg (hq0 v) (le_max_right _ _)
  have hS3 : Integrable fun v => q v * max (Real.log (q v)) 0 := by
    refine ⟨(hqm.mul ((Real.measurable_log.comp hqm).max measurable_const)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hS30)]
    exact lt_top_iff_ne_top.mpr hS
  have habs := ts_nu_log_int hg
  have hn := tb_nu_nonneg hg.nonneg
  have habs0 : ∀ v, 0 ≤ nu g v * (g v * |Real.log (g v)|) := fun v =>
    mul_nonneg (hn v) (mul_nonneg (hg.nonneg v) (abs_nonneg _))
  have hS10 : ∀ v, 0 ≤ nu g v * (g v * max (Real.log (g v)) 0) := fun v =>
    mul_nonneg (hn v) (mul_nonneg (hg.nonneg v) (le_max_right _ _))
  have hS1 : Integrable fun v => nu g v * (g v * max (Real.log (g v)) 0) := by
    refine habs.mono' ((ts_nu_meas hg.meas).mul (hg.meas.mul
      ((Real.measurable_log.comp hg.meas).max measurable_const))).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS10 v)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hg.nonneg v)) (hn v)
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hAm : MeasurableSet {v | g v < 1} := measurableSet_lt hg.meas measurable_const
  have hS2 : Integrable ({v | g v < 1}.indicator fun v => nu g v * (g v * |Real.log (g v)|)) := habs.indicator hAm
  have hR : Integrable fun v => g v + tsE v := hg.integrable.add hEi
  have hpt : ∀ᵐ v, nu g v * (g v * max (Real.log (g v)) 0) ≤ -(Real.log (G v) * Q g v) +
      ({v | g v < 1}.indicator (fun v => nu g v * (g v * |Real.log (g v)|)) v +
        (q v * max (Real.log (q v)) 0 + (g v + tsE v))) := by
    filter_upwards [hgG] with v hv
    have ha : nu g v * (g v * max (Real.log (g v)) 0) ≤ nu g v * (g v * Real.log (G v)) +
        {v | g v < 1}.indicator (fun v => nu g v * (g v * |Real.log (g v)|)) v := by
      rcases (hg.nonneg v).eq_or_lt with h0 | h0
      · have h1 : g v < 1 := by rw [← h0]; norm_num
        rw [indicator_of_mem (show v ∈ {v | g v < 1} from h1), ← h0]
        simp
      have hlog := Real.log_le_log h0 hv
      by_cases h1 : g v < 1
      · rw [indicator_of_mem (show v ∈ {v | g v < 1} from h1), ← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h0.le) (hn v)
        rw [max_eq_right (Real.log_nonpos h0.le h1.le)]
        linarith [neg_abs_le (Real.log (g v))]
      · rw [indicator_of_notMem (show v ∉ {v | g v < 1} from h1), add_zero, max_eq_left (Real.log_nonneg (not_lt.mp h1))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog h0.le) (hn v)
    have hb : q v * Real.log (G v) ≤ q v * max (Real.log (q v)) 0 + (g v + tsE v) := by
      rcases (hq0 v).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul, zero_add]
        exact add_nonneg (hg.nonneg v) (tsE_pos v).le
      · have h1 := Real.log_le_sub_one_of_pos (div_pos (hG0 v) h0)
        rw [Real.log_div (hG0 v).ne' h0.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 h0.le
        have h3 : q v * (G v / q v - 1) = G v - q v := by field_simp
        rw [h3] at h2
        have h4 := mul_le_mul_of_nonneg_left (le_max_left (Real.log (q v)) 0) h0.le
        have h5 := hGle v
        linarith
    have hc : -(Real.log (G v) * Q g v) = nu g v * (g v * Real.log (G v)) - q v * Real.log (G v) := by
      rw [Q, hq]; ring
    rw [hc]
    linarith
  have k4 : Integrable fun v => q v * max (Real.log (q v)) 0 + (g v + tsE v) := hS3.add hR
  have k3 : Integrable fun v => {v | g v < 1}.indicator (fun v => nu g v * (g v * |Real.log (g v)|)) v +
        (q v * max (Real.log (q v)) 0 + (g v + tsE v)) := hS2.add k4
  have k1 : Integrable fun v => -(Real.log (G v) * Q g v) := hLQ.neg
  have hint := integral_mono_ae hS1 (k1.add k3) hpt
  have hmass : ∫ v, g v = 1 := hg.mass
  have hsplit : ∫ v, ((fun v => -(Real.log (G v) * Q g v)) + fun v => {v | g v < 1}.indicator (fun v =>
      nu g v * (g v * |Real.log (g v)|)) v + (q v * max (Real.log (q v)) 0 + (g v + tsE v))) v =
      -(∫ v, Real.log (G v) * Q g v) + ((∫ v in {v | g v < 1}, nu g v * (g v * |Real.log (g v)|)) +
        ((∫ v, q v * max (Real.log (q v)) 0) + (1 + E₀))) := by
    rw [integral_add' k1 k3, integral_neg, integral_add hS2 k4, integral_indicator hAm, integral_add hS3 hR,
      integral_add hg.integrable hEi, hmass]
  rw [hsplit] at hint
  have hsm0 : 0 ≤ ∫ v in {v | g v < 1}, nu g v * (g v * |Real.log (g v)|) := setIntegral_nonneg hAm fun v _ => habs0 v
  have hQ0 : 0 ≤ ∫ v, q v * max (Real.log (q v)) 0 := integral_nonneg hS30
  have hfin : ∫ v, nu g v * (g v * max (Real.log (g v)) 0) ≤ (∫ v, q v * max (Real.log (q v)) 0) +
      (((entProd g).toReal + C₁ * (1 + firstMoment g)) + (∫ v in {v | g v < 1}, nu g v * (g v * |Real.log (g v)|)) +
        (1 + E₀)) := by linarith
  have hDr : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hS1 (ae_of_all _ hS10),
    ← ofReal_integral_eq_lintegral_ofReal hS3 (ae_of_all _ hS30)]
  refine (ENNReal.ofReal_le_ofReal hfin).trans ?_
  rw [ENNReal.ofReal_add hQ0 (by positivity)]
  refine add_le_add le_rfl ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hsm0,
    ENNReal.ofReal_add hDr (by positivity), ENNReal.ofReal_toReal hD, ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_add zero_le_one hm0, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal habs.integrableOn (ae_of_all _ habs0)]
  have h4 : entProd g ≤ 1 + entProd g := le_add_self
  have h5 : (1 : ℝ≥0∞) ≤ 1 + entProd g := le_self_add
  calc _ ≤ (1 + entProd g) + ENNReal.ofReal C₁ * ((1 + entProd g) + ENNReal.ofReal C₂ * (1 + entProd g)) +
        ENNReal.ofReal C₃ * (1 + entProd g) + ENNReal.ofReal (1 + E₀) * (1 + entProd g) :=
        add_le_add (add_le_add (add_le_add h4 (mul_le_mul_right (add_le_add h5 (h₂ g hg)) _)) (h₃ g hg))
          (le_mul_of_one_le_right zero_le h5)
    _ = (1 + ENNReal.ofReal C₁ + ENNReal.ofReal C₁ * ENNReal.ofReal C₂ + ENNReal.ofReal C₃ + ENNReal.ofReal (1 + E₀)) *
          (1 + entProd g) := by ring
    _ = _ := by
        congr 1
        rw [show 1 + C₁ + C₁ * C₂ + C₃ + 1 + E₀ = 1 + C₁ + C₁ * C₂ + C₃ + (1 + E₀) by ring,
          ENNReal.ofReal_add (p := 1 + C₁ + C₁ * C₂ + C₃) (by positivity) (by positivity),
          ENNReal.ofReal_add (p := 1 + C₁ + C₁ * C₂) (by positivity) (by positivity),
          ENNReal.ofReal_add (p := 1 + C₁) (by positivity) (by positivity),
          ENNReal.ofReal_add (p := 1) (q := C₁) (by positivity) (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_mul (p := C₁) (by positivity)]

/-! ### Step 4 -/

/-- `a log⁺ b ≤ a log (s / p) + a² / s + p b` for `s ≥ 1 ≥ p > 0`. -/
private lemma tg_young {a b s p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ s) (hp : 0 < p) (hp1 : p ≤ 1) :
    a * max (Real.log b) 0 ≤ a * Real.log (s / p) + s⁻¹ * a ^ 2 + p * b := by
  have hs0 : 0 < s := by linarith
  have hsp : 1 ≤ s / p := (one_le_div hp).mpr (hp1.trans hs)
  have h1 : 0 ≤ a * Real.log (s / p) := mul_nonneg ha (Real.log_nonneg hsp)
  have h2 : 0 ≤ s⁻¹ * a ^ 2 := by positivity
  have h3 : 0 ≤ p * b := by positivity
  rcases le_or_gt b 1 with h | h
  · rw [max_eq_right (Real.log_nonpos hb h), mul_zero]; positivity
  have hb0 : 0 < b := by linarith
  rw [max_eq_left (Real.log_nonneg h.le)]
  set c := Real.sqrt (b * p / s) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 = b * p / s := Real.sq_sqrt (by positivity)
  have hlog : Real.log b = Real.log (s / p) + 2 * Real.log c := by
    have h4 : Real.log (c ^ 2) = 2 * Real.log c := by rw [Real.log_pow]; norm_num
    rw [← h4, hc2, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have h5 : Real.log c ≤ c := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have h6 : 2 * (a * c) ≤ s⁻¹ * a ^ 2 + p * b := by
    have h7 : p * b = s * c ^ 2 := by rw [hc2]; field_simp
    have h8 : 0 ≤ s⁻¹ * (a - s * c) ^ 2 := by positivity
    have h9 : s⁻¹ * (a - s * c) ^ 2 = s⁻¹ * a ^ 2 - 2 * (a * c) + s * c ^ 2 := by field_simp; ring
    rw [h7]; linarith
  rw [hlog]
  nlinarith [mul_le_mul_of_nonneg_left h5 ha]

/-- The same in `[0, ∞]`. -/
private lemma tg_young_enn {a b : ℝ≥0∞} (hb : b ≠ ⊤) {s p : ℝ} (hs : 1 ≤ s) (hp : 0 < p) (hp1 : p ≤ 1) :
    a * ENNReal.ofReal (max (Real.log b.toReal) 0) ≤
      ENNReal.ofReal (Real.log (s / p)) * a + ENNReal.ofReal s⁻¹ * a ^ 2 + ENNReal.ofReal p * b := by
  have hs0 : 0 < s := by linarith
  by_cases ha : a = ⊤
  · have h1 : ENNReal.ofReal s⁻¹ * a ^ 2 = ⊤ := by
      rw [ha, ENNReal.top_pow (by norm_num), ENNReal.mul_top (by simpa using hs0)]
    rw [h1, add_top, top_add]; exact le_top
  have hl : 0 ≤ Real.log (s / p) := Real.log_nonneg ((one_le_div hp).mpr (hp1.trans hs))
  have h := tg_young (a := a.toReal) (b := b.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs hp hp1
  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  calc a * ENNReal.ofReal (max (Real.log b.toReal) 0) = ENNReal.ofReal (a.toReal * max (Real.log b.toReal) 0) := by
        rw [ENNReal.ofReal_mul ha0, ENNReal.ofReal_toReal ha]
    _ ≤ ENNReal.ofReal (a.toReal * Real.log (s / p) + s⁻¹ * a.toReal ^ 2 + p * b.toReal) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul (p := s⁻¹) (by positivity), ENNReal.ofReal_mul (p := p) hp.le,
          ENNReal.ofReal_pow ha0, ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb, mul_comm a]

/-- The levels `{g < 2}` and `{2^k ≤ g < 2^{k+1}}`. -/
private def tgLev (g : Vec3 → ℝ) (k : ℕ) : Set Vec3 :=
  if k = 0 then {v | g v < 2} else {v | (2 : ℝ) ^ k ≤ g v ∧ g v < 2 ^ (k + 1)}

private noncomputable def tgPart (g : Vec3 → ℝ) (k : ℕ) : Vec3 → ℝ := (tgLev g k).indicator g

private lemma tgLev_meas {g : Vec3 → ℝ} (hg : Measurable g) (k : ℕ) : MeasurableSet (tgLev g k) := by
  unfold tgLev
  split_ifs
  · exact measurableSet_lt hg measurable_const
  · exact (measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const)

private lemma tgPart_meas {g : Vec3 → ℝ} (hg : Measurable g) (k : ℕ) : Measurable (tgPart g k) :=
  hg.indicator (tgLev_meas hg k)

private lemma tgPart_nonneg {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (k : ℕ) (v : Vec3) : 0 ≤ tgPart g k v :=
  indicator_nonneg (fun v _ => h0 v) v

private lemma tgPart_le {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (k : ℕ) (v : Vec3) : tgPart g k v ≤ g v :=
  indicator_le_self' (fun v _ => h0 v) v

private lemma tgPart_lt {g : Vec3 → ℝ} (k : ℕ) (v : Vec3) : tgPart g k v ≤ 2 ^ (k + 1) := by
  unfold tgPart
  by_cases h : v ∈ tgLev g k
  · rw [indicator_of_mem h]
    unfold tgLev at h
    split_ifs at h with h1
    · subst h1
      have h' : g v < 2 := h
      norm_num
      exact h'.le
    · exact h.2.le
  · rw [indicator_of_notMem h]; positivity

/-- Every value belongs to exactly one level, and there `k log 2 ≤ log⁺ g`. -/
private lemma tg_level (g : Vec3 → ℝ) (v : Vec3) : ∃ k, v ∈ tgLev g k ∧ (∀ j ≠ k, v ∉ tgLev g j) ∧
    (k : ℝ) * Real.log 2 ≤ max (Real.log (g v)) 0 := by
  rcases lt_or_ge (g v) 2 with h | h
  · refine ⟨0, by simp [tgLev, h], fun j hj hv => ?_, by simp⟩
    rw [tgLev, if_neg hj] at hv
    have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hj)
    linarith [hv.1]
  · obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ g v by linarith) (by norm_num : (1 : ℝ) < 2)
    have hk : k ≠ 0 := by
      rintro rfl
      norm_num at h2
      linarith
    refine ⟨k, by rw [tgLev, if_neg hk]; exact ⟨h1, h2⟩, fun j hj hv => ?_, ?_⟩
    · by_cases hj0 : j = 0
      · rw [tgLev, if_pos hj0] at hv
        exact absurd h (not_le.mpr hv)
      · rw [tgLev, if_neg hj0] at hv
        rcases lt_or_gt_of_ne hj with h3 | h3
        · exact absurd (h1.trans_lt hv.2) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h3))
        · exact absurd (hv.1.trans_lt h2) (not_lt.mpr (pow_le_pow_right₀ (by norm_num) h3))
    · refine le_trans ?_ (le_max_left _ _)
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h1

/-- The parts add up to `g`. -/
private lemma tg_sum (g : Vec3 → ℝ) (c : ℕ → ℝ≥0∞) (v : Vec3) : ∃ k : ℕ, (k : ℝ) * Real.log 2 ≤ max (Real.log (g v)) 0 ∧
    (∑' j, c j * ENNReal.ofReal (tgPart g j v)) = c k * ENNReal.ofReal (g v) := by
  obtain ⟨k, h1, h2, h3⟩ := tg_level g v
  refine ⟨k, h3, ?_⟩
  rw [tsum_eq_single k fun j hj => by rw [tgPart, indicator_of_notMem (h2 j hj), ENNReal.ofReal_zero, mul_zero],
    tgPart, indicator_of_mem h1]

/-- The potential of a level: `∫ g_k(v') / |v - v'| dv' ≤ 14 · 2^{k/3}`. -/
private lemma tg_potential {g : Vec3 → ℝ} (hg : IsNormal g) (k : ℕ) (v : Vec3) :
    (∫⁻ x : Vec3, ENNReal.ofReal (tgPart g k x / ‖v - x‖)) ≤ ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3)) := by
  set r : ℝ := (2 : ℝ) ^ (-((k : ℝ) / 3)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  set P : ℝ := (2 : ℝ) ^ ((k : ℝ) / 3) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos (by norm_num) _
  have hrP : r * P = 1 := by rw [hr, hP, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hP3 : P ^ 3 = 2 ^ k := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hBm : MeasurableSet (Metric.closedBall v r) := Metric.isClosed_closedBall.measurableSet
  have hnear : (∫⁻ x in Metric.closedBall v r, ENNReal.ofReal (tgPart g k x / ‖v - x‖)) ≤
      ENNReal.ofReal (2 ^ (k + 1)) * ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
    calc _ ≤ ∫⁻ x in Metric.closedBall v r, ENNReal.ofReal (2 ^ (k + 1)) * (ENNReal.ofReal ‖v - x‖)⁻¹ := by
          refine lintegral_mono fun x => ?_
          rcases (norm_nonneg (v - x)).eq_or_lt with h | h
          · rw [← h, div_zero, ENNReal.ofReal_zero]; exact zero_le
          · rw [← ENNReal.ofReal_inv_of_pos h, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (tgPart_lt k x) (by positivity))
      _ = ENNReal.ofReal (2 ^ (k + 1)) * ∫⁻ x in Metric.closedBall (0 : Vec3) r, (ENNReal.ofReal ‖(0 : Vec3) - x‖)⁻¹ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [← lintegral_indicator hBm, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
            ← lintegral_add_left_eq_self _ v]
          refine lintegral_congr fun x => ?_
          have hmem : v + x ∈ Metric.closedBall v r ↔ x ∈ Metric.closedBall (0 : Vec3) r := by simp
          by_cases hx : x ∈ Metric.closedBall (0 : Vec3) r
          · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx]
            congr 3
            abel
          · rw [indicator_of_notMem fun h => hx (hmem.mp h), indicator_of_notMem hx]
      _ ≤ _ := mul_le_mul_right (lintegral_ball_inv_norm_le 0 hr0.le) _
  have hmass : (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg.nonneg)]
    have : ∫ v, g v = 1 := hg.mass
    rw [this, ENNReal.ofReal_one]
  have hfar : (∫⁻ x in (Metric.closedBall v r)ᶜ, ENNReal.ofReal (tgPart g k x / ‖v - x‖)) ≤ ENNReal.ofReal P := by
    calc _ ≤ ∫⁻ x in (Metric.closedBall v r)ᶜ, ENNReal.ofReal P * ENNReal.ofReal (g x) := by
          refine setLIntegral_mono' hBm.compl fun x hx => ?_
          have hx' : r < ‖v - x‖ := by
            rw [← dist_eq_norm, dist_comm]; exact not_le.mp hx
          rw [← ENNReal.ofReal_mul hP0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ (hr0.trans hx')]
          have h1 := tgPart_le hg.nonneg k x
          have h2 : 1 ≤ P * ‖v - x‖ := by
            rw [← hrP, mul_comm r P]; exact mul_le_mul_of_nonneg_left hx'.le hP0.le
          calc tgPart g k x ≤ g x * 1 := by linarith
            _ ≤ g x * (P * ‖v - x‖) := mul_le_mul_of_nonneg_left h2 (hg.nonneg x)
            _ = _ := by ring
      _ ≤ ∫⁻ x, ENNReal.ofReal P * ENNReal.ofReal (g x) := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]
  rw [← lintegral_add_compl _ hBm]
  refine (add_le_add hnear hfar).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hP0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 2 ^ (k + 1) * (2 * Real.pi * r ^ 2) = 4 * Real.pi * P := by
    rw [pow_succ, ← hP3]
    calc P ^ 3 * 2 * (2 * Real.pi * r ^ 2) = 4 * Real.pi * P * (r * P) ^ 2 := by ring
      _ = _ := by rw [hrP]; ring
  rw [h3]
  nlinarith [Real.pi_lt_d2]

/-- `‖𝖳_w g_k‖₂² ≤ 14 · 2^{k/3}`. -/
private lemma tg_sq {g : Vec3 → ℝ} (hg : IsNormal g) (k : ℕ) (w : Vec3) :
    (∫⁻ z, gainT w (tgPart g k) z ^ 2) ≤ ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3)) := by
  have hm := tgPart_meas hg.meas k
  have h0 := tgPart_nonneg hg.nonneg k
  have h := lintegral_gainT_mul hm hm h0 h0 w
  simp only [← pow_two] at h
  rw [h]
  set K := ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3)) with hK
  have hmass : (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg.nonneg)]
    have : ∫ v, g v = 1 := hg.mass
    rw [this, ENNReal.ofReal_one]
  have h1 : (∫⁻ v : Vec3, ∫⁻ v' : Vec3, ENNReal.ofReal (tgPart g k v * tgPart g k v' / ‖v - v'‖)) ≤ K := by
    calc _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal (g v) * K := by
          refine lintegral_mono fun v => ?_
          have h2 : ∀ x, ENNReal.ofReal (tgPart g k v * tgPart g k x / ‖v - x‖) =
              ENNReal.ofReal (tgPart g k v) * ENNReal.ofReal (tgPart g k x / ‖v - x‖) := fun x => by
            rw [← ENNReal.ofReal_mul (h0 v), mul_div_assoc]
          simp only [h2]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (tgPart_le hg.nonneg k v)) (tg_potential hg k v)
      _ = K := by rw [lintegral_mul_const _ hg.meas.ennreal_ofReal, hmass, one_mul]
  calc _ ≤ 1 * K := by
        refine mul_le_mul' ?_ h1
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_one Real.pi_pos]
        linarith [Real.pi_gt_three]
    _ = K := one_mul K

/-- `∫ 𝖳_w k dz = ∫ |v - w| k(v) dv`. -/
private lemma tg_mass (H : CitedInputs) {k : Vec3 → ℝ} (hk : Measurable k) (hk0 : ∀ v, 0 ≤ k v) (w : Vec3) :
    (∫⁻ z, gainT w k z) = ∫⁻ v : Vec3, ENNReal.ofReal (‖v - w‖ * k v) := by
  have h := lintegral_mul_gainT H hk hk0 (ζ := fun _ => 1) measurable_const w
  simp only [one_mul, mul_one] at h
  rw [h]
  refine lintegral_congr fun v => ?_
  exact (lintegral_const (μ := sphereProb) _).trans (by rw [measure_univ, mul_one])

/-- The operator `𝖳_w` is additive over the levels. -/
private lemma tg_tsum {g : Vec3 → ℝ} (hg : Measurable g) (w z : Vec3) :
    gainT w g z = ∑' k, gainT w (tgPart g k) z := by
  set ω := ‖z - w‖⁻¹ • (z - w) with hω
  have hdir : Measurable fun q : ℝ × ℝ => z + q.2 • planeDir ω q.1 := by
    unfold planeDir; fun_prop
  have hj : ∀ k, Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.2 * tgPart g k (z + q.2 • planeDir ω q.1)) := fun k =>
    (measurable_snd.mul ((tgPart_meas hg k).comp hdir)).ennreal_ofReal
  have hplane : planeInt ω g z = ∑' k, planeInt ω (tgPart g k) z := by
    unfold planeInt
    rw [← lintegral_tsum fun k => ((hj k).lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).aemeasurable]
    refine lintegral_congr fun θ => ?_
    have hjk : ∀ k, Measurable fun r : ℝ => ENNReal.ofReal (r * tgPart g k (z + r • planeDir ω θ)) := fun k =>
      (hj k).comp (measurable_const.prodMk measurable_id)
    change _ = ∑' k, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * tgPart g k (z + r • planeDir ω θ))
    rw [← lintegral_tsum fun k => (hjk k).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    obtain ⟨k, -, h⟩ := tg_sum g (fun _ => ENNReal.ofReal r) (z + r • planeDir ω θ)
    simp only [ENNReal.ofReal_mul hr.le]
    exact h.symm
  unfold gainT
  rw [ENNReal.tsum_mul_left, ← hplane]

/-- The numbers `s_k = 2^{2k/5}`. -/
private noncomputable def tgS (k : ℕ) : ℝ := (2 : ℝ) ^ ((k : ℝ) * (2 / 5))

/-- The ratio of the weights `p_k`. -/
private noncomputable def tgR : ℝ := (2 : ℝ) ^ (-(1 / 20) : ℝ)

private lemma tgR_pos : 0 < tgR := Real.rpow_pos_of_pos (by norm_num) _

private lemma tgR_lt : tgR < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- The weights `p_k = (1 - r) r^k`. -/
private noncomputable def tgP (k : ℕ) : ℝ := (1 - tgR) * tgR ^ k

private lemma tgP_pos (k : ℕ) : 0 < tgP k := mul_pos (by linarith [tgR_lt]) (pow_pos tgR_pos k)

private lemma tgP_le (k : ℕ) : tgP k ≤ 1 :=
  mul_le_one₀ (by linarith [tgR_pos]) (pow_nonneg tgR_pos.le k) (pow_le_one₀ tgR_pos.le tgR_lt.le)

private lemma tgP_sum : (∑' k, ENNReal.ofReal (tgP k)) = 1 := by
  have h1 : 0 < 1 - tgR := by linarith [tgR_lt]
  have h : ∀ k, ENNReal.ofReal (tgP k) = ENNReal.ofReal (1 - tgR) * ENNReal.ofReal tgR ^ k := fun k => by
    rw [tgP, ENNReal.ofReal_mul h1.le, ENNReal.ofReal_pow tgR_pos.le]
  simp only [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ tgR_pos.le]
  rw [ENNReal.ofReal_one]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1).ne' ENNReal.ofReal_ne_top

private lemma tgS_one_le (k : ℕ) : 1 ≤ tgS k := Real.one_le_rpow (by norm_num) (by positivity)

private lemma tg_log (k : ℕ) : Real.log (tgS k / tgP k) = 9 / 20 * (k * Real.log 2) - Real.log (1 - tgR) := by
  have h1 : 0 < 1 - tgR := by linarith [tgR_lt]
  have hS : 0 < tgS k := by linarith [tgS_one_le k]
  rw [Real.log_div hS.ne' (tgP_pos k).ne', tgS, tgP, Real.log_rpow (by norm_num),
    Real.log_mul h1.ne' (pow_pos tgR_pos k).ne', Real.log_pow, tgR, Real.log_rpow (by norm_num)]
  ring

private lemma tg_geom : ∃ K ≥ (0 : ℝ), (∑' k : ℕ, ENNReal.ofReal (tgS k)⁻¹ * ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3))) ≤
    ENNReal.ofReal K := by
  set x : ℝ := (2 : ℝ) ^ (-(1 / 15) : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h1 : 0 < 1 - x := by linarith
  refine ⟨14 * (1 - x)⁻¹, by positivity, le_of_eq ?_⟩
  have h : ∀ k : ℕ, ENNReal.ofReal (tgS k)⁻¹ * ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3)) =
      ENNReal.ofReal 14 * ENNReal.ofReal x ^ k := fun k => by
    have hS : 0 < tgS k := by linarith [tgS_one_le k]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hx0.le, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have h2 : (tgS k)⁻¹ * (2 : ℝ) ^ ((k : ℝ) / 3) = x ^ k := by
      rw [tgS, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num), hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [← h2]; ring
  simp only [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hx0.le,
    ← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_mul (by norm_num)]

private lemma tg_qplus_le {g : Vec3 → ℝ} (z : Vec3) : ENNReal.ofReal (Qplus g g z) ≤ QplusENN g g z := by
  have h : ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ),
      ENNReal.ofReal (∫ y, f y ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂μ := by
    intro Y _ μ f
    by_cases hf : Integrable f μ
    · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
      refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
      exact ENNReal.ofReal_toReal_le
    · rw [integral_undef hf, ENNReal.ofReal_zero]; exact zero_le
  exact (h _ _).trans (lintegral_mono fun w => h _ _)

private lemma tg_unit {g : Vec3 → ℝ} (hg : IsNormal g) : (∫⁻ v, ENNReal.ofReal (g v)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable (ae_of_all _ hg.nonneg)]
  have : ∫ v, g v = 1 := hg.mass
  rw [this, ENNReal.ofReal_one]

/-- `∫ g(w) ∫ |v - w| a(v) dv dw = ∫ ν_g a dv`. -/
private lemma tg_swap {g : Vec3 → ℝ} (hg : IsNormal g) {a : Vec3 → ℝ≥0∞} (ha : Measurable a) :
    (∫⁻ w, ENNReal.ofReal (g w) * ∫⁻ v, ENNReal.ofReal ‖v - w‖ * a v) = ∫⁻ v, ENNReal.ofReal (nu g v) * a v := by
  have hgm := hg.meas
  have hnu : ∀ v, (∫⁻ w : Vec3, ENNReal.ofReal (g w) * ENNReal.ofReal ‖v - w‖) = ENNReal.ofReal (nu g v) := fun v => by
    rw [nu, ofReal_integral_eq_lintegral_ofReal (tb_nu_int hg.fin v)
      (ae_of_all _ fun w => mul_nonneg (norm_nonneg _) (hg.nonneg w))]
    refine lintegral_congr fun w => ?_
    rw [← ENNReal.ofReal_mul (hg.nonneg w), mul_comm]
  have h1 : ∀ w, ENNReal.ofReal (g w) * (∫⁻ v, ENNReal.ofReal ‖v - w‖ * a v) =
      ∫⁻ v, ENNReal.ofReal (g w) * (ENNReal.ofReal ‖v - w‖ * a v) := fun w =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp only [h1]
  have h2 : Measurable (Function.uncurry fun w v : Vec3 => ENNReal.ofReal (g w) * (ENNReal.ofReal ‖v - w‖ * a v)) :=
    (hgm.comp measurable_fst).ennreal_ofReal.mul
      ((by fun_prop : Measurable fun x : Vec3 × Vec3 => ENNReal.ofReal ‖x.2 - x.1‖).mul (ha.comp measurable_snd))
  rw [lintegral_lintegral_swap h2.aemeasurable]
  refine lintegral_congr fun v => ?_
  have h3 : Measurable fun w => ENNReal.ofReal (g w) * ENNReal.ofReal ‖v - w‖ := hgm.ennreal_ofReal.mul (by fun_prop)
  rw [← hnu v, ← lintegral_mul_const _ h3]
  refine lintegral_congr fun w => ?_
  rw [mul_assoc]

private lemma tg_nug {g : Vec3 → ℝ} (hg : IsNormal g) :
    (∫⁻ v, ENNReal.ofReal (nu g v) * ENNReal.ofReal (g v)) ≤ ENNReal.ofReal (2 * firstMoment g) := by
  have hm0 := firstMoment_nonneg hg.nonneg
  have hi : Integrable fun v => ‖v‖ * g v + firstMoment g * g v := (tb_norm_int hg.fin).add (hg.integrable.const_mul _)
  have he : ∫ v, (‖v‖ * g v + firstMoment g * g v) = 2 * firstMoment g := by
    rw [integral_add (tb_norm_int hg.fin) (hg.integrable.const_mul _), integral_const_mul]
    have h1 : ∫ v, g v = 1 := hg.mass
    have h2 : ∫ v, ‖v‖ * g v = firstMoment g := rfl
    rw [h1, h2]; ring
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v =>
    add_nonneg (mul_nonneg (norm_nonneg v) (hg.nonneg v)) (mul_nonneg hm0 (hg.nonneg v)))]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul (tb_nu_nonneg hg.nonneg v), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hg.nu_upper v) (hg.nonneg v))

private lemma tg_sec₁ {T : Vec3 → Vec3 → ℝ≥0∞} (hT : Measurable fun x : Vec3 × Vec3 => T x.1 x.2) (w : Vec3) :
    Measurable fun z => T w z := hT.comp (measurable_const.prodMk measurable_id)

private lemma tg_sec₂ {T : Vec3 → Vec3 → ℝ≥0∞} (hT : Measurable fun x : Vec3 × Vec3 => T x.1 x.2) (z : Vec3) :
    Measurable fun w => T w z := hT.comp (measurable_id.prodMk measurable_const)

private lemma tg_sec₃ {T : Vec3 → Vec3 → ℝ≥0∞} (hT : Measurable fun x : Vec3 × Vec3 => T x.1 x.2) :
    Measurable fun x : Vec3 × Vec3 => T x.2 x.1 := hT.comp measurable_swap

/-- Tonelli with a weight `a(w)`. -/
private lemma tg_tonelli {a : Vec3 → ℝ≥0∞} (ha : Measurable a) {T : Vec3 → Vec3 → ℝ≥0∞}
    (hT : Measurable fun x : Vec3 × Vec3 => T x.1 x.2) :
    (∫⁻ z, ∫⁻ w, a w * T w z) = ∫⁻ w, a w * ∫⁻ z, T w z := by
  have h2 : Measurable (Function.uncurry fun z w : Vec3 => a w * T w z) := (ha.comp measurable_snd).mul (tg_sec₃ hT)
  rw [lintegral_lintegral_swap h2.aemeasurable]
  exact lintegral_congr fun w => lintegral_const_mul _ (tg_sec₁ hT w)

private lemma tg_weight_meas {a : Vec3 → ℝ≥0∞} (ha : Measurable a) {T : Vec3 → Vec3 → ℝ≥0∞}
    (hT : Measurable fun x : Vec3 × Vec3 => T x.1 x.2) : Measurable fun z => ∫⁻ w, a w * T w z := by
  have h2 : Measurable fun x : Vec3 × Vec3 => a x.2 * T x.2 x.1 := (ha.comp measurable_snd).mul (tg_sec₃ hT)
  exact h2.lintegral_prod_right'

private lemma tg_qint (H : CitedInputs) {g : Vec3 → ℝ} (hg : IsNormal g) :
    (∫⁻ z, QplusENN g g z) ≤ ENNReal.ofReal (2 * firstMoment g) := by
  have hgm := hg.meas
  have h1 : (∫⁻ z, QplusENN g g z) = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (g w) * gainT w g z :=
    lintegral_congr fun z => qplus_eq_gainT H hgm hgm hg.nonneg hg.nonneg z
  rw [h1, tg_tonelli (T := fun w z => gainT w g z) hgm.ennreal_ofReal (measurable_gainT hgm)]
  refine le_trans (le_of_eq ?_) (tg_nug hg)
  rw [← tg_swap hg hgm.ennreal_ofReal]
  refine lintegral_congr fun w => ?_
  rw [tg_mass H hgm hg.nonneg w]
  congr 1
  refine lintegral_congr fun v => ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _)]

private lemma tg_part_joint {g : Vec3 → ℝ} (hg : Measurable g) (k : ℕ) :
    Measurable fun x : Vec3 × Vec3 => gainT x.1 (tgPart g k) x.2 := measurable_gainT (tgPart_meas hg k)

private lemma tg_part_z {g : Vec3 → ℝ} (hg : Measurable g) (k : ℕ) (w : Vec3) :
    Measurable fun z => gainT w (tgPart g k) z := tg_sec₁ (T := fun w z => gainT w (tgPart g k) z) (tg_part_joint hg k) w

private lemma tg_part_w {g : Vec3 → ℝ} (hg : Measurable g) (k : ℕ) (z : Vec3) :
    Measurable fun w => gainT w (tgPart g k) z := tg_sec₂ (T := fun w z => gainT w (tgPart g k) z) (tg_part_joint hg k) z

/-- `𝗊 = ∑_k ∫ g(w) 𝖳_w g_k dw`. -/
private lemma tg_qz (H : CitedInputs) {g : Vec3 → ℝ} (hg : IsNormal g) (z : Vec3) :
    QplusENN g g z = ∑' k, ∫⁻ w, ENNReal.ofReal (g w) * gainT w (tgPart g k) z := by
  have h : ∀ k, Measurable fun w => ENNReal.ofReal (g w) * gainT w (tgPart g k) z := fun k =>
    hg.meas.ennreal_ofReal.mul (tg_part_w hg.meas k z)
  rw [qplus_eq_gainT H hg.meas hg.meas hg.nonneg hg.nonneg z, ← lintegral_tsum fun k => (h k).aemeasurable]
  refine lintegral_congr fun w => ?_
  rw [tg_tsum hg.meas w z, ENNReal.tsum_mul_left]

private lemma tg_qm (H : CitedInputs) {g : Vec3 → ℝ} (hg : IsNormal g) : Measurable (QplusENN g g) := by
  have h1 : QplusENN g g = fun z => ∑' k, ∫⁻ w, ENNReal.ofReal (g w) * gainT w (tgPart g k) z := funext (tg_qz H hg)
  rw [h1]
  exact Measurable.tsum fun k =>
    tg_weight_meas (T := fun w z => gainT w (tgPart g k) z) hg.meas.ennreal_ofReal (tg_part_joint hg.meas k)

/-- The integrals of the terms in the inequality of Young. -/
private noncomputable def tgI (g : Vec3 → ℝ) (t u : ℝ≥0∞) (k : ℕ) (z : Vec3) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (g w) * (t * gainT w (tgPart g k) z + u * gainT w (tgPart g k) z ^ 2)

private lemma tg_quad {T : Vec3 → Vec3 → ℝ≥0∞} (hT : Measurable fun x : Vec3 × Vec3 => T x.1 x.2) (t u : ℝ≥0∞) :
    Measurable fun x : Vec3 × Vec3 => t * T x.1 x.2 + u * T x.1 x.2 ^ 2 :=
  (hT.const_mul _).add ((hT.pow_const 2).const_mul _)

private lemma tgI_joint {g : Vec3 → ℝ} (hg : Measurable g) (t u : ℝ≥0∞) (k : ℕ) :
    Measurable fun x : Vec3 × Vec3 => t * gainT x.1 (tgPart g k) x.2 + u * gainT x.1 (tgPart g k) x.2 ^ 2 :=
  tg_quad (T := fun w z => gainT w (tgPart g k) z) (tg_part_joint hg k) t u

private lemma tgI_meas {g : Vec3 → ℝ} (hg : Measurable g) (t u : ℝ≥0∞) (k : ℕ) : Measurable (tgI g t u k) :=
  tg_weight_meas (T := fun w z => t * gainT w (tgPart g k) z + u * gainT w (tgPart g k) z ^ 2) hg.ennreal_ofReal
    (tgI_joint hg t u k)

private lemma tgI_int (H : CitedInputs) {g : Vec3 → ℝ} (hg : IsNormal g) {t : ℝ≥0∞} (u : ℝ≥0∞) (ht : t ≠ ⊤) (k : ℕ) :
    (∫⁻ z, tgI g t u k z) ≤ (∫⁻ v, ENNReal.ofReal (nu g v) * (t * ENNReal.ofReal (tgPart g k v))) +
      u * ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3)) := by
  have hgm := hg.meas
  unfold tgI
  rw [tg_tonelli (T := fun w z => t * gainT w (tgPart g k) z + u * gainT w (tgPart g k) z ^ 2) hgm.ennreal_ofReal
    (tgI_joint hgm t u k)]
  have h3 : ∀ w, ENNReal.ofReal (g w) * (∫⁻ z, (t * gainT w (tgPart g k) z + u * gainT w (tgPart g k) z ^ 2)) ≤
      ENNReal.ofReal (g w) * (∫⁻ v, ENNReal.ofReal ‖v - w‖ * (t * ENNReal.ofReal (tgPart g k v))) +
        ENNReal.ofReal (g w) * (u * ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3))) := by
    intro w
    have m1 := tg_part_z hgm k w
    rw [lintegral_add_left (m1.const_mul _),
      lintegral_const_mul _ m1, lintegral_const_mul _ (m1.pow_const 2), ← mul_add,
      tg_mass H (tgPart_meas hgm k) (tgPart_nonneg hg.nonneg k) w]
    refine mul_le_mul_right (add_le_add (le_of_eq ?_) (mul_le_mul_right (tg_sq hg k w) _)) _
    rw [← lintegral_const_mul' _ _ ht]
    refine lintegral_congr fun v => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), mul_left_comm]
  have h4 : Measurable fun v => t * ENNReal.ofReal (tgPart g k v) := (tgPart_meas hgm k).ennreal_ofReal.const_mul _
  have h5 : Measurable fun w => ENNReal.ofReal (g w) * (u * ENNReal.ofReal (14 * (2 : ℝ) ^ ((k : ℝ) / 3))) :=
    hgm.ennreal_ofReal.mul_const _
  refine (lintegral_mono h3).trans (le_of_eq ?_)
  rw [lintegral_add_right _ h5, tg_swap hg h4, lintegral_mul_const _ hgm.ennreal_ofReal, tg_unit hg, one_mul]

private noncomputable def tgt (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.log (tgS k / tgP k))

private noncomputable def tgu (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (tgS k)⁻¹

private lemma tgt_ne_top (k : ℕ) : tgt k ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The inequality at one point. -/
private lemma tg_at (H : CitedInputs) {g : Vec3 → ℝ} (hg : IsNormal g) {z : Vec3} (hz : QplusENN g g z ≠ ⊤) :
    ENNReal.ofReal (Qplus g g z * max (Real.log (Qplus g g z)) 0) ≤
      (∑' k, tgI g (tgt k) (tgu k) k z) + QplusENN g g z := by
  have hgm := hg.meas
  obtain ⟨b, hb⟩ : ∃ b, b = QplusENN g g z := ⟨_, rfl⟩
  have hbz : b ≠ ⊤ := by rw [hb]; exact hz
  obtain ⟨l, hl⟩ : ∃ l, l = ENNReal.ofReal (max (Real.log b.toReal) 0) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Qplus g g z := integral_nonneg fun w => integral_nonneg fun σ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))
  have hQb : ENNReal.ofReal (Qplus g g z) ≤ b := by rw [hb]; exact tg_qplus_le z
  have hQle : Qplus g g z ≤ b.toReal := (ENNReal.ofReal_le_iff_le_toReal hbz).mp hQb
  have h1 : ENNReal.ofReal (Qplus g g z * max (Real.log (Qplus g g z)) 0) ≤ b * l := by
    rw [ENNReal.ofReal_mul hQ0, hl]
    refine mul_le_mul' hQb (ENNReal.ofReal_le_ofReal ?_)
    rcases hQ0.eq_or_lt with h2 | h2
    · rw [← h2, Real.log_zero, max_self]; exact le_max_right _ _
    · exact max_le_max (Real.log_le_log h2 hQle) le_rfl
  have h2 : b * l = ∑' k, ∫⁻ w, ENNReal.ofReal (g w) * (gainT w (tgPart g k) z * l) := by
    rw [hb, tg_qz H hg z, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    have m1 : Measurable fun w => ENNReal.ofReal (g w) * gainT w (tgPart g k) z := hgm.ennreal_ofReal.mul (tg_part_w hgm k z)
    rw [← lintegral_mul_const _ m1]
    refine lintegral_congr fun w => ?_
    rw [mul_assoc]
  have h3 : ∀ k, (∫⁻ w, ENNReal.ofReal (g w) * (gainT w (tgPart g k) z * l)) ≤
      tgI g (tgt k) (tgu k) k z + ENNReal.ofReal (tgP k) * b := by
    intro k
    have h4 : (∫⁻ w, ENNReal.ofReal (g w) * (ENNReal.ofReal (tgP k) * b)) = ENNReal.ofReal (tgP k) * b := by
      rw [lintegral_mul_const _ hgm.ennreal_ofReal, tg_unit hg, one_mul]
    have h5 : Measurable fun w => ENNReal.ofReal (g w) *
        (tgt k * gainT w (tgPart g k) z + tgu k * gainT w (tgPart g k) z ^ 2) :=
      hgm.ennreal_ofReal.mul (tg_sec₂ (T := fun w z => tgt k * gainT w (tgPart g k) z + tgu k * gainT w (tgPart g k) z ^ 2)
        (tgI_joint hgm (tgt k) (tgu k) k) z)
    rw [tgI, ← h4, ← lintegral_add_left h5]
    refine lintegral_mono fun w => ?_
    rw [← mul_add, hl]
    exact mul_le_mul_right (tg_young_enn hbz (tgS_one_le k) (tgP_pos k) (tgP_le k)) _
  rw [← hb]
  calc _ ≤ b * l := h1
    _ ≤ ∑' k, (tgI g (tgt k) (tgu k) k z + ENNReal.ofReal (tgP k) * b) := by
        rw [h2]; exact ENNReal.tsum_le_tsum h3
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tgP_sum, one_mul]

/-- The first terms add up to a bit less than one half of the entropy. -/
private lemma tg_term {g : Vec3 → ℝ} (hg0 : ∀ v, 0 ≤ g v) {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc : c₀ = -Real.log (1 - tgR)) (v : Vec3) :
    ENNReal.ofReal (nu g v) * (∑' k, tgt k * ENNReal.ofReal (tgPart g k v)) ≤
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0)) +
        ENNReal.ofReal c₀ * (ENNReal.ofReal (nu g v) * ENNReal.ofReal (g v)) := by
  obtain ⟨k, hk, hsum⟩ := tg_sum g tgt v
  have hn := tb_nu_nonneg hg0 v
  have hL : 0 ≤ max (Real.log (g v)) 0 := le_max_right _ _
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h1 : 0 ≤ Real.log (tgS k / tgP k) :=
    Real.log_nonneg ((one_le_div (tgP_pos k)).mpr ((tgP_le k).trans (tgS_one_le k)))
  rw [hsum, hhalf, tgt, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul hn,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg hn (mul_nonneg (hg0 v) hL)))
      (mul_nonneg hc0 (mul_nonneg hn (hg0 v)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.log (tgS k / tgP k) ≤ 1 / 2 * max (Real.log (g v)) 0 + c₀ := by
    rw [tg_log, hc]
    linarith
  calc nu g v * (Real.log (tgS k / tgP k) * g v) ≤ nu g v * ((1 / 2 * max (Real.log (g v)) 0 + c₀) * g v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hg0 v)) hn
    _ = _ := by ring

theorem tg_gain (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v, ENNReal.ofReal (Qplus g g v * max (Real.log (Qplus g g v)) 0)) ≤
        (1 / 2 : ℝ≥0∞) * (∫⁻ v, ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0))) +
          ENNReal.ofReal (C * (1 + firstMoment g)) := by
  obtain ⟨K, hK, hKs⟩ := tg_geom
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = -Real.log (1 - tgR) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c₀ := by
    rw [hc₀, neg_nonneg]
    exact Real.log_nonpos (by linarith [tgR_lt]) (by linarith [tgR_pos])
  refine ⟨K + 2 * (c₀ + 1) + 1, by linarith, fun g hg => ?_⟩
  have hgm := hg.meas
  have hg0 := hg.nonneg
  have hm0 := firstMoment_nonneg hg0
  have hqm := tg_qm H hg
  have hqint := tg_qint H hg
  have hqfin : ∀ᵐ z, QplusENN g g z ≠ ⊤ := by
    filter_upwards [ae_lt_top hqm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqint)] with z hz using hz.ne
  have hnm : Measurable (nu g) := by
    have h3 : Measurable (Function.uncurry fun v w : Vec3 => ‖v - w‖ * g w) :=
      (measurable_fst.sub measurable_snd).norm.mul (hgm.comp measurable_snd)
    exact (h3.stronglyMeasurable.integral_prod_right).measurable
  have hE1 : Measurable fun v => ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0)) :=
    (hnm.mul (hgm.mul ((Real.measurable_log.comp hgm).max measurable_const))).ennreal_ofReal
  have hpm : ∀ k, Measurable fun v => ENNReal.ofReal (nu g v) * (tgt k * ENNReal.ofReal (tgPart g k v)) := fun k =>
    hnm.ennreal_ofReal.mul ((tgPart_meas hgm k).ennreal_ofReal.const_mul _)
  have s1 : (∫⁻ v, ENNReal.ofReal (Qplus g g v * max (Real.log (Qplus g g v)) 0)) ≤
      (∑' k, ∫⁻ z, tgI g (tgt k) (tgu k) k z) + ENNReal.ofReal (2 * firstMoment g) := by
    calc _ ≤ ∫⁻ z, ((∑' k, tgI g (tgt k) (tgu k) k z) + QplusENN g g z) :=
          lintegral_mono_ae (by filter_upwards [hqfin] with z hz using tg_at H hg hz)
      _ = (∑' k, ∫⁻ z, tgI g (tgt k) (tgu k) k z) + ∫⁻ z, QplusENN g g z := by
          rw [lintegral_add_right _ hqm, lintegral_tsum fun k => (tgI_meas hgm (tgt k) (tgu k) k).aemeasurable]
      _ ≤ _ := add_le_add le_rfl hqint
  have s2 : (∑' k, ∫⁻ z, tgI g (tgt k) (tgu k) k z) ≤
      (∫⁻ v, ENNReal.ofReal (nu g v) * (∑' k, tgt k * ENNReal.ofReal (tgPart g k v))) + ENNReal.ofReal K := by
    refine (ENNReal.tsum_le_tsum fun k => tgI_int H hg (tgu k) (tgt_ne_top k) k).trans ?_
    rw [ENNReal.tsum_add, ← lintegral_tsum fun k => (hpm k).aemeasurable]
    simp only [ENNReal.tsum_mul_left]
    exact add_le_add le_rfl hKs
  have s3 : (∫⁻ v, ENNReal.ofReal (nu g v) * (∑' k, tgt k * ENNReal.ofReal (tgPart g k v))) ≤
      (1 / 2 : ℝ≥0∞) * (∫⁻ v, ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0))) +
        ENNReal.ofReal c₀ * ENNReal.ofReal (2 * firstMoment g) := by
    refine (lintegral_mono (tg_term hg0 hc0 hc₀)).trans ?_
    rw [lintegral_add_left (hE1.const_mul _), lintegral_const_mul _ hE1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add le_rfl (mul_le_mul_right (tg_nug hg) _)
  refine s1.trans ((add_le_add (s2.trans (add_le_add s3 le_rfl)) le_rfl).trans ?_)
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  have h2m : 0 ≤ 2 * firstMoment g := by linarith
  rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add hK h2m, ← ENNReal.ofReal_add (mul_nonneg hc0 h2m) (add_nonneg hK h2m)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_nonneg hK hm0, mul_nonneg hc0 hm0]

/-! ### The statements -/

/-- Step 1, (7.4): the part where `g < 1`. -/
theorem spike_small :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v in {v | g v < 1}, ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|))) ≤ ENNReal.ofReal C * (1 + entProd g) :=
  ts_small

/-- Step 2, (7.6): `∫ ν_g g log⁺ g dv ≤ ∫ 𝗊 log⁺ 𝗊 dv + C (1 + 𝔇(g))` with the gain term `𝗊 = Q⁺(g, g)`. -/
theorem spike_entropy :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v, ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0))) ≤
        (∫⁻ v, ENNReal.ofReal (Qplus g g v * max (Real.log (Qplus g g v)) 0)) + ENNReal.ofReal C * (1 + entProd g) :=
  ts_entropy spike_small

/-- Step 4: `∫ 𝗊 log⁺ 𝗊 dv ≤ ½ ∫ ν_g g log⁺ g dv + C (1 + m₁)`. -/
theorem spike_gain (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v, ENNReal.ofReal (Qplus g g v * max (Real.log (Qplus g g v)) 0)) ≤
        (1 / 2 : ℝ≥0∞) * (∫⁻ v, ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0))) +
          ENNReal.ofReal (C * (1 + firstMoment g)) :=
  tg_gain H

/-- **Lemma 7.2.** `∫ ν_g g |log g| dv ≤ C (1 + 𝔇(g))` for all normal `g`, with an absolute constant `C`. -/
theorem dense_beams (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g →
      (∫⁻ v, ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|))) ≤ ENNReal.ofReal C * (1 + entProd g) := by
  obtain ⟨C₁, hC₁, h₁⟩ := spike_small
  obtain ⟨C₂, hC₂, h₂⟩ := spike_entropy
  obtain ⟨C₃, hC₃, h₃⟩ := spike_gain H
  obtain ⟨C₄, hC₄, h₄⟩ := firstMoment_le
  refine ⟨C₁ + 2 * (C₂ + C₃ + C₃ * C₄), by nlinarith, fun g hg => ?_⟩
  have hm0 := firstMoment_nonneg hg.nonneg
  have hgm := hg.meas
  have hn := tb_nu_nonneg hg.nonneg
  set E := ∫⁻ v, ENNReal.ofReal (nu g v * (g v * max (Real.log (g v)) 0)) with hE
  have hEfin : E ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ts_nu_log_int hg).lintegral_lt_top.ne (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hg.nonneg v)) (hn v)
  have h5 : (1 : ℝ≥0∞) ≤ 1 + entProd g := le_self_add
  have h6 : ENNReal.ofReal (C₃ * (1 + firstMoment g)) ≤ ENNReal.ofReal (C₃ + C₃ * C₄) * (1 + entProd g) := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one hm0, ENNReal.ofReal_one,
      ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.ofReal_mul (by linarith), add_mul, mul_add, mul_one, mul_assoc]
    exact add_le_add (le_mul_of_one_le_right zero_le h5) (mul_le_mul_right (h₄ g hg) _)
  set A := ENNReal.ofReal (C₂ + C₃ + C₃ * C₄) * (1 + entProd g) with hA
  have h7 : E ≤ A + 2⁻¹ * E := by
    calc E ≤ (∫⁻ v, ENNReal.ofReal (Qplus g g v * max (Real.log (Qplus g g v)) 0)) + ENNReal.ofReal C₂ * (1 + entProd g) :=
          h₂ g hg
      _ ≤ ((1 / 2 : ℝ≥0∞) * E + ENNReal.ofReal (C₃ + C₃ * C₄) * (1 + entProd g)) + ENNReal.ofReal C₂ * (1 + entProd g) :=
          add_le_add ((h₃ g hg).trans (add_le_add le_rfl h6)) le_rfl
      _ = _ := by
          rw [hA, one_div, add_assoc C₂, ENNReal.ofReal_add (p := C₂) (by linarith) (by positivity)]
          ring
  have h8 : E ≤ 2 * A := by
    have hh : 2⁻¹ * E ≠ ⊤ := ENNReal.mul_ne_top (by simp) hEfin
    have k1 : 2⁻¹ * E + 2⁻¹ * E = E := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    have k2 : 2⁻¹ * E ≤ A := by
      refine (ENNReal.add_le_add_iff_right hh).mp ?_
      rw [k1]; exact h7
    calc E = 2 * (2⁻¹ * E) := by rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ ≤ 2 * A := mul_le_mul_right k2 _
  have hSm : MeasurableSet {v | g v < 1} := measurableSet_lt hgm measurable_const
  have h9 : (∫⁻ v in {v | g v < 1}ᶜ, ENNReal.ofReal (nu g v * (g v * |Real.log (g v)|))) ≤ E := by
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral {v | g v < 1}ᶜ _)
    refine setLIntegral_congr_fun hSm.compl fun v hv => ?_
    have hv1 : 1 ≤ g v := not_lt.mp hv
    have hl := Real.log_nonneg hv1
    simp only [abs_of_nonneg hl, max_eq_left hl]
  rw [← lintegral_add_compl _ hSm]
  refine (add_le_add (h₁ g hg) (h9.trans h8)).trans (le_of_eq ?_)
  rw [hA, ← mul_assoc, ← add_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by linarith) (by positivity)]

end GasFollowsEuler

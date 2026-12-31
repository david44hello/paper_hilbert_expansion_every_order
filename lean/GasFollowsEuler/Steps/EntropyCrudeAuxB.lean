-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Pressure

public import GasFollowsEuler.Steps.EntropyCrudeAux

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the macroscopic part is bounded by the slope of the reference
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma pressureFn_state {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) :
    pressureFn τ (Real.log τ + 3 / 2 * Real.log θ) = θ / τ := by
  unfold pressureFn
  have h1 : 2 * (Real.log τ + 3 / 2 * Real.log θ) / 3 = Real.log τ * (2 / 3) + Real.log θ := by ring
  rw [h1, Real.exp_add, Real.exp_log hθ, ← Real.rpow_def_of_pos hτ, ← mul_assoc, ← Real.rpow_add hτ]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

lemma int3 {f g h : Vec3 → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) (a b : ℝ) :
    (∫ v, (f v - a * g v + b * h v)) = (∫ v, f v) - a * (∫ v, g v) + b * ∫ v, h v := by
  have h1 : Integrable (fun v => f v - a * g v) := hf.sub (hg.const_mul a)
  rw [integral_add h1 (hh.const_mul b), integral_sub hf (hg.const_mul a), integral_const_mul, integral_const_mul]

lemma abs_mul_log_le {t W : ℝ} (ht : 0 ≤ t) (hW : 1 ≤ W) (htW : t ≤ W) :
    |t * Real.log t| ≤ (6 + W ^ 2) * t ^ (5 / 6 : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  have hsplit : t = t ^ (1 / 6 : ℝ) * t ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  have h56 : 0 < t ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hpos _
  have key : |Real.log t * t ^ (1 / 6 : ℝ)| ≤ 6 + W ^ 2 := by
    rcases le_total t 1 with h1 | h1
    · have := Real.abs_log_mul_self_rpow_lt t (1 / 6) hpos h1 (by norm_num)
      have h6 : (1 : ℝ) / (1 / 6) = 6 := by norm_num
      rw [h6] at this
      nlinarith [sq_nonneg W]
    · have h2 : 0 ≤ Real.log t := Real.log_nonneg h1
      have h3 : Real.log t ≤ W := by linarith [Real.log_le_sub_one_of_pos hpos]
      have h4 : t ^ (1 / 6 : ℝ) ≤ W := by
        calc t ^ (1 / 6 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
          _ = t := Real.rpow_one t
          _ ≤ W := htW
      have h5 : 0 ≤ t ^ (1 / 6 : ℝ) := Real.rpow_nonneg ht _
      rw [abs_of_nonneg (by positivity)]
      nlinarith
  calc |t * Real.log t| = |Real.log t * t ^ (1 / 6 : ℝ)| * t ^ (5 / 6 : ℝ) := by
        conv_lhs => rw [hsplit, mul_right_comm, abs_mul, abs_of_pos h56, mul_comm (t ^ (1 / 6 : ℝ)), ← hsplit]
    _ ≤ _ := by gcongr

/-- `g log g` is small for large velocities. -/
lemma glog_ae {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    ∀ᵐ v, |g v * Real.log (g v)| ≤ (6 + W ^ 2) * W * ang v ^ (-(5 : ℝ)) := by
  filter_upwards [adm_ae (by linarith) hg] with v hv
  have hg0 := hg.nonneg v
  have hang1 : ang v ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
  have hgW : g v ≤ W := hv.trans (by nlinarith)
  have h1 : g v ^ (5 / 6 : ℝ) ≤ W * ang v ^ (-(5 : ℝ)) := by
    calc g v ^ (5 / 6 : ℝ) ≤ (W * ang v ^ (-p)) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow hg0 hv (by norm_num)
      _ = W ^ (5 / 6 : ℝ) * ang v ^ (-p * (5 / 6)) := by
          rw [Real.mul_rpow (by linarith) (ang_rpow_pos _ v).le, ← Real.rpow_mul (ang_pos v).le]
      _ ≤ W * ang v ^ (-(5 : ℝ)) := by
          apply mul_le_mul _ (ang_rpow_le (by linarith) v) (ang_rpow_pos _ v).le (by linarith)
          calc W ^ (5 / 6 : ℝ) ≤ W ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
            _ = W := Real.rpow_one W
  calc _ ≤ (6 + W ^ 2) * g v ^ (5 / 6 : ℝ) := abs_mul_log_le hg0 hW hgW
    _ ≤ (6 + W ^ 2) * (W * ang v ^ (-(5 : ℝ))) := by gcongr
    _ = _ := by ring

lemma glog_meas {g : Vec3 → ℝ} (hg : Measurable g) : Measurable fun v => g v * Real.log (g v) :=
  hg.mul (Real.measurable_log.comp hg)

lemma glog_int {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (fun v => g v * Real.log (g v)) ∧
      |∫ v, g v * Real.log (g v)| ≤ (6 + W ^ 2) * W * angInt 5 :=
  bnd_int (by norm_num) (glog_meas hg.meas) (glog_ae hp hW hg)

lemma v0_glog_int {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (fun v => v 0 * (g v * Real.log (g v))) ∧
      |∫ v, v 0 * (g v * Real.log (g v))| ≤ (6 + W ^ 2) * W * angInt 4 := by
  refine bnd_int (by norm_num) (v0_meas.mul (glog_meas hg.meas)) ?_
  filter_upwards [glog_ae hp hW hg] with v hv
  rw [abs_mul]
  calc |v 0| * |g v * Real.log (g v)| ≤ ang v * ((6 + W ^ 2) * W * ang v ^ (-(5 : ℝ))) :=
        mul_le_mul (abs_v0_le v) hv (abs_nonneg _) (ang_pos v).le
    _ = (6 + W ^ 2) * W * (ang v * ang v ^ (-(5 : ℝ))) := by ring
    _ = _ := by rw [ang_mul_rpow]; norm_num

lemma centered_int {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (U : Vec3) :
    Integrable (fun v => ‖v - U‖ ^ 2 * g v) := by
  refine (adm_moment hp hW hg (k := fun v => ‖v - U‖ ^ 2) (K := (1 + ‖U‖) ^ 2) (by positivity)
    (by fun_prop) fun v => ?_).1
  rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 := norm_sub_le v U
  have h2 := norm_le_ang v
  have h3 := one_le_ang v
  nlinarith [norm_nonneg U]

lemma smul_int {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (fun v => g v • v) := by
  have h := (adm_moment hp hW hg (k := fun v => ‖v‖) (K := 1) zero_le_one (by fun_prop)
    (fun v => by
      rw [abs_of_nonneg (norm_nonneg _), one_mul]
      exact (norm_le_ang v).trans (ang_le_ang_sq v))).1
  refine h.mono' (hg.meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg v), mul_comm]

/-- `3 ρ θ = ∫ |v - U|² g dv ≤ ∫ |v|² g dv`. -/
lemma temp_bounds {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : dens g ≠ 0) :
    (∫ v, ‖v - meanV g‖ ^ 2 * g v) = 3 * dens g * tempV g ∧ 0 ≤ dens g * tempV g ∧
      dens g * tempV g ≤ W * angInt (p - 2) := by
  have hE := adm_energy hp hW hg
  have hD := adm_int hp hW hg
  have h1 : (∫ v, ‖v - meanV g‖ ^ 2 * g v) = 3 * dens g * tempV g := by
    unfold tempV; field_simp
  have h2 : 0 ≤ ∫ v, ‖v - meanV g‖ ^ 2 * g v :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
  have h3 : (∫ v, ‖v - meanV g‖ ^ 2 * g v) = (∫ v, ‖v‖ ^ 2 * g v) - dens g * ‖meanV g‖ ^ 2 := by
    have hin : Integrable (fun v => inner ℝ (meanV g) (g v • v)) := (smul_int hp hW hg).const_inner _
    have h4 : (∫ v, inner ℝ (meanV g) (g v • v)) = dens g * ‖meanV g‖ ^ 2 := by
      rw [integral_inner (smul_int hp hW hg)]
      have : (∫ v, g v • v) = dens g • meanV g := by
        unfold meanV; rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
      rw [this, inner_smul_right, real_inner_self_eq_norm_sq]
    have h5 : ∀ v, ‖v - meanV g‖ ^ 2 * g v =
        (‖v‖ ^ 2 * g v - 2 * inner ℝ (meanV g) (g v • v)) + ‖meanV g‖ ^ 2 * g v := by
      intro v
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]; ring
    simp_rw [h5]
    rw [int3 hE.1 hin hD.1, h4]
    change _ + ‖meanV g‖ ^ 2 * dens g = _
    ring
  have h6 : 0 ≤ dens g * ‖meanV g‖ ^ 2 := mul_nonneg hD.2.1 (sq_nonneg _)
  refine ⟨h1, ?_, ?_⟩ <;> nlinarith [hE.2.2, hE.2.1]

lemma log_maxw {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (U v : Vec3) :
    Real.log (maxwellian ρ U θ v) = Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ) := by
  unfold maxwellian
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hρ.ne' (by positivity),
    Real.log_rpow (by positivity), Real.log_exp]
  ring

lemma tempV_pos {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : dens g ≠ 0) :
    0 < tempV g := by
  have hd0 : 0 < dens g := lt_of_le_of_ne (adm_int hp hW hg).2.1 (Ne.symm hd)
  have hi := centered_int hp hW hg (meanV g)
  have hn : 0 ≤ᵐ[volume] (fun v : Vec3 => ‖v - meanV g‖ ^ 2 * g v) :=
    Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
  unfold tempV
  refine mul_pos (inv_pos.mpr (mul_pos (by norm_num) hd0)) ?_
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  have hne : ∀ᵐ v : Vec3 ∂volume, v ≠ meanV g := by
    have hnull : (volume : Measure Vec3) {meanV g} = 0 := by simp
    apply ae_iff.mpr
    refine measure_mono_null ?_ hnull
    intro v hv
    exact not_not.mp hv
  have hgzero : g =ᵐ[volume] (fun _ : Vec3 => (0 : ℝ)) := by
    filter_upwards [hzero, hne] with v hv hvm
    change ‖v - meanV g‖ ^ 2 * g v = 0 at hv
    have hnorm : 0 < ‖v - meanV g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvm)
    exact (mul_eq_zero.mp hv).resolve_left (pow_pos hnorm 2).ne'
  apply hd
  simpa [dens] using integral_congr_ae hgzero

lemma int_rel_locMax {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : dens g ≠ 0) :
    (∫ v, relDensity (g v) (locMax g v)) = (∫ v, g v * Real.log (g v)) - dens g * Real.log (dens g)
      + 3 / 2 * dens g * Real.log (2 * Real.pi * tempV g) + 3 / 2 * dens g := by
  have hW0 : 0 ≤ W := by linarith
  have hθ := tempV_pos hp hW0 hg hd
  have hd0 : 0 < dens g := lt_of_le_of_ne (adm_int hp hW0 hg).2.1 (Ne.symm hd)
  have hMi : (∫ v, locMax g v) = dens g := integral_maxwellian hθ _
  have hMint : Integrable (locMax g) := by
    by_contra h
    rw [integral_undef h] at hMi
    exact hd hMi.symm
  have hpt : ∀ v, relDensity (g v) (locMax g v) =
      ((g v * Real.log (g v) - (Real.log (dens g) - 3 / 2 * Real.log (2 * Real.pi * tempV g) + 1) * g v)
        + (2 * tempV g)⁻¹ * (‖v - meanV g‖ ^ 2 * g v)) + locMax g v := by
    intro v
    have hM : 0 < locMax g v := maxwellian_pos hd0 hθ _ v
    rw [relDensity_eq (hg.nonneg v) hM]
    have : Real.log (locMax g v) = _ := log_maxw hd0 hθ (meanV g) v
    rw [this]; ring
  have hi1 := (glog_int hp hW hg).1
  have hi2 := (adm_int hp hW0 hg).1
  have hi3 := centered_int hp hW0 hg (meanV g)
  simp_rw [hpt]
  have hi4 : Integrable (fun v => g v * Real.log (g v)
      - (Real.log (dens g) - 3 / 2 * Real.log (2 * Real.pi * tempV g) + 1) * g v
      + (2 * tempV g)⁻¹ * (‖v - meanV g‖ ^ 2 * g v)) := (hi1.sub (hi2.const_mul _)).add (hi3.const_mul _)
  rw [integral_add hi4 hMint, int3 hi1 hi2 hi3, (temp_bounds hp hW0 hg hd).1, hMi]
  change _ - _ * dens g + _ + _ = _
  field_simp
  ring

lemma macroP_eq {p W τb sb : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hτb : 0 < τb) {g : Vec3 → ℝ} (hg : VelAdm p W g)
    (hd : dens g ≠ 0) :
    macroP τb sb g = dens g * (dens g * tempV g) - pressureFn τb sb * dens g
      + 5 / 3 * (pressureFn τb sb / τb) - 5 / 3 * pressureFn τb sb * dens g
      + 2 / 3 * pressureFn τb sb * (dens g * sb + (∫ v, g v * Real.log (g v))
          + 3 / 2 * (1 + Real.log (2 * Real.pi)) * dens g) := by
  have hW0 : 0 ≤ W := by linarith
  have hθ := tempV_pos hp hW0 hg hd
  have hd0 : 0 < dens g := lt_of_le_of_ne (adm_int hp hW0 hg).2.1 (Ne.symm hd)
  have h1 : pressureFn (dens g)⁻¹ (gasEnt g) = dens g * tempV g := by
    have : gasEnt g = Real.log (dens g)⁻¹ + 3 / 2 * Real.log (tempV g) := by
      unfold gasEnt; rw [Real.log_inv]
    rw [this, pressureFn_state (inv_pos.mpr hd0) hθ]; field_simp
  have h2 : Real.log (2 * Real.pi * tempV g) = Real.log (2 * Real.pi) + Real.log (tempV g) :=
    Real.log_mul (by positivity) hθ.ne'
  unfold macroP
  simp only [hd, ite_false]
  rw [int_rel_locMax hp hW hg hd, relPressure, h1, h2]
  unfold gasEnt
  field_simp
  ring

lemma macroP_bound {m B p W : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ (τ θ : ℝ) (g : Vec3 → ℝ), m ≤ τ → τ ≤ B → m ≤ θ → θ ≤ B → VelAdm p W g →
      0 ≤ macroP τ (Real.log τ + 3 / 2 * Real.log θ) g ∧ macroP τ (Real.log τ + 3 / 2 * Real.log θ) g ≤ K := by
  have hB0 : 0 < B := by linarith
  have hW0 : 0 ≤ W := by linarith
  set D : ℝ := W * angInt (p - 2) with hD
  have hD0 : 0 ≤ D := mul_nonneg hW0 (angInt_nonneg _)
  set L : ℝ := |Real.log m| + |Real.log B| with hL
  set G : ℝ := (6 + W ^ 2) * W * angInt 5 with hG
  have hG0 : 0 ≤ G := by have := angInt_nonneg 5; positivity
  set lp : ℝ := |Real.log (2 * Real.pi)| with hlp
  refine ⟨D * D + 5 / 3 * (B / m / m) + 2 / 3 * (B / m) * (D * (5 / 2 * L) + G + 3 / 2 * (1 + lp) * D) + 1, ?_,
    fun τ θ g h1 h2 h3 h4 hg => ?_⟩
  · have : 0 ≤ D * D + 5 / 3 * (B / m / m) + 2 / 3 * (B / m) * (D * (5 / 2 * L) + G + 3 / 2 * (1 + lp) * D) := by
      positivity
    linarith
  have hτ : 0 < τ := hm.trans_le h1
  have hθ : 0 < θ := hm.trans_le h3
  refine ⟨macroP_nonneg hp hτ hg, ?_⟩
  have hP : pressureFn τ (Real.log τ + 3 / 2 * Real.log θ) = θ / τ := pressureFn_state hτ hθ
  have hP0 : 0 < θ / τ := div_pos hθ hτ
  have hP1 : θ / τ ≤ B / m := by gcongr
  have hP2 : θ / τ / τ ≤ B / m / m := by gcongr
  have hBm : 0 < B / m := by positivity
  by_cases hd : dens g = 0
  · unfold macroP
    simp only [hd, ite_true]
    rw [hP]
    have : 0 ≤ D * D + 2 / 3 * (B / m) * (D * (5 / 2 * L) + G + 3 / 2 * (1 + lp) * D) := by positivity
    linarith
  · rw [macroP_eq hp hW hτ hg hd, hP]
    obtain ⟨-, hd0, hdD⟩ := adm_int hp hW0 hg
    obtain ⟨-, ht0, htD⟩ := temp_bounds hp hW0 hg hd
    have hs : Real.log τ + 3 / 2 * Real.log θ ≤ 5 / 2 * L := by
      have ha := (le_abs_self _).trans (abs_log_le_of_mem hm h1 h2)
      have hb := (le_abs_self _).trans (abs_log_le_of_mem hm h3 h4)
      linarith
    have hg1 := (le_abs_self _).trans (glog_int hp hW hg).2
    have hL0 : 0 ≤ L := by positivity
    have hlp0 : 0 ≤ lp := abs_nonneg _
    have hlp1 : Real.log (2 * Real.pi) ≤ lp := le_abs_self _
    have e1 : dens g * (dens g * tempV g) ≤ D * D := mul_le_mul hdD htD ht0 hD0
    have e2 : dens g * (Real.log τ + 3 / 2 * Real.log θ) ≤ D * (5 / 2 * L) :=
      (mul_le_mul_of_nonneg_left hs hd0).trans (mul_le_mul_of_nonneg_right hdD (by positivity))
    have e3 : 3 / 2 * (1 + Real.log (2 * Real.pi)) * dens g ≤ 3 / 2 * (1 + lp) * D := by
      calc 3 / 2 * (1 + Real.log (2 * Real.pi)) * dens g ≤ 3 / 2 * (1 + lp) * dens g := by gcongr
        _ ≤ _ := by gcongr
    have e4 : 2 / 3 * (θ / τ) * (dens g * (Real.log τ + 3 / 2 * Real.log θ) + (∫ v, g v * Real.log (g v))
          + 3 / 2 * (1 + Real.log (2 * Real.pi)) * dens g) ≤
        2 / 3 * (B / m) * (D * (5 / 2 * L) + G + 3 / 2 * (1 + lp) * D) := by
      calc _ ≤ 2 / 3 * (θ / τ) * (D * (5 / 2 * L) + G + 3 / 2 * (1 + lp) * D) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
    have e5 : 0 ≤ θ / τ * dens g := mul_nonneg hP0.le hd0
    nlinarith

lemma dens_stress_bound {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    |dens g * stress g| ≤ 2 * (W * angInt (p - 2)) ^ 2 := by
  set D : ℝ := W * angInt (p - 2) with hD
  obtain ⟨hgi, hd0, hdD⟩ := adm_int hp hW hg
  have hD0 : 0 ≤ D := hd0.trans hdD
  by_cases hd : dens g = 0
  · rw [hd, zero_mul, abs_zero]; positivity
  obtain ⟨-, ht0, htD⟩ := temp_bounds hp hW hg hd
  have hf := (adm_flux hp hW hg).1
  have hs := adm_moment hp hW hg (k := fun v => v 0 ^ 2) (K := 1) zero_le_one (by fun_prop)
    (fun v => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_v0_le v) 2)
  have h1 : (∫ v, (v 0 - velU g) ^ 2 * g v) = (∫ v, v 0 ^ 2 * g v) - massFlux g ^ 2 / dens g := by
    have h2 : ∀ v : Vec3, (v 0 - velU g) ^ 2 * g v =
        (v 0 ^ 2 * g v - 2 * velU g * (v 0 * g v)) + velU g ^ 2 * g v := fun v => by ring
    simp_rw [h2]
    rw [int3 hs.1 hf hgi]
    change _ - 2 * velU g * massFlux g + velU g ^ 2 * dens g = _
    unfold velU
    field_simp
    ring
  have h3 : 0 ≤ ∫ v, (v 0 - velU g) ^ 2 * g v :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
  have h4 : 0 ≤ massFlux g ^ 2 / dens g := by positivity
  have h5 : (∫ v, v 0 ^ 2 * g v) ≤ D := by
    have := (le_abs_self _).trans hs.2
    rwa [one_mul] at this
  have h6 : |stress g| ≤ 2 * D := by
    unfold stress
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg hd0]
  calc dens g * |stress g| ≤ D * (2 * D) := mul_le_mul hdD h6 (abs_nonneg _) hD0
    _ = _ := by ring

lemma dens_entFlux_bound {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    |dens g * entFlux g| ≤ W * angInt (p - 2) * ((6 + W ^ 2) * W * angInt 4 + (6 + W ^ 2) * W * angInt 5) := by
  have hW0 : 0 ≤ W := by linarith
  set D : ℝ := W * angInt (p - 2) with hD
  obtain ⟨hgi, hd0, hdD⟩ := adm_int hp hW0 hg
  have hD0 : 0 ≤ D := hd0.trans hdD
  have h4 := v0_glog_int hp hW hg
  have h5 := glog_int hp hW hg
  have hb4 : 0 ≤ (6 + W ^ 2) * W * angInt 4 := (abs_nonneg _).trans h4.2
  have hb5 : 0 ≤ (6 + W ^ 2) * W * angInt 5 := (abs_nonneg _).trans h5.2
  by_cases hd : dens g = 0
  · rw [hd, zero_mul, abs_zero]; positivity
  have h1 : dens g * entFlux g = dens g * (∫ v, v 0 * (g v * Real.log (g v)))
      - massFlux g * ∫ v, g v * Real.log (g v) := by
    unfold entFlux
    simp_rw [sub_mul]
    rw [integral_sub h4.1 (h5.1.const_mul _), integral_const_mul]
    unfold velU
    field_simp
  rw [h1]
  calc _ ≤ |dens g * (∫ v, v 0 * (g v * Real.log (g v)))| + |massFlux g * ∫ v, g v * Real.log (g v)| :=
        abs_sub _ _
    _ ≤ D * ((6 + W ^ 2) * W * angInt 4) + D * ((6 + W ^ 2) * W * angInt 5) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hd0]
        exact add_le_add (mul_le_mul hdD h4.2 (abs_nonneg _) hD0)
          (mul_le_mul (adm_flux hp hW0 hg).2 h5.2 (abs_nonneg _) hD0)
    _ = _ := by ring

/-- The macroscopic part of the balance is at most a multiple of the slope. -/
lemma balance_bound {c : RefConst} (hc : c.Good) {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), IsRef c t₀ T F A r → ∀ t ∈ Icc t₀ T, ∀ y,
      ∀ g : Vec3 → ℝ, VelAdm p W g → |balance F t y g| ≤ K * A t y ∧
        0 ≤ macroP (F.τ t y) (F.ent t y) g ∧ macroP (F.τ t y) (F.ent t y) g ≤ K := by
  have hW0 : 0 ≤ W := by linarith
  have hC : 1 ≤ c.C := hc.one_le_C
  have hB : 1 ≤ c.B := hc.one_le_B
  obtain ⟨K₁, hK₁, h₁⟩ := macroP_bound hc.m_pos hc.one_le_B hp hW
  set D : ℝ := W * angInt (p - 2) with hD
  have hD0 : 0 ≤ D := mul_nonneg hW0 (angInt_nonneg _)
  set G : ℝ := D * ((6 + W ^ 2) * W * angInt 4 + (6 + W ^ 2) * W * angInt 5) with hG
  have hG0 : 0 ≤ G := by have := angInt_nonneg 4; have := angInt_nonneg 5; positivity
  have hrest : 0 ≤ 2 * D ^ 2 + G + (D + D * c.B) := by positivity
  refine ⟨c.C * (K₁ + 2 * D ^ 2 + G + (D + D * c.B)), by nlinarith, ?_⟩
  intro t₀ T F A r hF t ht y g hg
  obtain ⟨hP0, hP1⟩ := h₁ (F.τ t y) (F.θ t y) g (hF.box_τ t ht y).1 (hF.box_τ t ht y).2
    (hF.box_θ t ht y).1 (hF.box_θ t ht y).2 hg
  change 0 ≤ macroP (F.τ t y) (F.ent t y) g at hP0
  change macroP (F.τ t y) (F.ent t y) g ≤ K₁ at hP1
  have hA := hF.A_nonneg t ht y
  have hsl := hF.slopes t ht y
  have ha : |F.a t y| ≤ c.C * A t y := by
    linarith [abs_nonneg (deriv (F.τ t) y), abs_nonneg (F.b t y)]
  have hb : |F.b t y| ≤ c.C * A t y := by
    linarith [abs_nonneg (deriv (F.τ t) y), abs_nonneg (F.a t y)]
  have hr := hF.r₀_le t ht y
  have hCA : 0 ≤ c.C * A t y := by positivity
  refine ⟨?_, hP0, hP1.trans (by nlinarith)⟩
  have e1 : |F.a t y * macroP (F.τ t y) (F.ent t y) g| ≤ c.C * A t y * K₁ := by
    rw [abs_mul, abs_of_nonneg hP0]
    exact mul_le_mul ha hP1 hP0 hCA
  have e2 : |dens g * F.a t y * stress g| ≤ c.C * A t y * (2 * D ^ 2) := by
    rw [show dens g * F.a t y * stress g = F.a t y * (dens g * stress g) by ring, abs_mul]
    exact mul_le_mul ha (dens_stress_bound hp hW0 hg) (abs_nonneg _) hCA
  have e3 : |dens g * F.b t y * entFlux g| ≤ c.C * A t y * G := by
    rw [show dens g * F.b t y * entFlux g = F.b t y * (dens g * entFlux g) by ring, abs_mul]
    exact mul_le_mul hb (dens_entFlux_bound hp hW hg) (abs_nonneg _) hCA
  have e4 : |(massFlux g - dens g * F.u t y) * F.r₀ t y| ≤ c.C * A t y * (D + D * c.B) := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul hr ?_ (abs_nonneg _) hCA
    obtain ⟨-, hd0, hdD⟩ := adm_int hp hW0 hg
    calc |massFlux g - dens g * F.u t y| ≤ |massFlux g| + |dens g * F.u t y| := abs_sub _ _
      _ ≤ D + D * c.B := by
          rw [abs_mul, abs_of_nonneg hd0]
          exact add_le_add (adm_flux hp hW0 hg).2 (mul_le_mul hdD (hF.box_u t ht y) (abs_nonneg _) hD0)
  unfold balance
  have e : ∀ a b c d : ℝ, |-a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, neg_abs_le b, neg_abs_le c, neg_abs_le d,
      le_abs_self a, le_abs_self b, le_abs_self c, le_abs_self d]
  refine (e _ _ _ _).trans ?_
  calc _ ≤ c.C * A t y * K₁ + c.C * A t y * (2 * D ^ 2) + c.C * A t y * G + c.C * A t y * (D + D * c.B) := by
        gcongr
    _ = _ := by ring

end EntAux

end GasFollowsEuler

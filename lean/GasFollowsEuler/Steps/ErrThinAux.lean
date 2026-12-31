-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrLinearAux

@[expose] public section

/-!
# Auxiliary lemmas for the errors at small density

All moments of `g` that occur are at most `C ρ^{1/2}` or at most `C`, where `ρ` is the density of `g`.
-/

namespace GasFollowsEuler.ErrAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The relative entropy at small density -/

lemma relDensity_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : b / 2 - a ≤ relDensity a b := by
  have h := relDensity_nonneg ha (by positivity : 0 < b / 2)
  unfold relDensity at *
  rcases eq_or_lt_of_le ha with rfl | hap
  · simp; linarith
  · rw [Real.log_div hap.ne' hb.ne']
    rw [Real.log_div hap.ne' (by positivity), Real.log_div hb.ne' (by norm_num)] at h
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h3 := mul_le_mul_of_nonneg_left h2 ha
    linarith

lemma velEnt_lower {g M : Vec3 → ℝ} (hg : Integrable g) (hg0 : ∀ v, 0 ≤ g v) (hM : Integrable M) (hM0 : ∀ v, 0 < M v)
    (hi : Integrable fun v => relDensity (g v) (M v)) : dens M / 2 - dens g ≤ velEnt g M := by
  have h1 : (∫ v, (M v / 2 - g v)) ≤ velEnt g M :=
    integral_mono ((hM.div_const 2).sub hg) hi fun v => relDensity_lower (hg0 v) (hM0 v)
  rwa [integral_sub (hM.div_const 2) hg, integral_div] at h1

/-! ### Moments at small density -/

/-- The first moments are at most `C ρ^{1/2}`. -/
lemma thin_moment {p : ℝ} (hp : 6 < p) {W : ℝ} (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g →
      Integrable g ∧ Integrable (fun v => ang v * g v) ∧ Integrable (fun v => ang v ^ 2 * g v) ∧ 0 ≤ dens g ∧
        (∫ v, ang v * g v) ≤ C * √(dens g) ∧ (∫ v, ang v ^ 2 * g v) ≤ C := by
  obtain ⟨C0, hC0, H0⟩ := adm_moment_unif (p := p) (k := 0) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  obtain ⟨C1, hC1, H1⟩ := adm_moment_unif (p := p) (k := 2) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  refine ⟨C1, hC1, fun g hg => ?_⟩
  obtain ⟨i0, -⟩ := H0 g hg
  obtain ⟨i2, b2⟩ := H1 g hg
  simp only [Real.rpow_zero, one_mul] at i0
  simp only [ang_rpow_two] at i2 b2
  obtain ⟨i3, b3⟩ := holder_interp hg.nonneg (fun v => mul_nonneg (sq_nonneg (ang v)) (hg.nonneg v)) i0 i2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : ∀ v, g v ^ (1 / 2 : ℝ) * (ang v ^ 2 * g v) ^ (1 / 2 : ℝ) = ang v * g v := fun v => by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ang_pos v).le]
    have := Real.mul_self_sqrt (hg.nonneg v)
    calc √(g v) * (ang v * √(g v)) = ang v * (√(g v) * √(g v)) := by ring
      _ = _ := by rw [this]
  simp only [heq] at i3 b3
  have n2 : 0 ≤ ∫ v, ang v ^ 2 * g v := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
  refine ⟨i0, i3, i2, integral_nonneg hg.nonneg, b3.trans ?_, b2⟩
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc √(∫ v, ang v ^ 2 * g v) ≤ √(C1 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = C1 := Real.sqrt_sq (by linarith)

/-- The integral of `|v - U|² g`, where `ρ |U| ≤ C ρ^{1/2}`. -/
lemma centered_second {g : Vec3 → ℝ} {C : ℝ} (hC : 1 ≤ C) (hgm : Measurable g) (hg0 : ∀ v, 0 ≤ g v) (i0 : Integrable g)
    (i2 : Integrable fun v => ang v ^ 2 * g v) (b2 : (∫ v, ang v ^ 2 * g v) ≤ C) (hρ : 0 < dens g) {U : Vec3}
    (hU : dens g * ‖U‖ ≤ C * √(dens g)) :
    Integrable (fun v => ‖v - U‖ ^ 2 * g v) ∧ (∫ v, ‖v - U‖ ^ 2 * g v) ≤ 4 * C ^ 2 := by
  have hpt : ∀ v, ‖v - U‖ ^ 2 * g v ≤ 2 * (ang v ^ 2 * g v) + 2 * ‖U‖ ^ 2 * g v := fun v => by
    have h1 : ‖v - U‖ ^ 2 ≤ 2 * ang v ^ 2 + 2 * ‖U‖ ^ 2 := by
      have h2 := norm_sub_le v U
      have h3 := ang_sq v
      nlinarith [norm_nonneg v, norm_nonneg U, norm_nonneg (v - U), sq_nonneg (‖v‖ - ‖U‖)]
    have := mul_le_mul_of_nonneg_right h1 (hg0 v)
    linarith
  have i3 := (i2.const_mul 2).add (i0.const_mul (2 * ‖U‖ ^ 2))
  have hi : Integrable (fun v => ‖v - U‖ ^ 2 * g v) := by
    refine i3.mono' ((by fun_prop : Measurable fun v : Vec3 => ‖v - U‖ ^ 2).mul hgm).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg0 v))]
    exact hpt v
  refine ⟨hi, (integral_mono hi i3 hpt).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i2.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul]
  have hd : (∫ v, g v) = dens g := rfl
  rw [hd]
  have h5 : ‖U‖ ^ 2 * dens g ≤ C ^ 2 := by
    have h6 : (dens g * ‖U‖) ^ 2 ≤ (C * √(dens g)) ^ 2 := by
      have : 0 ≤ dens g * ‖U‖ := by positivity
      gcongr
    rw [mul_pow, mul_pow, Real.sq_sqrt hρ.le] at h6
    have h7 : dens g * (‖U‖ ^ 2 * dens g) ≤ dens g * C ^ 2 := by linarith
    exact le_of_mul_le_mul_left h7 hρ
  nlinarith

/-- The mean velocity and the temperature at small density. -/
lemma thin_means {p : ℝ} (hp : 6 < p) {W : ℝ} (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → 0 < dens g →
      0 < tempV g ∧ dens g * tempV g ≤ C ∧ |massFlux g| ≤ C * √(dens g) ∧ (∫ v, (v 0 - velU g) ^ 2 * g v) ≤ C := by
  obtain ⟨C, hC, H⟩ := thin_moment hp hW
  refine ⟨4 * C ^ 2, by nlinarith, fun g hg hρ => ?_⟩
  obtain ⟨i0, i1, i2, -, b1, b2⟩ := H g hg
  have hs := Real.sqrt_nonneg (dens g)
  have hCC : C ≤ 4 * C ^ 2 := by nlinarith
  -- the mean velocity
  have hU : dens g * ‖meanV g‖ ≤ C * √(dens g) := by
    unfold meanV
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
    refine le_trans ?_ b1
    refine norm_integral_le_of_norm_le i1 (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hg.nonneg v), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_ang v) (hg.nonneg v)
  obtain ⟨i3, b3⟩ := centered_second hC hg.meas hg.nonneg i0 i2 b2 hρ hU
  have hF : |massFlux g| ≤ C * √(dens g) := by
    refine le_trans ?_ b1
    unfold massFlux
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le i1 (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hg.nonneg v)]
    exact mul_le_mul_of_nonneg_right (abs_coord_le v 0) (hg.nonneg v)
  have hpos : 0 < ∫ v, ‖v - meanV g‖ ^ 2 * g v := by
    have hnn : 0 ≤ fun v => ‖v - meanV g‖ ^ 2 * g v := fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)
    refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg hnn i3).mp h0.symm
    have h2 : g =ᵐ[volume] 0 := by
      have h3 : ∀ᵐ v : Vec3, v ≠ meanV g := by
        rw [ae_iff]; simp
      filter_upwards [h1, h3] with v hv hv'
      have h4 : ‖v - meanV g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv'))
      exact (mul_eq_zero.mp hv).resolve_left h4
    have h5 : dens g = 0 := by unfold dens; rw [integral_congr_ae h2]; simp
    exact hρ.ne' h5
  refine ⟨by unfold tempV; positivity, ?_, hF.trans (by gcongr), ?_⟩
  · unfold tempV
    have : dens g * ((3 * dens g)⁻¹ * ∫ v, ‖v - meanV g‖ ^ 2 * g v) = (∫ v, ‖v - meanV g‖ ^ 2 * g v) / 3 := by field_simp
    rw [this]; linarith
  · -- the coordinate in the direction of the axis
    have hU2 : dens g * ‖velU g • e1‖ ≤ C * √(dens g) := by
      rw [norm_smul, show ‖e1‖ = 1 from stdBasis_norm 0, mul_one, velU, Real.norm_eq_abs, abs_div, abs_of_pos hρ]
      field_simp
      exact hF
    obtain ⟨i4, b4⟩ := centered_second hC hg.meas hg.nonneg i0 i2 b2 hρ hU2
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)) i4
      (Eventually.of_forall fun v => ?_)) b4
    refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg v)
    have h1 := PiLp.norm_apply_le (v - velU g • e1) 0
    have h2 : (v - velU g • e1) 0 = v 0 - velU g := by simp [e1, stdBasis_apply]
    rw [h2, Real.norm_eq_abs] at h1
    rw [← sq_abs (v 0 - velU g)]
    gcongr

/-! ### The entropy flux -/

lemma abs_mul_log_le {a : ℝ} (ha : 0 ≤ a) : |a * Real.log a| ≤ 4 * a ^ (3 / 4 : ℝ) + a ^ 2 := by
  rcases eq_or_lt_of_le ha with rfl | hap
  · simp
  · have h1 : 0 ≤ a ^ (3 / 4 : ℝ) := by positivity
    rw [abs_mul, abs_of_pos hap]
    rcases le_total 1 a with h | h
    · rw [abs_of_nonneg (Real.log_nonneg h)]
      have := Real.log_le_sub_one_of_pos hap
      nlinarith
    · rw [abs_of_nonpos (Real.log_nonpos ha h)]
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hap (-(1 / 4) : ℝ))
      rw [Real.log_rpow hap] at h2
      have h3 : -Real.log a ≤ 4 * a ^ (-(1 / 4) : ℝ) := by linarith
      have h4 : a * a ^ (-(1 / 4) : ℝ) = a ^ (3 / 4 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one a]
        rw [← Real.rpow_add hap]; norm_num
      calc a * -Real.log a ≤ a * (4 * a ^ (-(1 / 4) : ℝ)) := by gcongr
        _ = 4 * a ^ (3 / 4 : ℝ) := by rw [← h4]; ring
        _ ≤ _ := by linarith [sq_nonneg a]

lemma log_moment {p : ℝ} (hp : 6 < p) {W : ℝ} (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g →
      Integrable (fun v => ang v * |g v * Real.log (g v)|) ∧ (∫ v, ang v * |g v * Real.log (g v)|) ≤ C := by
  have hW0 : 0 ≤ W := by linarith
  have hint : Integrable (fun v : Vec3 => (5 * W ^ 2) * ang v ^ (-(3 * p / 4 - 1))) :=
    (integrable_ang_rpow_neg (by linarith : 3 < 3 * p / 4 - 1)).const_mul _
  refine ⟨max 1 (∫ v : Vec3, (5 * W ^ 2) * ang v ^ (-(3 * p / 4 - 1))), le_max_left _ _, fun g hg => ?_⟩
  have hle : ∀ᵐ v : Vec3, ang v * |g v * Real.log (g v)| ≤ (5 * W ^ 2) * ang v ^ (-(3 * p / 4 - 1)) := by
    filter_upwards [adm_ae hW0 hg] with v hv
    have ha := ang_pos v
    have h1 := abs_mul_log_le (hg.nonneg v)
    have h2 : g v ^ (3 / 4 : ℝ) ≤ W ^ 2 * ang v ^ (-(3 * p / 4)) := by
      calc g v ^ (3 / 4 : ℝ) ≤ (W * ang v ^ (-p)) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (hg.nonneg v) hv (by norm_num)
        _ = W ^ (3 / 4 : ℝ) * ang v ^ (-(3 * p / 4)) := by
          rw [Real.mul_rpow hW0 (ang_rpow_pos v _).le, ← Real.rpow_mul ha.le]; congr 2; ring
        _ ≤ W ^ (2 : ℝ) * ang v ^ (-(3 * p / 4)) := by
          have := (ang_rpow_pos v (-(3 * p / 4))).le
          gcongr
          norm_num
        _ = _ := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : g v ^ 2 ≤ W ^ 2 * ang v ^ (-(3 * p / 4)) := by
      calc g v ^ 2 ≤ (W * ang v ^ (-p)) ^ 2 := by have := hg.nonneg v; gcongr
        _ = W ^ 2 * ang v ^ (-(2 * p)) := by
          rw [mul_pow, ← Real.rpow_natCast (ang v ^ (-p)), ← Real.rpow_mul ha.le]; congr 2; push_cast; ring
        _ ≤ _ := by gcongr W ^ 2 * ?_; exact ang_rpow_mono v (by linarith)
    calc ang v * |g v * Real.log (g v)| ≤ ang v * (5 * W ^ 2 * ang v ^ (-(3 * p / 4))) := by gcongr; linarith
      _ = 5 * W ^ 2 * (ang v ^ (1 : ℝ) * ang v ^ (-(3 * p / 4))) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add ha]; congr 2; ring
  have hi : Integrable (fun v => ang v * |g v * Real.log (g v)|) := by
    refine hint.mono' (measurable_ang.mul (continuous_abs.measurable.comp
      (hg.meas.mul (Real.measurable_log.comp hg.meas)))).aestronglyMeasurable ?_
    filter_upwards [hle] with v hv
    rwa [Real.norm_of_nonneg (mul_nonneg (ang_pos v).le (abs_nonneg _))]
  exact ⟨hi, (integral_mono_ae hi hint hle).trans (le_max_right _ _)⟩

/-- `ρ |∫ (v₁ - u) g log g dv| ≤ C ρ^{1/2}` for `ρ ≤ 1`. -/
lemma thin_entFlux {p : ℝ} (hp : 6 < p) {W : ℝ} (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → 0 < dens g → dens g ≤ 1 → dens g * |entFlux g| ≤ C * √(dens g) := by
  obtain ⟨C1, hC1, H1⟩ := thin_means hp hW
  obtain ⟨C2, hC2, H2⟩ := log_moment hp hW
  refine ⟨(1 + C1) * C2, by nlinarith, fun g hg hρ hρ1 => ?_⟩
  obtain ⟨-, -, hF, -⟩ := H1 g hg hρ
  obtain ⟨i2, b2⟩ := H2 g hg
  have hs := Real.sqrt_nonneg (dens g)
  have h1 : |entFlux g| ≤ (1 + |velU g|) * C2 := by
    unfold entFlux
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i2.const_mul (1 + |velU g|)) (Eventually.of_forall fun v => ?_)).trans ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have a1 := abs_sub (v 0) (velU g)
      have a2 := abs_coord_le v 0
      have a3 := le_mul_of_one_le_right (abs_nonneg (velU g)) (one_le_ang v)
      linarith
    · rw [integral_const_mul]; gcongr
  have h2 : dens g * |velU g| = |massFlux g| := by
    rw [velU, abs_div, abs_of_pos hρ]; field_simp
  have h3 : dens g ≤ √(dens g) := by
    calc dens g = √(dens g) * √(dens g) := (Real.mul_self_sqrt hρ.le).symm
      _ ≤ √(dens g) * 1 := by gcongr; exact Real.sqrt_le_one.mpr hρ1
      _ = _ := mul_one _
  calc dens g * |entFlux g| ≤ dens g * ((1 + |velU g|) * C2) := by gcongr
    _ = (dens g + |massFlux g|) * C2 := by rw [← h2]; ring
    _ ≤ (√(dens g) + C1 * √(dens g)) * C2 := by gcongr
    _ = _ := by ring

/-! ### The collision term -/

/-- `∫ Q(g, g) φ dv = ½ ∫ |v - w| g g_* Δφ`, and its bound. -/
lemma collision_bound {p W L Rc m : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hL : 0 ≤ L) (hR : 1 ≤ Rc) (hm0 : 0 ≤ m) (hm : m ≤ 6)
    {g φ : Vec3 → ℝ} (hg : VelAdm p W g) (hφm : Measurable φ) (hφ : ∀ v, |φ v| ≤ L * min (ang v) Rc ^ m)
    (i1 : Integrable fun v => ang v * g v) (i2 : Integrable fun v => ang v ^ (m + 1) * g v) :
    |∫ v, Q g v * φ v| ≤ 258 * L * ((∫ v, ang v ^ (m + 1) * g v) * ∫ v, ang v * g v) := by
  have hmin0 : ∀ v : Vec3, 0 ≤ min (ang v) Rc := fun v => by linarith [one_le_min_ang hR v]
  have hφ2 : ∀ v, |φ v| ≤ (L * Rc ^ m) * ang v ^ 2 := fun v => by
    refine (hφ v).trans ?_
    have h1 : min (ang v) Rc ^ m ≤ Rc ^ m := Real.rpow_le_rpow (hmin0 v) (min_le_right _ _) hm0
    calc L * min (ang v) Rc ^ m ≤ L * Rc ^ m := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_ang_sq v)
  obtain ⟨-, j1, hq⟩ := integral_mul_Q_eq_quarter hp hW (by positivity) hg.meas hφm hg.nonneg hg.bound hφ2
  have hag : ∀ v, |g v| = g v := fun v => abs_of_nonneg (hg.nonneg v)
  -- the weight `min(⟨v⟩, R)^m`
  have hpt : ∀ v, ang v * min (ang v) Rc ^ m * g v ≤ ang v ^ (m + 1) * g v := fun v => by
    refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg v)
    rw [Real.rpow_add (ang_pos v), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hmin0 v) (min_le_left _ _) hm0) (ang_pos v).le
  have hnn : ∀ v, 0 ≤ ang v * min (ang v) Rc ^ m * g v := fun v =>
    mul_nonneg (mul_nonneg (ang_pos v).le (Real.rpow_nonneg (hmin0 v) _)) (hg.nonneg v)
  have i3 : Integrable (fun v => ang v * min (ang v) Rc ^ m * g v) := by
    refine i2.mono' ((measurable_ang.mul (measurable_min_ang Rc m)).mul hg.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (hnn v)]; exact hpt v
  obtain ⟨j2, b2⟩ := bilin_bound (a := g) (b := g) (μ := fun v => min (ang v) Rc ^ m)
    (Ψ := fun q => collDiff φ q.1.1 q.1.2 q.2.1) (S := 129 * L) (by positivity) hg.meas hg.meas (measurable_collDiff hφm)
    (fun v => Real.rpow_nonneg (hmin0 v) _) (fun q => collDiff_abs_le hL hR hm0 hm hφ q.1.1 q.1.2 q.2)
    (by simpa only [hag] using i1) (by simpa only [hag] using i3) (by simpa only [hag] using i1) (by simpa only [hag] using i3)
  simp only [hag] at b2
  -- the gain term
  set H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ := fun v w v' w' => (φ v' + φ w' - φ v - φ w) * (g v' * g w') with hH
  have hHm : Measurable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => H q.1.1 q.1.2 q.2.1 q.2.2) := by
    have m1 : Measurable fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => q.1.1 := measurable_fst.comp measurable_fst
    have m2 : Measurable fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => q.1.2 := measurable_snd.comp measurable_fst
    have m3 : Measurable fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => q.2.1 := measurable_fst.comp measurable_snd
    have m4 : Measurable fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => q.2.2 := measurable_snd.comp measurable_snd
    exact ((((hφm.comp m3).add (hφm.comp m4)).sub (hφm.comp m1)).sub (hφm.comp m2)).mul ((hg.meas.comp m3).mul (hg.meas.comp m4))
  have j3 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * H q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1)) collMeasure := by
    refine (j2.sub j1).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply, hH, collDiff]
    ring
  have hex := collision_exchange_integral H hHm j3
  have hloss : (∫ q : (Vec3 × Vec3) × Sphere2,
      ‖q.1.1 - q.1.2‖ * H (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2 ∂collMeasure) =
      -∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ∂collMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hH, collDiff]
    ring
  have hsum : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ *
          (φ q.1.1 + φ q.1.2 - φ (vPost q.1.1 q.1.2 q.2.1) - φ (wPost q.1.1 q.1.2 q.2.1)) *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2) ∂collMeasure) =
      2 * ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ∂collMeasure := by
    have h1 : (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ *
          (φ q.1.1 + φ q.1.2 - φ (vPost q.1.1 q.1.2 q.2.1) - φ (wPost q.1.1 q.1.2 q.2.1)) *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2) ∂collMeasure) =
        (∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ∂collMeasure) -
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * H q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) ∂collMeasure := by
      rw [← integral_sub j2 j3]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [hH, collDiff]
      ring
    rw [h1, hex, hloss]; ring
  have hcomm : (∫ v, Q g v * φ v) = ∫ v, φ v * Q g v := integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
  rw [hcomm, hq, hsum]
  have b3 := integral_mono i3 i2 hpt
  have n1 : 0 ≤ ∫ v, ang v * g v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (hg.nonneg v)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have b4 := mul_le_mul_of_nonneg_right b3 n1
  have b5 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ 258 * L)
  linarith

/-! ### The macroscopic part -/

/-- `ρ log(1/ρ)` is at most `2 ρ^{1/2}`. -/
lemma neg_mul_log_le {ρ : ℝ} (hρ : 0 < ρ) : ρ * -Real.log ρ ≤ 2 * √ρ := by
  have hs : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hρ.le] at h1
  have h2 : -Real.log ρ ≤ 2 * (√ρ)⁻¹ := by linarith
  calc ρ * -Real.log ρ ≤ ρ * (2 * (√ρ)⁻¹) := by gcongr
    _ = 2 * √ρ := by
      nth_rewrite 1 [← Real.mul_self_sqrt hρ.le]
      field_simp

lemma pressure_box {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) :
    pressureFn τ (Real.log τ + 3 / 2 * Real.log θ) = θ / τ := by
  unfold pressureFn
  have h1 : 2 * (Real.log τ + 3 / 2 * Real.log θ) / 3 = Real.log τ * (2 / 3) + Real.log θ := by ring
  rw [h1, Real.exp_add, Real.exp_log hθ, ← Real.rpow_def_of_pos hτ, ← mul_assoc, ← Real.rpow_add hτ]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

/-- The lower bound of `𝖯` at small density. -/
lemma macroP_lower {p m B W : ℝ} (hp : 6 < p) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) (hW : 1 ≤ W) :
    ∃ C ≥ (1 : ℝ), ∀ (τ θ : ℝ) (g : Vec3 → ℝ), m ≤ τ → τ ≤ B → m ≤ θ → θ ≤ B → VelAdm p W g → dens g ≤ 1 →
      5 / 3 * (m / B ^ 2) - C * √(dens g) ≤ macroP τ (Real.log τ + 3 / 2 * Real.log θ) g := by
  obtain ⟨C1, hC1, H1⟩ := thin_means hp hW
  set c0 : ℝ := |Real.log m| with hc0
  have hc00 : 0 ≤ c0 := abs_nonneg _
  refine ⟨B / m * (8 / 3 + 2 / 3 * (5 + 3 / 2 * C1 + 5 / 2 * c0)), ?_, fun τ θ g h1 h2 h3 h4 hg hρ1 => ?_⟩
  · have : 1 ≤ B / m := by rw [one_le_div hm]; linarith
    nlinarith
  have hτ : 0 < τ := by linarith
  have hθ : 0 < θ := by linarith
  have hB0 : 0 < B := by linarith
  have hρ0 : 0 ≤ dens g := integral_nonneg hg.nonneg
  have hs := Real.sqrt_nonneg (dens g)
  unfold macroP relPressure
  rw [pressure_box hτ hθ]
  have hpb : m / B ^ 2 ≤ θ / τ / τ := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : τ * τ ≤ B ^ 2 := by nlinarith
    nlinarith [mul_nonneg hm.le (sub_nonneg.mpr this), mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg B)]
  have hpb2 : θ / τ ≤ B / m := by gcongr
  have hpb0 : 0 ≤ θ / τ := by positivity
  split_ifs with h0
  · have : 0 ≤ B / m * (8 / 3 + 2 / 3 * (5 + 3 / 2 * C1 + 5 / 2 * c0)) * √(dens g) := by positivity
    linarith
  · have hρ : 0 < dens g := lt_of_le_of_ne hρ0 (Ne.symm h0)
    obtain ⟨t0, t1, -, -⟩ := H1 g hg hρ
    have hent : 0 ≤ ∫ v, relDensity (g v) (locMax g v) := integral_nonneg fun v =>
      relDensity_nonneg (hg.nonneg v) (maxwellian_pos hρ t0 _ _)
    have hp0 : 0 ≤ pressureFn (dens g)⁻¹ (gasEnt g) := by
      unfold pressureFn; positivity
    have h5 : dens g ≤ √(dens g) := by
      calc dens g = √(dens g) * √(dens g) := (Real.mul_self_sqrt hρ.le).symm
        _ ≤ √(dens g) * 1 := by gcongr; exact Real.sqrt_le_one.mpr hρ1
        _ = _ := mul_one _
    -- the entropy of the gas
    have h6 : Real.log (tempV g) ≤ C1 - Real.log (dens g) := by
      have h7 := Real.log_le_log (by positivity) t1
      rw [Real.log_mul hρ.ne' t0.ne'] at h7
      have h8 := Real.log_le_sub_one_of_pos (by linarith : 0 < C1)
      linarith
    have h7 : dens g * gasEnt g ≤ (5 + 3 / 2 * C1) * √(dens g) := by
      unfold gasEnt
      have h8 := neg_mul_log_le hρ
      have h9 := mul_le_mul_of_nonneg_left h6 hρ.le
      have h10 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ C1)
      linarith
    have hl : ∀ z : ℝ, m ≤ z → -c0 ≤ Real.log z := fun z hz =>
      (neg_abs_le _).trans (Real.log_le_log hm hz)
    have h8 : dens g * (gasEnt g - (Real.log τ + 3 / 2 * Real.log θ)) ≤ (5 + 3 / 2 * C1 + 5 / 2 * c0) * √(dens g) := by
      have a1 := hl τ h1
      have a2 := hl θ h3
      have a3 : dens g * (-(Real.log τ + 3 / 2 * Real.log θ)) ≤ dens g * (5 / 2 * c0) := by gcongr; linarith
      have a4 : dens g * (5 / 2 * c0) ≤ √(dens g) * (5 / 2 * c0) := by gcongr
      linarith
    have h9 : (θ / τ) * (8 / 3 * dens g + 2 / 3 * (dens g * (gasEnt g - (Real.log τ + 3 / 2 * Real.log θ)))) ≤
        (B / m) * ((8 / 3 + 2 / 3 * (5 + 3 / 2 * C1 + 5 / 2 * c0)) * √(dens g)) := by
      refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (8 / 3 + 2 / 3 * (5 + 3 / 2 * C1 + 5 / 2 * c0)) * √(dens g)) hpb0).trans
        (mul_le_mul_of_nonneg_right hpb2 (by positivity))
      linarith
    have h10 : dens g * (pressureFn (dens g)⁻¹ (gasEnt g) - θ / τ + 5 / 3 * (θ / τ / τ) * ((dens g)⁻¹ - τ) -
        2 / 3 * (θ / τ) * (gasEnt g - (Real.log τ + 3 / 2 * Real.log θ))) =
        dens g * pressureFn (dens g)⁻¹ (gasEnt g) + 5 / 3 * (θ / τ / τ) -
          (θ / τ) * (8 / 3 * dens g + 2 / 3 * (dens g * (gasEnt g - (Real.log τ + 3 / 2 * Real.log θ)))) := by
      field_simp; ring
    rw [h10]
    have h11 : 0 ≤ dens g * pressureFn (dens g)⁻¹ (gasEnt g) := by positivity
    have h12 : 0 ≤ 2 / 3 * (θ / τ) * ∫ v, relDensity (g v) (locMax g v) := by positivity
    linarith

end GasFollowsEuler.ErrAux

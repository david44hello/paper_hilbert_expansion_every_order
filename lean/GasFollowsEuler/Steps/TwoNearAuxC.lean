-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoNearAuxA

public import GasFollowsEuler.Steps.TwoNearAuxB

public import GasFollowsEuler.Steps.TwoClose

public import GasFollowsEuler.Steps.TwoTail

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

/-!
# Near equilibrium: duality

The estimate (7.13) with the absorption of its error terms. The remaining bounds of Lemma 7.6 follow from it.
-/

namespace GasFollowsEuler.NearDual

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### The Maxwellians near `M^♮` -/

lemma nat_par : ∃ P ≥ (1 : ℝ), ∃ η > (0 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), |a - 1| + ‖U‖ + |θ - natTemp| ≤ η → ParBox P a U θ := by
  have hn := natTemp_pos
  set P : ℝ := max 2 (max (2 / natTemp) (2 * natTemp)) with hP
  have h2 : 2 ≤ P := le_max_left _ _
  have h3 : 2 / natTemp ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : 2 * natTemp ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P, by linarith, min (1 / 2) (natTemp / 2), lt_min (by norm_num) (by positivity), fun a U θ h => ?_⟩
  have h5 := h.trans (min_le_left _ _)
  have h6 := h.trans (min_le_right _ _)
  have a1 := abs_nonneg (a - 1)
  have a2 := norm_nonneg U
  have a3 := abs_nonneg (θ - natTemp)
  have b1 := abs_le.mp (show |a - 1| ≤ 1 / 2 by linarith)
  have b2 := abs_le.mp (show |θ - natTemp| ≤ natTemp / 2 by linarith)
  have hP2 : P⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
  refine ⟨by linarith [b1.1], by linarith [b1.2], by linarith, ?_, by linarith [b2.2]⟩
  have h7 : P⁻¹ ≤ (2 / natTemp)⁻¹ := inv_anti₀ (by positivity) h3
  rw [inv_div] at h7
  linarith [b2.1]

lemma box_max_pos {P a θ : ℝ} {U : Vec3} (hP : 1 ≤ P) (h : ParBox P a U θ) (v : Vec3) : 0 < maxwellian a U θ v := by
  have hP0 : 0 < P⁻¹ := by positivity
  exact maxwellian_pos (hP0.trans_le h.ρ_ge) (hP0.trans_le h.θ_ge) U v

lemma max_moments {P : ℝ} (hP : 1 ≤ P) (k : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ →
    Integrable (fun v => ang v ^ k * maxwellian a U θ v) ∧ (∫ v, ang v ^ k * maxwellian a U θ v) ≤ C := by
  obtain ⟨K, hK, h⟩ := maxwellian_pbd hP (q := (k : ℝ) + 4) (by positivity)
  set J : ℝ := ∫ v : Vec3, ang v ^ (-((k : ℝ) + 4 - k)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  refine ⟨1 + K * J, by have : 0 ≤ K * J := by positivity
                        linarith, fun a U θ hb => ?_⟩
  have e1 : (fun v => ang v ^ (k : ℝ) * |maxwellian a U θ v|) = fun v => ang v ^ k * maxwellian a U θ v := by
    funext v
    rw [abs_of_pos (box_max_pos hP hb v), Real.rpow_natCast]
  have h2 := (h a U θ hb).wInt_le (k := k) (by linarith)
  have h3 := (h a U θ hb).integrable (k := k) (by linarith)
  unfold wInt at h2
  rw [e1] at h2 h3
  exact ⟨h3, h2.trans (by linarith)⟩

lemma exp_power {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 0 < N) :
    ∃ C ≥ (1 : ℝ), ∀ r ≥ (1 : ℝ),
      Real.exp (-(κ * r ^ 2)) ≤ C * (r ^ N)⁻¹ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let C := ((N : ℝ) / κ) ^ N
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  have h1 : r ≤ (N : ℝ) / κ * Real.exp (κ * r ^ 2 / N) := by
    have h2 : κ * r ^ 2 / (N : ℝ) ≤ Real.exp (κ * r ^ 2 / N) := by
      linarith [Real.add_one_le_exp (κ * r ^ 2 / N)]
    have h3 := (div_le_iff₀ hn).mp h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    nlinarith [mul_le_mul_of_nonneg_left (show r ≤ r ^ 2 by nlinarith) hκ.le]
  have h4 := pow_le_pow_left₀ hr0.le h1 N
  rw [mul_pow, ← Real.exp_natCast_mul] at h4
  have he : (N : ℝ) * (κ * r ^ 2 / N) = κ * r ^ 2 := by
    field_simp
  rw [he] at h4
  have h5 : Real.exp (-(κ * r ^ 2)) ≤ C * (r ^ N)⁻¹ := by
    rw [Real.exp_neg]
    have h6 : 1 / Real.exp (κ * r ^ 2) ≤ C / r ^ N := by
      apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hr0 N)).mpr
      simpa only [one_mul, C] using h4
    simpa only [one_div, div_eq_mul_inv, one_mul] using h6
  exact h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### The fast particles -/

/-- The fast particles of `g` and of `M` together. -/
lemma fast_both {P : ℝ} (hP : 1 ≤ P) {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ A ≥ (1 : ℝ), ∀ R : ℝ, 4 / κ ≤ R → ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≠ ⊤ →
      ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ →
        (∫ v in {v : Vec3 | κ * R ≤ ang v}, ang v * (g v + maxwellian a U θ v)) ≤ C * (entProd g).toReal + A * (R ^ N)⁻¹ := by
  obtain ⟨C, hC, H⟩ := fast_particles
  refine ⟨4 * C, by linarith, fun N => ?_⟩
  obtain ⟨CN, hCN, HN⟩ := H N
  obtain ⟨CM, hCM, hM⟩ := max_moments hP (N + 1)
  have hκ0 := hκ.1
  have c1 : 0 ≤ 4 * CN * ((κ / 2) ^ N)⁻¹ := by positivity
  have c2 : 0 ≤ CM * (κ ^ N)⁻¹ := by positivity
  refine ⟨1 + 4 * CN * ((κ / 2) ^ N)⁻¹ + CM * (κ ^ N)⁻¹, by linarith, fun R hR g hg htop a U θ hb => ?_⟩
  have hR4 : 4 ≤ κ * R := by rwa [div_le_iff₀ hκ0, mul_comm] at hR
  have hR0 : 0 < R := by
    by_contra h
    nlinarith [not_lt.1 h]
  have hang : Measurable (ang : Vec3 → ℝ) := GasFollowsEuler.ErrDenseAux.measurable_ang
  have hSm : MeasurableSet {v : Vec3 | κ * R ≤ ang v} := measurableSet_le measurable_const hang
  have hD0 : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  have ig : Integrable fun v => ang v * g v := by
    have h1 := hg.integrable.add (tb_norm_int hg.fin)
    refine h1.mono' (hang.mul hg.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (hg.nonneg v))]
    change ang v * g v ≤ g v + ‖v‖ * g v
    have h2 : ang v ≤ 1 + ‖v‖ := by nlinarith [ang_sq v, norm_nonneg v, one_le_ang v]
    nlinarith [hg.nonneg v]
  obtain ⟨iM, bM⟩ := hM a U θ hb
  have hMpos := box_max_pos hP hb
  have iM1 : Integrable fun v => ang v * maxwellian a U θ v := by
    refine iM.mono' (hang.mul (measurable_maxwellian _ _ _)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (ang_pos v) (hMpos v))]
    refine mul_le_mul_of_nonneg_right ?_ (hMpos v).le
    calc ang v = ang v ^ 1 := (pow_one _).symm
      _ ≤ ang v ^ (N + 1) := pow_le_pow_right₀ (one_le_ang v) (by omega)
  have e1 : (fun v => ang v * (g v + maxwellian a U θ v)) = fun v => ang v * g v + ang v * maxwellian a U θ v := funext fun v => mul_add _ _ _
  rw [e1, integral_add ig.integrableOn iM1.integrableOn]
  -- the gas
  have b1 : (∫ v in {v : Vec3 | κ * R ≤ ang v}, ang v * g v) ≤ 4 * C * (entProd g).toReal + 4 * CN * ((κ / 2) ^ N)⁻¹ * (R ^ N)⁻¹ := by
    have hK2 : 2 ≤ κ * R / 2 := by linarith
    have h1 := HN g hg (κ * R / 2) hK2
    have h2 : ENNReal.ofReal (∫ v in {v : Vec3 | κ * R ≤ ang v}, ang v * g v) ≤
        ENNReal.ofReal (4 * (C * (entProd g).toReal + CN * ((κ * R / 2) ^ N)⁻¹)) := by
      rw [ofReal_integral_eq_lintegral_ofReal ig.integrableOn (ae_of_all _ fun v => mul_nonneg (ang_pos v).le (hg.nonneg v))]
      have hsub : {v : Vec3 | κ * R ≤ ang v} ⊆ {v : Vec3 | κ * R / 2 ≤ ‖v‖} := fun v (hv : κ * R ≤ ang v) => by
        have h2 : ang v ≤ 1 + ‖v‖ := by nlinarith [ang_sq v, norm_nonneg v, one_le_ang v]
        change κ * R / 2 ≤ ‖v‖
        linarith
      have hSm' : MeasurableSet {v : Vec3 | κ * R / 2 ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
      calc (∫⁻ v in {v : Vec3 | κ * R ≤ ang v}, ENNReal.ofReal (ang v * g v))
          ≤ ∫⁻ v in {v : Vec3 | κ * R / 2 ≤ ‖v‖}, ENNReal.ofReal (ang v * g v) := lintegral_mono_set hsub
        _ ≤ ∫⁻ v in {v : Vec3 | κ * R / 2 ≤ ‖v‖}, ENNReal.ofReal 4 * ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) := by
            refine setLIntegral_mono' hSm' fun v (hv : κ * R / 2 ≤ ‖v‖) => ?_
            rw [← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3 : 1 / 2 ≤ Real.log ‖v‖ := by
              have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (hK2.trans hv)
              linarith [Real.log_two_gt_d9]
            have h4 : ang v ≤ 2 * ‖v‖ := by nlinarith [ang_sq v, norm_nonneg v, one_le_ang v]
            have h5 : 2 * ‖v‖ ≤ 4 * (‖v‖ * Real.log ‖v‖) := by nlinarith [norm_nonneg v]
            calc ang v * g v ≤ 4 * (‖v‖ * Real.log ‖v‖) * g v := mul_le_mul_of_nonneg_right (h4.trans h5) (hg.nonneg v)
              _ = _ := by ring
        _ = ENNReal.ofReal 4 * ∫⁻ v in {v : Vec3 | κ * R / 2 ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal C * entProd g + ENNReal.ofReal (CN * ((κ * R / 2) ^ N)⁻¹)) := by gcongr
        _ = _ := by
            nth_rewrite 1 [← ENNReal.ofReal_toReal htop]
            rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    refine h3.trans (le_of_eq ?_)
    rw [show κ * R / 2 = κ / 2 * R by ring, mul_pow, mul_inv]
    ring
  -- the Maxwellian
  have b2 : (∫ v in {v : Vec3 | κ * R ≤ ang v}, ang v * maxwellian a U θ v) ≤ CM * (κ ^ N)⁻¹ * (R ^ N)⁻¹ := by
    have h1 : (∫ v in {v : Vec3 | κ * R ≤ ang v}, ang v * maxwellian a U θ v) ≤
        ∫ v in {v : Vec3 | κ * R ≤ ang v}, ((κ * R) ^ N)⁻¹ * (ang v ^ (N + 1) * maxwellian a U θ v) := by
      refine setIntegral_mono_on iM1.integrableOn (iM.const_mul _).integrableOn hSm fun v (hv : κ * R ≤ ang v) => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hMpos v).le
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hv N) (ang_pos v).le
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : (∫ v in {v : Vec3 | κ * R ≤ ang v}, ang v ^ (N + 1) * maxwellian a U θ v) ≤ CM :=
      (setIntegral_le_integral iM (Eventually.of_forall fun v => mul_nonneg (pow_pos (ang_pos v) _).le (hMpos v).le)).trans bM
    calc _ ≤ ((κ * R) ^ N)⁻¹ * CM := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [mul_pow, mul_inv]; ring
  have h0 : 0 ≤ (R ^ N)⁻¹ := by positivity
  nlinarith

/-! ### The main inequality -/

/-- The part of `g - M` where `g ≥ 2 M`. -/
noncomputable def bigPart (g M : Vec3 → ℝ) (v : Vec3) : ℝ := if 2 * M v ≤ g v then g v - M v else 0

lemma bigPart_nonneg {g M : Vec3 → ℝ} (hM : ∀ v, 0 ≤ M v) (v : Vec3) : 0 ≤ bigPart g M v := by
  unfold bigPart
  split_ifs with h
  · linarith [hM v]
  · exact le_rfl

lemma bigPart_le {g M : Vec3 → ℝ} (v : Vec3) : bigPart g M v ≤ |g v - M v| := by
  unfold bigPart
  split_ifs with h
  · exact le_abs_self _
  · exact abs_nonneg _

lemma bigPart_split {g M : Vec3 → ℝ} (hM : ∀ v, 0 ≤ M v) (v : Vec3) : g v ≤ 2 * (M v + bigPart g M v) := by
  unfold bigPart
  split_ifs with h <;> linarith [hM v]

lemma bigPart_meas {g M : Vec3 → ℝ} (hg : Measurable g) (hM : Measurable M) : Measurable (bigPart g M) :=
  (hg.sub hM).ite (measurableSet_le (hM.const_mul 2) hg) measurable_const

set_option maxHeartbeats 3200000 in
/-- (7.13) before the absorption. The numbers `y`, `k` and `j` are weighted integrals of `|g - M|`. -/
lemma main_ineq (H : CitedInputs) {P : ℝ} (hP : 1 ≤ P) :
    ∃ K ≥ (1 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∀ N : ℕ, ∃ A ≥ (1 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g →
      entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ → ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ →
        (∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v)) = 0 →
        (∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v) • v) = 0 →
        (∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v) * ‖v‖ ^ 2) = 0 →
        (∫ v, ang v * |g v - maxwellian a U θ v|) ≤ (∫ v in Metric.closedBall (0 : Vec3) R, ang v ^ 4 * |g v - maxwellian a U θ v|) +
          K * ((entProd g).toReal + A * (R ^ N)⁻¹) ∧
        ∀ F : Vec3 → ℝ, Measurable F → (∀ v, |F v| ≤ ang v ^ 4) → ∃ q ≥ (0 : ℝ),
          |∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v) * F v| ≤ Real.sqrt ((entProd g).toReal * q) +
            K * (∫ v, ang v * |g v - maxwellian a U θ v|) *
              ((∫ v in Metric.closedBall (0 : Vec3) R, ang v ^ 4 * |g v - maxwellian a U θ v|) +
                R ^ 3 * ((entProd g).toReal + A * (R ^ N)⁻¹)) +
            K * (R ^ 3 * ((entProd g).toReal + A * (R ^ N)⁻¹)) ∧
          q ≤ K * R ^ 6 ∧
          q ≤ K * (∫ v in Metric.closedBall (0 : Vec3) R, maxwellian a U θ v * (F v ^ 2 / ang v)) +
            K * R ^ 6 * ((∫ v in Metric.closedBall (0 : Vec3) R, ang v ^ 4 * bigPart g (maxwellian a U θ) v) +
              ((entProd g).toReal + A * (R ^ N)⁻¹)) := by
  obtain ⟨K₁, hK₁, hsol⟩ := dual_sol H hP
  obtain ⟨C₂, hC₂, κ, hκ, hcut⟩ := cut_bounds hP
  obtain ⟨C₃, hC₃, hfast⟩ := fast_both hP hκ
  obtain ⟨C₁, hC₁, hM1⟩ := max_moments hP 1
  obtain ⟨Cm, hCm, hmom⟩ := firstMoment_le
  have hκ0 := hκ.1
  have hκ1 := hκ.2
  have pK : 0 < K₁ := by linarith
  have pC2 : 0 < C₂ := by linarith
  have pC3 : 0 < C₃ := by linarith
  have pC1 : 0 < C₁ := by linarith
  have pCm : 0 < Cm := by linarith
  -- the bound for the first moments
  obtain ⟨m, hm⟩ : ∃ z, z = 1 + 2 * Cm + C₁ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by linarith
  have pm : 0 < m := by linarith
  obtain ⟨S, hS⟩ : ∃ z, z = 8 * K₁ := ⟨_, rfl⟩
  have pS : 0 < S := by rw [hS]; positivity
  obtain ⟨T, hT⟩ : ∃ z, z = C₃ + m := ⟨_, rfl⟩
  have pT : 0 < T := by rw [hT]; positivity
  obtain ⟨K, hK⟩ : ∃ z, z = 1 + T + 258 * K₁ * (1 + 8 * T) + C₂ * K₁ * T + 8 * (C₂ * K₁) * (2 * T) + 8 * S ^ 2 * m ^ 2 +
    32 * K₁ * m + 32 * S ^ 2 * (3 * m) * (1 + T) := ⟨_, rfl⟩
  have k1 : 0 ≤ 258 * K₁ * (1 + 8 * T) := by positivity
  have k2 : 0 ≤ C₂ * K₁ * T := by positivity
  have k3 : 0 ≤ 8 * (C₂ * K₁) * (2 * T) := by positivity
  have k4 : 0 ≤ 8 * S ^ 2 * m ^ 2 := by positivity
  have k5 : 0 ≤ 32 * K₁ * m := by positivity
  have k6 : 0 ≤ 32 * S ^ 2 * (3 * m) * (1 + T) := by positivity
  refine ⟨K, by linarith, max (4 / κ) (8 * P ^ 3), ?_, fun N => ?_⟩
  · have : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ hP
    exact le_max_of_le_right (by linarith)
  obtain ⟨A₁, hA₁, hfastN⟩ := hfast N
  obtain ⟨A₂, hA₂, hexp⟩ := exp_power hκ0 (N := N + 1) (Nat.succ_pos N)
  refine ⟨A₁ + A₂, by linarith, fun R hR g hg hDs a U θ hb o0 o1 o2 => ?_⟩
  have hRκ : 4 / κ ≤ R := (le_max_left _ _).trans hR
  have hRP : 8 * P ^ 3 ≤ R := (le_max_right _ _).trans hR
  have hR8 : 8 ≤ R := by
    have : (1 : ℝ) ≤ P ^ 3 := one_le_pow₀ hP
    linarith
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hDfin : entProd g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDs
  have hD0 : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  have hD1 : (entProd g).toReal ≤ 1 :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hDs).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hR1))
  have hfb := hfastN R hRκ g hg hDfin a U θ hb
  have hMpos := box_max_pos hP hb
  obtain ⟨iM1, bM1⟩ := hM1 a U θ hb
  have hpost : ∀ v w : Vec3, ∀ σ : Sphere2, maxwellian a U θ (vPost v w σ.1) * maxwellian a U θ (wPost v w σ.1) =
      maxwellian a U θ v * maxwellian a U θ w := fun v w σ => maxwellian_mul_post a θ U v w σ
  have hQM : ∀ v, Q (maxwellian a U θ) v = 0 := fun v => Q_maxwellian_eq_zero a θ U v
  have hlin := hsol a U θ hb
  have hcutb := hcut a U θ hb
  have hMm : Measurable (maxwellian a U θ) := measurable_maxwellian _ _ _
  obtain ⟨p, hp, W, hW⟩ := hg.fin
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  have hgP : PBd p (max W 0) g := PBd.of_adm hW0 ⟨hW.meas, hW.nonneg, hW.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  obtain ⟨KM, hKM, hMP'⟩ := maxwellian_pbd hP (q := p) (by linarith)
  have hMP := hMP' a U θ hb
  set M := maxwellian a U θ with hMdef
  set D := (entProd g).toReal with hDdef
  set G : Vec3 → ℝ := fun v => g v - M v with hG
  have hGP : PBd p (max W 0 + KM) G := hgP.sub hMP
  set B := Metric.closedBall (0 : Vec3) R with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hang : Measurable (ang : Vec3 → ℝ) := GasFollowsEuler.ErrDenseAux.measurable_ang
  have hGm : Measurable G := hg.meas.sub hMm
  have hGabs : Measurable fun v => |G v| := continuous_abs.measurable.comp hGm
  have hE0 : 0 < (R ^ N)⁻¹ := by positivity
  set E := (R ^ N)⁻¹ with hE
  obtain ⟨t, ht⟩ : ∃ z, z = D + (A₁ + A₂) * E := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  -- integrability with `⟨v⟩`
  have iw : ∀ {K' : ℝ} {h : Vec3 → ℝ}, PBd p K' h → Integrable fun v => ang v * |h v| := fun hh => by
    have := hh.integrable (k := 1) (by linarith)
    simpa only [Real.rpow_one] using this
  have iG := iw hGP
  have ig := iw hgP
  have iM := iw hMP
  have hgabs : ∀ v, |g v| = g v := fun v => abs_of_nonneg (hg.nonneg v)
  have hMabs : ∀ v, |M v| = M v := fun v => abs_of_pos (hMpos v)
  -- the first moments
  have mg : (∫ v, ang v * |g v|) ≤ 1 + 2 * Cm := by
    have h1 := hmom g hg
    rw [← ENNReal.ofReal_toReal hDfin, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hD0,
      ← ENNReal.ofReal_mul (by linarith)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have h3 : (∫ v, ang v * |g v|) ≤ ∫ v, (g v + ‖v‖ * g v) := by
      refine integral_mono ig (hg.integrable.add (tb_norm_int hg.fin)) fun v => ?_
      change ang v * |g v| ≤ g v + ‖v‖ * g v
      rw [hgabs]
      have h4 : ang v ≤ 1 + ‖v‖ := by nlinarith only [ang_sq v, norm_nonneg v, one_le_ang v]
      nlinarith only [mul_nonneg (sub_nonneg.2 h4) (hg.nonneg v)]
    rw [integral_add hg.integrable (tb_norm_int hg.fin)] at h3
    have h4 : (∫ v, g v) = 1 := hg.mass
    have h5 : (∫ v, ‖v‖ * g v) = firstMoment g := rfl
    rw [h4, h5] at h3
    linarith only [h3, h2, mul_le_mul_of_nonneg_left hD1 pCm.le]
  have mM : (∫ v, ang v * |M v|) ≤ C₁ := by
    simp only [pow_one] at bM1
    simpa only [hMabs] using bM1
  have hGle : ∀ v, |G v| ≤ g v + M v := fun v => by
    calc |g v - M v| ≤ |g v| + |M v| := abs_sub _ _
      _ = _ := by rw [hgabs, hMabs]
  set k := ∫ v, ang v * |G v| with hk
  have hk0 : 0 ≤ k := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have hkm : k ≤ m := by
    have h1 : k ≤ ∫ v, (ang v * |g v| + ang v * |M v|) := by
      refine integral_mono iG (ig.add iM) fun v => ?_
      change ang v * |G v| ≤ ang v * |g v| + ang v * |M v|
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (ang_pos v).le
    rw [integral_add ig iM] at h1
    linarith only [h1, mg, mM, hm]
  -- the fast particles
  set Sf : Set Vec3 := {v : Vec3 | κ * R ≤ ang v} with hSf
  have hSfm : MeasurableSet Sf := measurableSet_le measurable_const hang
  have hsub : Bᶜ ⊆ Sf := fun v hv => by
    rw [hB, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
    change κ * R ≤ ang v
    have := norm_le_ang v
    linarith only [hv, this, mul_le_mul_of_nonneg_right hκ1 hR0.le]
  have hnnG : ∀ v, 0 ≤ ang v * |G v| := fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have hf1 : (∫ v in Sf, ang v * |G v|) ≤ T * t := by
    have igM : Integrable fun v => ang v * (g v + M v) := by
      have := ig.add iM
      refine this.congr (Eventually.of_forall fun v => ?_)
      simp only [Pi.add_apply]
      rw [hgabs, hMabs]; ring
    have h1 : (∫ v in Sf, ang v * |G v|) ≤ ∫ v in Sf, ang v * (g v + M v) :=
      integral_mono iG.integrableOn igM.integrableOn fun v => mul_le_mul_of_nonneg_left (hGle v) (ang_pos v).le
    refine (h1.trans hfb).trans ?_
    calc C₃ * D + A₁ * E ≤ C₃ * (D + (A₁ + A₂) * E) := by
          have h2 : 0 ≤ A₂ * E := by positivity
          have h3 : A₁ * E ≤ C₃ * (A₁ * E) := le_mul_of_one_le_left (by positivity) hC₃
          have h4 : 0 ≤ C₃ * (A₂ * E) := by positivity
          linarith
      _ ≤ _ := by rw [← ht]; exact mul_le_mul_of_nonneg_right (by linarith) ht0
  have hf2 : (∫ v in Bᶜ, ang v * |G v|) ≤ T * t :=
    (setIntegral_mono_set iG.integrableOn (Eventually.of_forall hnnG) (Eventually.of_forall hsub)).trans hf1
  have hball : ∀ v ∈ B, ang v ≤ 2 * R := fun v hv => by
    rw [hB, Metric.mem_closedBall, dist_zero_right] at hv
    nlinarith only [ang_sq v, norm_nonneg v, one_le_ang v, hv, hR1]
  have hang4 : ∀ v ∈ B, ang v ^ 4 ≤ 8 * R ^ 3 * ang v := fun v hv => by
    calc ang v ^ 4 = ang v ^ 3 * ang v := by ring
      _ ≤ (2 * R) ^ 3 * ang v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ang_pos v).le (hball v hv) 3) (ang_pos v).le
      _ = _ := by ring
  have hang14 : ∀ v : Vec3, ang v ≤ ang v ^ 4 := fun v => by
    calc ang v = ang v ^ 1 := (pow_one _).symm
      _ ≤ ang v ^ 4 := pow_le_pow_right₀ (one_le_ang v) (by norm_num)
  have i4 : ∀ {h : Vec3 → ℝ}, Measurable h → (∀ v, 0 ≤ h v) → Integrable (fun v => ang v * h v) → IntegrableOn (fun v => ang v ^ 4 * h v) B := by
    intro h hh hh0 ih
    refine Integrable.mono' ((ih.const_mul (8 * R ^ 3)).integrableOn (s := B)) ((hang.pow_const 4).mul hh).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBm] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_pos (ang_pos v) 4).le (hh0 v)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hang4 v hv) (hh0 v)
  have iG4 := i4 hGabs (fun v => abs_nonneg _) iG
  set y := ∫ v in B, ang v ^ 4 * |G v| with hy
  have hy0 : 0 ≤ y := integral_nonneg fun v => mul_nonneg (pow_pos (ang_pos v) 4).le (abs_nonneg _)
  have hky : k ≤ y + T * t := by
    have h1 := integral_add_compl (μ := volume) hBm iG
    have h2 : (∫ v in B, ang v * |G v|) ≤ y :=
      integral_mono iG.integrableOn iG4 fun v => mul_le_mul_of_nonneg_right (hang14 v) (abs_nonneg _)
    rw [hk, ← h1]
    linarith
  rw [← ht]
  refine ⟨hky.trans (by
    have : T * t ≤ K * t := mul_le_mul_of_nonneg_right (by linarith) ht0
    linarith), fun F hF hFb => ?_⟩
  -- the solution of the dual equation
  have hF0m : Measurable (B.indicator F) := hF.indicator hBm
  have hF0b : ∀ v, |B.indicator F v| ≤ ang v ^ 4 := fun v => by
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv]; exact hFb v
    · rw [indicator_of_notMem hv, abs_zero]; exact (pow_pos (ang_pos v) 4).le
  obtain ⟨φ, hφm, hφb, ⟨α, β₀, β₁, β₂, γ, heq⟩, hen⟩ := hlin (B.indicator F) hF0m hF0b
  obtain ⟨hadd, hin, hout⟩ := hcutb K₁ pK φ hφm hφb R hRP
  set φi := B.indicator φ with hφi
  set φo := Bᶜ.indicator φ with hφo
  have him : Measurable φi := hφm.indicator hBm
  have hib : ∀ v, |φi v| ≤ K₁ * min (ang v) (2 * R) ^ 3 := fun v => by
    by_cases hv : v ∈ B
    · rw [hφi, indicator_of_mem hv, min_eq_left (hball v hv)]; exact hφb v
    · rw [hφi, indicator_of_notMem hv, abs_zero]
      have : 0 ≤ min (ang v) (2 * R) := le_min (ang_pos v).le (by linarith)
      positivity
  have hiS : ∀ v, |φi v| ≤ S * R ^ 3 := fun v => by
    refine (hib v).trans ?_
    have h0 : 0 ≤ min (ang v) (2 * R) := le_min (ang_pos v).le (by linarith)
    calc K₁ * min (ang v) (2 * R) ^ 3 ≤ K₁ * (2 * R) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (min_le_right _ _) 3) pK.le
      _ = _ := by rw [hS]; ring
  -- the integral with the source is the one with the operator
  have iL1 : Integrable fun v => G v * linL M φi v := by
    refine (iG.const_mul (C₂ * K₁ * R ^ 3)).mono' (hGm.mul (CorrAux.measurable_linL hMm him)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |G v| * |linL M φi v| ≤ |G v| * (C₂ * K₁ * R ^ 3 * ang v) := mul_le_mul_of_nonneg_left (hin v) (abs_nonneg _)
      _ = _ := by ring
  have hom : Measurable φo := hφm.indicator hBm.compl
  have hexp1 : Real.exp (-(κ * R ^ 2)) ≤ A₂ * E := by
    refine (hexp R hR1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hR1 (Nat.le_succ N))
  have hobd : ∀ v ∈ B, |G v * linL M φo v| ≤ 8 * (C₂ * K₁) * R ^ 3 * (Sf.indicator (fun v => ang v * |G v|) v + A₂ * E * (ang v * |G v|)) := by
    intro v hv
    rw [abs_mul]
    have h1 : (if κ * R ≤ ang v then (1 : ℝ) else 0) * (ang v * |G v|) = Sf.indicator (fun v => ang v * |G v|) v := by
      by_cases h : κ * R ≤ ang v
      · rw [if_pos h, one_mul, indicator_of_mem (show v ∈ Sf from h)]
      · rw [if_neg h, zero_mul, indicator_of_notMem (show v ∉ Sf from h)]
    have h2 : 0 ≤ (if κ * R ≤ ang v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    calc |G v| * |linL M φo v| ≤ |G v| * (C₂ * K₁ * ang v ^ 4 * ((if κ * R ≤ ang v then 1 else 0) + Real.exp (-(κ * R ^ 2)))) :=
          mul_le_mul_of_nonneg_left (hout v) (abs_nonneg _)
      _ ≤ |G v| * (C₂ * K₁ * (8 * R ^ 3 * ang v) * ((if κ * R ≤ ang v then 1 else 0) + A₂ * E)) := by
          have h3 := hang4 v hv
          have h4 := Real.exp_pos (-(κ * R ^ 2))
          have h5 := ang_pos v
          have h6 := abs_nonneg (G v)
          gcongr
      _ = 8 * (C₂ * K₁) * R ^ 3 * ((if κ * R ≤ ang v then (1 : ℝ) else 0) * (ang v * |G v|) + A₂ * E * (ang v * |G v|)) := by ring
      _ = _ := by rw [h1]
  have iob : Integrable fun v => 8 * (C₂ * K₁) * R ^ 3 * (Sf.indicator (fun v => ang v * |G v|) v + A₂ * E * (ang v * |G v|)) :=
    ((iG.indicator hSfm).add (iG.const_mul _)).const_mul _
  have iL2 : IntegrableOn (fun v => G v * linL M φo v) B := by
    refine Integrable.mono' iob.integrableOn (hGm.mul (CorrAux.measurable_linL hMm hom)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBm] with v hv
    rw [Real.norm_eq_abs]
    exact hobd v hv
  -- the polynomial does not contribute
  have hG2 : ∀ {f : Vec3 → ℝ}, Measurable f → (∀ v, |f v| ≤ ang v ^ (2 : ℝ)) → Integrable fun v => G v * f v := fun {f} hf hfb =>
    hGP.integrable_mul (k := 2) (Φ := 1) (by linarith) hf (fun v => by rw [one_mul]; exact hfb v)
  have e2 : ∀ v : Vec3, ang v ^ (2 : ℝ) = 1 + ‖v‖ ^ 2 := fun v => by
    rw [← ang_sq]; exact_mod_cast Real.rpow_natCast (ang v) 2
  have iG0 : Integrable G := by
    have := hG2 (f := fun _ => 1) measurable_const (fun v => by rw [e2, abs_one]; linarith [sq_nonneg ‖v‖])
    simpa only [mul_one] using this
  have hco : ∀ (v : Vec3) (i : Fin 3), |v i| ≤ ‖v‖ := fun v i => LinInv.coord_le v i
  have iGc : ∀ i : Fin 3, Integrable fun v : Vec3 => G v * v i := fun i => hG2 (by fun_prop) fun v => by
    rw [e2]
    have := hco v i
    nlinarith only [this, sq_nonneg (‖v‖ - 1), norm_nonneg v]
  have iGs : Integrable fun v : Vec3 => G v * ‖v‖ ^ 2 := hG2 (by fun_prop) fun v => by
    rw [e2, abs_of_nonneg (sq_nonneg _)]; linarith
  have iGv : IntegrableOn (fun v : Vec3 => G v • v) B := by
    have h1 : Integrable fun v : Vec3 => G v * ‖v‖ := hG2 (by fun_prop) fun v => by
      rw [e2, abs_of_nonneg (norm_nonneg _)]; nlinarith only [sq_nonneg (‖v‖ - 1), norm_nonneg v]
    refine (h1.norm.mono' (hGm.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)).integrableOn
    change ‖G v • v‖ ≤ ‖G v * ‖v‖‖
    rw [norm_smul, norm_mul, norm_norm]
  have hoc : ∀ i : Fin 3, (∫ v in B, G v * v i) = 0 := fun i => by
    have h1 := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm iGv
    have h2 : (∫ v in B, G v • v) = 0 := o1
    rw [h2, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp
  have hpoly : (∫ v in B, G v * F v) = (∫ v in B, G v * linL M φi v) + ∫ v in B, G v * linL M φo v := by
    have j0 := iG0.integrableOn (s := B)
    have jc := fun i => (iGc i).integrableOn (s := B)
    have js := iGs.integrableOn (s := B)
    have jp : (∫ v in B, (((((α * G v + β₀ * (G v * v 0)) + β₁ * (G v * v 1)) + β₂ * (G v * v 2)) + γ * (G v * ‖v‖ ^ 2)))) = 0 := by
      have q1 := (j0.const_mul α).add ((jc 0).const_mul β₀)
      have q2 := q1.add ((jc 1).const_mul β₁)
      have q3 := q2.add ((jc 2).const_mul β₂)
      have r1 := integral_add q3 (js.const_mul γ)
      have r2 := integral_add q2 ((jc 2).const_mul β₂)
      have r3 := integral_add q1 ((jc 1).const_mul β₁)
      have r4 := integral_add (j0.const_mul α) ((jc 0).const_mul β₀)
      simp only [Pi.add_apply] at r1 r2 r3 r4
      rw [r1, r2, r3, r4, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hoc 0, hoc 1, hoc 2]
      have h0 : (∫ v in B, G v) = 0 := o0
      have h2 : (∫ v in B, G v * ‖v‖ ^ 2) = 0 := o2
      rw [h0, h2]; ring
    have ip : IntegrableOn (fun v => ((((α * G v + β₀ * (G v * v 0)) + β₁ * (G v * v 1)) + β₂ * (G v * v 2)) + γ * (G v * ‖v‖ ^ 2))) B :=
      ((((j0.const_mul α).add ((jc 0).const_mul β₀)).add ((jc 1).const_mul β₁)).add ((jc 2).const_mul β₂)).add (js.const_mul γ)
    have h3 : (∫ v in B, G v * F v) = ∫ v in B, ((G v * linL M φi v + G v * linL M φo v) +
        ((((α * G v + β₀ * (G v * v 0)) + β₁ * (G v * v 1)) + β₂ * (G v * v 2)) + γ * (G v * ‖v‖ ^ 2))) := by
      refine setIntegral_congr_fun hBm fun v hv => ?_
      have h4 := heq v
      rw [indicator_of_mem hv, hadd v] at h4
      simp only
      have h5 : F v = linL M φi v + linL M φo v + (α + β₀ * v 0 + β₁ * v 1 + β₂ * v 2 + γ * ‖v‖ ^ 2) := by linarith
      rw [h5]; ring
    have iLL : IntegrableOn (fun v => G v * linL M φi v + G v * linL M φo v) B := iL1.integrableOn.add iL2
    rw [h3, integral_add iLL ip, jp, add_zero, integral_add iL1.integrableOn iL2]
  -- the collisions
  have hcoll := coll_expand (G := G) (g := g) hp hMP hGP (fun v => by rw [hG]; ring) hQM him hiS
  have hcs := coll_cauchy hg.fin him hiS hDfin
  set q := quadForm 1 φi g with hq
  have hq0 : 0 ≤ q := by
    rw [hq]; unfold quadForm
    refine mul_nonneg (by norm_num) (integral_nonneg fun z => ?_)
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))) (sq_nonneg _)
  have hcs' : |∫ v, Q g v * φi v| ≤ Real.sqrt (D * q) := Real.abs_le_sqrt hcs
  have iG3 : Integrable fun v => ang v * min (ang v) (2 * R) ^ 3 * |G v| := by
    refine (iG.const_mul ((2 * R) ^ 3)).mono' ((hang.mul ((hang.min measurable_const).pow_const 3)).mul hGabs).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    have h0 : 0 ≤ min (ang v) (2 * R) := le_min (ang_pos v).le (by linarith)
    have h1 := ang_pos v
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ ang v * (2 * R) ^ 3 * |G v| := by gcongr; exact min_le_right _ _
      _ = _ := by ring
  have hself := bilin_self pK.le (show (1 : ℝ) ≤ 2 * R by linarith) hGm iG iG3 him hib
  have hY : (∫ v, ang v * min (ang v) (2 * R) ^ 3 * |G v|) ≤ y + 8 * R ^ 3 * (T * t) := by
    rw [← integral_add_compl (μ := volume) hBm iG3]
    refine add_le_add ?_ ?_
    · refine integral_mono iG3.integrableOn iG4 fun v => ?_
      have h0 : 0 ≤ min (ang v) (2 * R) := le_min (ang_pos v).le (by linarith)
      calc ang v * min (ang v) (2 * R) ^ 3 * |G v| ≤ ang v * ang v ^ 3 * |G v| := by
            have := ang_pos v
            gcongr; exact min_le_left _ _
        _ = _ := by ring
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hf2 (by positivity))
      rw [← integral_const_mul]
      refine integral_mono iG3.integrableOn (iG.const_mul _).integrableOn fun v => ?_
      have h0 : 0 ≤ min (ang v) (2 * R) := le_min (ang_pos v).le (by linarith)
      calc ang v * min (ang v) (2 * R) ^ 3 * |G v| ≤ ang v * (2 * R) ^ 3 * |G v| := by
            have := ang_pos v
            gcongr; exact min_le_right _ _
        _ = _ := by ring
  have hs1 : |∫ v, Qbilin G G v * φi v| ≤ 258 * K₁ * (1 + 8 * T) * (k * (y + R ^ 3 * t)) := by
    refine hself.trans ?_
    calc 258 * K₁ * (k * ∫ v, ang v * min (ang v) (2 * R) ^ 3 * |G v|) ≤ 258 * K₁ * (k * (y + 8 * R ^ 3 * (T * t))) := by gcongr
      _ ≤ 258 * K₁ * (k * ((1 + 8 * T) * (y + R ^ 3 * t))) := by
          have h1 : y + 8 * R ^ 3 * (T * t) ≤ (1 + 8 * T) * (y + R ^ 3 * t) := by
            have h2 : 0 ≤ 8 * T * y := by positivity
            have h3 : 0 ≤ R ^ 3 * t := by positivity
            linarith
          gcongr
      _ = _ := by ring
  -- the errors of the cut-off
  have hr1 : |∫ v in Bᶜ, G v * linL M φi v| ≤ C₂ * K₁ * T * (R ^ 3 * t) := by
    have h1 : |∫ v in Bᶜ, G v * linL M φi v| ≤ ∫ v in Bᶜ, C₂ * K₁ * R ^ 3 * (ang v * |G v|) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (iG.const_mul _).integrableOn (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |G v| * |linL M φi v| ≤ |G v| * (C₂ * K₁ * R ^ 3 * ang v) := mul_le_mul_of_nonneg_left (hin v) (abs_nonneg _)
        _ = _ := by ring
    rw [integral_const_mul] at h1
    calc _ ≤ C₂ * K₁ * R ^ 3 * (T * t) := h1.trans (mul_le_mul_of_nonneg_left hf2 (by positivity))
      _ = _ := by ring
  have hr2 : |∫ v in B, G v * linL M φo v| ≤ 8 * (C₂ * K₁) * (2 * T) * (R ^ 3 * t) := by
    have h1 : |∫ v in B, G v * linL M φo v| ≤ ∫ v in B, 8 * (C₂ * K₁) * R ^ 3 * (Sf.indicator (fun v => ang v * |G v|) v + A₂ * E * (ang v * |G v|)) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le iob.integrableOn ?_
      filter_upwards [ae_restrict_mem hBm] with v hv
      rw [Real.norm_eq_abs]
      exact hobd v hv
    have hnn : ∀ v, 0 ≤ 8 * (C₂ * K₁) * R ^ 3 * (Sf.indicator (fun v => ang v * |G v|) v + A₂ * E * (ang v * |G v|)) := fun v => by
      have h2 : 0 ≤ Sf.indicator (fun v => ang v * |G v|) v := indicator_nonneg (fun v _ => hnnG v) v
      have h3 := hnnG v
      positivity
    have h2 := setIntegral_le_integral (s := B) iob (Eventually.of_forall hnn)
    have e5 : (∫ v, 8 * (C₂ * K₁) * R ^ 3 * (Sf.indicator (fun v => ang v * |G v|) v + A₂ * E * (ang v * |G v|))) =
        8 * (C₂ * K₁) * R ^ 3 * ((∫ v in Sf, ang v * |G v|) + A₂ * E * k) := by
      rw [integral_const_mul, integral_add (iG.indicator hSfm) (iG.const_mul _), integral_const_mul, integral_indicator hSfm]
    rw [e5] at h2
    have h3 : (∫ v in Sf, ang v * |G v|) + A₂ * E * k ≤ 2 * T * t := by
      have h4 : A₂ * E * k ≤ T * t := by
        have h5 : A₂ * E ≤ t := by rw [ht]; linarith only [hD0, mul_nonneg (zero_le_one.trans hA₁) hE0.le]
        calc A₂ * E * k ≤ t * m := mul_le_mul h5 hkm hk0 ht0
          _ ≤ T * t := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    calc _ ≤ 8 * (C₂ * K₁) * R ^ 3 * ((∫ v in Sf, ang v * |G v|) + A₂ * E * k) := h1.trans h2
      _ ≤ 8 * (C₂ * K₁) * R ^ 3 * (2 * T * t) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  refine ⟨q, hq0, ?_, ?_, ?_⟩
  · have h1 := integral_add_compl (μ := volume) hBm iL1
    have h2 : (∫ v in B, G v * F v) = (∫ v, Qbilin G G v * φi v) - (∫ v, Q g v * φi v) - (∫ v in Bᶜ, G v * linL M φi v) +
        ∫ v in B, G v * linL M φo v := by
      rw [hpoly, ← hcoll, ← h1]; ring
    change |∫ v in B, G v * F v| ≤ _
    rw [h2]
    have n1 : 0 ≤ k * (y + R ^ 3 * t) := by positivity
    have n2 : 0 ≤ R ^ 3 * t := by positivity
    have l1 : 258 * K₁ * (1 + 8 * T) * (k * (y + R ^ 3 * t)) ≤ K * (k * (y + R ^ 3 * t)) := mul_le_mul_of_nonneg_right (by linarith only [hK, k1, k2, k3, k4, k5, k6, pT]) n1
    have l2 : (C₂ * K₁ * T + 8 * (C₂ * K₁) * (2 * T)) * (R ^ 3 * t) ≤ K * (R ^ 3 * t) := mul_le_mul_of_nonneg_right (by linarith only [hK, k1, k2, k3, k4, k5, k6, pT]) n2
    have l3 : K * k * (y + R ^ 3 * t) = K * (k * (y + R ^ 3 * t)) := by ring
    rw [l3]
    have r1 := abs_le.1 hcs'
    have r2 := abs_le.1 hs1
    have r3 := abs_le.1 hr1
    have r4 := abs_le.1 hr2
    rw [abs_le]
    constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, l1, l2]
  · have h1 := quad_crude hg.meas ig him hiS
    refine h1.trans ?_
    have h2 : (∫ v, ang v * |g v|) ^ 2 ≤ m ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)) (by linarith) 2
    calc 8 * (S * R ^ 3) ^ 2 * (∫ v, ang v * |g v|) ^ 2 ≤ 8 * (S * R ^ 3) ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * S ^ 2 * m ^ 2 * R ^ 6 := by ring
      _ ≤ K * R ^ 6 := mul_le_mul_of_nonneg_right (by linarith only [hK, k1, k2, k3, k4, k5, k6, pT]) (by positivity)
  · have hHm := bigPart_meas hg.meas hMm
    have hH0 := bigPart_nonneg (g := g) (M := M) fun v => (hMpos v).le
    have hHabs : ∀ v, |bigPart g M v| = bigPart g M v := fun v => abs_of_nonneg (hH0 v)
    have hHG : ∀ v, bigPart g M v ≤ |G v| := bigPart_le
    have iH' : Integrable fun v => ang v * bigPart g M v := by
      refine iG.mono' (hang.mul hHm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (hH0 v))]
      exact mul_le_mul_of_nonneg_left (hHG v) (ang_pos v).le
    have iH : Integrable fun v => ang v * |bigPart g M v| := by simpa only [hHabs] using iH'
    have h1 := quad_split hg.meas hg.nonneg hMm (fun v => (hMpos v).le) hHm hH0 (bigPart_split fun v => (hMpos v).le) iM iH hpost him hiS
    have iH4 := i4 hHm hH0 iH'
    set j := ∫ v in B, ang v ^ 4 * bigPart g M v with hj
    have hj0 : 0 ≤ j := integral_nonneg fun v => mul_nonneg (pow_pos (ang_pos v) 4).le (hH0 v)
    set h := ∫ v, ang v * |bigPart g M v| with hh
    have hh0 : 0 ≤ h := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
    have hhk : h ≤ k := integral_mono iH iG fun v => by
      change ang v * |bigPart g M v| ≤ ang v * |G v|
      rw [hHabs]; exact mul_le_mul_of_nonneg_left (hHG v) (ang_pos v).le
    have hhj : h ≤ j + T * t := by
      rw [hh, ← integral_add_compl (μ := volume) hBm iH]
      refine add_le_add ?_ (le_trans ?_ hf2)
      · refine integral_mono iH.integrableOn iH4 fun v => ?_
        change ang v * |bigPart g M v| ≤ ang v ^ 4 * bigPart g M v
        rw [hHabs]; exact mul_le_mul_of_nonneg_right (hang14 v) (hH0 v)
      · refine integral_mono iH.integrableOn iG.integrableOn fun v => ?_
        change ang v * |bigPart g M v| ≤ ang v * |G v|
        rw [hHabs]; exact mul_le_mul_of_nonneg_left (hHG v) (ang_pos v).le
    -- the energy of the cut-off function
    have hen2 : (∫ v, ang v * (M v * φi v ^ 2)) ≤ K₁ * ∫ v in B, M v * (F v ^ 2 / ang v) := by
      have iφ : Integrable fun v => ang v * (M v * φ v ^ 2) := by
        obtain ⟨i7, -⟩ := (max_moments hP 7).choose_spec.2 a U θ hb
        refine (i7.const_mul (K₁ ^ 2)).mono' (hang.mul (hMm.mul (hφm.pow_const 2))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        have h2 := ang_pos v
        have h3 := hMpos v
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h4 : φ v ^ 2 ≤ (K₁ * ang v ^ 3) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφb v) 2
        calc _ ≤ ang v * (M v * (K₁ * ang v ^ 3) ^ 2) := by gcongr
          _ = _ := by ring
      have iφi : Integrable fun v => ang v * (M v * φi v ^ 2) := by
        refine iφ.mono' (hang.mul (hMm.mul (him.pow_const 2))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        have h2 := ang_pos v
        have h3 := hMpos v
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hv : v ∈ B
        · rw [hφi, indicator_of_mem hv]
        · rw [hφi, indicator_of_notMem hv, zero_pow two_ne_zero, mul_zero, mul_zero]; positivity
      have h2 : (∫ v, ang v * (M v * φi v ^ 2)) ≤ ∫ v, ang v * (M v * φ v ^ 2) := by
        refine integral_mono iφi iφ fun v => ?_
        have h2 := ang_pos v
        have h3 := hMpos v
        by_cases hv : v ∈ B
        · rw [hφi, indicator_of_mem hv]
        · rw [hφi, indicator_of_notMem hv, zero_pow two_ne_zero, mul_zero, mul_zero]; positivity
      refine (h2.trans hen).trans (le_of_eq ?_)
      rw [← integral_indicator hBm]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      by_cases hv : v ∈ B
      · simp only [indicator_of_mem hv]
      · simp only [indicator_of_notMem hv]; ring
    have hJ0 : 0 ≤ ∫ v in B, M v * (F v ^ 2 / ang v) :=
      integral_nonneg fun v => mul_nonneg (hMpos v).le (div_nonneg (sq_nonneg _) (ang_pos v).le)
    have mM0 : 0 ≤ ∫ v, ang v * |M v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
    refine h1.trans ?_
    have hmC : (∫ v, ang v * |M v|) ≤ m := by linarith
    have b1 : 32 * ((∫ v, ang v * (M v * φi v ^ 2)) * ∫ v, ang v * |M v|) ≤ 32 * K₁ * m * ∫ v in B, M v * (F v ^ 2 / ang v) := by
      calc _ ≤ 32 * ((K₁ * ∫ v in B, M v * (F v ^ 2 / ang v)) * m) := by gcongr
        _ = _ := by ring
    have b2 : 32 * (S * R ^ 3) ^ 2 * ((2 * (∫ v, ang v * |M v|) + h) * h) ≤ 32 * S ^ 2 * (3 * m) * (1 + T) * (R ^ 6 * (j + t)) := by
      have h2 : 2 * (∫ v, ang v * |M v|) + h ≤ 3 * m := by linarith
      have h3 : h ≤ (1 + T) * (j + t) := by
        have : 0 ≤ T * j := by positivity
        linarith
      calc _ ≤ 32 * (S * R ^ 3) ^ 2 * ((3 * m) * ((1 + T) * (j + t))) := by gcongr
        _ = _ := by ring
    have b3 : 32 * K₁ * m * (∫ v in B, M v * (F v ^ 2 / ang v)) ≤ K * ∫ v in B, M v * (F v ^ 2 / ang v) :=
      mul_le_mul_of_nonneg_right (by linarith only [hK, k1, k2, k3, k4, k5, k6, pT]) hJ0
    have b4 : 32 * S ^ 2 * (3 * m) * (1 + T) * (R ^ 6 * (j + t)) ≤ K * (R ^ 6 * (j + t)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hK, k1, k2, k3, k4, k5, k6, pT]) (by positivity)
    have b5 : K * R ^ 6 * (j + t) = K * (R ^ 6 * (j + t)) := by ring
    rw [b5]
    linarith only [b1, b2, b3, b4]

end GasFollowsEuler.NearDual

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoNearAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# Near equilibrium: the absorption

The duality estimate (7.13) in its final form, and the moments of the Maxwellian on a ball.
-/

namespace GasFollowsEuler.NearDual

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology

/-! ### The absorption, only numbers -/

lemma absorb {K D E t y k j R : ℝ} (hK : 1 ≤ K) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hE : 0 ≤ E) (ht : t = D + E) (hy0 : 0 ≤ y) (hj0 : 0 ≤ j)
    (hk0 : 0 ≤ k) (hR : 1 ≤ R) (hky : k ≤ y + K * t) (hsmall : K * k ≤ 1 / 2)
    (h1 : ∃ q ≥ (0 : ℝ), y ≤ Real.sqrt (D * q) + K * k * (y + R ^ 3 * t) + K * (R ^ 3 * t) ∧ q ≤ K * R ^ 6)
    (h2 : ∃ q ≥ (0 : ℝ), j ≤ Real.sqrt (D * q) + K * k * (y + R ^ 3 * t) + K * (R ^ 3 * t) ∧ q ≤ 9 * K * R ^ 6 * (j + t)) :
    K * k * (y + R ^ 3 * t) + K * (R ^ 3 * t) ≤ 99 * K ^ 4 * (R ^ 6 * D + R ^ 3 * E + (R ^ 3 * E) ^ 2) ∧
      j + t ≤ 209 * K ^ 4 * (R ^ 6 * D + R ^ 3 * E + (R ^ 3 * E) ^ 2) := by
  have hK0 : 0 < K := by linarith
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hR36 : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hs0 := Real.sqrt_nonneg D
  have hs2 := Real.sq_sqrt hD0
  have hs1 : Real.sqrt D ≤ 1 := by simpa using Real.sqrt_le_sqrt hD1
  have hDs : D ≤ Real.sqrt D := by nlinarith only [hs0, hs1, hs2]
  obtain ⟨x, hx⟩ : ∃ z, z = R ^ 3 * Real.sqrt D := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = R ^ 3 * E := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z, z = R ^ 3 * t := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hx2 : x ^ 2 = R ^ 6 * D := by rw [hx, mul_pow, hs2]; ring
  have hwx : w ≤ x + e := by
    rw [hw, hx, he, ht, mul_add]
    have := mul_le_mul_of_nonneg_left hDs (show 0 ≤ R ^ 3 by positivity)
    linarith
  have hwx2 : w ≤ x ^ 2 + e := by
    rw [hw, hx2, he, ht, mul_add]
    have := mul_le_mul_of_nonneg_right hR36 hD0
    linarith
  have htw : t ≤ w := by rw [hw]; exact le_mul_of_one_le_left ht0 hR3
  rw [← hx2, ← he, ← hw]
  rw [← hw] at h1 h2
  have hyw0 : 0 ≤ y + w := by positivity
  obtain ⟨q₁, hq₁, b1, b2⟩ := h1
  obtain ⟨q₂, hq₂, c1, c2⟩ := h2
  have s1 : Real.sqrt (D * q₁) ≤ K * x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc D * q₁ ≤ D * (K * R ^ 6) := mul_le_mul_of_nonneg_left b2 hD0
      _ = K * x ^ 2 := by rw [hx2]; ring
      _ ≤ (K * K) * x ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hK]) (sq_nonneg x)
      _ = _ := by ring
  have hhalf : K * k * (y + w) ≤ 1 / 2 * (y + w) := mul_le_mul_of_nonneg_right hsmall hyw0
  have hKx : x ≤ K * x := le_mul_of_one_le_left hx0 hK
  have hKe : e ≤ K * e := le_mul_of_one_le_left he0 hK
  have hKw : K * w ≤ K * x + K * e := by
    have := mul_le_mul_of_nonneg_left hwx hK0.le
    linarith
  have y1 : y + w ≤ 7 * K * (x + e) := by
    have : 0 ≤ K * e := by positivity
    have : 0 ≤ K * x := by positivity
    linarith
  have y2 : k ≤ 7 * K ^ 2 * (x + e) := by
    have h3 : k ≤ K * (y + w) := by
      have h4 : K * t ≤ K * w := mul_le_mul_of_nonneg_left htw hK0.le
      have h5 : y ≤ K * y := le_mul_of_one_le_left hy0 hK
      linarith
    calc k ≤ K * (y + w) := h3
      _ ≤ K * (7 * K * (x + e)) := mul_le_mul_of_nonneg_left y1 hK0.le
      _ = _ := by ring
  have hK4 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one _).symm
      _ ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have hK41 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hZ0 : 0 ≤ x ^ 2 + e + e ^ 2 := by positivity
  have p1 : K * k * (y + w) + K * w ≤ 99 * K ^ 4 * (x ^ 2 + e + e ^ 2) := by
    have h3 : K * k * (y + w) ≤ 49 * K ^ 4 * (x + e) ^ 2 := by
      calc K * k * (y + w) ≤ K * (7 * K ^ 2 * (x + e)) * (7 * K * (x + e)) := by gcongr
        _ = _ := by ring
    have h4 : (x + e) ^ 2 ≤ 2 * (x ^ 2 + e ^ 2) := by nlinarith only [sq_nonneg (x - e)]
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 49 * K ^ 4 by positivity)
    have h6 : K * w ≤ K ^ 4 * (x ^ 2 + e) := mul_le_mul hK4 hwx2 hw0 (by positivity)
    have h7 : 0 ≤ K ^ 4 * e := by positivity
    have h8 : 0 ≤ K ^ 4 * e ^ 2 := by positivity
    linarith
  refine ⟨p1, ?_⟩
  have hjt : 0 ≤ j + t := by positivity
  have s2 : Real.sqrt (D * q₂) ≤ 1 / 2 * (j + t) + 9 / 2 * K * x ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc D * q₂ ≤ D * (9 * K * R ^ 6 * (j + t)) := mul_le_mul_of_nonneg_left c2 hD0
      _ = 9 * K * x ^ 2 * (j + t) := by rw [hx2]; ring
      _ ≤ _ := by nlinarith only [sq_nonneg (1 / 2 * (j + t) - 9 / 2 * K * x ^ 2)]
  have h9 : K * x ^ 2 ≤ K ^ 4 * (x ^ 2 + e + e ^ 2) := by
    refine mul_le_mul hK4 ?_ (sq_nonneg x) (by positivity)
    linarith [sq_nonneg e]
  have h10 : t ≤ K ^ 4 * (x ^ 2 + e + e ^ 2) := by
    calc t ≤ x ^ 2 + e + e ^ 2 := by linarith [sq_nonneg e]
      _ ≤ _ := le_mul_of_one_le_left hZ0 hK41
  linarith

lemma final_real {K D q JM J Cs R u Z : ℝ} (hK : 1 ≤ K) (hD0 : 0 ≤ D) (hJM : 0 ≤ JM) (hJ : JM ≤ J) (hCs : 1 ≤ Cs) (hJC : JM ≤ Cs)
    (hu0 : 0 ≤ u) (hu : u ≤ 209 * K ^ 4 * Z) (hZ : R ^ 6 * D ≤ Z) (hR : 1 ≤ R)
    (hq : q ≤ K * JM + K * R ^ 6 * u) :
    Real.sqrt (D * q) ≤ K * Cs * Real.sqrt D * min 1 (Real.sqrt J) + 209 * K ^ 5 * Z := by
  have hK0 : 0 < K := by linarith
  have hJ0 : 0 ≤ J := hJM.trans hJ
  have hZ0 : 0 ≤ Z := (by positivity : (0 : ℝ) ≤ R ^ 6 * D).trans hZ
  have hs0 := Real.sqrt_nonneg D
  have hs2 := Real.sq_sqrt hD0
  have hm0 : 0 ≤ min 1 (Real.sqrt J) := le_min zero_le_one (Real.sqrt_nonneg _)
  have a1 : D * (K * JM) ≤ (K * Cs * Real.sqrt D * min 1 (Real.sqrt J)) ^ 2 := by
    have h1 : JM ≤ Cs * min 1 (Real.sqrt J) ^ 2 := by
      rcases le_total 1 (Real.sqrt J) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h, Real.sq_sqrt hJ0]
        exact hJ.trans (le_mul_of_one_le_left hJ0 hCs)
    calc D * (K * JM) ≤ D * (K * (Cs * min 1 (Real.sqrt J) ^ 2)) := by gcongr
      _ = (K * Cs) * (D * min 1 (Real.sqrt J) ^ 2) := by ring
      _ ≤ (K * Cs) ^ 2 * (D * min 1 (Real.sqrt J) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 1 ≤ K * Cs := one_le_mul_of_one_le_of_one_le hK hCs
          nlinarith only [this]
      _ = _ := by rw [mul_pow (K * Cs * Real.sqrt D), mul_pow (K * Cs), hs2]; ring
  have a2 : D * (K * R ^ 6 * u) ≤ (209 * K ^ 5 * Z) ^ 2 := by
    calc D * (K * R ^ 6 * u) = K * (R ^ 6 * D) * u := by ring
      _ ≤ K * Z * (209 * K ^ 4 * Z) := by gcongr
      _ = 209 * K ^ 5 * Z ^ 2 := by ring
      _ ≤ (209 * K ^ 5) ^ 2 * Z ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Z)
          have : 1 ≤ K ^ 5 := one_le_pow₀ hK
          nlinarith only [this]
      _ = _ := by ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h2 : 0 ≤ 2 * (K * Cs * Real.sqrt D * min 1 (Real.sqrt J)) * (209 * K ^ 5 * Z) := by positivity
  calc D * q ≤ D * (K * JM + K * R ^ 6 * u) := mul_le_mul_of_nonneg_left hq hD0
    _ = D * (K * JM) + D * (K * R ^ 6 * u) := by ring
    _ ≤ (K * Cs * Real.sqrt D * min 1 (Real.sqrt J)) ^ 2 + (209 * K ^ 5 * Z) ^ 2 := add_le_add a1 a2
    _ ≤ _ := by linarith

/-! ### The duality estimate -/

set_option maxHeartbeats 1600000 in
/-- **(7.13)**, with all error terms absorbed. -/
theorem duality (H : CitedInputs) :
    ∃ η > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∃ K ≥ (1 : ℝ), ∀ N : ℕ, ∃ A ≥ (1 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g →
      entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ → ∀ (a : ℝ) (U : Vec3) (θ : ℝ), |a - 1| + ‖U‖ + |θ - natTemp| ≤ η →
        (∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v)) = 0 →
        (∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v) • v) = 0 →
        (∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v) * ‖v‖ ^ 2) = 0 →
        0 < a ∧ 0 < θ ∧ ∀ ψ : Vec3 → ℝ, Measurable ψ → (∀ v, |ψ v| ≤ ang v ^ 4) →
          |∫ v in Metric.closedBall (0 : Vec3) R, (g v - maxwellian a U θ v) * ψ v| ≤
            K * Real.sqrt (entProd g).toReal *
              min 1 (Real.sqrt (∫ v in Metric.closedBall (0 : Vec3) R, (g v + maxwellian a U θ v) / ang v * ψ v ^ 2)) +
            K * R ^ 6 * (entProd g).toReal + A * (R ^ N)⁻¹ := by
  obtain ⟨P, hP, η₁, hη₁, hbox⟩ := nat_par
  obtain ⟨K, hK, R₁, hR₁, hmain⟩ := main_ineq H hP
  obtain ⟨C₇, hC₇, hM7⟩ := max_moments hP 7
  obtain ⟨Cd, hCd, hdist⟩ := wInt_maxwellian_sub_le hP (k := 1) (by norm_num)
  have hK0 : 0 < K := by linarith
  have hκ : 0 < 1 / (4 * K) := by positivity
  obtain ⟨δ, hδ, hclose⟩ := close_natMax H hκ
  have hη₂ : 0 < 1 / (4 * K * Cd) := by have : 0 < Cd := by linarith
                                        positivity
  have k1 : 0 ≤ 308 * K ^ 5 := by positivity
  have k2 : 0 ≤ K * C₇ := by positivity
  refine ⟨min η₁ (1 / (4 * K * Cd)), lt_min hη₁ hη₂, max R₁ δ⁻¹, hR₁.trans (le_max_left _ _), 1 + K * C₇ + 308 * K ^ 5, by linarith,
    fun N => ?_⟩
  obtain ⟨A, hA, hineq⟩ := hmain (N + 6)
  have hA0 : 0 < A := by linarith
  have k3 : 0 ≤ 308 * K ^ 5 * (A + A ^ 2) := by positivity
  refine ⟨1 + 308 * K ^ 5 * (A + A ^ 2), by linarith, fun R hR g hg hDs a U θ hd o0 o1 o2 => ?_⟩
  have hb := hbox a U θ (hd.trans (min_le_left _ _))
  have hnb : ParBox P 1 0 natTemp := hbox 1 0 natTemp (by simpa using hη₁.le)
  have hR1' : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR2 : 2 ≤ R := hR₁.trans hR1'
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hMpos := box_max_pos hP hb
  have hP0 : 0 < P⁻¹ := by positivity
  refine ⟨hP0.trans_le hb.ρ_ge, hP0.trans_le hb.θ_ge, ?_⟩
  obtain ⟨hky, hF⟩ := hineq R hR1' g hg hDs a U θ hb o0 o1 o2
  obtain ⟨i7, b7⟩ := hM7 a U θ hb
  have hMm : Measurable (maxwellian a U θ) := measurable_maxwellian _ _ _
  have hDfin : entProd g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDs
  have hD0 : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  have hD1 : (entProd g).toReal ≤ 1 :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hDs).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hR1))
  have hang : Measurable (ang : Vec3 → ℝ) := GasFollowsEuler.ErrDenseAux.measurable_ang
  -- `g` is close to `M`
  have hsmall : K * (∫ v, ang v * |g v - maxwellian a U θ v|) ≤ 1 / 2 := by
    have hδR : (R ^ 16)⁻¹ ≤ δ := by
      have h1 : δ⁻¹ ≤ R := (le_max_right _ _).trans hR
      calc (R ^ 16)⁻¹ ≤ R⁻¹ := by
            refine inv_anti₀ hR0 ?_
            calc R = R ^ 1 := (pow_one _).symm
              _ ≤ R ^ 16 := pow_le_pow_right₀ hR1 (by norm_num)
        _ ≤ δ := by rwa [inv_le_comm₀ hR0 hδ]
    have h1 := hclose g hg (hDs.trans (ENNReal.ofReal_le_ofReal hδR))
    have h2 := hdist a U θ 1 0 natTemp hb hnb
    have h3 : Cd * parDist a U θ 1 0 natTemp ≤ 1 / (4 * K) := by
      have h4 : parDist a U θ 1 0 natTemp ≤ 1 / (4 * K * Cd) := by
        unfold parDist; rw [sub_zero]; exact hd.trans (min_le_right _ _)
      calc _ ≤ Cd * (1 / (4 * K * Cd)) := mul_le_mul_of_nonneg_left h4 (by linarith)
        _ = _ := by have : Cd ≠ 0 := by linarith
                    field_simp
    obtain ⟨p, hp, W, hW⟩ := hg.fin
    have hgP : PBd p (max W 0) g :=
      PBd.of_adm (le_max_right _ _) ⟨hW.meas, hW.nonneg, hW.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    obtain ⟨KM, -, hMP⟩ := maxwellian_pbd hP (q := p) (by linarith)
    have hN := hMP 1 0 natTemp hnb
    have hM := hMP a U θ hb
    have j1 := (hgP.sub hN).integrable (k := 1) (by linarith)
    have j2 := (hM.sub hN).integrable (k := 1) (by linarith)
    have j3 := (hgP.sub hM).integrable (k := 1) (by linarith)
    have h5 : wInt 1 (fun v => g v - maxwellian a U θ v) ≤ wInt 1 (fun v => g v - natMax v) + wInt 1 (fun v => maxwellian a U θ v - maxwellian 1 0 natTemp v) := by
      unfold wInt
      refine le_trans (integral_mono j3 (j1.add j2) fun v => ?_) (le_of_eq (integral_add j1 j2))
      change ang v ^ (1 : ℝ) * |g v - maxwellian a U θ v| ≤ ang v ^ (1 : ℝ) * |g v - maxwellian 1 0 natTemp v| +
        ang v ^ (1 : ℝ) * |maxwellian a U θ v - maxwellian 1 0 natTemp v|
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ang_pos v).le _)
      have := abs_sub_le (g v) (maxwellian 1 0 natTemp v) (maxwellian a U θ v)
      rwa [abs_sub_comm (maxwellian 1 0 natTemp v)] at this
    have e6 : wInt 1 (fun v => g v - maxwellian a U θ v) = ∫ v, ang v * |g v - maxwellian a U θ v| := by
      unfold wInt; simp only [Real.rpow_one]
    rw [e6] at h5
    have h7 : (∫ v, ang v * |g v - maxwellian a U θ v|) ≤ 1 / (2 * K) := by
      have e7 : 1 / (4 * K) + 1 / (4 * K) = 1 / (2 * K) := by field_simp; norm_num
      linarith
    calc _ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left h7 hK0.le
      _ = _ := by field_simp
  set M := maxwellian a U θ with hMdef
  set D := (entProd g).toReal with hDdef
  set B := Metric.closedBall (0 : Vec3) R with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hk0 : 0 ≤ ∫ v, ang v * |g v - M v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  set k := ∫ v, ang v * |g v - M v| with hk
  have hy0 : 0 ≤ ∫ v in B, ang v ^ 4 * |g v - M v| := integral_nonneg fun v => mul_nonneg (pow_pos (ang_pos v) 4).le (abs_nonneg _)
  set y := ∫ v in B, ang v ^ 4 * |g v - M v| with hy
  have hH0 := bigPart_nonneg (g := g) (M := M) fun v => (hMpos v).le
  have hj0 : 0 ≤ ∫ v in B, ang v ^ 4 * bigPart g M v := integral_nonneg fun v => mul_nonneg (pow_pos (ang_pos v) 4).le (hH0 v)
  set j := ∫ v in B, ang v ^ 4 * bigPart g M v with hj
  have hE0 : 0 ≤ A * (R ^ (N + 6))⁻¹ := by positivity
  obtain ⟨t, ht⟩ : ∃ z, z = D + A * (R ^ (N + 6))⁻¹ := ⟨_, rfl⟩
  rw [← ht] at hky
  have hang4 : ∀ v : Vec3, 0 < ang v ^ 4 := fun v => pow_pos (ang_pos v) 4
  -- the test function with the sign
  have T1 : ∃ q ≥ (0 : ℝ), y ≤ Real.sqrt (D * q) + K * k * (y + R ^ 3 * t) + K * (R ^ 3 * t) ∧ q ≤ K * R ^ 6 := by
    obtain ⟨q, hq0, b1, b2, -⟩ := hF (fun v => if 0 ≤ g v - M v then ang v ^ 4 else -(ang v ^ 4))
      ((hang.pow_const 4).ite (measurableSet_le measurable_const (hg.meas.sub hMm)) (hang.pow_const 4).neg)
      (fun v => by split_ifs <;> simp [abs_of_pos (ang_pos v)])
    refine ⟨q, hq0, ?_, b2⟩
    have e1 : (∫ v in B, (g v - M v) * (if 0 ≤ g v - M v then ang v ^ 4 else -(ang v ^ 4))) = y := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      split_ifs with h
      · rw [abs_of_nonneg h, mul_comm]
      · rw [abs_of_neg (not_le.1 h)]; ring
    rw [e1, ← ht] at b1
    exact (le_abs_self _).trans b1
  -- the test function where `g ≥ 2 M`
  have hball : ∀ v ∈ B, ang v ≤ 2 * R := fun v hv => by
    rw [hB, Metric.mem_closedBall, dist_zero_right] at hv
    nlinarith only [ang_sq v, norm_nonneg v, one_le_ang v, hv, hR1]
  have iang : ∀ {h : Vec3 → ℝ} (n : ℕ), Integrable h → IntegrableOn (fun v => ang v ^ n * h v) B := fun {h} n hh =>
    IntegrableOn.continuousOn_mul (GasFollowsEuler.ErrDenseAux.continuous_ang.pow n).continuousOn hh.integrableOn (isCompact_closedBall _ _)
  have iM : Integrable M := by
    refine i7.mono' hMm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hMpos v)]
    exact le_mul_of_one_le_left (hMpos v).le (one_le_pow₀ (one_le_ang v))
  have iH : Integrable (bigPart g M) := by
    refine (hg.integrable.sub iM).norm.mono' (bigPart_meas hg.meas hMm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hH0 v)]
    exact bigPart_le v
  have T2 : ∃ q ≥ (0 : ℝ), j ≤ Real.sqrt (D * q) + K * k * (y + R ^ 3 * t) + K * (R ^ 3 * t) ∧ q ≤ 9 * K * R ^ 6 * (j + t) := by
    obtain ⟨q, hq0, b1, -, b3⟩ := hF (fun v => if 2 * M v ≤ g v then ang v ^ 4 else 0)
      ((hang.pow_const 4).ite (measurableSet_le (hMm.const_mul 2) hg.meas) measurable_const)
      (fun v => by
        split_ifs
        · rw [abs_of_pos (hang4 v)]
        · rw [abs_zero]; exact (hang4 v).le)
    rw [← ht] at b1 b3
    refine ⟨q, hq0, ?_, ?_⟩
    · have e1 : (∫ v in B, (g v - M v) * (if 2 * M v ≤ g v then ang v ^ 4 else 0)) = j := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only
        unfold bigPart
        split_ifs with h <;> ring
      rw [e1] at b1
      exact (le_abs_self _).trans b1
    · have h1 : (∫ v in B, M v * ((if 2 * M v ≤ g v then ang v ^ 4 else 0) ^ 2 / ang v)) ≤ 8 * R ^ 3 * j := by
        rw [hj, ← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (hMpos v).le (div_nonneg (sq_nonneg _) (ang_pos v).le))
          ((iang 4 iH).const_mul _) ?_
        filter_upwards [ae_restrict_mem hBm] with v hv
        have hav := ang_pos v
        unfold bigPart
        split_ifs with h
        · have h2 : M v ≤ g v - M v := by linarith
          have h3 : (ang v ^ 4) ^ 2 / ang v = ang v ^ 3 * ang v ^ 4 := by field_simp
          have h4 : ang v ^ 3 ≤ 8 * R ^ 3 := by
            calc ang v ^ 3 ≤ (2 * R) ^ 3 := pow_le_pow_left₀ hav.le (hball v hv) 3
              _ = _ := by ring
          rw [h3]
          calc M v * (ang v ^ 3 * ang v ^ 4) ≤ (g v - M v) * (8 * R ^ 3 * ang v ^ 4) :=
                mul_le_mul h2 (mul_le_mul_of_nonneg_right h4 (hang4 v).le) (by positivity) (by linarith [hMpos v])
            _ = _ := by ring
        · norm_num
      have h2 : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR1 (by norm_num)
      have ht0 : 0 ≤ t := by rw [ht]; positivity
      calc q ≤ K * (∫ v in B, M v * ((if 2 * M v ≤ g v then ang v ^ 4 else 0) ^ 2 / ang v)) + K * R ^ 6 * (j + t) := b3
        _ ≤ K * (8 * R ^ 6 * j) + K * R ^ 6 * (j + t) := by
            have h3 : 8 * R ^ 3 * j ≤ 8 * R ^ 6 * j := by gcongr
            have := mul_le_mul_of_nonneg_left (h1.trans h3) hK0.le
            linarith
        _ ≤ _ := by
            have : 0 ≤ K * R ^ 6 * t := by positivity
            linarith
  obtain ⟨a1, a2⟩ := absorb hK hD0 hD1 hE0 ht hy0 hj0 hk0 hR1 hky hsmall T1 T2
  set Z := R ^ 6 * D + R ^ 3 * (A * (R ^ (N + 6))⁻¹) + (R ^ 3 * (A * (R ^ (N + 6))⁻¹)) ^ 2 with hZ
  -- the errors
  have hZE : Z ≤ R ^ 6 * D + (A + A ^ 2) * (R ^ N)⁻¹ := by
    have hRN : 0 < R ^ N := by positivity
    have h1 : R ^ 3 * (R ^ (N + 6))⁻¹ ≤ (R ^ N)⁻¹ := by
      rw [pow_add, mul_inv]
      have h2 : R ^ 3 * (R ^ 6)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_right₀ hR1 (by norm_num)
      calc R ^ 3 * ((R ^ N)⁻¹ * (R ^ 6)⁻¹) = (R ^ N)⁻¹ * (R ^ 3 * (R ^ 6)⁻¹) := by ring
        _ ≤ (R ^ N)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := mul_one _
    have h3 : R ^ 3 * (A * (R ^ (N + 6))⁻¹) ≤ A * (R ^ N)⁻¹ := by
      calc _ = A * (R ^ 3 * (R ^ (N + 6))⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hA0.le
    have h4 : (R ^ 3 * (A * (R ^ (N + 6))⁻¹)) ^ 2 ≤ A ^ 2 * (R ^ N)⁻¹ := by
      calc _ ≤ (A * (R ^ N)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = A ^ 2 * (R ^ N)⁻¹ * (R ^ N)⁻¹ := by ring
        _ ≤ A ^ 2 * (R ^ N)⁻¹ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hR1)) (by positivity)
        _ = _ := mul_one _
    rw [hZ]
    linarith
  have hZD : R ^ 6 * D ≤ Z := by
    rw [hZ]
    have : 0 ≤ R ^ 3 * (A * (R ^ (N + 6))⁻¹) := by positivity
    linarith [sq_nonneg (R ^ 3 * (A * (R ^ (N + 6))⁻¹))]
  have hZ0 : 0 ≤ Z := (by positivity : (0 : ℝ) ≤ R ^ 6 * D).trans hZD
  intro ψ hψ hψb
  obtain ⟨q, hq0, b1, -, b3⟩ := hF ψ hψ hψb
  rw [← ht] at b1 b3
  have hψ2 : ∀ v, ψ v ^ 2 ≤ ang v ^ 8 := fun v => by
    calc ψ v ^ 2 = |ψ v| ^ 2 := (sq_abs _).symm
      _ ≤ (ang v ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hψb v) 2
      _ = _ := by ring
  have hψ3 : ∀ v, ψ v ^ 2 / ang v ≤ ang v ^ 7 := fun v => by
    rw [div_le_iff₀ (ang_pos v)]
    calc ψ v ^ 2 ≤ ang v ^ 8 := hψ2 v
      _ = _ := by ring
  have iMψ : IntegrableOn (fun v => M v * (ψ v ^ 2 / ang v)) B := by
    refine (Integrable.mono' i7 (hMm.mul ((hψ.pow_const 2).div hang)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)).integrableOn
    change ‖M v * (ψ v ^ 2 / ang v)‖ ≤ ang v ^ 7 * M v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hMpos v).le (div_nonneg (sq_nonneg _) (ang_pos v).le)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ3 v) (hMpos v).le
  have igψ : IntegrableOn (fun v => g v * (ψ v ^ 2 / ang v)) B := by
    refine Integrable.mono' (iang 7 hg.integrable) (hg.meas.mul ((hψ.pow_const 2).div hang)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    change ‖g v * (ψ v ^ 2 / ang v)‖ ≤ ang v ^ 7 * g v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg.nonneg v) (div_nonneg (sq_nonneg _) (ang_pos v).le)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ3 v) (hg.nonneg v)
  have hJ0 : 0 ≤ ∫ v in B, M v * (ψ v ^ 2 / ang v) :=
    integral_nonneg fun v => mul_nonneg (hMpos v).le (div_nonneg (sq_nonneg _) (ang_pos v).le)
  have hJC : (∫ v in B, M v * (ψ v ^ 2 / ang v)) ≤ C₇ := by
    refine le_trans ?_ ((setIntegral_le_integral (s := B) i7 (Eventually.of_forall fun v => mul_nonneg (pow_pos (ang_pos v) 7).le (hMpos v).le)).trans b7)
    refine integral_mono iMψ i7.integrableOn fun v => ?_
    change M v * (ψ v ^ 2 / ang v) ≤ ang v ^ 7 * M v
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ3 v) (hMpos v).le
  have hJJ : (∫ v in B, M v * (ψ v ^ 2 / ang v)) ≤ ∫ v in B, (g v + M v) / ang v * ψ v ^ 2 := by
    have e1 : (fun v => (g v + M v) / ang v * ψ v ^ 2) = fun v => g v * (ψ v ^ 2 / ang v) + M v * (ψ v ^ 2 / ang v) := by
      funext v; ring
    rw [e1, integral_add igψ iMψ]
    have : 0 ≤ ∫ v in B, g v * (ψ v ^ 2 / ang v) :=
      integral_nonneg fun v => mul_nonneg (hg.nonneg v) (div_nonneg (sq_nonneg _) (ang_pos v).le)
    linarith
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hfin := final_real hK hD0 hJ0 hJJ hC₇ hJC (add_nonneg hj0 ht0) a2 hZD hR1 b3
  have hm0 : 0 ≤ Real.sqrt D * min 1 (Real.sqrt (∫ v in B, (g v + M v) / ang v * ψ v ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_min zero_le_one (Real.sqrt_nonneg _))
  refine b1.trans ?_
  have hK45 : K ^ 4 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
  have c1 : 99 * K ^ 4 * Z + 209 * K ^ 5 * Z ≤ 308 * K ^ 5 * Z := by
    have := mul_le_mul_of_nonneg_right hK45 hZ0
    linarith
  have c2 : 308 * K ^ 5 * Z ≤ 308 * K ^ 5 * (R ^ 6 * D) + 308 * K ^ 5 * (A + A ^ 2) * (R ^ N)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hZE k1
    linarith
  have c3 : 0 ≤ (1 + K * C₇) * (R ^ 6 * D) := by positivity
  have c4 : 0 ≤ (1 + 308 * K ^ 5) * (Real.sqrt D * min 1 (Real.sqrt (∫ v in B, (g v + M v) / ang v * ψ v ^ 2))) :=
    mul_nonneg (by linarith) hm0
  have c5 : 0 ≤ (R ^ N)⁻¹ := by positivity
  linarith only [hfin, a1, c1, c2, c3, c4, c5]

/-! ### The Maxwellian on the ball -/

/-- An integral against a Maxwellian in the units of this Maxwellian. -/
lemma max_avg {P a θ : ℝ} {U : Vec3} (hP : 1 ≤ P) (hb : ParBox P a U θ) (h : Vec3 → ℝ) :
    (∫ v, h v * maxwellian a U θ v) = a * LinInv.avg (fun z => h (Real.sqrt θ • z + U)) := by
  obtain ⟨hl, hlθ, -, -, ha⟩ := box_lam hP hb
  have hθe : maxwellian a U θ = maxwellian a U (Real.sqrt θ ^ 2) := by rw [hlθ]
  rw [hθe, LinInv.integral_map _ hl U]
  unfold LinInv.avg
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [max_map a hl]
  field_simp

/-- A function whose integral against the Maxwellian is zero has a small integral over a large ball. -/
lemma ball_small {P : ℝ} (hP : 1 ≤ P) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ → ∀ h : Vec3 → ℝ, Measurable h → (∀ v, |h v| ≤ 8 * ang v ^ 3) →
      LinInv.avg (fun z => h (Real.sqrt θ • z + U)) = 0 → ∀ R ≥ (2 : ℝ),
        |∫ v in Metric.closedBall (0 : Vec3) R, h v * maxwellian a U θ v| ≤ C * (R ^ N)⁻¹ := by
  obtain ⟨C, hC, hM⟩ := max_moments hP (N + 3)
  refine ⟨8 * C, by linarith, fun a U θ hb h hh hhb h0 R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hMpos := box_max_pos hP hb
  obtain ⟨i1, b1⟩ := hM a U θ hb
  have hMm : Measurable (maxwellian a U θ) := measurable_maxwellian _ _ _
  have hang3 : ∀ v : Vec3, ang v ^ 3 ≤ ang v ^ (N + 3) := fun v => pow_le_pow_right₀ (one_le_ang v) (by omega)
  have ih : Integrable fun v => h v * maxwellian a U θ v := by
    refine (i1.const_mul 8).mono' (hh.mul hMm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hMpos v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hhb v).trans (mul_le_mul_of_nonneg_left (hang3 v) (by norm_num))) (hMpos v).le
  have h1 := integral_add_compl (μ := volume) (s := Metric.closedBall (0 : Vec3) R) Metric.isClosed_closedBall.measurableSet ih
  rw [max_avg hP hb, h0, mul_zero] at h1
  have h2 : (∫ v in Metric.closedBall (0 : Vec3) R, h v * maxwellian a U θ v) =
      -∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, h v * maxwellian a U θ v := by linarith
  rw [h2, abs_neg]
  have h3 : |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, h v * maxwellian a U θ v| ≤
      ∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, 8 * (R ^ N)⁻¹ * (ang v ^ (N + 3) * maxwellian a U θ v) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i1.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with v hv
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hMpos v), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hhb v).trans ?_) (hMpos v).le
    have h4 : R ^ N ≤ ang v ^ N := pow_le_pow_left₀ hR0.le (hv.le.trans (norm_le_ang v)) N
    have h5 : 1 ≤ (R ^ N)⁻¹ * ang v ^ N := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact h4
    have h6 := pow_pos (ang_pos v) 3
    calc 8 * ang v ^ 3 = 8 * (1 * ang v ^ 3) := by ring
      _ ≤ 8 * ((R ^ N)⁻¹ * ang v ^ N * ang v ^ 3) := by gcongr
      _ = _ := by rw [pow_add]; ring
  refine h3.trans ?_
  rw [integral_const_mul]
  have h7 : (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ang v ^ (N + 3) * maxwellian a U θ v) ≤ C :=
    (setIntegral_le_integral i1 (Eventually.of_forall fun v => mul_nonneg (pow_pos (ang_pos v) _).le (hMpos v).le)).trans b1
  calc _ ≤ 8 * (R ^ N)⁻¹ * C := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

/-- The first moments, the heat flux and the stress of the Maxwellian relative to its mean velocity, over a large ball. -/
theorem center_tail :
    ∃ η > (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (1 : ℝ), ∀ R ≥ (2 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), |a - 1| + ‖U‖ + |θ - natTemp| ≤ η →
      0 < a ∧ 0 < θ ∧ ‖U‖ ≤ 1 ∧
      |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * maxwellian a U θ v| ≤ C * (R ^ N)⁻¹ ∧
      |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * ‖v - U‖ ^ 2 * maxwellian a U θ v| +
        |∫ v in Metric.closedBall (0 : Vec3) R, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * maxwellian a U θ v| +
        (|∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 1 - U 1) * maxwellian a U θ v| +
          |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 2 - U 2) * maxwellian a U θ v|) ≤ C * (R ^ N)⁻¹ := by
  obtain ⟨P, hP, η₁, hη₁, hbox⟩ := nat_par
  refine ⟨min η₁ 1, lt_min hη₁ one_pos, fun N => ?_⟩
  obtain ⟨C, hC, h⟩ := ball_small hP N
  refine ⟨4 * C, by linarith, fun R hR a U θ hd => ?_⟩
  have hb := hbox a U θ (hd.trans (min_le_left _ _))
  have hU : ‖U‖ ≤ 1 := by
    have h1 := hd.trans (min_le_right _ _)
    linarith [abs_nonneg (a - 1), abs_nonneg (θ - natTemp)]
  obtain ⟨hl, -, -, -, ha⟩ := box_lam hP hb
  have hθ : 0 < θ := (by positivity : (0 : ℝ) < P⁻¹).trans_le hb.θ_ge
  have hE : 0 ≤ (R ^ N)⁻¹ := by positivity
  -- the size of the polynomials
  have n1 : ∀ v : Vec3, ‖v - U‖ ≤ 2 * ang v := fun v => by
    have h1 := norm_sub_le v U
    have h2 := norm_le_ang v
    have h3 := one_le_ang v
    linarith
  have nc : ∀ (v : Vec3) (i : Fin 3), |v i - U i| ≤ ‖v - U‖ := fun v i => by
    have := LinInv.coord_le (v - U) i
    simpa only [PiLp.sub_apply] using this
  have hp : ∀ (v : Vec3) (x : ℝ) (n : ℕ), n ≤ 3 → |x| ≤ ‖v - U‖ ^ n → |x| ≤ 8 * ang v ^ 3 := fun v x n hn hx => by
    have h3 := one_le_ang v
    calc |x| ≤ ‖v - U‖ ^ n := hx
      _ ≤ (2 * ang v) ^ n := pow_le_pow_left₀ (norm_nonneg _) (n1 v) n
      _ ≤ (2 * ang v) ^ 3 := pow_le_pow_right₀ (by linarith) hn
      _ = _ := by ring
  have hcz : ∀ (z : Vec3) (i : Fin 3), (Real.sqrt θ • z + U) i - U i = Real.sqrt θ * z i := fun z i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hnz : ∀ z : Vec3, ‖Real.sqrt θ • z + U - U‖ ^ 2 = Real.sqrt θ ^ 2 * ‖z‖ ^ 2 := fun z => by
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_pow]
  have t0 := h a U θ hb (fun v => v 0 - U 0) (by fun_prop) (fun v => hp v _ 1 (by norm_num) (by rw [pow_one]; exact nc v 0))
    (by
      simp only [hcz]
      rw [LinInv.avg_smul, LinInv.avg_coord, mul_zero]) R hR
  have t1 := h a U θ hb (fun v => (v 0 - U 0) * ‖v - U‖ ^ 2) (by fun_prop) (fun v => hp v _ 3 le_rfl (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - U‖)]
      calc _ ≤ ‖v - U‖ * ‖v - U‖ ^ 2 := mul_le_mul_of_nonneg_right (nc v 0) (sq_nonneg _)
        _ = _ := by ring))
    (by
      simp only [hcz, hnz]
      refine LinInv.avg_odd fun z => ?_
      rw [norm_neg]
      simp only [PiLp.neg_apply]
      ring) R hR
  have t2 := h a U θ hb (fun v => (v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) (by fun_prop) (fun v => hp v _ 2 (by norm_num) (by
      have h1 : (v 0 - U 0) ^ 2 ≤ ‖v - U‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (nc v 0) 2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v 0 - U 0), sq_nonneg ‖v - U‖]))
    (by
      simp only [hcz, hnz]
      have e1 : ∀ z : Vec3, (Real.sqrt θ * z 0) ^ 2 - Real.sqrt θ ^ 2 * ‖z‖ ^ 2 / 3 = Real.sqrt θ ^ 2 * (z 0 * z 0) - Real.sqrt θ ^ 2 / 3 * ‖z‖ ^ 2 := fun z => by ring
      rw [LinInv.avg_congr e1, LinInv.avg_sub ((LinInv.gr_coord2 0 0).smul _) (LinInv.gr_sq.smul _) (by norm_num) (by norm_num),
        LinInv.avg_smul, LinInv.avg_smul, LinInv.avg_coord2, LinInv.avg_sq, if_pos rfl]
      ring) R hR
  have off : ∀ i : Fin 3, i ≠ 0 → |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v i - U i) * maxwellian a U θ v| ≤ C * (R ^ N)⁻¹ := fun i hi =>
    h a U θ hb (fun v => (v 0 - U 0) * (v i - U i)) (by fun_prop) (fun v => hp v _ 2 (by norm_num) (by
      rw [abs_mul, sq]
      exact mul_le_mul (nc v 0) (nc v i) (abs_nonneg _) (norm_nonneg _)))
    (by
      simp only [hcz]
      have e1 : ∀ z : Vec3, Real.sqrt θ * z 0 * (Real.sqrt θ * z i) = Real.sqrt θ ^ 2 * (z 0 * z i) := fun z => by ring
      rw [LinInv.avg_congr e1, LinInv.avg_smul, LinInv.avg_coord2, if_neg (Ne.symm hi), mul_zero]) R hR
  have t3 := off 1 (by decide)
  have t4 := off 2 (by decide)
  have hCE : 0 ≤ C * (R ^ N)⁻¹ := by positivity
  refine ⟨ha, hθ, hU, by linarith, by linarith⟩

end GasFollowsEuler.NearDual

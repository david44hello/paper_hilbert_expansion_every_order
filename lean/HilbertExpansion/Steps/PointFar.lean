-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointForms

public import GasFollowsEuler.Steps.TwoFluxBound

public import GasFollowsEuler.Steps.TwoFlowFlux

import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Function.EssSup

@[expose] public section

/-!
# The pointwise bound for far gas (Proposition 4.2)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `𝖨 ≤ ∫ 𝖩 - θ̄ 𝔇 + θ̄ |∫ Q ψ|`, from the definition of `iRate`. -/
private lemma far_split {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ} (hg : VelFin g)
    (hD : entProd g ≠ ⊤) (hθ : 0 ≤ F.θ t y') :
    F.iRate Y t x y' g ≤ (∫ v, F.jRate Y t x y' g v) - F.θ t y' * (entProd g).toReal +
      F.θ t y' * |∫ v, Q g v * (F.hat Y t x y').ψ v| := by
  have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (∫ v, Q g v * (F.hat Y t x y').ψ v)) hθ
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (∫ v, Q g v * (F.hat Y t x y').ψ v)) hθ
  first
    | unfold Approx.iRate
      linarith only [h1, h2]

private lemma far_meas {g : Vec3 → ℝ} (hg : VelFin g) : Measurable g ∧ ∀ v, 0 ≤ g v := by
  first
    | exact ⟨hg.1, hg.2.1⟩
    | exact ⟨hg.meas, hg.nonneg⟩
    | exact ⟨hg.measurable, hg.nonneg⟩
    | exact ⟨hg.1, hg.2⟩
    | exact ⟨hg.2.1, hg.1⟩
    | obtain ⟨p, hp, W, h⟩ := hg
      exact ⟨h.meas, h.nonneg⟩
    | obtain ⟨p, W, hp, h⟩ := hg
      exact ⟨h.meas, h.nonneg⟩

private lemma far_ang (v : Vec3) : 1 ≤ ang v ∧ ‖v‖ ≤ ang v := by
  first
    | exact ⟨one_le_ang v, norm_le_ang v⟩
    | unfold ang
      exact ⟨Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg ‖v‖]),
        (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith only [sq_nonneg ‖v‖]))⟩
    | unfold ang angR
      exact ⟨Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg ‖v‖]),
        (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith only [sq_nonneg ‖v‖]))⟩

private lemma far_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
    | unfold ang angR
      exact Real.sq_sqrt (by positivity)

private lemma far_ang_meas : Measurable fun v : Vec3 => ang v ^ 2 := by
  first
    | have h : (fun v : Vec3 => ang v ^ 2) = fun v => 1 + ‖v‖ ^ 2 := funext far_ang_sq
      rw [h]
      exact (continuous_const.add (continuous_norm.pow 2)).measurable

/-- A finite weighted supremum is a bound almost everywhere. -/
private lemma far_sup {p : ℝ} {g : Vec3 → ℝ}
    (h : essSup (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) volume ≠ ⊤) :
    ∃ W : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ W := by
  first
    | have h1 := ENNReal.ae_le_essSup (μ := (volume : Measure Vec3))
        (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))
      refine ⟨(essSup (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) volume).toReal, ?_⟩
      filter_upwards [h1] with v hv
      exact (ENNReal.ofReal_le_iff_le_toReal h).1 hv

/-- OPEN (if the guess of the definition of `VelFin` fails). The finite norm, written with numbers. -/
private lemma far_norm {g : Vec3 → ℝ} (hg : VelFin g) :
    ∃ p > (5 : ℝ), ∃ W : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ W := by
  first
    | obtain ⟨p, hp, W, h⟩ := hg
      exact ⟨p, by linarith, far_sup (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.bound)⟩
    | obtain ⟨p, W, hp, h⟩ := hg
      exact ⟨p, by linarith, far_sup (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.bound)⟩
    | obtain ⟨p, hp, W, hW, h⟩ := hg
      exact ⟨p, by linarith, far_sup (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.bound)⟩
    | obtain ⟨W, p, hp, h⟩ := hg
      exact ⟨p, by linarith, far_sup (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.bound)⟩
    | obtain ⟨hm, h0, p, hp, h⟩ := hg
      exact ⟨p, by linarith, far_sup h.ne⟩
    | obtain ⟨hm, h0, p, hp, h⟩ := hg
      exact ⟨p, by linarith, far_sup h⟩
    | obtain ⟨hm, h0, p, hp, W, h⟩ := hg
      exact ⟨p, by linarith, far_sup (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)⟩
    | obtain ⟨p, hp, hm, h0, h⟩ := hg
      exact ⟨p, by linarith, far_sup h.ne⟩
    | obtain ⟨p, hp, hm, h0, h⟩ := hg
      exact ⟨p, by linarith, far_sup h⟩

private lemma far_pt_norm {a s p W x : ℝ} (ha : 1 ≤ a) (has : a ^ 2 = s) (hp : 5 < p) (hx : 0 ≤ x)
    (h : a ^ p * |x| ≤ W) : a ^ 2 * x ≤ W * s ^ (-(p - 2) / 2) ∧ x ≤ W := by
  first
    | have a0 : 0 < a := zero_lt_one.trans_le ha
      rw [abs_of_nonneg hx] at h
      have e1 : s ^ (-(p - 2) / 2) = a ^ (-(p - 2)) := by
        rw [← has, ← Real.rpow_natCast a 2, ← Real.rpow_mul a0.le]
        congr 1
        push_cast
        ring
      have e2 : a ^ 2 = a ^ p * a ^ (-(p - 2)) := by
        rw [← Real.rpow_add a0, ← Real.rpow_natCast a 2]
        congr 1
        push_cast
        ring
      have h1 : 1 ≤ a ^ p := Real.one_le_rpow ha (by linarith only [hp])
      refine ⟨?_, (le_mul_of_one_le_left hx h1).trans h⟩
      rw [e1]
      calc a ^ 2 * x = a ^ p * a ^ (-(p - 2)) * x := by rw [e2]
        _ = a ^ p * x * a ^ (-(p - 2)) := mul_right_comm _ _ _
        _ ≤ W * a ^ (-(p - 2)) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg a0.le _)

private lemma far_int {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v => ang v ^ 2 * g v := by
  first
    | obtain ⟨p, hp, W, hW⟩ := far_norm hg
      have hr : (Module.finrank ℝ Vec3 : ℝ) < p - 2 := by
        have e : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
        have e' : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [e, e']
        linarith only [hp]
      have hJ : Integrable fun v : Vec3 => ((1 : ℝ) + ‖v‖ ^ 2) ^ (-(p - 2) / 2) :=
        integrable_rpow_neg_one_add_norm_sq hr
      refine (hJ.const_mul W).mono' (far_ang_meas.mul (far_meas hg).1).aestronglyMeasurable ?_
      filter_upwards [hW] with v hv
      have h0 := (far_meas hg).2 v
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
      exact (far_pt_norm (far_ang v).1 (far_ang_sq v) hp h0 hv).1

private lemma far_radius (g : Vec3 → ℝ) : 0 ≤ bulkRadius g := by
  first
    | exact bulkRadius_nonneg g
    | exact bulkRadius_nonneg
    | unfold bulkRadius
      positivity
    | unfold bulkRadius
      exact Real.sInf_nonneg fun r hr => hr.1
    | unfold bulkRadius
      exact Real.sInf_nonneg fun r hr => hr.1.le

private lemma far_defs (g : Vec3 → ℝ) : dens g = (∫ v, g v) ∧ massFlux g = ∫ v : Vec3, v 0 * g v := by
  first
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, integral_congr_ae (Filter.Eventually.of_forall fun v => mul_comm _ _)⟩

private lemma far_coord_meas : Measurable fun v : Vec3 => v 0 := by
  first
    | fun_prop
    | exact (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable
    | measurability

private lemma far_coord_le (v : Vec3) : |v 0| ≤ ‖v‖ := by
  first
    | exact (Real.norm_eq_abs (v 0)).symm.trans_le (PiLp.norm_apply_le v 0)
    | simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0

private lemma far_coord_sub (v a : Vec3) : |v 0 - a 0| ≤ ‖v - a‖ := by
  first
    | exact far_coord_le (v - a)
    | simpa using far_coord_le (v - a)

/-! ### Inequalities for numbers -/

private lemma far_mul {a b α β : ℝ} (ha : |a| ≤ α) (hb : |b| ≤ β) : |a * b| ≤ α * β := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma far_log_le {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ x := by
  rcases eq_or_lt_of_le hx with h0 | h0
  · rw [← h0, Real.log_zero]
  · linarith only [Real.log_le_sub_one_of_pos h0]

private lemma far_abslog {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  first
    | have h1 := Real.log_le_sub_one_of_pos hx
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
      rw [Real.log_inv] at h2
      have h3 := inv_pos.2 hx
      exact abs_le.2 ⟨by linarith only [h2, hx], by linarith only [h1, h3]⟩

private lemma far_pt0 {a y : ℝ} (ha : 1 ≤ a) (hy : 0 ≤ y) : ‖y‖ ≤ a ^ 2 * y := by
  rw [Real.norm_eq_abs, abs_of_nonneg hy]
  exact le_mul_of_one_le_left hy (one_le_pow₀ ha)

private lemma far_ptc {a x u : ℝ} (ha : 1 ≤ a) (hx : |x| ≤ a) : |x - u| ≤ (1 + |u|) * a := by
  have h1 := abs_le.1 hx
  have h2 := neg_abs_le u
  have h3 := le_abs_self u
  have h4 : |u| ≤ |u| * a := le_mul_of_one_le_right (abs_nonneg u) ha
  exact abs_le.2 ⟨by linarith only [h1.1, h2, h3, h4], by linarith only [h1.2, h2, h3, h4]⟩

private lemma far_ptu {a x y u : ℝ} (ha : 1 ≤ a) (hx : |x| ≤ a) (hy : 0 ≤ y) :
    |(x - u) * y| ≤ (1 + |u|) * (a ^ 2 * y) := by
  first
    | have h := far_ptc (u := u) ha hx
      have hu : 0 ≤ 1 + |u| := by positivity
      have ha2 : a ≤ a ^ 2 := by nlinarith only [ha]
      rw [abs_mul, abs_of_nonneg hy]
      calc |x - u| * y ≤ ((1 + |u|) * a) * y := mul_le_mul_of_nonneg_right h hy
        _ = (1 + |u|) * (a * y) := by ring
        _ ≤ (1 + |u|) * (a ^ 2 * y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha2 hy) hu

private lemma far_ptq {a x y u : ℝ} (ha : 1 ≤ a) (hx : |x| ≤ a) (hy : 0 ≤ y) :
    |(x - u) ^ 2 * y| ≤ (1 + |u|) ^ 2 * (a ^ 2 * y) := by
  first
    | have h := pow_le_pow_left₀ (abs_nonneg _) (far_ptc (u := u) ha hx) 2
      rw [sq_abs] at h
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hy)]
      calc (x - u) ^ 2 * y ≤ ((1 + |u|) * a) ^ 2 * y := mul_le_mul_of_nonneg_right h hy
        _ = (1 + |u|) ^ 2 * (a ^ 2 * y) := by ring

private lemma far_enn {a κ c : ℝ} {D : ℝ≥0∞} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hD : D ≠ ⊤)
    (h : ENNReal.ofReal a ≤ ENNReal.ofReal κ * D + ENNReal.ofReal c) : a ≤ κ * D.toReal + c := by
  have e : ENNReal.ofReal κ * D + ENNReal.ofReal c = ENNReal.ofReal (κ * D.toReal + c) := by
    rw [ENNReal.ofReal_add (mul_nonneg hκ ENNReal.toReal_nonneg) hc, ENNReal.ofReal_mul hκ, ENNReal.ofReal_toReal hD]
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hκ ENNReal.toReal_nonneg) hc)).1 h

private lemma far_T1 {ρ θy eF a : ℝ} (hρ : 0 ≤ ρ) (h : |θy| ≤ a) : ρ * θy * eF ≤ a * (ρ * |eF|) := by
  calc ρ * θy * eF ≤ |ρ * θy * eF| := le_abs_self _
    _ = |θy| * (ρ * |eF|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hρ]
      ring
    _ ≤ a * (ρ * |eF|) := mul_le_mul_of_nonneg_right h (mul_nonneg hρ (abs_nonneg _))

/-- The powers of `R = ε^{-b}`. -/
private lemma far_pow {ε b : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b) (hbq : b * (4 * q + 4) ≤ 1 / 2) :
    1 ≤ ε ^ (-b) ∧ ε * (ε ^ (-b)) ^ (2 * q) ≤ 1 := by
  first
    | have h1 : 1 ≤ ε ^ (-b) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith only [hb])
      have h0 : 0 ≤ b * (q : ℝ) := mul_nonneg hb.le (Nat.cast_nonneg q)
      have he : (-1 : ℝ) ≤ -b * ((2 * q : ℕ) : ℝ) := by
        push_cast
        nlinarith only [h0, hbq, hb]
      have h2 : (ε ^ (-b)) ^ (2 * q) ≤ ε⁻¹ := by
        rw [← Real.rpow_natCast (ε ^ (-b)) (2 * q), ← Real.rpow_mul hε0.le, ← Real.rpow_neg_one ε]
        exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 he
      have h3 := mul_le_mul_of_nonneg_left h2 hε0.le
      rw [mul_inv_cancel₀ hε0.ne'] at h3
      exact ⟨h1, h3⟩

private lemma far_pow' {ε R s : ℝ} {q : ℕ} (hε0 : 0 ≤ ε) (hR : 1 ≤ R) (hs : 0 ≤ s) (h : ε * R ^ (2 * q) ≤ 1) :
    ε ^ 2 * R ^ (2 * q) ≤ ε ∧ ε ^ 2 * R ^ q ≤ ε ^ 2 * R ^ (2 * q) ∧ ε ^ 2 ≤ ε ^ 2 * R ^ (2 * q) ∧
      ε + ε * R ^ q * s ≤ ε + ε * R ^ (q + 1) * s := by
  first
    | have h1 : ε ^ 2 * R ^ (2 * q) ≤ ε := by
        have h2 := mul_le_mul_of_nonneg_left h hε0
        calc ε ^ 2 * R ^ (2 * q) = ε * (ε * R ^ (2 * q)) := by ring
          _ ≤ ε * 1 := h2
          _ = ε := mul_one ε
      have h2 : R ^ q ≤ R ^ (2 * q) := pow_le_pow_right₀ hR (by omega)
      have h3 : R ^ q ≤ R ^ (q + 1) := pow_le_pow_right₀ hR (Nat.le_succ q)
      have h4 : (1 : ℝ) ≤ R ^ (2 * q) := one_le_pow₀ hR
      exact ⟨h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg ε), le_mul_of_one_le_right (sq_nonneg ε) h4,
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hε0) hs)⟩

private lemma far_S {C₁ i E : ℝ} (hC : 1 ≤ C₁) (h : 1 ≤ i * E) (hE : 0 ≤ E) :
    C₁ * (1 + E) ≤ C₁ * (1 + i) * E ∧ 1 ≤ C₁ * (1 + i) * E := by
  have h0 : 0 ≤ C₁ := zero_le_one.trans hC
  have h1 := mul_le_mul_of_nonneg_left h h0
  have h2 := mul_nonneg h0 hE
  have h3 : C₁ * (1 + i) * E = C₁ * E + C₁ * (i * E) := by ring
  rw [h3]
  exact ⟨by linarith only [h1], by linarith only [h1, h2, hC]⟩

/-- The sum of the terms in (4.4). -/
private lemma far_sum {A S G ρ θy eF θt L κt dm acc ux V φI pt py pu J Z₁ Z₆ : ℝ} (hA : 1 ≤ A) (hS : 1 ≤ S) (hG : 0 ≤ G)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ S) (hL : |L| ≤ S) (hdm : |dm| ≤ (1 + A) * S) (hV : |V| ≤ (1 + A) ^ 2 * S)
    (hθt : |θt| ≤ A * G) (hκt : |κt| ≤ A * G) (hacc : |acc| ≤ A * G) (hux : |ux| ≤ A * G) (hpt : |pt| ≤ A * G)
    (hpy : |py| ≤ A * G) (hpu : |pu| ≤ A * G) (h1 : ρ * θy * eF ≤ Z₁) (h6 : |φI| ≤ Z₆)
    (hJ : J = ρ * θy * eF + θt * L + ρ * κt - dm * acc - ux * V - φI + pt - dm * py + pu) :
    J ≤ Z₁ + Z₆ + (4 * A + 2 * (A * (1 + A)) + A * (1 + A) ^ 2) * (G * S) := by
  first
    | have hρ' : |ρ| ≤ S := by rwa [abs_of_nonneg hρ0]
      have e1 := (abs_le.1 (far_mul hθt hL)).2
      have e2 := (abs_le.1 (far_mul hρ' hκt)).2
      have e3 := (abs_le.1 (far_mul hdm hacc)).1
      have e4 := (abs_le.1 (far_mul hux hV)).1
      have e5 := (abs_le.1 (far_mul hdm hpy)).1
      have e6 : A * G ≤ A * G * S := le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA) hG) hS
      have e7 := (abs_le.1 hpt).2
      have e8 := (abs_le.1 hpu).2
      have e9 := (abs_le.1 h6).1
      have s1 : S * (A * G) = A * G * S := by ring
      have s2 : (1 + A) * S * (A * G) = A * (1 + A) * (G * S) := by ring
      have s3 : A * G * ((1 + A) ^ 2 * S) = A * (1 + A) ^ 2 * (G * S) := by ring
      have s4 : (4 * A + 2 * (A * (1 + A)) + A * (1 + A) ^ 2) * (G * S) =
        4 * (A * G * S) + 2 * (A * (1 + A) * (G * S)) + A * (1 + A) ^ 2 * (G * S) := by ring
      rw [s1] at e2
      rw [s2] at e3 e5
      rw [s3] at e4
      rw [s4, hJ]
      linarith only [e1, e2, e3, e4, e5, e6, e7, e8, e9, h1]

/-- The term with `φ`. -/
private lemma far_Z6 {Cφ Cw ε Rq s G P S ρ M W X D : ℝ} (hCφ : 0 ≤ Cφ) (hε : 0 ≤ ε) (hs : 0 ≤ s) (hRq : 0 ≤ Rq)
    (hP : ε ^ 2 * Rq ≤ P) (hPε : P ≤ ε) (hG : ε + ε * Rq * s ≤ G) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ S) (hM0 : 0 ≤ M) (hM : M ≤ S)
    (hW0 : 0 ≤ W) (hW : W ≤ Cw * (X + D)) :
    Cφ * ε * Rq * (ε + s) * ρ + Cφ * ε ^ 2 * Rq * (M + W) ≤ 2 * Cφ * (G * S) + Cφ * Cw * (P * (X + D)) := by
  first
    | have h0 : 0 ≤ ε * Rq * s := mul_nonneg (mul_nonneg hε hRq) hs
      have hG0 : 0 ≤ G := by linarith only [hε, h0, hG]
      have hP0 : 0 ≤ P := (mul_nonneg (sq_nonneg ε) hRq).trans hP
      have a1 : ε * Rq * (ε + s) ≤ G := by
        have e : ε * Rq * (ε + s) = ε ^ 2 * Rq + ε * Rq * s := by ring
        rw [e]
        linarith only [hP, hPε, hG]
      have a2 : ε * Rq * (ε + s) * ρ ≤ G * S := mul_le_mul a1 hρ hρ0 hG0
      have a3 : ε ^ 2 * Rq * M ≤ G * S := mul_le_mul (by linarith only [hP, hPε, hG, h0]) hM hM0 hG0
      have a4 : ε ^ 2 * Rq * W ≤ P * (Cw * (X + D)) := mul_le_mul hP hW hW0 hP0
      have a5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add a2 a3) a4) hCφ
      calc Cφ * ε * Rq * (ε + s) * ρ + Cφ * ε ^ 2 * Rq * (M + W)
          = Cφ * (ε * Rq * (ε + s) * ρ + ε ^ 2 * Rq * M + ε ^ 2 * Rq * W) := by ring
        _ ≤ Cφ * (G * S + G * S + P * (Cw * (X + D))) := a5
        _ = 2 * Cφ * (G * S) + Cφ * Cw * (P * (X + D)) := by ring

/-- The last step: everything is collected. -/
private lemma far_final {m A Cp K₁ K₂ K₃ ε R s θ D X Dψ E I J Qa C : ℝ} {q : ℕ} (hm : 0 < m) (hmθ : m ≤ θ) (hθA : θ ≤ A)
    (hR : 1 ≤ R) (hD : 0 ≤ D) (hX : 0 ≤ X) (hE : 0 ≤ E) (hCp : 0 ≤ Cp) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃)
    (hG : 0 ≤ ε + ε * R ^ (q + 1) * s) (hI : I ≤ J - θ * D + θ * Qa)
    (hJ : J ≤ m / 8 * D + K₁ * (ε ^ 2 * R ^ (2 * q) * X) + K₂ * ((ε + ε * R ^ (q + 1) * s) * E) +
      K₃ * (ε ^ 2 * R ^ (2 * q) * (X + D)))
    (hQ : Qa ≤ 1 / 8 * D + Cp * ε ^ 2 * R ^ (2 * q) * (X + D))
    (hψ : Dψ ≤ 3 * D + Cp * ε ^ 2 * R ^ (2 * q) * X + Cp * ε ^ 2 * R ^ (2 * q) * D)
    (hs1 : Cp * (ε ^ 2 * R ^ (2 * q)) ≤ 1) (hs2 : (K₃ + A * Cp) * (ε ^ 2 * R ^ (2 * q)) ≤ m / 4)
    (hC1 : K₂ ≤ C) (hC2 : K₁ + K₃ + A * Cp + m / 8 * Cp ≤ C) :
    I ≤ -(m / 8 * Dψ) + C * (ε + ε * R ^ (q + 1) * s) * E + C * ε ^ 2 * R ^ (2 * q + 1) * X := by
  first
    | obtain ⟨G, hGe⟩ : ∃ G, G = ε + ε * R ^ (q + 1) * s := ⟨_, rfl⟩
      obtain ⟨P, hP⟩ : ∃ P, P = ε ^ 2 * R ^ (2 * q) := ⟨_, rfl⟩
      obtain ⟨P', hP'⟩ : ∃ P', P' = ε ^ 2 * R ^ (2 * q + 1) := ⟨_, rfl⟩
      have hR0 : 0 ≤ R := zero_le_one.trans hR
      have hP0 : 0 ≤ P := by
        rw [hP]
        exact mul_nonneg (sq_nonneg ε) (pow_nonneg hR0 _)
      have hPP : P ≤ P' := by
        rw [hP, hP']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _)) (sq_nonneg ε)
      have hQ' : Qa ≤ 1 / 8 * D + Cp * P * (X + D) := hQ.trans_eq (by rw [hP]; ring)
      have hψ' : Dψ ≤ 3 * D + Cp * P * X + Cp * P * D := hψ.trans_eq (by rw [hP]; ring)
      rw [← hP] at hs1 hs2
      rw [← hP, ← hGe] at hJ
      rw [← hGe] at hG
      have hθ0 : 0 ≤ θ := hm.le.trans hmθ
      have hA0 : 0 ≤ A := hθ0.trans hθA
      have hXD : 0 ≤ X + D := add_nonneg hX hD
      have a1 := mul_le_mul_of_nonneg_left hQ' hθ0
      have a2 := mul_le_mul_of_nonneg_right hθA (mul_nonneg (mul_nonneg hCp hP0) hXD)
      have a3 := mul_le_mul_of_nonneg_right hmθ hD
      have a4 := mul_le_mul_of_nonneg_right hs2 hD
      have hm8 : 0 ≤ m / 8 := by linarith only [hm]
      have a5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 hD) hm8
      have a6 := mul_le_mul_of_nonneg_left hψ' hm8
      have b3 : I ≤ -(m / 8 * Dψ) + (K₁ + K₃ + A * Cp + m / 8 * Cp) * (P * X) + K₂ * (G * E) := by
        nlinarith only [hI, hJ, a1, a2, a3, a4, a5, a6]
      have hsum0 : 0 ≤ K₁ + K₃ + A * Cp + m / 8 * Cp :=
        add_nonneg (add_nonneg (add_nonneg hK₁ hK₃) (mul_nonneg hA0 hCp)) (mul_nonneg hm8 hCp)
      have c1 : (K₁ + K₃ + A * Cp + m / 8 * Cp) * (P * X) ≤ C * (P' * X) :=
        mul_le_mul hC2 (mul_le_mul_of_nonneg_right hPP hX) (mul_nonneg hP0 hX) (hsum0.trans hC2)
      have c2 : K₂ * (G * E) ≤ C * (G * E) := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hG hE)
      have e : -(m / 8 * Dψ) + C * (ε + ε * R ^ (q + 1) * s) * E + C * ε ^ 2 * R ^ (2 * q + 1) * X =
          -(m / 8 * Dψ) + C * (G * E) + C * (P' * X) := by
        rw [hGe, hP']
        ring
      rw [e]
      linarith only [b3, c1, c2]

/-! ### Integrals -/

private lemma far_bd {f h : Vec3 → ℝ} (hh : Integrable h) (hb : ∀ v, |f v| ≤ h v) : |∫ v, f v| ≤ ∫ v, h v := by
  first
    | exact (Real.norm_eq_abs _).symm.trans_le
        (norm_integral_le_of_norm_le hh (Filter.Eventually.of_forall fun v => (Real.norm_eq_abs (f v)).trans_le (hb v)))

private lemma far_int0 {g : Vec3 → ℝ} (hg : VelFin g) : Integrable g := by
  first
    | exact (far_int hg).mono' (far_meas hg).1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => far_pt0 (far_ang v).1 ((far_meas hg).2 v))

private lemma far_int1 {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v : Vec3 => v 0 * g v := by
  first
    | have h : ∀ v : Vec3, ‖v 0 * g v‖ ≤ ang v ^ 2 * g v := by
        intro v
        have h1 := far_ptu (u := 0) (far_ang v).1 ((far_coord_le v).trans (far_ang v).2) ((far_meas hg).2 v)
        rw [sub_zero, abs_zero, add_zero, one_mul] at h1
        rw [Real.norm_eq_abs]
        exact h1
      exact (far_int hg).mono' (far_coord_meas.mul (far_meas hg).1).aestronglyMeasurable
        (Filter.Eventually.of_forall h)

private lemma far_mass {g : Vec3 → ℝ} (hg : VelFin g) (u : ℝ) :
    (∫ v : Vec3, (v 0 - u) * g v) = massFlux g - dens g * u := by
  first
    | rw [(far_defs g).1, (far_defs g).2, ← integral_mul_const, ← integral_sub (far_int1 hg) ((far_int0 hg).mul_const u)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      show (v 0 - u) * g v = v 0 * g v - g v * u
      ring

private lemma far_dens_nonneg {g : Vec3 → ℝ} (hg : VelFin g) : 0 ≤ dens g := by
  rw [(far_defs g).1]
  exact integral_nonneg (far_meas hg).2

/-- The moments of the order up to two. -/
private lemma far_lin {g : Vec3 → ℝ} (hg : VelFin g) (u : ℝ) :
    dens g ≤ (∫ v, ang v ^ 2 * g v) ∧
    |massFlux g - dens g * u| ≤ (1 + |u|) * (∫ v, ang v ^ 2 * g v) ∧
    |∫ v : Vec3, (v 0 - u) ^ 2 * g v| ≤ (1 + |u|) ^ 2 * (∫ v, ang v ^ 2 * g v) := by
  first
    | have h0 := (far_meas hg).2
      have hI := far_int hg
      have h1 : dens g ≤ ∫ v, ang v ^ 2 * g v := by
        rw [(far_defs g).1]
        exact integral_mono (far_int0 hg) hI fun v => le_mul_of_one_le_left (h0 v) (one_le_pow₀ (far_ang v).1)
      have h2 : |massFlux g - dens g * u| ≤ (1 + |u|) * (∫ v, ang v ^ 2 * g v) := by
        rw [← far_mass hg u, ← integral_const_mul]
        exact far_bd (hI.const_mul _) fun v => far_ptu (far_ang v).1 ((far_coord_le v).trans (far_ang v).2) (h0 v)
      have h3 : |∫ v : Vec3, (v 0 - u) ^ 2 * g v| ≤ (1 + |u|) ^ 2 * (∫ v, ang v ^ 2 * g v) := by
        rw [← integral_const_mul]
        exact far_bd (hI.const_mul _) fun v => far_ptq (far_ang v).1 ((far_coord_le v).trans (far_ang v).2) (h0 v)
      exact ⟨h1, h2, h3⟩

private lemma far_center_int {g : Vec3 → ℝ} (hg : VelFin g) (a : Vec3) : Integrable fun v => ‖v - a‖ * g v := by
  first
    | have h : ∀ v : Vec3, ‖‖v - a‖ * g v‖ ≤ (1 + ‖a‖) * (ang v ^ 2 * g v) := by
        intro v
        have h1 := (far_ang v).1
        have h2 := (far_ang v).2
        have h3 := (far_meas hg).2 v
        have h4 : ‖v - a‖ ≤ (1 + ‖a‖) * ang v ^ 2 := by
          nlinarith only [norm_sub_le v a, h1, h2, norm_nonneg a, mul_nonneg (norm_nonneg a) (sub_nonneg.2 h1),
            mul_nonneg (mul_nonneg (norm_nonneg a) (sub_nonneg.2 h1)) (zero_le_one.trans h1)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) h3), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 h3
      exact ((far_int hg).const_mul (1 + ‖a‖)).mono'
        (((measurable_id.sub_const a).norm.mul (far_meas hg).1).aestronglyMeasurable) (Filter.Eventually.of_forall h)

private lemma far_flux_pt {ρ x a n I y mF : ℝ} (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (h1 : |x - a| ≤ n) (h2 : |mF - ρ * a| ≤ I) :
    |x * ρ - mF| * y ≤ ρ * (n * y) + I * y := by
  have h3 : |x * ρ - mF| ≤ ρ * n + I := by
    have a1 := abs_le.1 (far_mul (le_of_eq (abs_of_nonneg hρ)) h1)
    have a2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith only [a1.1, a2.2], by linarith only [a1.2, a2.1]⟩
  calc |x * ρ - mF| * y ≤ (ρ * n + I) * y := mul_le_mul_of_nonneg_right h3 hy
    _ = ρ * (n * y) + I * y := by ring

/-- `∫ |v₁ ρ - m| g ≤ C (ρ² r_b + 𝔇)`. -/
private lemma far_flux : ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelFin g → entProd g ≠ ⊤ →
    Integrable (fun v : Vec3 => |v 0 * dens g - massFlux g| * g v) ∧
    (∫ v : Vec3, |v 0 * dens g - massFlux g| * g v) ≤ C * (dens g ^ 2 * bulkRadius g + (entProd g).toReal) := by
  first
    | obtain ⟨C, hC, h⟩ := pc_first
      refine ⟨2 * C, by linarith only [hC], fun g hg hD => ?_⟩
      have hf := h g hg hD
      have h0 := (far_meas hg).2
      have hρ := far_dens_nonneg hg
      have hN := far_center_int hg (bulkCenter g)
      have hI0 := far_int0 hg
      have hc : |massFlux g - dens g * bulkCenter g 0| ≤ ∫ v, ‖v - bulkCenter g‖ * g v := by
        rw [← far_mass hg (bulkCenter g 0)]
        refine far_bd hN fun v => ?_
        rw [abs_mul, abs_of_nonneg (h0 v)]
        exact mul_le_mul_of_nonneg_right (far_coord_sub v (bulkCenter g)) (h0 v)
      obtain ⟨I, hI⟩ : ∃ I, I = ∫ v, ‖v - bulkCenter g‖ * g v := ⟨_, rfl⟩
      rw [← hI] at hc hf
      have hp : ∀ v : Vec3, |v 0 * dens g - massFlux g| * g v ≤ dens g * (‖v - bulkCenter g‖ * g v) + I * g v :=
        fun v => far_flux_pt hρ (h0 v) (far_coord_sub v (bulkCenter g)) hc
      have hR : Integrable (fun v : Vec3 => dens g * (‖v - bulkCenter g‖ * g v) + I * g v) :=
        (hN.const_mul (dens g)).add (hI0.const_mul I)
      have hm : Measurable (fun v : Vec3 => |v 0 * dens g - massFlux g| * g v) :=
        (((far_coord_meas.mul_const (dens g)).sub_const (massFlux g)).norm).mul (far_meas hg).1
      have hW : Integrable (fun v : Vec3 => |v 0 * dens g - massFlux g| * g v) := by
        refine hR.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (h0 v))]
        exact hp v
      refine ⟨hW, (integral_mono hW hR hp).trans ?_⟩
      have e : (∫ v : Vec3, (dens g * (‖v - bulkCenter g‖ * g v) + I * g v)) = 2 * (dens g * I) := by
        rw [integral_add (hN.const_mul (dens g)) (hI0.const_mul I), integral_const_mul, integral_const_mul, ← hI,
          ← (far_defs g).1]
        ring
      calc (∫ v : Vec3, (dens g * (‖v - bulkCenter g‖ * g v) + I * g v)) = 2 * (dens g * I) := e
        _ ≤ 2 * (C * (dens g ^ 2 * bulkRadius g + (entProd g).toReal)) := by linarith only [hf]
        _ = 2 * C * (dens g ^ 2 * bulkRadius g + (entProd g).toReal) := by ring

/-- The integral of `g 𝓣φ`. -/
private lemma far_phi {g φ : Vec3 → ℝ} (hg : VelFin g) {P₁ P₂ : ℝ} (hP₂ : 0 ≤ P₂)
    (hφ : ∀ v : Vec3, |φ v| ≤ P₁ + P₂ * (ang v + |v 0 * dens g - massFlux g|))
    (hW : Integrable (fun v : Vec3 => |v 0 * dens g - massFlux g| * g v)) :
    |∫ v, g v * φ v| ≤ P₁ * dens g +
      P₂ * ((∫ v, ang v ^ 2 * g v) + ∫ v : Vec3, |v 0 * dens g - massFlux g| * g v) := by
  first
    | have h0 := (far_meas hg).2
      have hI := far_int hg
      have hI0 := far_int0 hg
      have hS : Integrable (fun v : Vec3 => ang v ^ 2 * g v + |v 0 * dens g - massFlux g| * g v) := hI.add hW
      have hR : Integrable (fun v : Vec3 => P₁ * g v + P₂ * (ang v ^ 2 * g v + |v 0 * dens g - massFlux g| * g v)) :=
        (hI0.const_mul P₁).add (hS.const_mul P₂)
      have hp : ∀ v : Vec3, |g v * φ v| ≤ P₁ * g v + P₂ * (ang v ^ 2 * g v + |v 0 * dens g - massFlux g| * g v) := by
        intro v
        have ha : ang v ≤ ang v ^ 2 := by nlinarith only [(far_ang v).1]
        rw [abs_mul, abs_of_nonneg (h0 v)]
        calc g v * |φ v| ≤ g v * (P₁ + P₂ * (ang v + |v 0 * dens g - massFlux g|)) :=
              mul_le_mul_of_nonneg_left (hφ v) (h0 v)
          _ ≤ g v * (P₁ + P₂ * (ang v ^ 2 + |v 0 * dens g - massFlux g|)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) hP₂)) (h0 v)
          _ = P₁ * g v + P₂ * (ang v ^ 2 * g v + |v 0 * dens g - massFlux g| * g v) := by ring
      refine (far_bd hR hp).trans (le_of_eq ?_)
      rw [integral_add (hI0.const_mul P₁) (hS.const_mul P₂), integral_const_mul, integral_const_mul,
        integral_add hI hW, ← (far_defs g).1]

/-! ### The moments and the entropy of the gas -/

/-- The powers of `R = ε^{-b}` for the bound of `ψ`. -/
private lemma far_rq {ε b : ℝ} {q : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b) (hbq : b * q ≤ 1 / 2) :
    1 ≤ ε ^ (-b) ∧ ε * (ε ^ (-b)) ^ q ≤ 1 := by
  first
    | have h1 : 1 ≤ ε ^ (-b) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith only [hb])
      have he : (-1 : ℝ) ≤ -b * (q : ℝ) := by
        have e : -b * (q : ℝ) = -(b * (q : ℝ)) := neg_mul _ _
        rw [e]
        linarith only [hbq]
      have h2 : (ε ^ (-b)) ^ q ≤ ε⁻¹ := by
        rw [← Real.rpow_natCast (ε ^ (-b)) q, ← Real.rpow_mul hε0.le, ← Real.rpow_neg_one ε]
        exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 he
      have h3 := mul_le_mul_of_nonneg_left h2 hε0.le
      rw [mul_inv_cancel₀ hε0.ne'] at h3
      exact ⟨h1, h3⟩

/-- The function `ψ` is bounded, because the weight is cut off at `R`. -/
private lemma far_cut {ε R K a p : ℝ} {q : ℕ} (hε : 0 ≤ ε) (hR : 1 ≤ R) (hRq : ε * R ^ q ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ≤ Real.sqrt (1 + R ^ 2)) (h : |p| ≤ K * ε * a ^ q) : |p| ≤ |K| * 2 ^ q := by
  first
    | have h1 : Real.sqrt (1 + R ^ 2) ≤ 2 * R :=
        Real.sqrt_le_iff.2 ⟨by linarith only [hR], by nlinarith only [hR]⟩
      have h2 : a ^ q ≤ (2 * R) ^ q := pow_le_pow_left₀ ha0 (ha.trans h1) q
      have h20 : (0 : ℝ) ≤ 2 ^ q := pow_nonneg zero_le_two q
      have h3 : ε * a ^ q ≤ 2 ^ q := by
        calc ε * a ^ q ≤ ε * (2 * R) ^ q := mul_le_mul_of_nonneg_left h2 hε
          _ = 2 ^ q * (ε * R ^ q) := by
              rw [mul_pow]
              ring
          _ ≤ 2 ^ q * 1 := mul_le_mul_of_nonneg_left hRq h20
          _ = 2 ^ q := mul_one _
      calc |p| ≤ K * ε * a ^ q := h
        _ = K * (ε * a ^ q) := mul_assoc _ _ _
        _ ≤ |K| * (ε * a ^ q) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg hε (pow_nonneg ha0 q))
        _ ≤ |K| * 2 ^ q := mul_le_mul_of_nonneg_left h3 (abs_nonneg K)

private lemma far_angCut {R : ℝ} (v : Vec3) : 0 ≤ angCut R v ∧ angCut R v ≤ Real.sqrt (1 + R ^ 2) := by
  first
    | unfold angCut
      exact ⟨le_min (zero_le_one.trans (far_ang v).1) (Real.sqrt_nonneg _), min_le_right _ _⟩

private lemma far_loc_gas (P : Loc) (v : Vec3) :
    P.gas v = P.S.ρ * (2 * Real.pi * P.S.θ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-‖v - P.S.u • e1‖ ^ 2 / (2 * P.S.θ)) * Real.exp (P.ψ v) := by
  first
    | rfl
    | unfold Loc.gas State.gas maxwellian
      rfl
    | simp only [Loc.gas, State.gas, maxwellian]

/-- What `Loc.Adm` says about `Loc.gas`: a Maxwellian with parameters in the box, times `e^ψ` with a bounded `ψ`. -/
private lemma far_loc {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) (δ : ℝ) :
    ∃ m₁ > (0 : ℝ), ∃ B₁ D : ℝ, ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ P : Loc, P.Adm m B K q b δ ε →
      ∃ (ρ θ : ℝ) (u : Vec3) (ψ : Vec3 → ℝ), m₁ ≤ ρ ∧ ρ ≤ B₁ ∧ m₁ ≤ θ ∧ θ ≤ B₁ ∧ ‖u‖ ≤ B₁ ∧ Measurable ψ ∧
        (∀ v, |ψ v| ≤ D) ∧
        ∀ v, P.gas v = ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) * Real.exp (ψ v) := by
  first
    | refine ⟨m, hm, |B| * (1 + ‖(e1 : Vec3)‖), |K| * 2 ^ q, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro ε hε P hP
      have hε1 : ε ≤ 1 := hε.2.trans (by norm_num)
      obtain ⟨hR, hRq⟩ := far_rq (q := q) hε.1 hε1 hb hbq
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP.box
      have hn : 0 ≤ ‖(e1 : Vec3)‖ := norm_nonneg _
      have hB : B ≤ |B| * (1 + ‖(e1 : Vec3)‖) :=
        (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) (by linarith only [hn]))
      have hu : ‖P.S.u • (e1 : Vec3)‖ ≤ |B| * (1 + ‖(e1 : Vec3)‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (h3.trans (le_abs_self B)) (by linarith only [hn]) hn (abs_nonneg B)
      have hψ : ∀ v, |P.ψ v| ≤ |K| * 2 ^ q := fun v =>
        far_cut hε.1.le hR hRq (far_angCut v).1 (far_angCut v).2 (hP.bound v)
      exact ⟨P.S.ρ, P.S.θ, P.S.u • (e1 : Vec3), P.ψ, h1, h2.trans hB, h4, h5.trans hB, hu, hP.meas, hψ,
        far_loc_gas P⟩

/-- The product of a Maxwellian and `e^ψ` is one exponential. -/
private lemma far_one_exp {ρ x e ψ : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    ρ * x ^ (-(3 : ℝ) / 2) * Real.exp e * Real.exp ψ =
      Real.exp (Real.log ρ + Real.log x * (-(3 : ℝ) / 2) + e + ψ) := by
  first
    | rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hρ, Real.rpow_def_of_pos hx]

/-- The exponent without the quadratic part. -/
private lemma far_expo {m B D ρ θ ψ : ℝ} (hm : 0 < m) (h1 : m ≤ ρ) (h2 : ρ ≤ B) (h3 : m ≤ θ) (h4 : θ ≤ B)
    (h5 : |ψ| ≤ D) :
    |Real.log ρ + Real.log (2 * Real.pi * θ) * (-(3 : ℝ) / 2) + ψ| ≤ B + m⁻¹ + 3 / 2 * (7 * B + m⁻¹) + D := by
  first
    | have hρ : 0 < ρ := hm.trans_le h1
      have hθ : 0 < θ := hm.trans_le h3
      have p1 := Real.pi_gt_three
      have p2 := Real.pi_lt_d2
      have hx : 0 < 2 * Real.pi * θ := mul_pos (mul_pos two_pos Real.pi_pos) hθ
      have a1 := abs_le.1 (far_abslog hρ)
      have a2 := abs_le.1 (far_abslog hx)
      have a3 : 2 * Real.pi * θ ≤ 7 * B := by
        have h := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 7 by linarith only [p2]) hθ.le
        linarith only [h, h4]
      have a4 : m ≤ 2 * Real.pi * θ := by
        have h := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * Real.pi by linarith only [p1]) hθ.le
        linarith only [h, h3]
      have a5 : (2 * Real.pi * θ)⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hx hm).2 a4
      have a6 : ρ⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hρ hm).2 h1
      have a7 := abs_le.1 h5
      exact abs_le.2 ⟨by linarith only [a1.1, a2.2, a3, a5, a6, a7.1, h2],
        by linarith only [a1.2, a2.1, a3, a5, a6, a7.2, h2]⟩

/-- The quadratic part of the exponent. -/
private lemma far_quad {m B θ n s : ℝ} (hm : 0 < m) (h3 : m ≤ θ) (h4 : θ ≤ B) (hn0 : 0 ≤ n)
    (hn1 : n ≤ 2 * (1 + B ^ 2) * s) (hn2 : s / 2 - (1 / 2 + B ^ 2) ≤ n) :
    -((1 + B ^ 2) * m⁻¹ * s) ≤ -n / (2 * θ) ∧
      -n / (2 * θ) ≤ (1 / 2 + B ^ 2) * (B⁻¹ / 2) - B⁻¹ / 4 * s := by
  first
    | have hθ : 0 < θ := hm.trans_le h3
      have hB : 0 < B := hθ.trans_le h4
      have h2θ : 0 < 2 * θ := mul_pos two_pos hθ
      have h2m : 0 < 2 * m := mul_pos two_pos hm
      have h2B : 0 < 2 * B := mul_pos two_pos hB
      have i1 : (2 * θ)⁻¹ ≤ (2 * m)⁻¹ := (inv_le_inv₀ h2θ h2m).2 (by linarith only [h3])
      have i2 : (2 * B)⁻¹ ≤ (2 * θ)⁻¹ := (inv_le_inv₀ h2B h2θ).2 (by linarith only [h4])
      have e1 : (2 * m)⁻¹ = m⁻¹ / 2 := by
        rw [mul_inv]
        ring
      have e2 : (2 * B)⁻¹ = B⁻¹ / 2 := by
        rw [mul_inv]
        ring
      rw [e1] at i1
      rw [e2] at i2
      have hmi : 0 ≤ m⁻¹ / 2 := (div_pos (inv_pos.2 hm) two_pos).le
      have hBi : 0 ≤ B⁻¹ / 2 := (div_pos (inv_pos.2 hB) two_pos).le
      have j1 := mul_le_mul_of_nonneg_left i1 hn0
      have j2 := mul_le_mul_of_nonneg_right hn1 hmi
      have j3 := mul_le_mul_of_nonneg_left i2 hn0
      have j4 := mul_le_mul_of_nonneg_right hn2 hBi
      have e3 : -n / (2 * θ) = -(n * (2 * θ)⁻¹) := by rw [neg_div, div_eq_mul_inv]
      rw [e3]
      obtain ⟨z, hz⟩ : ∃ z, z = n * (2 * θ)⁻¹ := ⟨_, rfl⟩
      rw [← hz] at j1 j3 ⊢
      exact ⟨by linarith only [j1, j2], by linarith only [j3, j4]⟩

private lemma far_sandwich {T M k a s E₀ Q X : ℝ} (hT : 0 ≤ T) (hs : 1 ≤ s) (hX : X = Real.exp (E₀ + Q))
    (h1 : |E₀| ≤ T) (h2 : -(M * s) ≤ Q) (h3 : Q ≤ k - a * s) (hM : 0 ≤ M) :
    Real.exp (-((1 + T + M + Real.exp (T + k)) * s)) ≤ X ∧
      X ≤ (1 + T + M + Real.exp (T + k)) * Real.exp (-(a * s)) := by
  first
    | have h4 := abs_le.1 h1
      obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (T + k) := ⟨_, rfl⟩
      have hW0 : 0 < W := by
        rw [hW]
        exact Real.exp_pos _
      have hs0 : 0 ≤ s := zero_le_one.trans hs
      have h5 : T ≤ T * s := le_mul_of_one_le_right hT hs
      have h6 : 0 ≤ W * s := mul_nonneg hW0.le hs0
      rw [hX, ← hW]
      constructor
      · exact Real.exp_le_exp.2 (by linarith only [h4.1, h2, h5, h6, hs0])
      · calc Real.exp (E₀ + Q) ≤ Real.exp (T + k + -(a * s)) := Real.exp_le_exp.2 (by linarith only [h4.2, h3])
          _ = W * Real.exp (-(a * s)) := by rw [Real.exp_add, hW]
          _ ≤ (1 + T + M + W) * Real.exp (-(a * s)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hT, hM]) (Real.exp_pos _).le

private lemma far_shift {B : ℝ} {u : Vec3} (hu : ‖u‖ ≤ B) (v : Vec3) :
    ‖v - u‖ ^ 2 ≤ 2 * (1 + B ^ 2) * ang v ^ 2 ∧ ang v ^ 2 / 2 - (1 / 2 + B ^ 2) ≤ ‖v - u‖ ^ 2 := by
  first
    | rw [far_ang_sq v]
      have h1 : ‖v - u‖ ≤ ‖v‖ + B := (norm_sub_le v u).trans (add_le_add le_rfl hu)
      have h2 : ‖v‖ ≤ ‖v - u‖ + B := by
        have h := norm_add_le (v - u) u
        rw [sub_add_cancel] at h
        exact h.trans (add_le_add le_rfl hu)
      have h3 := pow_le_pow_left₀ (norm_nonneg (v - u)) h1 2
      have h4 := pow_le_pow_left₀ (norm_nonneg v) h2 2
      have h5 := sq_nonneg (‖v‖ - B)
      have h6 := sq_nonneg (‖v - u‖ - B)
      have h7 := mul_nonneg (sq_nonneg B) (sq_nonneg ‖v‖)
      exact ⟨by nlinarith only [h3, h5, h7], by nlinarith only [h4, h6]⟩

/-- The reference `M̂ e^ψ` lies between two Gaussians. -/
private lemma far_gas {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) (δ : ℝ) :
    ∃ a > (0 : ℝ), ∃ L ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ P : Loc, P.Adm m B K q b δ ε →
      Measurable P.gas ∧ (∀ v, Real.exp (-(L * ang v ^ 2)) ≤ P.gas v) ∧
        ∀ v, P.gas v ≤ L * Real.exp (-(a * ang v ^ 2)) := by
  first
    | obtain ⟨m₁, hm₁, B₁, D, ε₀, hε₀, hloc⟩ := far_loc (B := B) hm K q hb hbq δ
      obtain ⟨B', hB'⟩ : ∃ B', B' = max B₁ m₁ := ⟨_, rfl⟩
      have hBB : B₁ ≤ B' := by
        rw [hB']
        exact le_max_left _ _
      have hB0 : 0 < B' := by
        rw [hB']
        exact hm₁.trans_le (le_max_right _ _)
      have hmi : 0 < m₁⁻¹ := inv_pos.2 hm₁
      have hBi : 0 < B'⁻¹ := inv_pos.2 hB0
      obtain ⟨T, hT⟩ : ∃ T, T = B' + m₁⁻¹ + 3 / 2 * (7 * B' + m₁⁻¹) + |D| := ⟨_, rfl⟩
      have hT0 : 0 ≤ T := by linarith only [hT, hB0, hmi, abs_nonneg D]
      obtain ⟨M, hM⟩ : ∃ M, M = (1 + B' ^ 2) * m₁⁻¹ := ⟨_, rfl⟩
      have hM0 : 0 ≤ M := by
        rw [hM]
        positivity
      obtain ⟨k, hk⟩ : ∃ k, k = (1 / 2 + B' ^ 2) * (B'⁻¹ / 2) := ⟨_, rfl⟩
      refine ⟨B'⁻¹ / 4, by linarith only [hBi], 1 + T + M + Real.exp (T + k),
        by linarith only [hT0, hM0, Real.exp_pos (T + k)], ε₀, hε₀, ?_⟩
      intro ε hε P hP
      obtain ⟨ρ, θ, u, ψ, r1, r2, r3, r4, r5, hψm, hψ, hgas⟩ := hloc ε hε P hP
      have key : ∀ v : Vec3, Real.exp (-((1 + T + M + Real.exp (T + k)) * ang v ^ 2)) ≤ P.gas v ∧
          P.gas v ≤ (1 + T + M + Real.exp (T + k)) * Real.exp (-(B'⁻¹ / 4 * ang v ^ 2)) := by
        intro v
        obtain ⟨n1, n2⟩ := far_shift (r5.trans hBB) v
        obtain ⟨q1, q2⟩ := far_quad hm₁ r3 (r4.trans hBB) (sq_nonneg ‖v - u‖) n1 n2
        have o1 := far_expo hm₁ r1 (r2.trans hBB) r3 (r4.trans hBB) ((hψ v).trans (le_abs_self D))
        rw [← hT] at o1
        rw [← hM] at q1
        rw [← hk] at q2
        refine far_sandwich hT0 (one_le_pow₀ (far_ang v).1) ?_ o1 q1 q2 hM0
        rw [hgas v, far_one_exp (hm₁.trans_le r1)
          (mul_pos (mul_pos two_pos Real.pi_pos) (hm₁.trans_le r3))]
        congr 1
        ring
      have hmeas : Measurable P.gas := by
        have e : P.gas = fun v => ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) *
            Real.exp (ψ v) := funext hgas
        rw [e]
        have c1 : Continuous fun v : Vec3 => -‖v - u‖ ^ 2 / (2 * θ) :=
          (((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _
        exact ((Real.continuous_exp.comp c1).measurable.const_mul _).mul (Real.measurable_exp.comp hψm)
      exact ⟨hmeas, fun v => (key v).1, fun v => (key v).2⟩

/-- A gas with a finite norm is bounded. -/
private lemma far_gbdd {g : Vec3 → ℝ} (hg : VelFin g) : ∃ B : ℝ, ∀ᵐ v, g v ≤ B := by
  first
    | obtain ⟨p, hp, W, hW⟩ := far_norm hg
      refine ⟨W, ?_⟩
      filter_upwards [hW] with v hv
      exact (far_pt_norm (far_ang v).1 (far_ang_sq v) hp ((far_meas hg).2 v) hv).2

/-- `velEnt` is the integral of `relDensity`. -/
private lemma far_velEnt {g M : Vec3 → ℝ} (hi : Integrable fun v => relDensity (g v) (M v))
    (h0 : ∀ v, 0 ≤ relDensity (g v) (M v)) : velEnt g M = ∫ v, relDensity (g v) (M v) := by
  first
    | rfl
    | unfold velEnt
      exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hi.aestronglyMeasurable).symm

/-- The Gaussian is integrable. -/
private lemma far_gauss {a : ℝ} (ha : 0 < a) : Integrable fun v : Vec3 => Real.exp (-(a * ang v ^ 2)) := by
  first
    | have h1 : Integrable fun v : Vec3 => Real.exp (-a * ‖v‖ ^ 2) := by
        by_contra hc
        have h2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec3) ha
        rw [integral_undef hc] at h2
        have h3 : 0 < (Real.pi / a) ^ (Module.finrank ℝ Vec3 / 2 : ℝ) :=
          Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _
        exact h3.ne h2
      have h4 : (fun v : Vec3 => Real.exp (-(a * ang v ^ 2))) = fun v => Real.exp (-a) * Real.exp (-a * ‖v‖ ^ 2) := by
        funext v
        rw [far_ang_sq, ← Real.exp_add]
        congr 1
        ring
      rw [h4]
      exact h1.const_mul _

private lemma far_rel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    relDensity x y = x * Real.log x - x + y - x * Real.log y := by
  first
    | unfold relDensity
      rcases eq_or_lt_of_le hx with h0 | h0
      · rw [← h0]
        simp
      · rw [Real.log_div h0.ne' hy.ne']
        ring

/-- The inequality of Young. -/
private lemma far_young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (l : ℝ) :
    x * l ≤ relDensity x y + y * (Real.exp l - 1) := by
  first
    | rw [far_rel hx hy]
      rcases eq_or_lt_of_le hx with h0 | h0
      · rw [← h0]
        have h := mul_pos hy (Real.exp_pos l)
        linarith only [h]
      · have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy (Real.exp_pos l)) h0)
        rw [Real.log_div (mul_pos hy (Real.exp_pos l)).ne' h0.ne', Real.log_mul hy.ne' (Real.exp_pos l).ne',
          Real.log_exp] at h
        have h2 := mul_le_mul_of_nonneg_left h h0.le
        have hne : x ≠ 0 := h0.ne'
        have h3 : x * (y * Real.exp l / x) = y * Real.exp l := by field_simp
        have h4 : x * (y * Real.exp l / x - 1) = y * Real.exp l - x := by
          rw [mul_sub, h3, mul_one]
        rw [h4] at h2
        linarith only [h2]

private lemma far_rel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ relDensity x y := by
  first
    | have h := far_young hx hy 0
      rw [Real.exp_zero, sub_self, mul_zero, mul_zero, add_zero] at h
      exact h

private lemma far_pt_xlog {x B s : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) (hs : 1 ≤ s) :
    |x * Real.log x| ≤ (B + 1) * (s * x) + Real.exp (-(1 * s)) := by
  first
    | have hy := Real.exp_pos (-(1 * s))
      have h1 := far_rel_nonneg hx hy
      rw [far_rel hx hy, Real.log_exp] at h1
      have hsx : x ≤ s * x := le_mul_of_one_le_left hx hs
      have h2 : x * Real.log x ≤ x * x := mul_le_mul_of_nonneg_left (far_log_le hx) hx
      have h3 : x * x ≤ B * (s * x) := mul_le_mul hB hsx hx (hx.trans hB)
      have h4 : 0 ≤ B * (s * x) := (mul_nonneg hx hx).trans h3
      exact abs_le.2 ⟨by linarith only [h1, h4, hx], by linarith only [h2, h3, hsx, hx, hy]⟩

private lemma far_ent_int {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v => g v * Real.log (g v) := by
  first
    | obtain ⟨B, hB⟩ := far_gbdd hg
      have h1 : Integrable fun v : Vec3 => (|B| + 1) * (ang v ^ 2 * g v) + Real.exp (-(1 * ang v ^ 2)) :=
        ((far_int hg).const_mul (|B| + 1)).add (far_gauss one_pos)
      refine h1.mono' ((far_meas hg).1.mul (Real.measurable_log.comp (far_meas hg).1)).aestronglyMeasurable ?_
      filter_upwards [hB] with v hv
      rw [Real.norm_eq_abs]
      exact far_pt_xlog ((far_meas hg).2 v) (hv.trans (le_abs_self B)) (one_le_pow₀ (far_ang v).1)

private lemma far_pt_mom {a L s x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hyL : y ≤ L * Real.exp (-(a * s))) :
    a / 2 * (s * x) ≤ relDensity x y + L * Real.exp (-(a / 2 * s)) := by
  first
    | have h := far_young hx hy (a / 2 * s)
      have h2 : y * Real.exp (a / 2 * s) ≤ L * Real.exp (-(a / 2 * s)) := by
        calc y * Real.exp (a / 2 * s) ≤ L * Real.exp (-(a * s)) * Real.exp (a / 2 * s) :=
              mul_le_mul_of_nonneg_right hyL (Real.exp_pos _).le
          _ = L * Real.exp (-(a / 2 * s)) := by
              rw [mul_assoc, ← Real.exp_add, show -(a * s) + a / 2 * s = -(a / 2 * s) by ring]
      linarith only [h, h2, hy]

private lemma far_pt_log {a L s x y : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (hs : 1 ≤ s) (hx : 0 ≤ x)
    (hyl : Real.exp (-(L * s)) ≤ y) (hyL : y ≤ L * Real.exp (-(a * s))) :
    |x * Real.log y| ≤ L * (s * x) ∧ y ≤ L * Real.exp (-(a / 2 * s)) := by
  first
    | have hy : 0 < y := (Real.exp_pos _).trans_le hyl
      have hL0 : 0 ≤ L := zero_le_one.trans hL
      have has : 0 < a * s := mul_pos ha (zero_lt_one.trans_le hs)
      have h1 : -(L * s) ≤ Real.log y := (Real.le_log_iff_exp_le hy).2 hyl
      have h2 : Real.exp (-(a * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [has])
      have h3 : y ≤ L := hyL.trans (mul_le_of_le_one_right hL0 h2)
      have h4 : L ≤ L * s := le_mul_of_one_le_right hL0 hs
      have h5 : Real.log y ≤ L * s := (far_log_le hy.le).trans (h3.trans h4)
      have h6 : |Real.log y| ≤ L * s := abs_le.2 ⟨h1, h5⟩
      refine ⟨?_, hyL.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [has])) hL0)⟩
      rw [abs_mul, abs_of_nonneg hx]
      calc x * |Real.log y| ≤ x * (L * s) := mul_le_mul_of_nonneg_left h6 hx
        _ = L * (s * x) := by ring

private lemma far_pt_ent {L s x y W : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) (hy : 0 < y)
    (h1 : |x * Real.log y| ≤ L * (s * x)) (h2 : y ≤ W) :
    |x * Real.log x| ≤ relDensity x y + W + (1 + L) * (s * x) := by
  first
    | have h3 := far_rel_nonneg hx hy
      have h4 := far_rel hx hy
      have h5 : x ≤ s * x := le_mul_of_one_le_left hx hs
      have h6 := abs_le.1 h1
      exact abs_le.2 ⟨by linarith only [h3, h4, h5, h6.1, hx, h2, hy], by linarith only [h3, h4, h5, h6.2, hx, h2, hy]⟩

private lemma far_arith {a L J E M N : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (hJ : 0 ≤ J) (hE : 0 ≤ E)
    (hM : a / 2 * M ≤ E + L * J) (hN : N ≤ E + L * J + (1 + L) * M) :
    M ≤ (1 + L * J) * (1 + (2 + L) * (2 / a)) * (1 + E) ∧ N ≤ (1 + L * J) * (1 + (2 + L) * (2 / a)) * (1 + E) := by
  first
    | have hLJ : 0 ≤ L * J := mul_nonneg (zero_le_one.trans hL) hJ
      have hi : 0 < 2 / a := div_pos two_pos ha
      have hne : a ≠ 0 := ha.ne'
      have e0 : 2 / a * (a / 2) = 1 := by field_simp
      obtain ⟨i, hie⟩ : ∃ i, i = 2 / a := ⟨_, rfl⟩
      rw [← hie] at e0 hi ⊢
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1 + L * J) * (1 + E) := ⟨_, rfl⟩
      have h0 : 0 ≤ L * J * E := mul_nonneg hLJ hE
      have hZ1 : E + L * J ≤ Z := by
        rw [hZ]
        linarith only [h0]
      have hZ0 : 0 ≤ Z := (add_nonneg hE hLJ).trans hZ1
      have h1 : M ≤ i * Z := by
        have h2 := mul_le_mul_of_nonneg_left (hM.trans hZ1) hi.le
        have h3 : i * (a / 2 * M) = M := by rw [← mul_assoc, e0, one_mul]
        rwa [h3] at h2
      have h4 : 0 ≤ i * Z := mul_nonneg hi.le hZ0
      have h5 : 0 ≤ L * (i * Z) := mul_nonneg (zero_le_one.trans hL) h4
      have h6 : (1 + L) * M ≤ (1 + L) * (i * Z) := mul_le_mul_of_nonneg_left h1 (by linarith only [hL])
      have e : (1 + L * J) * (1 + (2 + L) * i) * (1 + E) = Z + 2 * (i * Z) + L * (i * Z) := by
        rw [hZ]
        ring
      rw [e]
      exact ⟨by linarith only [h1, h4, h5, hZ0], by linarith only [hN, hZ1, h6, h4]⟩

set_option maxHeartbeats 1600000 in
/-- The moments and the entropy of a gas relative to a function between two Gaussians. -/
private lemma far_between {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L) :
    ∃ C ≥ (1 : ℝ), ∀ F g : Vec3 → ℝ, Measurable F → (∀ v, Real.exp (-(L * ang v ^ 2)) ≤ F v) →
      (∀ v, F v ≤ L * Real.exp (-(a * ang v ^ 2))) → VelFin g →
        (∫ v, ang v ^ 2 * g v) ≤ C * (1 + velEnt g F) ∧
        |∫ v, g v * Real.log (g v)| ≤ C * (1 + velEnt g F) := by
  first
    | have hW : Integrable fun v : Vec3 => Real.exp (-(a / 2 * ang v ^ 2)) := far_gauss (half_pos ha)
      obtain ⟨J, hJ⟩ : ∃ J, J = ∫ v : Vec3, Real.exp (-(a / 2 * ang v ^ 2)) := ⟨_, rfl⟩
      have hJ0 : 0 ≤ J := by
        rw [hJ]
        exact integral_nonneg fun v => (Real.exp_pos _).le
      have hL0 : 0 ≤ L := zero_le_one.trans hL
      have c1 : 0 ≤ L * J := mul_nonneg hL0 hJ0
      have c2 : 0 ≤ (2 + L) * (2 / a) := mul_nonneg (by linarith only [hL0]) (div_pos two_pos ha).le
      refine ⟨(1 + L * J) * (1 + (2 + L) * (2 / a)),
        one_le_mul_of_one_le_of_one_le (by linarith only [c1]) (by linarith only [c2]), ?_⟩
      intro F g hFm hFl hFu hg
      have h0 := (far_meas hg).2
      have hs : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => one_le_pow₀ (far_ang v).1
      have hF0 : ∀ v, 0 < F v := fun v => (Real.exp_pos _).trans_le (hFl v)
      have hlog := fun v : Vec3 => far_pt_log ha hL (hs v) (h0 v) (hFl v) (hFu v)
      have hI := far_int hg
      have hI0 := far_int0 hg
      have hLW : Integrable fun v : Vec3 => L * Real.exp (-(a / 2 * ang v ^ 2)) := hW.const_mul L
      have hFi : Integrable F := by
        refine hLW.mono' hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (hF0 v)]
        exact (hlog v).2
      have hgF : Integrable fun v => g v * Real.log (F v) := by
        refine (hI.const_mul L).mono' ((far_meas hg).1.mul (Real.measurable_log.comp hFm)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs]
        exact (hlog v).1
      have hR0 : ∀ v, 0 ≤ relDensity (g v) (F v) := fun v => far_rel_nonneg (h0 v) (hF0 v)
      have hRi : Integrable fun v => relDensity (g v) (F v) := by
        have e : (fun v => relDensity (g v) (F v)) =
            fun v => g v * Real.log (g v) - g v + F v - g v * Real.log (F v) := funext fun v => far_rel (h0 v) (hF0 v)
        rw [e]
        exact (((far_ent_int hg).sub hI0).add hFi).sub hgF
      rw [far_velEnt hRi hR0]
      have hE0 : 0 ≤ ∫ v, relDensity (g v) (F v) := integral_nonneg hR0
      have hS : Integrable fun v => relDensity (g v) (F v) + L * Real.exp (-(a / 2 * ang v ^ 2)) := hRi.add hLW
      have eS : (∫ v, (relDensity (g v) (F v) + L * Real.exp (-(a / 2 * ang v ^ 2)))) =
          (∫ v, relDensity (g v) (F v)) + L * J := by
        rw [integral_add hRi hLW, integral_const_mul, ← hJ]
      have hM : a / 2 * (∫ v, ang v ^ 2 * g v) ≤ (∫ v, relDensity (g v) (F v)) + L * J := by
        rw [← eS, ← integral_const_mul]
        exact integral_mono (hI.const_mul (a / 2)) hS fun v => far_pt_mom (h0 v) (hF0 v) (hFu v)
      have hN : |∫ v, g v * Real.log (g v)| ≤
          (∫ v, relDensity (g v) (F v)) + L * J + (1 + L) * ∫ v, ang v ^ 2 * g v := by
        rw [← eS, ← integral_const_mul, ← integral_add hS (hI.const_mul (1 + L))]
        exact far_bd (hS.add (hI.const_mul (1 + L))) fun v => far_pt_ent (hs v) (h0 v) (hF0 v) (hlog v).1 (hlog v).2
      exact far_arith ha hL hJ0 hE0 hM hN

/-- The moments and the entropy of the gas, from the two Gaussians. -/
private lemma far_moments {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b)
    (hbq : b * (4 * q + 4) ≤ 1 / 2) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ P : Loc, P.Adm m B K q b δ ε →
      ∀ g : Vec3 → ℝ, VelFin g →
        (∫ v, ang v ^ 2 * g v) ≤ C * (1 + velEnt g P.gas) ∧
        |∫ v, g v * Real.log (g v)| ≤ C * (1 + velEnt g P.gas) := by
  first
    | have h0 : 0 ≤ b * (q : ℝ) := mul_nonneg hb.le (Nat.cast_nonneg q)
      have hbq' : b * q ≤ 1 / 2 := by linarith only [h0, hbq, hb]
      obtain ⟨a, ha, L, hL, ε₀, hε₀, hgas⟩ := far_gas (B := B) hm K q hb hbq' δ
      obtain ⟨C, hC, h⟩ := far_between ha hL
      refine ⟨C, hC, ε₀, hε₀, fun ε hε P hP g hg => ?_⟩
      obtain ⟨g1, g2, g3⟩ := hgas ε hε P hP
      exact h P.gas g g1 g2 g3 hg

/-! ### The bounds for the coefficients -/

/-- OPEN (if the guess of the names fails). The box for the temperature and the velocity, a field of `IsApprox`. -/
private lemma far_box (K c C₀ : ℝ) (q K₀ : ℕ) (b δ : ℝ) :
    ∃ m > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ),
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ y : ℝ,
        m ≤ F.θ t y ∧ F.θ t y ≤ A ∧ |F.u t y| ≤ A := by
  first
    | refine ⟨(max K 1)⁻¹, inv_pos.2 (zero_lt_one.trans_le (le_max_right K 1)), max K 1, le_max_right K 1, ?_⟩
      intro T ε U F r hF t ht y
      have hK : 1 ≤ K := hF.good.one_le_K
      rw [max_eq_left hK]
      exact ⟨(hF.box_θ t ht y).1, (hF.box_θ t ht y).2, hF.box_u t ht y⟩

/-- The first derivatives of the fields, from the fields of `IsApprox`. Everything else about the coefficients follows from this. -/
private lemma far_grad (K c C₀ : ℝ) (q K₀ : ℕ) (b δ : ℝ) :
    ∃ A ≥ (1 : ℝ), ∀ (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ),
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (y G : ℝ),
        G = ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) →
        |deriv (F.θ t) y| ≤ A * ε ∧ |deriv (fun s => F.θ s y) t| ≤ A * G ∧ |deriv (fun s => F.u s y) t| ≤ A * G ∧
        |deriv (F.u t) y| ≤ A * G ∧ |deriv (F.τ t) y| ≤ A * G := by
  first
    | refine ⟨max K 1, le_max_right K 1, ?_⟩
      intro T ε U F r hF t ht y G hG
      have hK : 1 ≤ K := hF.good.one_le_K
      have hK0 : 0 < K := zero_lt_one.trans_le hK
      rw [max_eq_left hK]
      have h1 : |deriv (F.θ t) y| ≤ K * ε := (hF.first_θ t ht y).2
      have h2 : |deriv (fun s => F.θ s y) t| ≤ K * ε := (hF.first_θ t ht y).1
      have h3 : |deriv (fun s => F.u s y) t| ≤ K * ε := (hF.first_u t ht y).1
      have h4 : |deriv (F.u t) y| ≤ K * ε := (hF.first_u t ht y).2
      have h5 : |deriv (F.τ t) y| ≤ K * ε := (hF.first_τ t ht y).2
      have h6 : 0 ≤ K * ε := (abs_nonneg _).trans h1
      have hε : 0 ≤ ε := by
        by_contra hc
        have h7 := mul_neg_of_pos_of_neg hK0 (not_le.1 hc)
        exact absurd h6 (not_le.2 h7)
      have hz : 0 ≤ ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) :=
        mul_nonneg (mul_nonneg hε (pow_nonneg (Real.rpow_nonneg hε _) _)) (Real.exp_pos _).le
      have hεG : ε ≤ G := by linarith only [hG, hz]
      have up : K * ε ≤ K * G := mul_le_mul_of_nonneg_left hεG hK0.le
      exact ⟨h1, h2.trans up, h3.trans up, h4.trans up, h5.trans up⟩

/-- The derivative of `ρ θ` with `ρ = 1/τ`. -/
private lemma far_calc {τ θ : ℝ → ℝ} {t τ' θ' : ℝ} (hτ : HasDerivAt τ τ' t) (hθ : HasDerivAt θ θ' t) (h0 : 0 < τ t) :
    deriv (fun s => (τ s)⁻¹ * θ s) t = (τ t)⁻¹ * θ' - τ' * (τ t)⁻¹ ^ 2 * θ t := by
  first
    | have h : HasDerivAt (fun s => (τ s)⁻¹ * θ s) (-τ' / τ t ^ 2 * θ t + (τ t)⁻¹ * θ') t := (hτ.inv h0.ne').mul hθ
      rw [h.deriv]
      ring

/-- The derivative of `θ (-log ρ + (3/2) log (2πθ) - 1)` with `ρ = 1/τ`. -/
private lemma far_calc_log {τ θ : ℝ → ℝ} {t τ' θ' : ℝ} (hτ : HasDerivAt τ τ' t) (hθ : HasDerivAt θ θ' t)
    (h0 : 0 < τ t) (h1 : 0 < θ t) :
    deriv (fun s => θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)) t =
      θ' * (Real.log (τ t) + 3 / 2 * Real.log (2 * Real.pi * θ t) - 1) + θ t * (τ' / τ t) + 3 / 2 * θ' := by
  first
    | have a1 : HasDerivAt (fun s => Real.log (τ s)) (τ' / τ t) t := hτ.log h0.ne'
      have a2 : HasDerivAt (fun s => Real.log (2 * Real.pi * θ s)) (2 * Real.pi * θ' / (2 * Real.pi * θ t)) t :=
        (hθ.const_mul (2 * Real.pi)).log (mul_pos (mul_pos two_pos Real.pi_pos) h1).ne'
      have a3 : HasDerivAt (fun s => Real.log (τ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)
          (τ' / τ t + 3 / 2 * (2 * Real.pi * θ' / (2 * Real.pi * θ t))) t :=
        (a1.add (a2.const_mul (3 / 2))).sub_const 1
      have a4 : HasDerivAt (fun s => θ s * (Real.log (τ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1))
          (θ' * (Real.log (τ t) + 3 / 2 * Real.log (2 * Real.pi * θ t) - 1) +
            θ t * (τ' / τ t + 3 / 2 * (2 * Real.pi * θ' / (2 * Real.pi * θ t)))) t := hθ.mul a3
      have hf : (fun s => θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)) =
          fun s => θ s * (Real.log (τ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1) := by
        funext s
        rw [Real.log_inv, neg_neg]
      have e1 : 2 * Real.pi * θ' / (2 * Real.pi * θ t) = θ' / θ t :=
        mul_div_mul_left _ _ (mul_pos two_pos Real.pi_pos).ne'
      have hne : θ t ≠ 0 := h1.ne'
      have e2 : θ t * (θ' / θ t) = θ' := by field_simp
      rw [hf, a4.deriv, e1]
      linear_combination (3 / 2) * e2

private lemma far_pres_le {i Q a A β τ' θ θ' : ℝ} (hi0 : 0 ≤ i) (hi : i ≤ Q) (hθ : |θ| ≤ A) (h1 : |τ'| ≤ a)
    (h2 : |θ'| ≤ β) : |i * θ' - τ' * i ^ 2 * θ| ≤ Q * β + a * Q ^ 2 * A := by
  first
    | have e0 : |i| ≤ Q := by rwa [abs_of_nonneg hi0]
      have e1 := abs_le.1 (far_mul e0 h2)
      have e2 : |i ^ 2| ≤ Q ^ 2 := by
        rw [abs_of_nonneg (pow_nonneg hi0 2)]
        exact pow_le_pow_left₀ hi0 hi 2
      have e3 := abs_le.1 (far_mul (far_mul h1 e2) hθ)
      exact abs_le.2 ⟨by linarith only [e1.1, e3.2], by linarith only [e1.2, e3.1]⟩

private lemma far_logs {Q A m τ θ : ℝ} (hτ : 0 < τ) (hτQ : τ ≤ Q) (hiQ : τ⁻¹ ≤ Q) (hm : 0 < m) (hmθ : m ≤ θ)
    (hθA : θ ≤ A) :
    |Real.log τ + 3 / 2 * Real.log (2 * Real.pi * θ) - 1| ≤ 2 * Q + 3 / 2 * (7 * A + m⁻¹) + 1 := by
  first
    | have hθ : 0 < θ := hm.trans_le hmθ
      have p1 := Real.pi_gt_three
      have p2 := Real.pi_lt_d2
      have hx : 0 < 2 * Real.pi * θ := mul_pos (mul_pos two_pos Real.pi_pos) hθ
      have a1 := abs_le.1 (far_abslog hτ)
      have a2 := abs_le.1 (far_abslog hx)
      have a3 : 2 * Real.pi * θ ≤ 7 * A := by
        have h := mul_le_mul_of_nonneg_right (show 2 * Real.pi ≤ 7 by linarith only [p2]) hθ.le
        linarith only [h, hθA]
      have a4 : m ≤ 2 * Real.pi * θ := by
        have h := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * Real.pi by linarith only [p1]) hθ.le
        linarith only [h, hmθ]
      have a5 : (2 * Real.pi * θ)⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hx hm).2 a4
      exact abs_le.2 ⟨by linarith only [a1.1, a2.1, a3, a5, hτQ, hiQ], by linarith only [a1.2, a2.2, a3, a5, hτQ, hiQ]⟩

private lemma far_kappa_le {Q A L g l τ θ τ' θ' : ℝ} (hτ : 0 < τ) (hiQ : τ⁻¹ ≤ Q) (hθ : |θ| ≤ A) (hl : |l| ≤ L)
    (h1 : |τ'| ≤ g) (h2 : |θ'| ≤ g) :
    |θ' * l + θ * (τ' / τ) + 3 / 2 * θ'| ≤ g * L + A * (g * Q) + 3 / 2 * g := by
  first
    | have e0 : |τ⁻¹| ≤ Q := by rwa [abs_of_pos (inv_pos.2 hτ)]
      have e1 := abs_le.1 (far_mul h2 hl)
      have e2 := abs_le.1 (far_mul hθ (far_mul h1 e0))
      have e3 := abs_le.1 h2
      have hd : τ' / τ = τ' * τ⁻¹ := div_eq_mul_inv _ _
      rw [hd]
      exact abs_le.2 ⟨by linarith only [e1.1, e2.1, e3.1], by linarith only [e1.2, e2.2, e3.2]⟩

private lemma far_coef {x p S G : ℝ} (h : x = p * G) (hp : p ≤ S) (hG : 0 ≤ G) : x ≤ S * G := by
  rw [h]
  exact mul_le_mul_of_nonneg_right hp hG

set_option maxHeartbeats 1600000 in
/-- The bounds for the coefficients of the approximate solution, from the box and the first derivatives. -/
private lemma far_slopes (K c C₀ : ℝ) (q K₀ : ℕ) {b : ℝ} (hb : 0 < b)
    (hbq : b * (4 * q + 4) ≤ 1 / 2) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ m > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ)
      (Y : ℝ → ℝ → ℝ), IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ), ∀ G : ℝ,
        G = ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) →
        m ≤ F.θ t y' ∧ F.θ t y' ≤ A ∧ |F.u t (Y t x)| ≤ A ∧ |deriv (F.θ t) y'| ≤ A * ε ∧
        |deriv (fun s => F.θ s y') t| ≤ A * G ∧
        |deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t| ≤ A * G ∧
        |F.acc t (Y t x)| ≤ A * G ∧ |F.ux t (Y t x)| ≤ A * G ∧
        |deriv (fun s => F.ρ s y' * F.θ s y') t| ≤ A * G ∧
        |deriv (fun y => F.ρ t y * F.θ t y) y'| ≤ A * G ∧
        |F.ρ t y' * F.θ t y' * F.ux t (Y t x)| ≤ A * G := by
  first
    | obtain ⟨m, hm, A₁, hA₁, hbox⟩ := far_box K c C₀ q K₀ b δ
      obtain ⟨A₂, hA₂, hgrad⟩ := far_grad K c C₀ q K₀ b δ
      obtain ⟨Q, hQe⟩ : ∃ Q, Q = max K 1 := ⟨_, rfl⟩
      have hQ1 : 1 ≤ Q := by
        rw [hQe]
        exact le_max_right _ _
      have hKQ : K ≤ Q := by
        rw [hQe]
        exact le_max_left _ _
      obtain ⟨A, hAe⟩ : ∃ A, A = A₁ + A₂ := ⟨_, rfl⟩
      have hA1 : 1 ≤ A := by linarith only [hAe, hA₁, hA₂]
      have hA₁A : A₁ ≤ A := by linarith only [hAe, hA₂]
      have hA₂A : A₂ ≤ A := by linarith only [hAe, hA₁]
      have hA0 : 0 < A := zero_lt_one.trans_le hA1
      have hQ0 : 0 < Q := zero_lt_one.trans_le hQ1
      have hmi : 0 < m⁻¹ := inv_pos.2 hm
      obtain ⟨p₂, hp₂⟩ : ∃ z, z = Q * A := ⟨_, rfl⟩
      obtain ⟨p₃, hp₃⟩ : ∃ z, z = Q * A * (Q * A) := ⟨_, rfl⟩
      obtain ⟨p₄, hp₄⟩ : ∃ z, z = Q * A + A * Q ^ 2 * A := ⟨_, rfl⟩
      obtain ⟨p₅, hp₅⟩ : ∃ z, z = A * (2 * Q + 3 / 2 * (7 * A + m⁻¹) + 1) + A * (A * Q) + 3 / 2 * A := ⟨_, rfl⟩
      have n₂ : 0 < p₂ := by
        rw [hp₂]
        positivity
      have n₃ : 0 < p₃ := by
        rw [hp₃]
        positivity
      have n₄ : 0 < p₄ := by
        rw [hp₄]
        positivity
      have n₅ : 0 < p₅ := by
        rw [hp₅]
        positivity
      obtain ⟨S, hSe⟩ : ∃ S, S = A + p₂ + p₃ + p₄ + p₅ := ⟨_, rfl⟩
      have s₁ : A ≤ S := by linarith only [hSe, n₂, n₃, n₄, n₅]
      have s₂ : p₂ ≤ S := by linarith only [hSe, hA0, n₃, n₄, n₅]
      have s₃ : p₃ ≤ S := by linarith only [hSe, hA0, n₂, n₄, n₅]
      have s₄ : p₄ ≤ S := by linarith only [hSe, hA0, n₂, n₃, n₅]
      have s₅ : p₅ ≤ S := by linarith only [hSe, hA0, n₂, n₃, n₄]
      refine ⟨m, hm, S, hA1.trans s₁, ?_⟩
      intro ε hε T U F r Y hF t ht x y' G hG
      have hz : 0 ≤ ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) :=
        mul_nonneg (mul_nonneg hε.1.le (pow_nonneg (Real.rpow_nonneg hε.1.le _) _)) (Real.exp_pos _).le
      have hεG : ε ≤ G := by linarith only [hG, hz]
      have hG0 : 0 ≤ G := hε.1.le.trans hεG
      obtain ⟨a1, a2, -⟩ := hbox T ε U F r hF t ht y'
      obtain ⟨-, -, a4⟩ := hbox T ε U F r hF t ht (Y t x)
      obtain ⟨b1, b2, -, b4, b5⟩ := hgrad T ε U F r hF t ht y' G hG
      obtain ⟨-, -, b6, b7, -⟩ := hgrad T ε U F r hF t ht (Y t x) G hG
      have up : A₂ * G ≤ A * G := mul_le_mul_of_nonneg_right hA₂A hG0
      have hSG : A * G ≤ S * G := mul_le_mul_of_nonneg_right s₁ hG0
      have hK1 : 1 ≤ K := hF.good.one_le_K
      have hK0 : 0 < K := zero_lt_one.trans_le hK1
      have t1 : K⁻¹ ≤ F.τ t y' := (hF.box_τ t ht y').1
      have t2 : F.τ t y' ≤ K := (hF.box_τ t ht y').2
      have t3 : K⁻¹ ≤ F.τ t (Y t x) := (hF.box_τ t ht (Y t x)).1
      have hτ0 : 0 < F.τ t y' := (inv_pos.2 hK0).trans_le t1
      have hτ1 : 0 < F.τ t (Y t x) := (inv_pos.2 hK0).trans_le t3
      have i1 : (F.τ t y')⁻¹ ≤ Q := (inv_le_of_inv_le₀ hK0 t1).trans hKQ
      have i2 : (F.τ t (Y t x))⁻¹ ≤ Q := (inv_le_of_inv_le₀ hK0 t3).trans hKQ
      have hθ0 : 0 < F.θ t y' := hm.trans_le a1
      have hθA : F.θ t y' ≤ A := a2.trans hA₁A
      have hθ' : |F.θ t y'| ≤ A := by rwa [abs_of_pos hθ0]
      obtain ⟨sτ, sτ'⟩ := mix_sections ((hF.smooth_τ t ht y').differentiableAt (by first | norm_num | exact two_ne_zero | simp))
      obtain ⟨sθ, sθ'⟩ := mix_sections ((hF.smooth_θ t ht y').differentiableAt (by first | norm_num | exact two_ne_zero | simp))
      have hmass : deriv (fun s => F.τ s y') t = deriv (F.u t) y' := hF.mass t ht y'
      have c1 : |deriv (fun s => F.τ s y') t| ≤ A * G := by
        rw [hmass]
        exact b4.trans up
      have c2 : |deriv (fun s => F.θ s y') t| ≤ A * G := b2.trans up
      have c3 : |deriv (F.τ t) y'| ≤ A * G := b5.trans up
      have c4 : |deriv (F.θ t) y'| ≤ A * G :=
        b1.trans ((mul_le_mul_of_nonneg_right hA₂A hε.1.le).trans (mul_le_mul_of_nonneg_left hεG hA0.le))
      have e1 : deriv (fun s => F.ρ s y' * F.θ s y') t =
          (F.τ t y')⁻¹ * deriv (fun s => F.θ s y') t -
            deriv (fun s => F.τ s y') t * (F.τ t y')⁻¹ ^ 2 * F.θ t y' :=
        far_calc sτ.hasDerivAt sθ.hasDerivAt hτ0
      have e2 : deriv (fun y => F.ρ t y * F.θ t y) y' =
          (F.τ t y')⁻¹ * deriv (F.θ t) y' - deriv (F.τ t) y' * (F.τ t y')⁻¹ ^ 2 * F.θ t y' :=
        far_calc sτ'.hasDerivAt sθ'.hasDerivAt hτ0
      have e3 : deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t =
          deriv (fun s => F.θ s y') t * (Real.log (F.τ t y') + 3 / 2 * Real.log (2 * Real.pi * F.θ t y') - 1) +
            F.θ t y' * (deriv (fun s => F.τ s y') t / F.τ t y') + 3 / 2 * deriv (fun s => F.θ s y') t :=
        far_calc_log sτ.hasDerivAt sθ.hasDerivAt hτ0 hθ0
      have r1 : |F.ρ t y'| ≤ Q := by
        show |(F.τ t y')⁻¹| ≤ Q
        rwa [abs_of_pos (inv_pos.2 hτ0)]
      have r2 : |F.ρ t (Y t x)| ≤ Q := by
        show |(F.τ t (Y t x))⁻¹| ≤ Q
        rwa [abs_of_pos (inv_pos.2 hτ1)]
      have hux : |F.ux t (Y t x)| ≤ Q * (A * G) := by
        show |F.ρ t (Y t x) * deriv (F.u t) (Y t x)| ≤ Q * (A * G)
        exact far_mul r2 (b7.trans up)
      refine ⟨a1, hθA.trans s₁, a4.trans (hA₁A.trans s₁),
        b1.trans (mul_le_mul_of_nonneg_right (hA₂A.trans s₁) hε.1.le), c2.trans hSG, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e3]
        exact (far_kappa_le hτ0 i1 hθ' (far_logs hτ0 (t2.trans hKQ) i1 hm a1 hθA) c1 c2).trans
          (far_coef (by rw [hp₅]; ring) s₅ hG0)
      · show |deriv (fun s => F.u s (Y t x)) t| ≤ S * G
        exact (b6.trans up).trans hSG
      · exact hux.trans (far_coef (by rw [hp₂]; ring) s₂ hG0)
      · rw [e1]
        exact (far_pres_le (inv_pos.2 hτ0).le i1 hθ' c1 c2).trans (far_coef (by rw [hp₄]; ring) s₄ hG0)
      · rw [e2]
        exact (far_pres_le (inv_pos.2 hτ0).le i1 hθ' c3 c4).trans (far_coef (by rw [hp₄]; ring) s₄ hG0)
      · exact (far_mul (far_mul r1 hθ') hux).trans (far_coef (by rw [hp₃]; ring) s₃ hG0)

set_option maxHeartbeats 1600000 in
/-- Far gas, `𝖾 ≥ κ₀`. -/
theorem point_far (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) {κ₀ : ℝ} (hκ : κ₀ ∈ Ioo (0 : ℝ) 1) {b : ℝ} (hb : 0 < b) (hbq : b * (4 * q + 4) ≤ 1 / 2)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ c₁ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ)
      (Y : ℝ → ℝ → ℝ), IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), VelFin g → entProd g ≠ ⊤ →
        κ₀ ≤ velEnt g (F.hat Y t x y').gas →
          F.iRate Y t x y' g ≤ -(c₁ * (prodψ (F.hat Y t x y').ψ g).toReal) +
            C * (ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t))) * velEnt g (F.hat Y t x y').gas +
            C * ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) * (dens g ^ 2 * bulkRadius g) := by
  first
    | have hbq0 : 0 ≤ b * (q : ℝ) := mul_nonneg hb.le (Nat.cast_nonneg q)
      have hbq' : b * q ≤ 1 / 2 := by nlinarith only [hbq0, hbq, hb]
      obtain ⟨m₁, hm₁, B, K', hadm⟩ := hat_adm K c C₀ q K₀
      obtain ⟨m, hm, A, hA, hsl⟩ := far_slopes K c C₀ q K₀ hb hbq hδ
      obtain ⟨C₁, hC₁, ε₁, hε₁, hmom⟩ := far_moments (B := B) hm₁ K' q hb hbq hδ
      obtain ⟨Cp, hCp, hprod⟩ := prod_compare (B := B) hm₁ K' q hb hbq'
      obtain ⟨Cφ, hCφ, hphi⟩ := phiRate_le K c C₀ q K₀ hδ.1
      obtain ⟨Cw, hCw, hflux⟩ := far_flux
      obtain ⟨κ, hκe⟩ : ∃ κ, κ = min (m / 8) (1 / 2) := ⟨_, rfl⟩
      have hm8 : 0 < m / 8 := by linarith only [hm]
      have hκ0 : 0 < κ := by
        rw [hκe]
        exact lt_min hm8 (by norm_num)
      have hκ1 : κ < 1 := by
        rw [hκe]
        exact (min_le_right _ _).trans_lt (by norm_num)
      have hκm : κ ≤ m / 8 := by
        rw [hκe]
        exact min_le_left _ _
      obtain ⟨q₀, hq₀, Kκ, hKκ, hent⟩ := entFlux_small H (δ := κ) ⟨hκ0, hκ1⟩
      have hA0 : 0 < A := zero_lt_one.trans_le hA
      have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁
      have hCp0 : 0 < Cp := zero_lt_one.trans_le hCp
      have hCφ0 : 0 < Cφ := zero_lt_one.trans_le hCφ
      have hCw0 : 0 < Cw := zero_lt_one.trans_le hCw
      have hKκ0 : 0 < Kκ := zero_lt_one.trans_le hKκ
      have hκ₀ : 0 < κ₀ := hκ.1
      obtain ⟨N, hN⟩ : ∃ N, N = C₁ * (1 + κ₀⁻¹) := ⟨_, rfl⟩
      have hN0 : 0 < N := by
        rw [hN]
        positivity
      obtain ⟨K₁, hK₁⟩ : ∃ z, z = Kκ * A ^ 2 := ⟨_, rfl⟩
      obtain ⟨K₂, hK₂⟩ : ∃ z, z = (4 * A + 2 * (A * (1 + A)) + A * (1 + A) ^ 2 + 2 * Cφ) * N := ⟨_, rfl⟩
      obtain ⟨K₃, hK₃⟩ : ∃ z, z = Cφ * Cw := ⟨_, rfl⟩
      have hK₁0 : 0 < K₁ := by
        rw [hK₁]
        positivity
      have hK₂0 : 0 < K₂ := by
        rw [hK₂]
        positivity
      have hK₃0 : 0 < K₃ := by
        rw [hK₃]
        positivity
      have hACp : 0 < A * Cp := mul_pos hA0 hCp0
      have hmCp : 0 < m / 8 * Cp := mul_pos hm8 hCp0
      have hL0 : 0 < K₃ + A * Cp := add_pos hK₃0 hACp
      have hm4 : 0 < m / 4 := by linarith only [hm]
      refine ⟨m / 8, hm8, K₁ + K₃ + A * Cp + m / 8 * Cp + K₂ + 1,
        by linarith only [hK₁0, hK₂0, hK₃0, hACp, hmCp],
        min ε₁ (min (q₀ / A) (min (m / 4 / (K₃ + A * Cp)) (1 / Cp))),
        ⟨lt_min hε₁.1 (lt_min (div_pos hq₀.1 hA0) (lt_min (div_pos hm4 hL0) (div_pos one_pos hCp0))),
          (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
      intro ε hε T U F r Y hF t ht x y' g hg hD hE
      have hε0 : 0 < ε := hε.1
      have hεa : ε ≤ ε₁ := hε.2.trans (min_le_left _ _)
      have hεb := hε.2.trans (min_le_right _ _)
      have hεc : ε ≤ q₀ / A := hεb.trans (min_le_left _ _)
      have hεd := hεb.trans (min_le_right _ _)
      have hεe : ε ≤ m / 4 / (K₃ + A * Cp) := hεd.trans (min_le_left _ _)
      have hεf : ε ≤ 1 / Cp := hεd.trans (min_le_right _ _)
      have hε1 : ε ≤ 1 := hεa.trans hε₁.2.le
      have hq' : A * ε ≤ q₀ := (le_div_iff₀' hA0).1 hεc
      have hLε : (K₃ + A * Cp) * ε ≤ m / 4 := (le_div_iff₀' hL0).1 hεe
      have hCε : Cp * ε ≤ 1 := (le_div_iff₀' hCp0).1 hεf
      have hP := hadm b δ T ε U F r Y hF t ht x y'
      obtain ⟨hmθ, hθA, hu, hθy, hθt, hκt, hacc, hux, hpt, hpy, hpu⟩ :=
        hsl ε ⟨hε0, hε1⟩ T U F r Y hF t ht x y' _ rfl
      obtain ⟨hM, hLg⟩ := hmom ε ⟨hε0, hεa⟩ _ hP g hg
      obtain ⟨-, hψ, -, hQ⟩ := hprod ε ⟨hε0, hε1⟩ δ _ hP g hg hD
      obtain ⟨hWi, hW⟩ := hflux g hg hD
      obtain ⟨-, -, hJ⟩ := jRate_integral hF ht x y' hg
      obtain ⟨hdM, hdm, hV⟩ := far_lin hg (F.u t (Y t x))
      have hsplit := far_split (Y := Y) hF ht x y' hg hD (hm.le.trans hmθ)
      have hρ0 := far_dens_nonneg hg
      have hX0 : 0 ≤ dens g ^ 2 * bulkRadius g := mul_nonneg (sq_nonneg _) (far_radius g)
      have hD0 : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
      have hE0 : 0 ≤ velEnt g (F.hat Y t x y').gas := hκ₀.le.trans hE
      have hs0 : 0 ≤ Real.exp (-(c * t)) := (Real.exp_pos _).le
      obtain ⟨hR1, hR2⟩ := far_pow (q := q) hε0 hε1 hb hbq
      have hR0 : 0 ≤ ε ^ (-b) := zero_le_one.trans hR1
      obtain ⟨p1, p2, p3, p4⟩ := far_pow' (q := q) hε0.le hR1 hs0 hR2
      have hG0 : 0 ≤ ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) :=
        add_nonneg hε0.le (mul_nonneg (mul_nonneg hε0.le (pow_nonneg hR0 _)) hs0)
      have hi : 1 ≤ κ₀⁻¹ * velEnt g (F.hat Y t x y').gas := by
        have h := mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hκ₀.le)
        rwa [inv_mul_cancel₀ hκ₀.ne'] at h
      obtain ⟨hS1, hS2⟩ := far_S hC₁ hi hE0
      rw [← hN] at hS1 hS2
      have hMS := hM.trans hS1
      have hLS := hLg.trans hS1
      have hM0 := hρ0.trans hdM
      have hρS := hdM.trans hMS
      have hdm' := hdm.trans (mul_le_mul (add_le_add (le_refl (1 : ℝ)) hu) hMS hM0 (by positivity))
      have hV' := hV.trans (mul_le_mul
        (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1 : ℝ)) hu) 2) hMS hM0 (by positivity))
      have ht1 := far_enn hκ0.le (mul_nonneg (mul_nonneg hKκ0.le (sq_nonneg (A * ε))) hX0) hD
        (hent (A * ε) ⟨mul_nonneg hA0.le hε0.le, hq'⟩ g hg)
      have hZ1 : dens g * deriv (F.θ t) y' * entFlux g ≤ m / 8 * (entProd g).toReal +
          K₁ * (ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g)) := by
        have g1 := mul_le_mul_of_nonneg_right hκm hD0
        have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p3 hX0) hK₁0.le
        have g3 : Kκ * (A * ε) ^ 2 * (dens g ^ 2 * bulkRadius g) = K₁ * (ε ^ 2 * (dens g ^ 2 * bulkRadius g)) := by
          rw [hK₁]
          ring
        rw [g3] at ht1
        exact (far_T1 hρ0 hθy).trans (ht1.trans (add_le_add g1 g2))
      have hW0 : 0 ≤ ∫ v : Vec3, |v 0 * dens g - massFlux g| * g v :=
        integral_nonneg fun v => mul_nonneg (abs_nonneg _) ((far_meas hg).2 v)
      have hZ6 := (far_phi hg (mul_nonneg (mul_nonneg hCφ0.le (sq_nonneg ε)) (pow_nonneg hR0 q))
        (fun v => hphi b T ε U F r Y hF t ht x y' g v) hWi).trans
        (far_Z6 hCφ0.le hε0.le hs0 (pow_nonneg hR0 q) p2 p1 p4 hρ0 hρS hM0 hMS hW0 hW)
      have hsum := far_sum hA hS2 hG0 hρ0 hρS hLS hdm' hV' hθt hκt hacc hux hpt hpy hpu hZ1 hZ6 hJ
      have hs1 := (mul_le_mul_of_nonneg_left p1 hCp0.le).trans hCε
      have hs2 := (mul_le_mul_of_nonneg_left p1 hL0.le).trans hLε
      have hJ' : (∫ v, F.jRate Y t x y' g v) ≤ m / 8 * (entProd g).toReal +
          K₁ * (ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g)) +
          K₂ * ((ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t))) * velEnt g (F.hat Y t x y').gas) +
          K₃ * (ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g + (entProd g).toReal)) := by
        refine hsum.trans (le_of_eq ?_)
        rw [hK₂, hK₃]
        ring
      exact far_final hm hmθ hθA hR1 hD0 hX0 hE0 hCp0.le hK₁0.le hK₃0.le hG0 hsplit hJ' hQ hψ hs1 hs2
        (by linarith only [hK₁0, hK₃0, hACp, hmCp]) (by linarith only [hK₂0])

end HilbertExpansion

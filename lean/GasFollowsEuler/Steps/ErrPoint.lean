-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrLinear

public import GasFollowsEuler.Steps.ErrThin

public import GasFollowsEuler.Steps.ErrDense

public import GasFollowsEuler.Steps.ErrSmall

public import GasFollowsEuler.Steps.CorrCancel

public import GasFollowsEuler.Steps.Square

public import GasFollowsEuler.Steps.Pressure

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Young's inequality for the quadratic errors: a part of the production is absorbed. -/
private lemma young_dense {m K₁ K : ℝ} (hm : 0 < m) (hK₁ : 1 ≤ K₁) (hK : 1 ≤ K) :
    ∃ η > (0 : ℝ), η ≤ 1 ∧ ∃ C ≥ (1 : ℝ), ∀ A D P T e : ℝ, 0 ≤ A → A ≤ η → 0 ≤ D → 0 ≤ P → 1 ≤ T → 0 ≤ e →
      D ≤ 2 * P + K * T * A ^ 2 →
      K₁ * A * (e ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) + D + D ^ (3 / 4 : ℝ)) ≤
        m / 2 * P + C * (T * (A ^ 2 * e + A ^ 2 * e ^ (1 / 2 : ℝ) + A ^ (5 / 2 : ℝ))) := by
  have hK₁0 : 0 < K₁ := by linarith
  have hK0 : 0 < K := by linarith
  refine ⟨min 1 (m / (16 * K₁)), lt_min one_pos (by positivity), min_le_left _ _,
    8 * K₁ ^ 2 / m + 3 * (K₁ * K) + 2 * K₁ * (16 * K₁ / m) ^ 3 + 1, ?_, ?_⟩
  · have : 0 ≤ 8 * K₁ ^ 2 / m + 3 * (K₁ * K) + 2 * K₁ * (16 * K₁ / m) ^ 3 := by positivity
    linarith
  intro A D P T e hA hAη hD hP hT he hDle
  have hA1 : A ≤ 1 := hAη.trans (min_le_left _ _)
  have hAm : 16 * K₁ * A ≤ m := by
    have h := hAη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ q ^ 4 = P :=
    ⟨P ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP]; norm_num⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ b ^ 2 = A :=
    ⟨Real.sqrt A, Real.sqrt_nonneg _, Real.sq_sqrt hA⟩
  obtain ⟨E, hE, rfl⟩ : ∃ E : ℝ, 0 ≤ E ∧ E ^ 2 = e :=
    ⟨Real.sqrt e, Real.sqrt_nonneg _, Real.sq_sqrt he⟩
  have hb1 : b ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hEr : (E ^ 2) ^ (1 / 2 : ℝ) = E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE]; norm_num
  have hbr : (b ^ 2) ^ (5 / 2 : ℝ) = b ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_natCast]; norm_num
  have hKT : 1 ≤ K * T := by nlinarith
  have hsplit : ∀ s : ℝ, 0 < s → s ≤ 1 →
      D ^ s ≤ 2 * (q ^ 4) ^ s + K * T * ((b ^ 2) ^ 2) ^ s := by
    intro s hs hs1
    have h2 : (2 : ℝ) ^ s ≤ 2 := by
      calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
        _ = 2 := Real.rpow_one 2
    have h3 : (K * T) ^ s ≤ K * T := by
      calc (K * T) ^ s ≤ (K * T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKT hs1
        _ = K * T := Real.rpow_one _
    calc D ^ s ≤ (2 * q ^ 4 + K * T * (b ^ 2) ^ 2) ^ s := Real.rpow_le_rpow hD hDle hs.le
      _ ≤ (2 * q ^ 4) ^ s + (K * T * (b ^ 2) ^ 2) ^ s :=
        Real.rpow_add_le_add_rpow (by positivity) (by positivity) hs.le hs1
      _ = 2 ^ s * (q ^ 4) ^ s + (K * T) ^ s * ((b ^ 2) ^ 2) ^ s := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ _ := by gcongr
  have hD1 : D ^ (1 / 2 : ℝ) ≤ 2 * q ^ 2 + K * T * b ^ 2 := by
    have h := hsplit (1 / 2) (by norm_num) (by norm_num)
    have e1 : (q ^ 4) ^ (1 / 2 : ℝ) = q ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_natCast]; norm_num
    have e2 : ((b ^ 2) ^ 2) ^ (1 / 2 : ℝ) = b ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_natCast]; norm_num
    rwa [e1, e2] at h
  have hD2 : D ^ (3 / 4 : ℝ) ≤ 2 * q ^ 3 + K * T * b ^ 3 := by
    have h := hsplit (3 / 4) (by norm_num) (by norm_num)
    have e1 : (q ^ 4) ^ (3 / 4 : ℝ) = q ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_natCast]; norm_num
    have e2 : ((b ^ 2) ^ 2) ^ (3 / 4 : ℝ) = b ^ 3 := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hb, ← Real.rpow_natCast]; norm_num
    rwa [e1, e2] at h
  rw [hEr, hbr]
  have hT0 : 0 < T := by linarith
  have hstep : K₁ * b ^ 2 * (E * D ^ (1 / 2 : ℝ) + D + D ^ (3 / 4 : ℝ)) ≤
      K₁ * b ^ 2 * (E * (2 * q ^ 2 + K * T * b ^ 2) + (2 * q ^ 4 + K * T * (b ^ 2) ^ 2) +
        (2 * q ^ 3 + K * T * b ^ 3)) := by
    gcongr
  refine hstep.trans ?_
  have h1 : 2 * K₁ * (b ^ 2 * E * q ^ 2) ≤ m / 8 * q ^ 4 + 8 * K₁ ^ 2 / m * (b ^ 4 * E ^ 2) := by
    have h := sq_nonneg (m * q ^ 2 - 8 * K₁ * (b ^ 2 * E))
    have h' : 0 ≤ (m * q ^ 2 - 8 * K₁ * (b ^ 2 * E)) ^ 2 / (8 * m) := by positivity
    have e1 : (m * q ^ 2 - 8 * K₁ * (b ^ 2 * E)) ^ 2 / (8 * m) =
        m / 8 * q ^ 4 + 8 * K₁ ^ 2 / m * (b ^ 4 * E ^ 2) - 2 * K₁ * (b ^ 2 * E * q ^ 2) := by
      field_simp
      ring
    linarith
  have h2 : 2 * K₁ * (b ^ 2 * q ^ 4) ≤ m / 8 * q ^ 4 := by
    have hq4 : 0 ≤ q ^ 4 := by positivity
    nlinarith
  have h3 : 2 * K₁ * (b ^ 2 * q ^ 3) ≤ m / 8 * q ^ 4 + 2 * K₁ * (16 * K₁ / m) ^ 3 * b ^ 8 := by
    rcases le_total (16 * K₁ * b ^ 2) (m * q) with h | h
    · have hq3 : 0 ≤ q ^ 3 := by positivity
      have h4 : 0 ≤ 2 * K₁ * (16 * K₁ / m) ^ 3 * b ^ 8 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h hq3]
    · have hq' : q ≤ 16 * K₁ / m * b ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
      have hq3 : q ^ 3 ≤ (16 * K₁ / m * b ^ 2) ^ 3 := pow_le_pow_left₀ hq hq' 3
      calc 2 * K₁ * (b ^ 2 * q ^ 3) ≤ 2 * K₁ * (b ^ 2 * (16 * K₁ / m * b ^ 2) ^ 3) := by gcongr
        _ = 2 * K₁ * (16 * K₁ / m) ^ 3 * b ^ 8 := by ring
        _ ≤ _ := by
          have : 0 ≤ m / 8 * q ^ 4 := by positivity
          linarith
  have hb8 : b ^ 8 ≤ T * b ^ 5 := by
    have h5 : b ^ 8 ≤ b ^ 5 := pow_le_pow_of_le_one hb hb1 (by norm_num)
    have h6 : 0 ≤ b ^ 5 := by positivity
    nlinarith
  have hb6 : T * b ^ 6 ≤ T * b ^ 5 := by
    have h5 : b ^ 6 ≤ b ^ 5 := pow_le_pow_of_le_one hb hb1 (by norm_num)
    gcongr
  have hbE : b ^ 4 * E ^ 2 ≤ T * (b ^ 4 * E ^ 2) := le_mul_of_one_le_left (by positivity) hT
  set c1 := 8 * K₁ ^ 2 / m with hc1
  set c2 := K₁ * K with hc2
  set c3 := 2 * K₁ * (16 * K₁ / m) ^ 3 with hc3
  have hc1' : 0 ≤ c1 := by positivity
  have hc2' : 0 ≤ c2 := by positivity
  have hc3' : 0 ≤ c3 := by positivity
  set X := T * (b ^ 4 * E ^ 2) with hX
  set Y := T * (b ^ 4 * E) with hY
  set Z := T * b ^ 5 with hZ
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have hq40 : 0 ≤ m / 8 * q ^ 4 := by positivity
  have e2 : (c1 + 3 * c2 + c3 + 1) * (T * ((b ^ 2) ^ 2 * E ^ 2 + (b ^ 2) ^ 2 * E + b ^ 5)) =
      (c1 + 3 * c2 + c3 + 1) * (X + Y + Z) := by
    rw [hX, hY, hZ]; ring
  have e3 : K₁ * b ^ 2 * (E * (2 * q ^ 2 + K * T * b ^ 2) + (2 * q ^ 4 + K * T * (b ^ 2) ^ 2) +
        (2 * q ^ 3 + K * T * b ^ 3)) =
      2 * K₁ * (b ^ 2 * E * q ^ 2) + 2 * K₁ * (b ^ 2 * q ^ 4) + 2 * K₁ * (b ^ 2 * q ^ 3) +
        c2 * Y + c2 * (T * b ^ 6) + c2 * Z := by
    rw [hc2, hY, hZ]; ring
  rw [e2, e3]
  have h4 : c1 * (b ^ 4 * E ^ 2) ≤ c1 * X := mul_le_mul_of_nonneg_left hbE hc1'
  have h5 : c2 * (T * b ^ 6) ≤ c2 * Z := mul_le_mul_of_nonneg_left hb6 hc2'
  have h6 : c3 * b ^ 8 ≤ c3 * Z := mul_le_mul_of_nonneg_left hb8 hc3'
  nlinarith [mul_nonneg hc1' hY0, mul_nonneg hc1' hZ0, mul_nonneg hc2' hX0, mul_nonneg hc2' hY0,
    mul_nonneg hc2' hZ0, mul_nonneg hc3' hX0, mul_nonneg hc3' hY0]

/-- The algebra of the balance: the square is completed and the entropy of the reference is cancelled. -/
private lemma balance_le {p W : ℝ} (hp : 6 < p) {F : Ref} {χ₁ χ₄ : Vec3 → ℝ} {β t₀ t y K : ℝ}
    {g : Vec3 → ℝ} (hg : VelAdm p W g) (hθ : 0 < F.θ t y)
    (hφ : Measurable (corr F χ₁ χ₄ β t₀ t y)) (hφb : ∀ v, |corr F χ₁ χ₄ β t₀ t y v| ≤ K) (hD : entProd g ≠ ⊤) :
    -(F.θ t y * (entProd g).toReal) + balance F t y g - (∫ v, Q g v * corr F χ₁ χ₄ β t₀ t y v)
        - (∫ v, g v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => v 0 * dens g - massFlux g) v) ≤
      -(F.θ t y * (entProdCorr (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) g).toReal)
        - F.a t y * macroP (F.τ t y) (F.ent t y) g
        + |err₂ F χ₁ χ₄ β t₀ t y g| + (|err₁ F χ₁ χ₄ β t₀ t y g| + |err₃ F t y g|)
        + |(∫ v, F.gas t y v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => (F.τ t y)⁻¹ * (v 0 - F.u t y)) v) -
            quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) (F.gas t y)| := by
  have h := (complete_square hp hθ hg hφ hφb hD).2.1
  have h1 := le_abs_self (err₁ F χ₁ χ₄ β t₀ t y g)
  have h2 := le_abs_self (err₂ F χ₁ χ₄ β t₀ t y g)
  have h3 := le_abs_self (err₃ F t y g)
  have h4 := neg_abs_le ((∫ v, F.gas t y v * corrDeriv F χ₁ χ₄ β t₀ t y
    (fun v => (F.τ t y)⁻¹ * (v 0 - F.u t y)) v) - quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) (F.gas t y))
  have e1 : err₁ F χ₁ χ₄ β t₀ t y g = quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) g -
      quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) (F.gas t y)
      - (∫ v, g v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => v 0 * dens g - massFlux g) v)
      + ∫ v, F.gas t y v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => (F.τ t y)⁻¹ * (v 0 - F.u t y)) v := rfl
  have e2 : err₂ F χ₁ χ₄ β t₀ t y g = (∫ v, Q g v * corr F χ₁ χ₄ β t₀ t y v)
      - dens g * F.a t y * stress g + dens g * F.b t y * entFlux g := rfl
  have e3 : err₃ F t y g = -((massFlux g - dens g * F.u t y) * F.r₀ t y) := rfl
  have e4 : balance F t y g = -(F.a t y * macroP (F.τ t y) (F.ent t y) g) - dens g * F.a t y * stress g
      + dens g * F.b t y * entFlux g - (massFlux g - dens g * F.u t y) * F.r₀ t y := rfl
  linarith

/-- The correction is a measurable function of the velocity. -/
private lemma corr_measurable {F : Ref} {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    (β t₀ t y : ℝ) : Measurable (corr F χ₁ χ₄ β t₀ t y) := by
  have hcut : ∀ (Rc : ℝ) (χ : Vec3 → ℝ), Continuous χ → Continuous (cutAt Rc χ) := by
    intro Rc χ hχ
    unfold cutAt
    exact (Real.smoothTransition.continuous.comp (by fun_prop)).mul hχ
  have hl : Continuous fun v : Vec3 => (Real.sqrt (F.θ t y))⁻¹ • (v - F.u t y • e1) := by fun_prop
  apply Continuous.measurable
  change Continuous fun v => corrector χ₁ χ₄ (cutRadius β t₀ t) (F.a t y) (F.b t y) (F.θ t y) (F.u t y) v
  unfold corrector
  exact ((continuous_const.mul ((hcut _ _ h₁).comp hl)).neg).sub (continuous_const.mul ((hcut _ _ h₄).comp hl))

private lemma one_le_cutRadius_ErrPoint {β t₀ t : ℝ} (hβ : 0 < β) (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t) : 1 ≤ cutRadius β t₀ t := by
  have h1 : 1 ≤ t₀ ^ β := Real.one_le_rpow ht₀ hβ.le
  have h2 : 1 ≤ Real.exp (β * (t - t₀)) := Real.one_le_exp (mul_nonneg hβ.le (by linarith))
  unfold cutRadius
  nlinarith

private lemma exp_cut_le {κ α R : ℝ} (hκ : 0 < κ) (hα : α ≤ 1) (hR : 1 ≤ R) :
    Real.exp (-(κ * R ^ 2)) ≤ κ⁻¹ * R ^ (-α) := by
  have hR0 : 0 < R := by linarith
  have h1 : Real.exp (-(κ * R ^ 2)) ≤ (κ * R ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    apply inv_anti₀ (by positivity)
    linarith [Real.add_one_le_exp (κ * R ^ 2)]
  refine h1.trans ?_
  rw [mul_inv]
  gcongr
  calc (R ^ 2)⁻¹ = R ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hR0.le]; norm_num
    _ ≤ R ^ (-α) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)

private lemma growthExp_bounds {p : ℝ} (hp : 6 < p) : 2 < growthExp p ∧ growthExp p ≤ 3 := by
  unfold growthExp
  exact ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩

/-- All errors at a point: the balance of `𝓔 - 𝓒` before the integration over `x`. The number `C₀` does not depend on `W`. The
term with the minimum comes from the places where the density is small. For an expanding reference it is absorbed by the
term with `𝖯`. -/
theorem pointwise_balance (H : CitedInputs) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) :
    ∃ α₀ ∈ Ioc (0 : ℝ) (1 / 2), ∀ {c : RefConst}, c.Good → ∃ C₀ ≥ (1 : ℝ), ∀ α ∈ Ioc (0 : ℝ) α₀, ∀ χ₁ χ₄ : Vec3 → ℝ,
      IsLinSolution (growthExp p) zeta₁ χ₁ → IsLinSolution (growthExp p) zeta₄ χ₄ →
      ∀ W ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ ts ≥ (1 : ℝ),
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        ts ≤ t₀ → entProd g ≠ ⊤ →
          -(F.θ t y * (entProd g).toReal) + balance F t y g - (∫ v, Q g v * corr F χ₁ χ₄ β t₀ t y v)
              - (∫ v, g v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => v 0 * dens g - massFlux g) v) ≤
            -(c.m / 2 * (entProdCorr (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) g).toReal)
              + (A t y / 2 * min (macroP (F.τ t y) (F.ent t y) g) (C₀ * velEnt g (F.gas t y))
                - F.a t y * macroP (F.τ t y) (F.ent t y) g)
              + C * errBound α β γ t₀ t (A t y) (r t y) (velEnt g (F.gas t y)) := by
  obtain ⟨α₁, hα₁, Hlin⟩ := linear_errors hp hp13
  obtain ⟨α₂, hα₂, Hdense⟩ := dense_errors H hp hp13
  obtain ⟨α₃, hα₃, Hsmall⟩ := corr_small hp hp13
  obtain ⟨α₄, hα₄, Hmom⟩ := moment_errors hp hp13
  have hm := growthExp_bounds hp
  refine ⟨min (min α₁ α₂) (min α₃ α₄), ⟨lt_min (lt_min hα₁.1 hα₂.1) (lt_min hα₃.1 hα₄.1),
    (min_le_left _ _).trans ((min_le_left _ _).trans hα₁.2)⟩, ?_⟩
  intro c hc
  obtain ⟨κ, hκ, Hthin⟩ := thin_errors hc hp hp13
  refine ⟨1, le_rfl, ?_⟩
  intro α hα χ₁ χ₄ h₁ h₄ W hW
  have hα1 : α ∈ Ioc (0 : ℝ) α₁ := ⟨hα.1, hα.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hα2 : α ∈ Ioc (0 : ℝ) α₂ := ⟨hα.1, hα.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hα3 : α ∈ Ioc (0 : ℝ) α₃ := ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hα4 : α ∈ Ioc (0 : ℝ) α₄ := ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hαle : α ≤ 1 := by linarith [hα1.2, hα₁.2]
  obtain ⟨ρ₀, hρ₀, Hthin⟩ := Hthin χ₁ χ₄ h₁ h₄ W hW
  obtain ⟨CL, hCL, Hlin⟩ := Hlin hc α hα1 χ₁ χ₄ h₁ h₄ W hW
  obtain ⟨CD, hCD, Hdense⟩ := Hdense hc α hα2 χ₁ χ₄ h₁ h₄ W hW ρ₀ hρ₀.1
  obtain ⟨CS, hCS, Hsmall⟩ := Hsmall hc α hα3 χ₁ χ₄ h₁ h₄ W hW
  obtain ⟨CM, hCM, Hmom⟩ := Hmom hc α hα4 W hW 1 one_pos
  obtain ⟨CB, hCB, κB, hκB, Hbd⟩ := corr_bounds hc hm.1 hm.2 h₁ h₄
  obtain ⟨CC, hCC, κC, hκC, Hcan⟩ := corr_cancel hc hm.1 hm.2 h₁ h₄
  have hm0 := hc.m_pos
  have hmle := hc.m_le
  have hcC := hc.one_le_C
  obtain ⟨η, hη, hη1, CY, hCY, HY⟩ := young_dense (m := c.m) (K₁ := CD) (K := 2 / c.m * CS) hm0 hCD
    (by
      have h2 : 1 ≤ 2 / c.m := by rw [le_div_iff₀ hm0]; linarith
      nlinarith)
  have hκC' : 0 ≤ CC * κC⁻¹ := by positivity
  refine ⟨CL + CD + CY + CC * κC⁻¹, by linarith, max 1 (c.C / η), le_max_left _ _, ?_⟩
  intro β γ t₀ T t y F A r g hS hts hD
  have hR := hS.ref
  have ht := hS.t_mem
  have ht₀ := hS.t₀_ge
  have hθ : c.m ≤ F.θ t y := (hR.box_θ t ht y).1
  have hθ0 : 0 < F.θ t y := hm0.trans_le hθ
  have hτ0 : 0 < F.τ t y := hm0.trans_le (hR.box_τ t ht y).1
  have hA0 : 0 ≤ A t y := hR.A_nonneg t ht y
  have hr0 : 0 ≤ r t y := by
    refine le_trans ?_ (hR.r_lower t ht y)
    unfold Ref.second
    positivity
  have hAη : A t y ≤ η := by
    refine (hR.A_le t ht y).trans ?_
    have h1 : c.C / η ≤ t := (le_max_right _ _).trans (hts.trans ht.1)
    have ht0 : 0 < t := by linarith [ht.1]
    rw [div_le_iff₀ ht0]
    rw [div_le_iff₀ hη] at h1
    linarith
  have hR1 : 1 ≤ cutRadius β t₀ t := one_le_cutRadius_ErrPoint hS.β_pos ht₀ ht.1
  have hT1 : 1 ≤ t₀ ^ (8 * β) := Real.one_le_rpow ht₀ (by linarith [hS.β_pos])
  have he0 : 0 ≤ velEnt g (F.gas t y) := (Hmom β γ t₀ T t y F A r g hS).1
  have hP0 : 0 ≤ macroP (F.τ t y) (F.ent t y) g := macroP_nonneg hp hτ0 hS.adm
  have hφ : Measurable (corr F χ₁ χ₄ β t₀ t y) :=
    corr_measurable h₁.smooth.continuous h₄.smooth.continuous β t₀ t y
  have hφb : ∀ v, |corr F χ₁ χ₄ β t₀ t y v| ≤ CB * A t y * cutRadius β t₀ t ^ growthExp p := by
    intro v
    refine (Hbd β t₀ T F A r hS.β_pos hS.β_le ht₀ hR t ht y v).2.1.trans ?_
    have : min (ang v) (cutRadius β t₀ t) ^ growthExp p ≤ cutRadius β t₀ t ^ growthExp p :=
      Real.rpow_le_rpow (le_min (ang_pos v).le (by linarith)) (min_le_right _ _) (by linarith)
    gcongr
  have hbal := balance_le (χ₁ := χ₁) (χ₄ := χ₄) (β := β) (t₀ := t₀) hp hS.adm hθ0 hφ hφb hD
  have hlin := Hlin β γ t₀ T t y F A r g hS
  have hcan := Hcan β t₀ T F A r hS.β_pos hS.β_le ht₀ hR t ht y
  have hexp := exp_cut_le hκC hαle hR1
  have hDle := (complete_square hp hθ0 hS.adm hφ hφb hD).2.2
  obtain ⟨-, hq0, hq⟩ := Hsmall β γ t₀ T t y F A r g hS
  have hthin := Hthin β γ t₀ T t y F A r g hS
  have hdense := Hdense β γ t₀ T t y F A r g hS
  have hDφ0 : 0 ≤ (entProdCorr (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) g).toReal := ENNReal.toReal_nonneg
  have hD0 : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  refine hbal.trans ?_
  clear hbal
  set Dφ := (entProdCorr (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) g).toReal
  set D := (entProd g).toReal
  set e := velEnt g (F.gas t y)
  set P := macroP (F.τ t y) (F.ent t y) g
  set Rm := cutRadius β t₀ t ^ (-α)
  set S := Real.exp (-(α * γ * (t - t₀)))
  set Tt := t₀ ^ (8 * β)
  set a := A t y
  set rr := r t y
  have hRm0 : 0 ≤ Rm := by positivity
  have hS0 : 0 ≤ S := (Real.exp_pos _).le
  have hTt0 : 0 ≤ Tt := by linarith
  -- the terms of the bound
  have hB1 : 0 ≤ Tt * (a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ)) := by positivity
  have hB2 : 0 ≤ Tt * (rr * e ^ α) := by positivity
  have hB3 : 0 ≤ a * (S + Rm) * e ^ α := by positivity
  have hB4 : 0 ≤ (a + rr) * Rm := by positivity
  have hB5 : 0 ≤ a * S * e ^ α := by positivity
  have hB6 : 0 ≤ rr * Rm := by positivity
  have hEB : errBound α β γ t₀ t a rr e = Tt * (rr * e ^ α)
      + Tt * (a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ)) + a * (S + Rm) * e ^ α + (a + rr) * Rm := by
    change Tt * (rr * e ^ α + a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ))
      + a * (S + Rm) * e ^ α + (a + rr) * Rm = _
    ring
  have hlin' : |err₁ F χ₁ χ₄ β t₀ t y g| + |err₃ F t y g| ≤
      CL * (Tt * (rr * e ^ α) + a * (S + Rm) * e ^ α) := by
    refine hlin.trans ?_
    have : CL * (Tt * rr + Rm * a) * e ^ α = CL * (Tt * (rr * e ^ α) + a * (S + Rm) * e ^ α - a * S * e ^ α) := by
      ring
    rw [this]
    gcongr
    linarith
  have hcan' := hcan.trans (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (by linarith : (0 : ℝ) ≤ CC) (add_nonneg hA0 hr0)))
  have hcan'' : CC * (a + rr) * (κC⁻¹ * Rm) = CC * κC⁻¹ * ((a + rr) * Rm) := by ring
  rw [hcan''] at hcan'
  have hθD : c.m * Dφ ≤ F.θ t y * Dφ := mul_le_mul_of_nonneg_right hθ hDφ0
  have hmain : |err₂ F χ₁ χ₄ β t₀ t y g| ≤ c.m / 2 * Dφ + a / 2 * min P (1 * e) +
      (CD * (a * (S + Rm) * e ^ α + (a + rr) * Rm) +
        CY * (Tt * (a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ)))) := by
    have hrest : 0 ≤ CD * (a * (S + Rm) * e ^ α + (a + rr) * Rm) +
        CY * (Tt * (a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ))) := by positivity
    rcases le_total (dens g) ρ₀ with hd | hd
    · obtain ⟨h1, h2, h3⟩ := hthin hd
      have h4 : κ ≤ min P (1 * e) := le_min h2 (by rw [one_mul]; exact h1)
      have h5 : κ / 2 * a ≤ a / 2 * min P (1 * e) := by nlinarith
      have h6 : 0 ≤ c.m / 2 * Dφ := by positivity
      linarith
    · have h1 := hdense hd hD
      have h4 : 0 ≤ a / 2 * min P (1 * e) :=
        mul_nonneg (by linarith) (le_min hP0 (by rw [one_mul]; exact he0))
      have hD' : D ≤ 2 * Dφ + 2 / c.m * CS * Tt * a ^ 2 := by
        refine hDle.trans ?_
        have h5 : 2 / F.θ t y ≤ 2 / c.m := by gcongr
        have h6 := mul_le_mul h5 hq hq0 (by positivity)
        have h7 : 2 / c.m * (CS * Tt * a ^ 2) = 2 / c.m * CS * Tt * a ^ 2 := by ring
        linarith
      have h8 := HY a D Dφ Tt e hA0 hAη hD0 hDφ0 hT1 he0 hD'
      have h9 : CD * a * (e ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) + D + D ^ (3 / 4 : ℝ) + (S + Rm) * e ^ α + Rm) =
          CD * a * (e ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) + D + D ^ (3 / 4 : ℝ)) +
            CD * (a * (S + Rm) * e ^ α + a * Rm) := by ring
      have h10 : CD * (a * (S + Rm) * e ^ α + a * Rm) ≤ CD * (a * (S + Rm) * e ^ α + (a + rr) * Rm) := by
        gcongr
        linarith
      linarith
  rw [hEB]
  set B1 := Tt * (a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ))
  set B2 := Tt * (rr * e ^ α)
  set B3 := a * (S + Rm) * e ^ α
  set B4 := (a + rr) * Rm
  set M := CC * κC⁻¹
  have hCL0 : 0 ≤ CL := by linarith
  have hCD0 : 0 ≤ CD := by linarith
  have hCY0 : 0 ≤ CY := by linarith
  have hfin : CL * (B2 + B3) + (CD * (B3 + B4) + CY * B1) + M * B4 ≤ (CL + CD + CY + M) * (B2 + B1 + B3 + B4) := by
    have e1 : (CL + CD + CY + M) * (B2 + B1 + B3 + B4) =
        (CL * (B2 + B3) + (CD * (B3 + B4) + CY * B1) + M * B4) + (CL * (B1 + B4) + CD * (B1 + B2) +
          CY * (B2 + B3 + B4) + M * (B1 + B2 + B3)) := by ring
    have h1 : 0 ≤ CL * (B1 + B4) + CD * (B1 + B2) + CY * (B2 + B3 + B4) + M * (B1 + B2 + B3) := by positivity
    linarith
  linarith

end GasFollowsEuler

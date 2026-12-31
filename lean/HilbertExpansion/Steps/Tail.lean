-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.ProdCorr

public import GasFollowsEuler.Steps.TwoNearAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# Fast particles and large values at the points of `𝒢` (Lemma 3.1)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The two entropy productions at a point of `𝒢` -/

private lemma ta_exp {b ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {N n : ℕ} (h : b * n ≤ N) : ε ^ N * (ε ^ (-b)) ^ n ≤ 1 := by
  rw [eps_R_pow hε.1]
  exact Real.rpow_le_one hε.1.le hε.2 (by linarith)

/-- Between constants the entropy production of the gas and the one of the normal function are comparable. -/
theorem ta_prod {κ₀ Kn R : ℝ} {A : ℕ} {P : Loc} {g : Vec3 → ℝ} (hKn : 1 ≤ Kn) (hR : 0 < R) (hN : P.Near κ₀ A R g)
    (hd : Kn⁻¹ ≤ dens g ∧ dens g ≤ Kn) (hr : Kn⁻¹ ≤ bulkRadius g ∧ bulkRadius g ≤ Kn) :
    entProd g ≠ ⊤ ∧ (entProd g).toReal ≤ Kn ^ 3 * (R ^ A)⁻¹ := by
  have hK0 : 0 < Kn := by linarith
  have hρ : 0 < dens g := (inv_pos.mpr hK0).trans_le hd.1
  have hr0 : 0 < bulkRadius g := (inv_pos.mpr hK0).trans_le hr.1
  have hRA : 0 ≤ (R ^ A)⁻¹ := by positivity
  have h1 : entProd g ≤ ENNReal.ofReal (Kn ^ 3 * (R ^ A)⁻¹) := by
    have e : ENNReal.ofReal (Kn ^ 3 * (R ^ A)⁻¹) = ENNReal.ofReal (Kn ^ 3) * ENNReal.ofReal (R ^ A)⁻¹ := ENNReal.ofReal_mul (by positivity)
    rw [entProd_bulkScale hN.fin hρ, e]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hN.small
    calc dens g ^ 2 * bulkRadius g ≤ Kn ^ 2 * Kn := mul_le_mul (pow_le_pow_left₀ hρ.le hd.2 2) hr.2 hr0.le (by positivity)
      _ = Kn ^ 3 := by ring
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, ENNReal.toReal_le_of_le_ofReal (by positivity) h1⟩

/-- At the points of `𝒢` the number `𝔇_ψ` is finite, and `𝗍 ≤ C R^{-A}`. -/
theorem tt_small {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ A : ℕ, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g →
        prodψ P.ψ g ≠ ⊤ ∧ ∀ N ≥ 1, P.tt ε N g ≤ C * ((ε ^ (-b)) ^ A)⁻¹ := by
  obtain ⟨κ₀, hκ₀, δ₀, hδ₀, Kn, hKn, hnear⟩ := loc_near (B := B) hm
  have hK0 : 0 < Kn := by linarith
  refine ⟨κ₀, hκ₀, δ₀, hδ₀, fun A => ⟨1 / (2 * (A + 2 * q + 1)), by positivity, fun b hb => ?_⟩⟩
  have hb1 : b * (A + 2 * q + 1) ≤ 1 / 2 := by
    have h := hb.2
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hA0 : 0 ≤ b * (A : ℝ) := mul_nonneg hb.1.le (Nat.cast_nonneg A)
  have hq0 : 0 ≤ b * (q : ℝ) := mul_nonneg hb.1.le (Nat.cast_nonneg q)
  have hb0 := hb.1
  have hbq : b * q ≤ 1 / 2 := by linarith
  obtain ⟨ε₀, hε₀, hn⟩ := hnear K q b hb.1 hbq
  obtain ⟨C₁, hC₁, hcomp⟩ := prod_compare (B := B) hm K q hb.1 hbq
  refine ⟨3 * Kn ^ 3 + C₁ * Kn ^ 3 + C₁ * Kn ^ 3 + 1, ?_, ε₀, hε₀, ?_⟩
  · have : 0 ≤ C₁ * Kn ^ 3 := by positivity
    have : 0 ≤ Kn ^ 3 := by positivity
    linarith
  intro ε hε δ hδ P hP g hg
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀.2.le⟩
  have hε0 := hε.1
  obtain ⟨n1, n2, -, -⟩ := hn ε hε δ hδ P hP g hg.fin hg.near
  have hR1 := one_le_R hb.1.le hε1
  have hR0 : 0 < ε ^ (-b) := by linarith
  obtain ⟨d1, d2⟩ := ta_prod hKn hR0 hg n1 n2
  obtain ⟨c1, c2, -, -⟩ := hcomp ε hε1 δ P hP g hg.fin d1
  refine ⟨c1, fun N hN => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  have e1 : ε ^ 2 * R ^ (2 * q) * R ^ A ≤ 1 := by
    rw [hR, mul_assoc, ← pow_add]
    refine ta_exp hε1 ?_
    push_cast
    linarith
  have e2 : ε ^ N * R ^ A ≤ 1 := by
    rw [hR]
    refine ta_exp hε1 ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [← hR] at c2 d2 hR1 hR0 ⊢
  have hRA : 0 < R ^ A := by positivity
  have hRA1 : (R ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR1)
  have f1 : ε ^ 2 * R ^ (2 * q) ≤ (R ^ A)⁻¹ := by rw [← one_div, le_div_iff₀ hRA]; exact e1
  have f2 : ε ^ N ≤ (R ^ A)⁻¹ := by rw [← one_div, le_div_iff₀ hRA]; exact e2
  have hρ : 0 < dens g := (inv_pos.mpr hK0).trans_le n1.1
  have hr0 : 0 < bulkRadius g := (inv_pos.mpr hK0).trans_le n2.1
  have f3 : dens g ^ 2 * bulkRadius g ≤ Kn ^ 3 := by
    calc dens g ^ 2 * bulkRadius g ≤ Kn ^ 2 * Kn := mul_le_mul (pow_le_pow_left₀ hρ.le n1.2 2) n2.2 hr0.le (by positivity)
      _ = Kn ^ 3 := by ring
  have f0 : 0 ≤ (R ^ A)⁻¹ := by positivity
  have f4 : (entProd g).toReal ≤ Kn ^ 3 := d2.trans (mul_le_of_le_one_right (by positivity) hRA1)
  have g1 : C₁ * ε ^ 2 * R ^ (2 * q) * (dens g ^ 2 * bulkRadius g) ≤ C₁ * Kn ^ 3 * (R ^ A)⁻¹ := by
    calc _ = C₁ * (ε ^ 2 * R ^ (2 * q)) * (dens g ^ 2 * bulkRadius g) := by ring
      _ ≤ C₁ * (R ^ A)⁻¹ * Kn ^ 3 := by gcongr
      _ = _ := by ring
  have g2 : C₁ * ε ^ 2 * R ^ (2 * q) * (entProd g).toReal ≤ C₁ * Kn ^ 3 * (R ^ A)⁻¹ := by
    calc _ = C₁ * (ε ^ 2 * R ^ (2 * q)) * (entProd g).toReal := by ring
      _ ≤ C₁ * (R ^ A)⁻¹ * Kn ^ 3 := by
          have : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
          gcongr
      _ = _ := by ring
  unfold Loc.tt
  calc (prodψ P.ψ g).toReal + ε ^ N ≤ (3 * (Kn ^ 3 * (R ^ A)⁻¹) + C₁ * Kn ^ 3 * (R ^ A)⁻¹ + C₁ * Kn ^ 3 * (R ^ A)⁻¹) + (R ^ A)⁻¹ := by linarith
    _ = _ := by ring

/-! ### Lemma 3.1 -/

private lemma ta_change (U : Vec3) {r : ℝ} (hr : 0 < r) (F : Vec3 → ℝ≥0∞) {s : Set Vec3} (hs : MeasurableSet s) :
    ∫⁻ v in s, F v = ENNReal.ofReal (r ^ 3) * ∫⁻ w in {w | U + r • w ∈ s}, F (U + r • w) := by
  have hm : Measurable fun w : Vec3 => U + r • w := by fun_prop
  have e : {w : Vec3 | U + r • w ∈ s} = (fun w : Vec3 => U + r • w) ⁻¹' s := rfl
  rw [e, ← lintegral_indicator hs, tb_affine_lintegral U hr, ← lintegral_indicator (hm hs)]
  rfl

private lemma ta_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- The weight with the logarithm, in the units of the bulk. -/
private lemma ta_weight {k h a L : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (ha : 2 ≤ a) (hL : |Real.log k| ≤ L) :
    (1 + |Real.log (k * h)|) * (k * h) ≤ k * (2 * (1 + L)) * (h * (Real.log a + |Real.log h|)) := by
  rcases hh.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have h1 : (1 : ℝ) / 2 ≤ Real.log a := ta_log_two.trans (Real.log_le_log (by norm_num) ha)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans hL
  have h2 : |Real.log (k * h)| ≤ L + |Real.log h| := by
    rw [Real.log_mul hk.ne' h0.ne']
    exact (abs_add_le _ _).trans (by linarith)
  have h3 : 1 + |Real.log (k * h)| ≤ 2 * (1 + L) * (Real.log a + |Real.log h|) := by
    have h4 : 1 + L ≤ 2 * (1 + L) * Real.log a := by nlinarith
    have h5 : |Real.log h| ≤ 2 * (1 + L) * |Real.log h| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    calc _ ≤ (1 + L) + |Real.log h| := by linarith
      _ ≤ _ := by rw [mul_add]; linarith
  calc _ ≤ 2 * (1 + L) * (Real.log a + |Real.log h|) * (k * h) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

private lemma ta_large {k h L : ℝ} (hk : 0 < k) (hh : 2 ≤ h) (hL : |Real.log k| ≤ L) :
    k * h * Real.log (k * h) ≤ k * (1 + 2 * L) * (h * Real.log h) := by
  have h0 : 0 < h := by linarith
  have h1 : (1 : ℝ) / 2 ≤ Real.log h := ta_log_two.trans (Real.log_le_log (by norm_num) hh)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans hL
  have h2 : Real.log (k * h) ≤ (1 + 2 * L) * Real.log h := by
    rw [Real.log_mul hk.ne' h0.ne']
    have := (le_abs_self _).trans hL
    nlinarith
  calc _ ≤ k * h * ((1 + 2 * L) * Real.log h) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The part of the reference that has fast particles only. -/
private lemma ta_gas {m B : ℝ} (hm : 0 < m) (n : ℕ) : ∃ A > (0 : ℝ), ∀ P : Loc, P.S.InBox m B → Measurable P.ψ → (∀ v, |P.ψ v| ≤ 1) →
    ∀ (s : Set Vec3) (X : ℝ), MeasurableSet s → 0 < X → (∀ v ∈ s, X ≤ ang v) →
      ∫⁻ v in s, ENNReal.ofReal (ang v * P.gas v) ≤ ENNReal.ofReal (A * (X ^ n)⁻¹) := by
  obtain ⟨A, hA, h⟩ := gauss_moment (B := B) hm (n + 1)
  refine ⟨3 * A, by positivity, fun P hS hψm hψ s X hs hX hsX => ?_⟩
  obtain ⟨i1, i2⟩ := h P.S hS
  obtain ⟨-, -, f3, -⟩ := loc_gas_facts hm hS hψm hψ
  have hg := gas_nonneg hm hS
  have hXn : 0 < X ^ n := by positivity
  have h1 : ∀ v ∈ s, ENNReal.ofReal (ang v * P.gas v) ≤ ENNReal.ofReal (3 * (X ^ n)⁻¹ * (ang v ^ (n + 1) * P.S.gas v)) := by
    intro v hv
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 := ang_pos v
    have a2 : 1 ≤ (X ^ n)⁻¹ * ang v ^ n := by
      rw [← div_eq_inv_mul, one_le_div hXn]
      exact pow_le_pow_left₀ hX.le (hsX v hv) n
    calc ang v * P.gas v ≤ ang v * (3 * P.S.gas v) := mul_le_mul_of_nonneg_left (f3 v) a1.le
      _ = 1 * (3 * (ang v * P.S.gas v)) := by ring
      _ ≤ (X ^ n)⁻¹ * ang v ^ n * (3 * (ang v * P.S.gas v)) := mul_le_mul_of_nonneg_right a2 (by have := (hg v).le; positivity)
      _ = _ := by ring
  calc _ ≤ ∫⁻ v in s, ENNReal.ofReal (3 * (X ^ n)⁻¹ * (ang v ^ (n + 1) * P.S.gas v)) := setLIntegral_mono' hs h1
    _ ≤ ∫⁻ v, ENNReal.ofReal (3 * (X ^ n)⁻¹ * (ang v ^ (n + 1) * P.S.gas v)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ v, 3 * (X ^ n)⁻¹ * (ang v ^ (n + 1) * P.S.gas v)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (i1.const_mul _)]
        exact Eventually.of_forall fun v => mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (ang_pos v).le _) (hg v).le)
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        calc 3 * (X ^ n)⁻¹ * (∫ v, ang v ^ (n + 1) * P.S.gas v) ≤ 3 * (X ^ n)⁻¹ * A := mul_le_mul_of_nonneg_left i2 (by positivity)
          _ = _ := by ring

/-- **Lemma 3.1.** At the points of `𝒢` the fast particles and the large values are bounded by `𝗍 = 𝔇_ψ + ε^N`, for every `N`. -/
theorem lemma_3_1 (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₁ ≥ (2 : ℝ), ∃ A : ℕ, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ N : ℕ, ∀ c₂ > (0 : ℝ),
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε →
        ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g →
          (∫⁻ v in {v : Vec3 | c₂ * ε ^ (-b) ≤ ‖v - bulkCenter g‖},
            ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v + P.gas v))) ≤ ENNReal.ofReal (C * P.tt ε N g) ∧
          (∫⁻ v in {v | A₁ ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal (C * P.tt ε N g) := by
  obtain ⟨κ₀, hκ₀, δ₀, hδ₀, Kn, hKn, hnear⟩ := loc_near (B := B) hm
  obtain ⟨η₀, hη₀, d₀, hd₀, A₀, hA₀, C₀, hC₀, hbig⟩ := large_fast_corr H
  have hK0 : 0 < Kn := by linarith
  refine ⟨κ₀, hκ₀, δ₀, hδ₀, A₀ * Kn ^ 4, ?_, 1, 1 / (2 * (2 * q + 2)), by positivity, fun b hb N c₂ hc₂ => ?_⟩
  · have : 1 ≤ Kn ^ 4 := one_le_pow₀ hKn
    nlinarith
  have hb1 : b * (2 * q + 2) ≤ 1 / 2 := by
    have h := hb.2
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hb0 := hb.1
  have hq0 : 0 ≤ b * (q : ℝ) := mul_nonneg hb.1.le (Nat.cast_nonneg q)
  have hbq : b * q ≤ 1 / 2 := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (N : ℝ) ≤ b * n := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((N : ℝ) / b)
    exact ⟨n, by rw [div_le_iff₀ hb0] at hn; linarith⟩
  obtain ⟨CN, hCN, hbigN⟩ := hbig n
  obtain ⟨G, hG, hgas⟩ := ta_gas (B := B) hm n
  obtain ⟨e₁, he₁, hn1⟩ := hnear K q b hb0 hbq
  obtain ⟨e₂, he₂, hψ⟩ := psi_small K q hb0 hbq (show 0 < min η₀ 1 from lt_min hη₀.1 one_pos)
  obtain ⟨e₃, he₃, hR⟩ := R_large hb0 (max (2 * Kn / c₂) d₀⁻¹)
  obtain ⟨C₁, hC₁, hcomp⟩ := prod_compare (B := B) hm K q hb0 hbq
  -- the constants
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * Kn := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨Ca, hCa⟩ : ∃ Ca, Ca = Kn ^ 3 * (3 * Kn * (Kn ^ 4 * (2 * (1 + 2 * L)))) := ⟨_, rfl⟩
  have hCa0 : 0 < Ca := by rw [hCa]; positivity
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = Ca * CN * (Kn ^ 3 + (Kn / c₂) ^ n) + G * (2 / c₂) ^ n + Ca * C₀ * Kn ^ 3 := ⟨_, rfl⟩
  have hCb0 : 0 < Cb := by rw [hCb]; positivity
  refine ⟨Cb + 1, by linarith, min e₁ (min e₂ e₃), ⟨lt_min he₁.1 (lt_min he₂.1 he₃.1), (min_le_left _ _).trans_lt he₁.2⟩, ?_⟩
  intro ε hε δ hδ P hP g hg
  have hεa : ε ∈ Ioc (0 : ℝ) e₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεb : ε ∈ Ioc (0 : ℝ) e₂ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεc : ε ∈ Ioc (0 : ℝ) e₃ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hεa.2.trans he₁.2.le⟩
  have hε0 := hε.1
  obtain ⟨n1, n2, n3, -⟩ := hn1 ε hεa δ hδ P hP g hg.fin hg.near
  obtain ⟨p1, p2⟩ := hψ ε hεb m B δ P hP
  have hRl := hR ε hεc
  have hR1 := one_le_R hb0.le hε1
  have hRN : ((ε ^ (-b)) ^ n)⁻¹ ≤ ε ^ N := by
    have h1 : (1 : ℝ) ≤ ε ^ N * (ε ^ (-b)) ^ n := by
      rw [eps_R_pow hε0]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1.2 (by linarith)
    rw [← one_div, div_le_iff₀ (by positivity)]
    exact h1
  obtain ⟨R, hRd⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRd] at hRl hR1 hRN hg ⊢
  have hR0 : 0 < R := by linarith
  obtain ⟨d1, d2⟩ := ta_prod hKn hR0 hg n1 n2
  obtain ⟨c1, -, -, -⟩ := hcomp ε hε1 δ P hP g hg.fin d1
  have hρ : 0 < dens g := (inv_pos.mpr hK0).trans_le n1.1
  have hr0 : 0 < bulkRadius g := (inv_pos.mpr hK0).trans_le n2.1
  -- the normal function
  obtain ⟨U, hU⟩ : ∃ U, U = bulkCenter g := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = bulkRadius g := ⟨_, rfl⟩
  obtain ⟨gh, hgh⟩ : ∃ gh, gh = bulkScale g := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Vec3 → ℝ, φ = fun w => P.ψ (U + r • w) := ⟨_, rfl⟩
  have hNo : IsNormal gh := by rw [hgh]; exact isNormal_bulkScale hg.fin hρ
  have hresc : prodψ P.ψ g = ENNReal.ofReal (dens g ^ 2 * r) * entProdCorr 1 φ gh := by
    rw [hφ, hgh, hr, hU]
    exact prodCorr_rescale hg.fin.nonneg hρ (bulkCenter g) hr0
  rw [← hr] at n2 hr0
  rw [← hU] at n3 ⊢
  have hDh : entProdCorr 1 φ gh ≤ ENNReal.ofReal (Kn ^ 3) * prodψ P.ψ g := by
    rw [hresc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal]
    have a1 : 1 ≤ Kn * dens g := by
      have := mul_le_mul_of_nonneg_left n1.1 hK0.le
      rwa [mul_inv_cancel₀ hK0.ne'] at this
    have a2 : 1 ≤ Kn * r := by
      have := mul_le_mul_of_nonneg_left n2.1 hK0.le
      rwa [mul_inv_cancel₀ hK0.ne'] at this
    calc (1 : ℝ) ≤ (Kn * dens g) ^ 2 * (Kn * r) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ a1) a2
      _ = _ := by ring
  have hφm : Measurable φ := by
    rw [hφ]
    have := hP.meas
    fun_prop
  have hφd : ∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ η₀ := by
    intro v w σ
    have h1 : ∀ a b : Vec3, ‖(U + r • a) - (U + r • b)‖ = r * ‖a - b‖ := by
      intro a b
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    have h2 : vPost (U + r • v) (U + r • w) σ.1 = U + r • vPost v w σ.1 := by unfold vPost; rw [h1]; module
    have h3 : wPost (U + r • v) (U + r • w) σ.1 = U + r • wPost v w σ.1 := by unfold wPost; rw [h1]; module
    have h4 : collDiff φ v w σ.1 = collDiff P.ψ (U + r • v) (U + r • w) σ.1 := by
      rw [hφ]; unfold collDiff; rw [h2, h3]
    rw [h4]
    exact (p2 _ _ _).trans (min_le_left _ _)
  have hsm : entProd gh ≤ ENNReal.ofReal d₀ := by
    rw [hgh]
    refine hg.small.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_one]
    exact inv_le_of_inv_le₀ hd₀ ((le_max_right _ _).trans hRl)
  -- the factor between the two functions
  obtain ⟨k, hk⟩ : ∃ k, k = dens g * (r ^ 3)⁻¹ := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hri : r⁻¹ ≤ Kn := inv_le_of_inv_le₀ hK0 n2.1
  have hk1 : k ≤ Kn ^ 4 := by
    rw [hk, ← inv_pow]
    calc dens g * r⁻¹ ^ 3 ≤ Kn * Kn ^ 3 := mul_le_mul n1.2 (pow_le_pow_left₀ (by positivity) hri 3) (by positivity) hK0.le
      _ = _ := by ring
  have hk2 : k⁻¹ ≤ Kn ^ 4 := by
    rw [hk, mul_inv, inv_inv]
    calc (dens g)⁻¹ * r ^ 3 ≤ Kn * Kn ^ 3 :=
          mul_le_mul (inv_le_of_inv_le₀ hK0 n1.1) (pow_le_pow_left₀ hr0.le n2.2 3) (by positivity) hK0.le
      _ = _ := by ring
  have hlogK : Real.log (Kn ^ 4) ≤ L := by
    rw [Real.log_pow, hL]
    have := Real.log_le_sub_one_of_pos hK0
    push_cast
    linarith
  have hkL : |Real.log k| ≤ L := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (inv_pos.mpr hk0) hk2
      rw [Real.log_inv] at this
      linarith
    · exact (Real.log_le_log hk0 hk1).trans hlogK
  have hgk : ∀ w, g (U + r • w) = k * gh w := by
    intro w
    rw [hgh, hk, bulkScale, rescale, ← hU, ← hr]
    field_simp
  have hgh0 : ∀ w, 0 ≤ gh w := hNo.nonneg
  have hang : ∀ w, ang (U + r • w) ≤ 3 * Kn * ang w := fun w => by
    rw [add_comm]; exact GasFollowsEuler.NearDual.ang_map hKn n3 hr0.le n2.2 w
  obtain ⟨b1, b2⟩ := hbigN gh φ hNo hφm hsm hφd
  have hgm := hg.fin.meas
  have hr3 : r ^ 3 ≤ Kn ^ 3 := pow_le_pow_left₀ hr0.le n2.2 3
  have htt0 : 0 ≤ P.tt ε N g := add_nonneg ENNReal.toReal_nonneg (by positivity)
  have hS : ENNReal.ofReal (prodψ P.ψ g).toReal = prodψ P.ψ g := ENNReal.ofReal_toReal c1
  have hStt : prodψ P.ψ g ≤ ENNReal.ofReal (P.tt ε N g) := by
    rw [← hS]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have hNtt : ε ^ N ≤ P.tt ε N g := le_add_of_nonneg_left ENNReal.toReal_nonneg
  constructor
  · -- fast particles
    have hs : MeasurableSet {v : Vec3 | c₂ * R ≤ ‖v - U‖} := measurableSet_le measurable_const (by fun_prop)
    obtain ⟨X, hX⟩ : ∃ X, X = c₂ * R / Kn := ⟨_, rfl⟩
    have hX2 : 2 ≤ X := by
      rw [hX, le_div_iff₀ hK0]
      have := (le_max_left _ _).trans hRl
      rw [div_le_iff₀ hc₂] at this
      linarith
    have hX0 : 0 < X := by linarith
    have hm1 : Measurable fun v => ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v)) := by
      have h1 := tb_ang_meas
      have h2 := Real.measurable_log.comp hgm
      exact (h1.mul ((measurable_const.add (continuous_abs.measurable.comp h2)).mul hgm)).ennreal_ofReal
    have hf := loc_gas_facts hm hP.box hP.meas fun v => (p1 v).trans (min_le_right _ _)
    have h1 : (∫⁻ v in {v : Vec3 | c₂ * R ≤ ‖v - U‖}, ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v))) ≤
        ENNReal.ofReal (Ca * CN * (Kn ^ 3 + (Kn / c₂) ^ n)) * ENNReal.ofReal (P.tt ε N g) := by
      rw [ta_change U hr0 _ hs]
      have hsub : {w : Vec3 | U + r • w ∈ {v : Vec3 | c₂ * R ≤ ‖v - U‖}} ⊆ {w | X ≤ ‖w‖} := by
        intro w hw
        simp only [mem_setOf_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hw ⊢
        rw [hX, div_le_iff₀ hK0]
        calc c₂ * R ≤ r * ‖w‖ := hw
          _ ≤ Kn * ‖w‖ := mul_le_mul_of_nonneg_right n2.2 (norm_nonneg _)
          _ = _ := mul_comm _ _
      have hX' : MeasurableSet {w : Vec3 | X ≤ ‖w‖} := measurableSet_le measurable_const measurable_norm
      have hpt : ∀ w ∈ {w : Vec3 | X ≤ ‖w‖}, ENNReal.ofReal (ang (U + r • w) * ((1 + |Real.log (g (U + r • w))|) * g (U + r • w))) ≤
          ENNReal.ofReal (3 * Kn * (Kn ^ 4 * (2 * (1 + 2 * L)))) * ENNReal.ofReal (ang w * gh w * (Real.log (ang w) + |Real.log (gh w)|)) := by
        intro w hw
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have a0 := ang_pos w
        have a1 : 2 ≤ ang w := hX2.trans ((show X ≤ ‖w‖ from hw).trans (norm_le_ang w))
        have a2 := ta_weight hk0 (hgh0 w) a1 hkL
        rw [← hgk w] at a2
        have a3 : 0 ≤ gh w * (Real.log (ang w) + |Real.log (gh w)|) :=
          mul_nonneg (hgh0 w) (add_nonneg (Real.log_nonneg (by linarith)) (abs_nonneg _))
        have a4 : k * (2 * (1 + L)) ≤ Kn ^ 4 * (2 * (1 + 2 * L)) := mul_le_mul hk1 (by linarith) (by positivity) (by positivity)
        have a5 : 0 ≤ (1 + |Real.log (g (U + r • w))|) * g (U + r • w) := mul_nonneg (by positivity) (hg.fin.nonneg _)
        calc _ ≤ 3 * Kn * ang w * (Kn ^ 4 * (2 * (1 + 2 * L)) * (gh w * (Real.log (ang w) + |Real.log (gh w)|))) :=
              mul_le_mul (hang w) (a2.trans (mul_le_mul_of_nonneg_right a4 a3)) a5 (by positivity)
          _ = _ := by ring
      have hXn : (X ^ n)⁻¹ ≤ (Kn / c₂) ^ n * P.tt ε N g := by
        have h2 : (X ^ n)⁻¹ = (Kn / c₂) ^ n * (R ^ n)⁻¹ := by
          rw [hX, div_pow, div_pow, mul_pow]; field_simp
        rw [h2]
        exact mul_le_mul_of_nonneg_left (hRN.trans hNtt) (by positivity)
      calc _ ≤ ENNReal.ofReal (Kn ^ 3) * ∫⁻ w in {w : Vec3 | X ≤ ‖w‖}, ENNReal.ofReal (3 * Kn * (Kn ^ 4 * (2 * (1 + 2 * L)))) *
              ENNReal.ofReal (ang w * gh w * (Real.log (ang w) + |Real.log (gh w)|)) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hr3) ((lintegral_mono_set hsub).trans (setLIntegral_mono' hX' hpt))
        _ = ENNReal.ofReal Ca * ∫⁻ w in {w : Vec3 | X ≤ ‖w‖}, ENNReal.ofReal (ang w * gh w * (Real.log (ang w) + |Real.log (gh w)|)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hCa]
        _ ≤ ENNReal.ofReal Ca * (ENNReal.ofReal CN * (entProdCorr 1 φ gh + ENNReal.ofReal (X ^ n)⁻¹)) := mul_le_mul' le_rfl (b2 X hX2)
        _ ≤ ENNReal.ofReal Ca * (ENNReal.ofReal CN * (ENNReal.ofReal (Kn ^ 3) * ENNReal.ofReal (P.tt ε N g) +
              ENNReal.ofReal ((Kn / c₂) ^ n) * ENNReal.ofReal (P.tt ε N g))) := by
            refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (hDh.trans (mul_le_mul' le_rfl hStt)) ?_))
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hXn
        _ = _ := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (show 0 ≤ Ca * CN by positivity),
              ENNReal.ofReal_mul hCa0.le]
            ring
    have h2 : (∫⁻ v in {v : Vec3 | c₂ * R ≤ ‖v - U‖}, ENNReal.ofReal (ang v * P.gas v)) ≤
        ENNReal.ofReal (G * (2 / c₂) ^ n) * ENNReal.ofReal (P.tt ε N g) := by
      refine (hgas P hP.box hP.meas (fun v => (p1 v).trans (min_le_right _ _)) _ (c₂ * R / 2) hs (by positivity) fun v hv => ?_).trans ?_
      · have a1 : c₂ * R ≤ ‖v - U‖ := hv
        have a2 := norm_sub_le v U
        have a3 := norm_le_ang v
        have a4 : 2 * Kn ≤ c₂ * R := by
          rw [hX, le_div_iff₀ hK0] at hX2
          linarith
        linarith
      · rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : ((c₂ * R / 2) ^ n)⁻¹ = (2 / c₂) ^ n * (R ^ n)⁻¹ := by
          rw [div_pow, div_pow, mul_pow]; field_simp
        rw [h3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hRN.trans hNtt) (by positivity)
    calc _ = ∫⁻ v in {v : Vec3 | c₂ * R ≤ ‖v - U‖}, (ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v)) + ENNReal.ofReal (ang v * P.gas v)) := by
          refine lintegral_congr fun v => ?_
          rw [mul_add, ENNReal.ofReal_add (mul_nonneg (ang_pos v).le (mul_nonneg (by positivity) (hg.fin.nonneg v)))
            (mul_nonneg (ang_pos v).le (hf.2.1 v).le)]
      _ = (∫⁻ v in {v : Vec3 | c₂ * R ≤ ‖v - U‖}, ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v))) +
            ∫⁻ v in {v : Vec3 | c₂ * R ≤ ‖v - U‖}, ENNReal.ofReal (ang v * P.gas v) := lintegral_add_left hm1 _
      _ ≤ ENNReal.ofReal (Ca * CN * (Kn ^ 3 + (Kn / c₂) ^ n)) * ENNReal.ofReal (P.tt ε N g) +
            ENNReal.ofReal (G * (2 / c₂) ^ n) * ENNReal.ofReal (P.tt ε N g) := add_le_add h1 h2
      _ ≤ _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ htt0)
          rw [hCb]
          have : 0 ≤ Ca * C₀ * Kn ^ 3 := by positivity
          linarith
  · -- large values
    have hs : MeasurableSet {v : Vec3 | A₀ * Kn ^ 4 ≤ g v} := measurableSet_le measurable_const hgm
    rw [ta_change U hr0 _ hs]
    have hsub : {w : Vec3 | U + r • w ∈ {v : Vec3 | A₀ * Kn ^ 4 ≤ g v}} ⊆ {w | A₀ ≤ gh w} := by
      intro w hw
      simp only [mem_setOf_eq] at hw ⊢
      rw [hgk] at hw
      have h1 : k * gh w ≤ gh w * Kn ^ 4 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hk1 (hgh0 w)
      exact le_of_mul_le_mul_right (hw.trans h1) (by positivity)
    have hA' : MeasurableSet {w : Vec3 | A₀ ≤ gh w} := measurableSet_le measurable_const hNo.meas
    have hpt : ∀ w ∈ {w : Vec3 | A₀ ≤ gh w}, ENNReal.ofReal (ang (U + r • w) * (g (U + r • w) * Real.log (g (U + r • w)))) ≤
        ENNReal.ofReal (3 * Kn * (Kn ^ 4 * (2 * (1 + 2 * L)))) * ENNReal.ofReal (ang w * (gh w * Real.log (gh w))) := by
      intro w hw
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have a0 := ang_pos w
      have a1 : 2 ≤ gh w := hA₀.trans hw
      have a2 := ta_large hk0 a1 hkL
      rw [← hgk w] at a2
      have a3 : 0 ≤ gh w * Real.log (gh w) := mul_nonneg (hgh0 w) (Real.log_nonneg (by linarith))
      have a4 : k * (1 + 2 * L) ≤ Kn ^ 4 * (2 * (1 + 2 * L)) := mul_le_mul hk1 (by linarith) (by positivity) (by positivity)
      calc _ ≤ ang (U + r • w) * (Kn ^ 4 * (2 * (1 + 2 * L)) * (gh w * Real.log (gh w))) :=
            mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_right a4 a3)) (ang_pos _).le
        _ ≤ 3 * Kn * ang w * (Kn ^ 4 * (2 * (1 + 2 * L)) * (gh w * Real.log (gh w))) :=
            mul_le_mul_of_nonneg_right (hang w) (mul_nonneg (by positivity) a3)
        _ = _ := by ring
    calc _ ≤ ENNReal.ofReal (Kn ^ 3) * ∫⁻ w in {w : Vec3 | A₀ ≤ gh w}, ENNReal.ofReal (3 * Kn * (Kn ^ 4 * (2 * (1 + 2 * L)))) *
            ENNReal.ofReal (ang w * (gh w * Real.log (gh w))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hr3) ((lintegral_mono_set hsub).trans (setLIntegral_mono' hA' hpt))
      _ = ENNReal.ofReal Ca * ∫⁻ w in {w : Vec3 | A₀ ≤ gh w}, ENNReal.ofReal (ang w * (gh w * Real.log (gh w))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hCa]
      _ ≤ ENNReal.ofReal Ca * (ENNReal.ofReal C₀ * (ENNReal.ofReal (Kn ^ 3) * ENNReal.ofReal (P.tt ε N g))) :=
          mul_le_mul' le_rfl (b1.trans (mul_le_mul' le_rfl (hDh.trans (mul_le_mul' le_rfl hStt))))
      _ = ENNReal.ofReal (Ca * C₀ * Kn ^ 3 * P.tt ε N g) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hCa0.le]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ htt0)
          rw [hCb]
          have h1 : 0 ≤ Ca * CN * (Kn ^ 3 + (Kn / c₂) ^ n) := by positivity
          have h2 : 0 ≤ G * (2 / c₂) ^ n := by positivity
          linarith

end HilbertExpansion

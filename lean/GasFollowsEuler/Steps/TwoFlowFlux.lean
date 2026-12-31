-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixed

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.TwoFluxBound

import Mathlib.Tactic

@[expose] public section

/-!
# The flux of the entropy (Lemma 8.4)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The case of a normal function. -/
private theorem entFlux_small_normal (H : CitedInputs) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ q₀ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∀ q ∈ Icc (0 : ℝ) q₀, ∀ g : Vec3 → ℝ, IsNormal g →
      ENNReal.ofReal (q * |entFlux g|) ≤ ENNReal.ofReal δ * entProd g + ENNReal.ofReal (K * q ^ 2) := by
  obtain ⟨C₁, hC₁, hcrude⟩ := entFlux_normal_le H
  obtain ⟨η₀, hη₀, -, hηt, ⟨R₀, hR₀, C, hC, hnear⟩, -⟩ := near_equilibrium H
  obtain ⟨E, hE, hnear⟩ := hnear 40
  have hδ0 := hδ.1
  have hT : 0 < natTemp := by linarith
  set τ := natTemp⁻¹ with hτ
  have hτ0 : 0 < τ := by positivity
  set r₀ := min R₀⁻¹ (δ / (2 * (C₁ + C))) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀1 : r₀ ≤ 1 / 2 := (min_le_left _ _).trans (by
    rw [one_div]; exact inv_anti₀ (by norm_num) hR₀)
  refine ⟨r₀ ^ 40, ⟨by positivity, pow_lt_one₀ hr₀0.le (by linarith) (by norm_num)⟩, (τ * C) ^ 2 / (2 * δ) + (1 + τ) * E + 1, ?_, ?_⟩
  · have : 0 ≤ (τ * C) ^ 2 / (2 * δ) + (1 + τ) * E := by positivity
    linarith
  intro q hq g hg
  rcases hq.1.eq_or_lt with h0 | hq0
  · rw [← h0, zero_mul, ENNReal.ofReal_zero]; exact bot_le
  set r := q ^ ((40 : ℕ) : ℝ)⁻¹ with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hrq : r ^ 40 = q := Real.rpow_inv_natCast_pow hq0.le (by norm_num)
  have hrr : r ≤ r₀ := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hr₀0.le (by norm_num : (40 : ℕ) ≠ 0)
    rw [hrq] at this
    exact absurd hq.2 (not_le.2 this)
  have hr1 : r ≤ 1 := by linarith
  have hrδ : r * (2 * (C₁ + C)) ≤ δ := by
    have h1 := hrr.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  have hRr : R₀ ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hr0]; exact hrr.trans (min_le_left _ _)
  by_cases hD : entProd g ≤ ENNReal.ofReal ((r⁻¹) ^ 16)⁻¹
  · -- the gas is near an equilibrium
    obtain ⟨a, U, θ, hdist, -, -, hB⟩ := hnear r⁻¹ hRr g hg hD
    have hDf : entProd g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
    set d := (entProd g).toReal with hd
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hθ : natTemp / 2 ≤ θ := by
      unfold natDist at hdist
      have h1 : |θ - natTemp| ≤ natTemp / 2 := by linarith [abs_nonneg (a - 1), norm_nonneg U]
      linarith [(abs_le.1 h1).1]
    have hθ0 : 0 < θ := by linarith
    have hθi : (2 * θ)⁻¹ ≤ τ := by rw [hτ]; exact inv_anti₀ hT (by linarith)
    set I := ∫ v in Metric.closedBall (0 : Vec3) r⁻¹, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v with hI
    have h1 : |entFlux g + (2 * θ)⁻¹ * I| ≤ C * (r⁻¹) ^ 12 * d + E * ((r⁻¹) ^ 40)⁻¹ := hB.flux
    have h2 : |I| ≤ C * Real.sqrt d + E * ((r⁻¹) ^ 40)⁻¹ := by
      refine le_trans ?_ hB.linear
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have e40 : ((r⁻¹) ^ 40)⁻¹ = q := by rw [inv_pow, inv_inv, hrq]
    rw [e40] at h1 h2
    have h3 : |entFlux g| ≤ C * (r⁻¹) ^ 12 * d + E * q + τ * (C * Real.sqrt d + E * q) := by
      have e : entFlux g = (entFlux g + (2 * θ)⁻¹ * I) - (2 * θ)⁻¹ * I := by ring
      rw [e]
      refine (abs_sub _ _).trans (add_le_add h1 ?_)
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * θ)⁻¹)]
      gcongr
    have hs := Real.sqrt_nonneg d
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
    have h4 : q * |entFlux g| ≤ δ * d + ((τ * C) ^ 2 / (2 * δ) + (1 + τ) * E + 1) * q ^ 2 := by
      have e1 : q * (C * (r⁻¹) ^ 12 * d) = C * r ^ 28 * d := by
        have : q = r ^ 12 * r ^ 28 := by rw [← hrq]; ring
        rw [this, inv_pow]; field_simp
      have h5 : C * r ^ 28 ≤ δ / 2 := by
        have h6 : r ^ 28 ≤ r := pow_le_of_le_one hr0.le hr1 (by norm_num)
        have h7 : C * r ^ 28 ≤ C * r := by gcongr
        nlinarith
      have h8 : q * (τ * (C * Real.sqrt d)) ≤ δ / 2 * d + (τ * C) ^ 2 / (2 * δ) * q ^ 2 := by
        have h9 : 0 ≤ (δ * Real.sqrt d - τ * C * q) ^ 2 / (2 * δ) := by positivity
        have h10 : (δ * Real.sqrt d - τ * C * q) ^ 2 / (2 * δ) =
            δ / 2 * Real.sqrt d ^ 2 + (τ * C) ^ 2 / (2 * δ) * q ^ 2 - q * (τ * (C * Real.sqrt d)) := by
          field_simp; ring
        rw [h10, hsq] at h9
        linarith
      calc q * |entFlux g| ≤ q * (C * (r⁻¹) ^ 12 * d + E * q + τ * (C * Real.sqrt d + E * q)) := by gcongr
        _ = q * (C * (r⁻¹) ^ 12 * d) + q * (τ * (C * Real.sqrt d)) + (1 + τ) * E * q ^ 2 := by ring
        _ ≤ δ / 2 * d + (δ / 2 * d + (τ * C) ^ 2 / (2 * δ) * q ^ 2) + (1 + τ) * E * q ^ 2 := by
            rw [e1]; gcongr
        _ ≤ _ := by nlinarith [sq_nonneg q]
    rw [← ENNReal.ofReal_toReal hDf, ← hd, ← ENNReal.ofReal_mul hδ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h4
  · -- the gas produces much entropy
    push Not at hD
    refine le_trans ?_ le_self_add
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((r⁻¹) ^ 16) * entProd g := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((r⁻¹) ^ 16) * ENNReal.ofReal ((r⁻¹) ^ 16)⁻¹ := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
        _ ≤ _ := by gcongr
    calc ENNReal.ofReal (q * |entFlux g|) = ENNReal.ofReal q * ENNReal.ofReal |entFlux g| := ENNReal.ofReal_mul hq0.le
      _ ≤ ENNReal.ofReal q * (ENNReal.ofReal C₁ * (ENNReal.ofReal ((r⁻¹) ^ 16) * entProd g + entProd g)) := by
          gcongr
          exact (hcrude g hg).trans (by gcongr)
      _ = ENNReal.ofReal (q * (C₁ * ((r⁻¹) ^ 16 + 1))) * entProd g := by
          rw [ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add (by positivity) zero_le_one,
            ENNReal.ofReal_one]
          ring
      _ ≤ _ := by
          gcongr
          have e1 : q * (C₁ * ((r⁻¹) ^ 16 + 1)) = C₁ * (r ^ 24 + r ^ 40) := by
            have : q = r ^ 16 * r ^ 24 := by rw [← hrq]; ring
            rw [mul_left_comm, mul_add, mul_one]
            congr 2
            · rw [this, inv_pow]; field_simp
            · exact hrq.symm
          rw [e1]
          have h6 : r ^ 24 ≤ r := pow_le_of_le_one hr0.le hr1 (by norm_num)
          have h7 : r ^ 40 ≤ r := pow_le_of_le_one hr0.le hr1 (by norm_num)
          have h8 : C₁ * (r ^ 24 + r ^ 40) ≤ C₁ * (r + r) := by gcongr
          nlinarith

/-- The flux of the entropy with a small factor `q`, for every gas: no reference occurs. It is used with `q = C ε` in Lemma 8.4 and with other small
functions `q(t, y)` in Section 12.5. (In the proof `R = q^{-1/40}`.) -/
theorem entFlux_small (H : CitedInputs) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ q₀ ∈ Ioo (0 : ℝ) 1, ∃ Kδ ≥ (1 : ℝ), ∀ q ∈ Icc (0 : ℝ) q₀, ∀ g : Vec3 → ℝ, VelFin g →
      ENNReal.ofReal (q * (dens g * |entFlux g|)) ≤
        ENNReal.ofReal δ * entProd g + ENNReal.ofReal (Kδ * q ^ 2 * (dens g ^ 2 * bulkRadius g)) := by
  obtain ⟨q₀, hq₀, K, hK, hmain⟩ := entFlux_small_normal H hδ
  refine ⟨q₀, hq₀, K, hK, fun q hq g hg => ?_⟩
  have hρ₀ : 0 ≤ dens g := integral_nonneg hg.nonneg
  rcases hρ₀.eq_or_lt with he | hρ
  · rw [← he, zero_mul, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have hr := bulkRadius_pos hg.nonneg hρ
    have hn := isNormal_bulkScale hg hρ
    have hs : q * (dens g * |entFlux g|) = (dens g ^ 2 * bulkRadius g) * (q * |entFlux (bulkScale g)|) := by
      rw [entFlux_rescale hg hρ (bulkCenter g) hr, abs_mul, abs_of_pos (mul_pos hρ hr)]
      unfold bulkScale
      ring
    have h0 : 0 ≤ dens g ^ 2 * bulkRadius g := mul_nonneg (sq_nonneg _) hr.le
    rw [hs, ENNReal.ofReal_mul h0, entProd_bulkScale hg hρ]
    calc _ ≤ ENNReal.ofReal (dens g ^ 2 * bulkRadius g) *
          (ENNReal.ofReal δ * entProd (bulkScale g) + ENNReal.ofReal (K * q ^ 2)) := by gcongr; exact hmain q hq _ hn
      _ = _ := by
          rw [show K * q ^ 2 * (dens g ^ 2 * bulkRadius g) = (dens g ^ 2 * bulkRadius g) * (K * q ^ 2) by ring,
            ENNReal.ofReal_mul (p := dens g ^ 2 * bulkRadius g) h0]
          ring

/-- **Lemma 8.4.** For `ε ≤ ε(δ)` the flux of the entropy is at most `δ 𝔇 + C(δ) ε² ρ² r_b`, and it is zero for `|y(t, x)| ≥ C₀/ε`. -/
theorem flow_flux (H : CitedInputs) {C : ℝ} (hC : 1 ≤ C) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∃ Kδ ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (C₀ T : ℝ) (U : ℝ → ℝ → State) (M : MixRef),
      IsFlowMix C C₀ ε T U M → ∀ t ∈ Icc 0 (T / ε), ∀ (y' : ℝ) (g : Vec3 → ℝ), VelFin g →
        (|y'| ≤ C₀ / ε → ENNReal.ofReal |mixFlux M t y' g| ≤
          ENNReal.ofReal δ * entProd g + ENNReal.ofReal (Kδ * ε ^ 2 * (dens g ^ 2 * bulkRadius g))) ∧
        (C₀ / ε ≤ |y'| → mixFlux M t y' g = 0) := by
  obtain ⟨q₀, hq₀, K, hK, hmain⟩ := entFlux_small H hδ
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  refine ⟨q₀ / C, ⟨div_pos hq₀.1 hC0, (div_le_one hC0).2 (hq₀.2.le.trans hC)⟩, K * C ^ 2, one_le_mul_of_one_le_of_one_le hK hC2, ?_⟩
  intro ε hε C₀ T U M hM t ht y' g hg
  refine ⟨fun _ => ?_, fun hy => ?_⟩
  · have hq : C * ε ∈ Icc (0 : ℝ) q₀ := ⟨mul_nonneg hC0.le hε.1.le, by
      have := hε.2; rw [le_div_iff₀ hC0] at this; linarith⟩
    have hρ : 0 ≤ dens g := integral_nonneg hg.nonneg
    have h1 : |mixFlux M t y' g| ≤ C * ε * (dens g * |entFlux g|) := by
      have h2 := (hM.slopes t ht y').2
      have e : |mixFlux M t y' g| = |M.dθ t y'| * (dens g * |entFlux g|) := by
        unfold mixFlux
        rw [abs_mul, abs_mul, abs_of_nonneg hρ]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    refine (ENNReal.ofReal_le_ofReal h1).trans ((hmain _ hq g hg).trans (le_of_eq ?_))
    congr 2
    ring
  · unfold mixFlux
    rw [(hM.far t ht y' hy).2, mul_zero, zero_mul]

end GasFollowsEuler

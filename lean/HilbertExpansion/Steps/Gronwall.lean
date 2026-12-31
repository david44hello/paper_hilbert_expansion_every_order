-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.GronwallAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# The inequality of Gronwall (Section 5.3)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The weight in the inequality -/

/-- `λ(s) = M (ε s + ε R^{q+1} (1 - e^{-cs})/c)`, so that `λ' = M γ`. -/
private noncomputable def gwL (k : Consts) (M ε s : ℝ) : ℝ :=
  M * (ε * s + ε * k.R ε ^ (k.q + 1) * ((1 - Real.exp (-(k.c * s))) / k.c))

private lemma gwL_deriv {k : Consts} (hc : 0 < k.c) (M ε s : ℝ) : HasDerivAt (gwL k M ε) (M * k.γ ε s) s := by
  have h1 : HasDerivAt (fun s => Real.exp (-(k.c * s))) (Real.exp (-(k.c * s)) * -(k.c * 1)) s :=
    (((hasDerivAt_id' s).const_mul k.c).neg).exp
  have h2 : HasDerivAt (fun s => ε * s + ε * k.R ε ^ (k.q + 1) * ((1 - Real.exp (-(k.c * s))) / k.c))
      (ε * 1 + ε * k.R ε ^ (k.q + 1) * ((0 - Real.exp (-(k.c * s)) * -(k.c * 1)) / k.c)) s :=
    ((hasDerivAt_id' s).const_mul ε).add ((((hasDerivAt_const s (1 : ℝ)).sub h1).div_const k.c).const_mul _)
  refine (h2.const_mul M).congr_deriv ?_
  unfold Consts.γ
  field_simp
  ring

private lemma gwL_zero (k : Consts) (M ε : ℝ) : gwL k M ε 0 = 0 := by unfold gwL; simp

private lemma gwL_mono {k : Consts} (hc : 0 < k.c) {M ε : ℝ} (hM : 0 ≤ M) (hγ : ∀ s, 0 ≤ k.γ ε s) : Monotone (gwL k M ε) :=
  monotone_of_deriv_nonneg (fun s => (gwL_deriv hc M ε s).differentiableAt) fun s => by
    rw [(gwL_deriv hc M ε s).deriv]; exact mul_nonneg hM (hγ s)

private lemma gwL_le {k : Consts} (hc : 0 < k.c) {M ε T s : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hR : 0 ≤ k.R ε) (hs : s ∈ Icc 0 (T / ε))
    (h1 : ε * k.R ε ^ (k.q + 1) ≤ 1) : gwL k M ε s ≤ M * (T + 1 / k.c) := by
  unfold gwL
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hM
  · have := (le_div_iff₀ hε).mp hs.2
    linarith
  · have h2 : (1 - Real.exp (-(k.c * s))) / k.c ≤ 1 / k.c := div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(k.c * s))]) hc.le
    have h3 : 0 ≤ (1 - Real.exp (-(k.c * s))) / k.c := by
      refine div_nonneg ?_ hc.le
      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hs.1))
      linarith
    calc ε * k.R ε ^ (k.q + 1) * ((1 - Real.exp (-(k.c * s))) / k.c) ≤ 1 * (1 / k.c) := mul_le_mul h1 h2 h3 zero_le_one
      _ = 1 / k.c := one_mul _

/-- `∫₀ᵗ γ Φ e^λ ds ≤ Φ e^{λ(t)}/M`. -/
private lemma gw_integral {k : Consts} (hc : 0 < k.c) {M ε Φ A t : ℝ} (hM : 0 < M) (hΦ : 0 ≤ Φ) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hγ : ∀ s, 0 ≤ k.γ ε s) :
    (∫⁻ s in Ioc 0 t, ENNReal.ofReal (k.γ ε s * (A * (Φ * Real.exp (gwL k M ε s))))) ≤
      ENNReal.ofReal (A / M * (Φ * Real.exp (gwL k M ε t))) := by
  have hd : ∀ s, HasDerivAt (fun s => A / M * (Φ * Real.exp (gwL k M ε s))) (k.γ ε s * (A * (Φ * Real.exp (gwL k M ε s)))) s := by
    intro s
    refine ((((gwL_deriv hc M ε s).exp).const_mul Φ).const_mul (A / M)).congr_deriv ?_
    field_simp
  have hcL : Continuous (gwL k M ε) := continuous_iff_continuousAt.mpr fun s => (gwL_deriv hc M ε s).continuousAt
  have hcont : Continuous fun s => k.γ ε s * (A * (Φ * Real.exp (gwL k M ε s))) :=
    (gamma_continuous k ε).mul (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp hcL)))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s) (hcont.intervalIntegrable _ _)
  have h2 : IntegrableOn (fun s => k.γ ε s * (A * (Φ * Real.exp (gwL k M ε s)))) (Ioc 0 t) := (hcont.intervalIntegrable 0 t).1
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun s => mul_nonneg (hγ s) (by positivity)),
    ← intervalIntegral.integral_of_le ht, h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 ≤ A / M * (Φ * Real.exp (gwL k M ε 0)) := by positivity
  linarith

/-! ### Powers of `ε` -/

private lemma gw_powers {b ε : ℝ} {q : ℕ} (hb : 0 < b) (hbq : b * (2 * q + 2) ≤ 1 / 4) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ε * (ε ^ (-b)) ^ (q + 1) ≤ 1 ∧ ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) ≤ ε ^ (1 / 4 : ℝ) ∧
      ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) * ε ^ (-(1 / 2) : ℝ) ≤ ε * ε ^ (1 / 4 : ℝ) := by
  have h0 := hε.1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hp : ∀ n : ℕ, (ε ^ (-b)) ^ n = ε ^ (-(b * n)) := fun n => by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; ring_nf
  have h2 : ε ^ 2 = ε ^ (2 : ℝ) := by norm_num
  have h1 : ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
  have hmono : ∀ {a a' : ℝ}, a' ≤ a → ε ^ a ≤ ε ^ a' := fun h => Real.rpow_le_rpow_of_exponent_ge h0 hε.2 h
  have hbq0 : 0 ≤ b * q := mul_nonneg hb.le hq
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    nth_rewrite 1 [h1]
    rw [← Real.rpow_add h0]
    refine Real.rpow_le_one h0.le hε.2 ?_
    push_cast
    nlinarith
  · rw [hp, h2, ← Real.rpow_add h0]
    refine hmono ?_
    push_cast
    nlinarith
  · rw [hp, h2, ← Real.rpow_add h0, ← Real.rpow_add h0]
    nth_rewrite 2 [h1]
    rw [← Real.rpow_add h0]
    refine hmono ?_
    push_cast
    nlinarith

/-- The absorption in real numbers. -/
private lemma gw_absorb {x x₀ c₁ d Eb Cp K C₅ M η rr L σ C₆ Λ τ ν ε A₂ EE : ℝ} (hCp : 1 ≤ Cp) (hK : 1 ≤ K) (hC₅ : 0 ≤ C₅)
    (hM : M = 8 * Cp * (K + C₅)) (hη : η = 1 / (16 * Cp * K)) (hd : 0 ≤ d) (hEb : 0 ≤ Eb) (hEE : Eb ≤ EE) (hC₆ : 1 ≤ C₆) (hτ : 0 ≤ τ) (hε : 0 < ε)
    (hσ : 0 ≤ σ) (hσν : σ ≤ ν) (hσΛ : σ * Λ ≤ ε * ν) (hc₁ : 0 < c₁) (hν : 0 ≤ ν)
    (hν₁ : ν * (16 * Cp * C₆ * K * (τ + 1)) ≤ 1) (hν₂ : ν * (16 * Cp * C₆ * K ^ 2 * (EE + 1)) ≤ 1) (hν₃ : ν * (2 * Cp * C₆) ≤ c₁)
    (hL : L = 2 * C₅ * (1 + EE) / ε) (hA₂ : A₂ = Cp * (1 / (4 * η) + K) * (2 * C₅ * (1 + EE)))
    (h : x + c₁ * d ≤ x₀ + Cp * ((K + C₅) / M * Eb + η * K * Eb + (1 / (4 * η) + K) * rr ^ 2 * L +
      σ * (C₆ * Λ * (τ / ε * (K * Eb)) + C₆ * ((K * Eb) ^ 2 + d)))) :
    x + c₁ / 2 * d ≤ x₀ + A₂ * (rr ^ 2 / ε) + 5 / 16 * Eb := by
  have hCp0 : 0 < Cp := by linarith
  have hK0 : 0 < K := by linarith
  have hC₆0 : 0 < C₆ := by linarith
  have hEE0 : 0 ≤ EE := hEb.trans hEE
  have t₁ : Cp * ((K + C₅) / M * Eb) = Eb / 8 := by
    have : K + C₅ ≠ 0 := by positivity
    rw [hM]; field_simp
  have t₂ : Cp * (η * K * Eb) = Eb / 16 := by rw [hη]; field_simp
  have t₃ : Cp * ((1 / (4 * η) + K) * rr ^ 2 * L) = A₂ * (rr ^ 2 / ε) := by rw [hA₂, hL]; ring
  have t₄ : Cp * (σ * (C₆ * Λ * (τ / ε * (K * Eb)))) ≤ Eb / 16 := by
    have h1 : Cp * (σ * (C₆ * Λ * (τ / ε * (K * Eb)))) = σ * Λ * (Cp * C₆ * K * τ * Eb / ε) := by ring
    rw [h1]
    calc σ * Λ * (Cp * C₆ * K * τ * Eb / ε) ≤ ε * ν * (Cp * C₆ * K * τ * Eb / ε) := mul_le_mul_of_nonneg_right hσΛ (by positivity)
      _ = ν * (16 * Cp * C₆ * K * τ) * (Eb / 16) := by field_simp
      _ ≤ 1 * (Eb / 16) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hν₁) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hν
      _ = Eb / 16 := one_mul _
  have t₅ : Cp * (σ * (C₆ * (K * Eb) ^ 2)) ≤ Eb / 16 := by
    calc Cp * (σ * (C₆ * (K * Eb) ^ 2)) = σ * (16 * Cp * C₆ * K ^ 2 * Eb) * (Eb / 16) := by ring
      _ ≤ ν * (16 * Cp * C₆ * K ^ 2 * (EE + 1)) * (Eb / 16) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hσν ?_ (by positivity) hν) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 1 * (Eb / 16) := mul_le_mul_of_nonneg_right hν₂ (by positivity)
      _ = Eb / 16 := one_mul _
  have t₆ : Cp * (σ * (C₆ * d)) ≤ c₁ / 2 * d := by
    calc Cp * (σ * (C₆ * d)) = σ * (2 * Cp * C₆) * (d / 2) := by ring
      _ ≤ ν * (2 * Cp * C₆) * (d / 2) := by gcongr
      _ ≤ c₁ * (d / 2) := mul_le_mul_of_nonneg_right hν₃ (by positivity)
      _ = _ := by ring
  have hsplit : Cp * ((K + C₅) / M * Eb + η * K * Eb + (1 / (4 * η) + K) * rr ^ 2 * L +
      σ * (C₆ * Λ * (τ / ε * (K * Eb)) + C₆ * ((K * Eb) ^ 2 + d))) = Cp * ((K + C₅) / M * Eb) + Cp * (η * K * Eb) +
        Cp * ((1 / (4 * η) + K) * rr ^ 2 * L) + Cp * (σ * (C₆ * Λ * (τ / ε * (K * Eb)))) + Cp * (σ * (C₆ * (K * Eb) ^ 2)) + Cp * (σ * (C₆ * d)) := by ring
  rw [hsplit, t₁, t₂, t₃] at h
  linarith

private lemma gw_error_pos {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r) :
    0 < ∫ s in (0 : ℝ)..(T / ε), r s := by
  have hT := hF.T_pos
  have hε := hF.ε_pos
  have h1 : (∫ _ in (0 : ℝ)..(T / ε), ε ^ k.K₀) ≤ ∫ s in (0 : ℝ)..(T / ε), r s :=
    intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const hF.r_int hF.r_lower
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  exact lt_of_lt_of_le (by positivity) h1

private lemma gw_quarter {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) (h : ε ≤ ν ^ 4) : ε ^ (1 / 4 : ℝ) ≤ ν := by
  calc ε ^ (1 / 4 : ℝ) ≤ (ν ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hε.le h (by norm_num)
    _ = ν := by rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num

private lemma gw_level {ε Λ₀ : ℝ} (hε : 0 < ε) (hΛ : 0 < Λ₀) (h : ε ≤ (Λ₀ ^ 2)⁻¹) : Λ₀ ≤ ε ^ (-(1 / 2) : ℝ) := by
  have h1 : ((Λ₀ ^ 2)⁻¹) ^ (-(1 / 2) : ℝ) = Λ₀ := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
    norm_num
  rw [← h1]
  exact Real.rpow_le_rpow_of_nonpos hε h (by norm_num)

set_option maxHeartbeats 2000000 in
/-- (5.3): if `𝓔 ≤ E₀` on `[0, T/ε]`, then `𝓔(t) ≤ C (𝓔(0) + 𝗋²/ε)` with `𝗋 = ∫ r`, and the same for the integral of `𝔇_ψ`. -/
theorem gronwall (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ T E₀ : ℝ, ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (p : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
        (y : ℝ → ℝ → ℝ), Setting ⟨K, c, C₀, q, K₀, b, δ⟩ T ε p (T / ε) U F r Y f f₀ y →
        (∀ t ∈ Icc 0 (T / ε), F.ent Y y f t ≤ ENNReal.ofReal E₀) → (∫ s in (0 : ℝ)..(T / ε), r s) ≤ 1 → ∀ t ∈ Icc 0 (T / ε),
          F.ent Y y f t + (∫⁻ s in Icc 0 t, ∫⁻ x : ℝ, prodψ (F.hat Y s x (y s x)).ψ (fun v => f s (x, v))) ≤
            ENNReal.ofReal C * (F.ent Y y f 0 + ENNReal.ofReal ((∫ s in (0 : ℝ)..(T / ε), r s) ^ 2 / ε)) := by
  obtain ⟨b₁, hb₁, δ₁, hδ₁, hpt⟩ := point_bound H K c C₀ q K₀
  obtain ⟨m, hm, B, K', hadm⟩ := hat_adm K c C₀ q K₀
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨min b₁ (1 / (4 * (2 * q + 2))), lt_min hb₁ (by positivity), δ₁, hδ₁, ?_⟩
  intro b hb δ hδ T E₀
  have hb1 : b ≤ b₁ := hb.2.trans (min_le_left _ _)
  have hbq8 : b * (2 * q + 2) ≤ 1 / 4 := by
    calc b * (2 * q + 2) ≤ 1 / (4 * (2 * q + 2)) * (2 * q + 2) := mul_le_mul_of_nonneg_right (hb.2.trans (min_le_right _ _)) (by positivity)
      _ = 1 / 4 := by field_simp
  have hbq : b * q ≤ 1 / 2 := by nlinarith [hb.1, mul_nonneg hb.1.le hq0]
  by_cases hk : (Consts.mk K c C₀ q K₀ b δ).Good
  swap
  · exact ⟨1, le_rfl, 1 / 2, by norm_num, fun ε _ p U F r Y f f₀ y hS => absurd hS.approx.good hk⟩
  have hK1 : 1 ≤ K := hk.one_le_K
  have hc0 : 0 < c := hk.c_pos
  have hK0 : 0 < K := by linarith
  obtain ⟨κ₀, hκ, c₁, hc₁, Cp, hCp, e₁, he₁, hpt⟩ := hpt b ⟨hb.1, hb1⟩ δ hδ
  obtain ⟨Cm, hCm, e₂, he₂, hmom⟩ := loc_moments (B := B) hm K' q hb.1 hbq
  obtain ⟨Kr, hKr, hrad⟩ := dens_mul_radius_le (B := B) hm
  obtain ⟨Cc, hCc, hcmp⟩ := prod_compare (B := B) hm K' q hb.1 hbq
  obtain ⟨C₅, hC₅, e₃, he₃, hdisp⟩ := lemma_5_2 ⟨K, c, C₀, q, K₀, b, δ⟩ hk T
  have hCp0 : 0 < Cp := by linarith
  have hC₅0 : 0 < C₅ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * Cp * (K + C₅) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨Λm, hΛm⟩ : ∃ Λm, Λm = M * (|T| + 1 / c) := ⟨_, rfl⟩
  obtain ⟨EE, hEE⟩ : ∃ EE, EE = |E₀| * Real.exp Λm := ⟨_, rfl⟩
  have hEE0 : 0 ≤ EE := by rw [hEE]; positivity
  obtain ⟨C₆, hC₆, Λ₀, hΛ₀, e₄, he₄, hfar⟩ := far_dense_corr (B := B) hm K' q hκ.1 hb.1 hbq (K * EE)
  have hC₆0 : 0 < C₆ := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (16 * Cp * K) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = Cp * (1 / (4 * η) + K) * (2 * C₅ * (1 + EE)) := ⟨_, rfl⟩
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = 16 * Cp * C₆ * K * (|T| + 1) := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = 16 * Cp * C₆ * K ^ 2 * (EE + 1) := ⟨_, rfl⟩
  have hn₁0 : 0 < n₁ := by rw [hn₁]; positivity
  have hn₂0 : 0 < n₂ := by rw [hn₂]; positivity
  have hn₃0 : 0 < 2 * Cp * C₆ := by positivity
  obtain ⟨ν, hν⟩ : ∃ ν, ν = min n₁⁻¹ (min n₂⁻¹ (c₁ / (2 * Cp * C₆))) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν]; exact lt_min (inv_pos.mpr hn₁0) (lt_min (inv_pos.mpr hn₂0) (by positivity))
  have hν₁ : ν * n₁ ≤ 1 := by
    calc ν * n₁ ≤ n₁⁻¹ * n₁ := mul_le_mul_of_nonneg_right (by rw [hν]; exact min_le_left _ _) hn₁0.le
      _ = 1 := inv_mul_cancel₀ hn₁0.ne'
  have hν₂ : ν * n₂ ≤ 1 := by
    calc ν * n₂ ≤ n₂⁻¹ * n₂ := mul_le_mul_of_nonneg_right (by rw [hν]; exact (min_le_right _ _).trans (min_le_left _ _)) hn₂0.le
      _ = 1 := inv_mul_cancel₀ hn₂0.ne'
  have hν₃ : ν * (2 * Cp * C₆) ≤ c₁ := by
    calc ν * (2 * Cp * C₆) ≤ c₁ / (2 * Cp * C₆) * (2 * Cp * C₆) :=
          mul_le_mul_of_nonneg_right (by rw [hν]; exact (min_le_right _ _).trans (min_le_right _ _)) hn₃0.le
      _ = c₁ := div_mul_cancel₀ _ hn₃0.ne'
  have hΛ₀0 : 0 < Λ₀ := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = (1 + 2 / c₁) * (1 + Real.exp Λm) * (1 + A₂) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by
    rw [hC]
    have h1 : 1 ≤ 1 + 2 / c₁ := by have : 0 < 2 / c₁ := by positivity
                                   linarith
    have h2 : 1 ≤ 1 + Real.exp Λm := by linarith [Real.exp_pos Λm]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) (by linarith)
  obtain ⟨e₅, he₅⟩ : ∃ e₅, e₅ = min (ν ^ 4) (Λ₀ ^ 2)⁻¹ := ⟨_, rfl⟩
  have he₅0 : 0 < e₅ := by rw [he₅]; exact lt_min (by positivity) (by positivity)
  refine ⟨C, hC1, min e₁ (min e₂ (min e₃ (min e₄ e₅))),
    ⟨lt_min he₁.1 (lt_min he₂.1 (lt_min he₃.1 (lt_min he₄.1 he₅0))), (min_le_left _ _).trans_lt he₁.2⟩, ?_⟩
  intro ε hε p U F r Y f f₀ y hS hEnt _ t₁ ht₁
  have hεe₁ : ε ∈ Ioc 0 e₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεe₂ : ε ∈ Ioc 0 e₂ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεe₃ : ε ∈ Ioc 0 e₃ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hεe₄ : ε ∈ Ioc 0 e₄ :=
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hεe₅ : ε ≤ e₅ := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hF := hS.approx
  have hT := hF.T_pos
  have hε0 := hε.1
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε0, hF.ε_le⟩
  have hTa : |T| = T := abs_of_pos hT
  have hTe : 0 ≤ T / ε := by positivity
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = ∫ s in (0 : ℝ)..(T / ε), r s := ⟨_, rfl⟩
  have hrr0 : 0 < rr := by rw [hrr]; exact gw_error_pos hF
  rw [← hrr]
  -- small powers of `ε`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ε ^ 2 * (ε ^ (-b)) ^ (2 * q + 1) := ⟨_, rfl⟩
  obtain ⟨hw₁, hw₂, hw₃⟩ := gw_powers (q := q) hb.1 hbq8 hε1
  have hquart : ε ^ (1 / 4 : ℝ) ≤ ν := gw_quarter hε0 hν0 (hεe₅.trans (by rw [he₅]; exact min_le_left _ _))
  have hR0 : 0 < ε ^ (-b) := Real.rpow_pos_of_pos hε0 _
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hσν : σ ≤ ν := by rw [hσ]; exact hw₂.trans hquart
  have hσΛ : σ * ε ^ (-(1 / 2) : ℝ) ≤ ε * ν := by rw [hσ]; exact hw₃.trans (mul_le_mul_of_nonneg_left hquart hε0.le)
  have hΛ : Λ₀ ≤ ε ^ (-(1 / 2) : ℝ) := gw_level hε0 hΛ₀0 (hεe₅.trans (by rw [he₅]; exact min_le_right _ _))
  have hΛ0 : 0 < ε ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hε0 _
  -- the reference at the points
  have hP : ∀ s ∈ Icc 0 (T / ε), ∀ x y' : ℝ, (F.hat Y s x y').Adm m B K' q b δ ε := hadm b δ T ε U F r Y hF
  have hint : ∀ s ∈ Icc 0 (T / ε), ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → Integrable (fun v => relDensity (g v) ((F.hat Y s x (y s x)).gas v)) :=
    fun s hs x g hg => (hmom ε hεe₂ δ _ (hP s hs x _) g hg).1
  have hnn : ∀ s ∈ Icc 0 (T / ε), ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → 0 ≤ velEnt g (F.hat Y s x (y s x)).gas :=
    fun s hs x g hg => (hmom ε hεe₂ δ _ (hP s hs x _) g hg).2.1
  have h0m : (0 : ℝ) ∈ Icc 0 (T / ε) := ⟨le_rfl, hTe⟩
  have hfinE : ∀ s ∈ Icc 0 (T / ε), F.ent Y y f s ≠ ⊤ := fun s hs => (lt_of_le_of_lt (hEnt s hs) ENNReal.ofReal_lt_top).ne
  have hE0 : F.ent Y y f 0 < ⊤ := (hfinE 0 h0m).lt_top
  -- the weight
  have hγ : ∀ s, 0 ≤ Consts.γ ⟨K, c, C₀, q, K₀, b, δ⟩ ε s := gamma_nonneg hF
  let lam : ℝ → ℝ := gwL ⟨K, c, C₀, q, K₀, b, δ⟩ M ε
  have hlam_mono : Monotone lam := gwL_mono hc0 hM0.le hγ
  have hlam0 : lam 0 = 0 := gwL_zero _ _ _
  have hlam_nn : ∀ s ∈ Icc 0 (T / ε), 0 ≤ lam s := fun s hs => by rw [← hlam0]; exact hlam_mono hs.1
  have hlam_le : ∀ s ∈ Icc 0 (T / ε), lam s ≤ Λm := fun s hs => by
    rw [hΛm, hTa]; exact gwL_le (k := ⟨K, c, C₀, q, K₀, b, δ⟩) hc0 hM0.le hε0 hR0.le hs hw₁
  -- the supremum
  let G : ℝ → ℝ := fun s => (F.ent Y y f s).toReal * Real.exp (-lam s)
  have hG_le : ∀ s ∈ Icc 0 (T / ε), G s ≤ |E₀| := by
    intro s hs
    have h1 : (F.ent Y y f s).toReal ≤ |E₀| := by
      refine ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) ((hEnt s hs).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    have h2 : Real.exp (-lam s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hlam_nn s hs))
    calc G s ≤ |E₀| * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (abs_nonneg _)
      _ = |E₀| := mul_one _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = sSup (G '' Icc 0 (T / ε)) := ⟨_, rfl⟩
  have hbdd : BddAbove (G '' Icc 0 (T / ε)) := ⟨|E₀|, by rintro _ ⟨s, hs, rfl⟩; exact hG_le s hs⟩
  have hne : (G '' Icc 0 (T / ε)).Nonempty := ⟨_, 0, h0m, rfl⟩
  have hGΦ : ∀ s ∈ Icc 0 (T / ε), G s ≤ Φ := fun s hs => by rw [hΦ]; exact le_csSup hbdd ⟨s, hs, rfl⟩
  have hG0 : ∀ s, 0 ≤ G s := fun s => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hΦ0 : 0 ≤ Φ := (hG0 0).trans (hGΦ 0 h0m)
  have hΦE : Φ ≤ |E₀| := by rw [hΦ]; exact csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact hG_le s hs)
  let E : ℝ → ℝ := fun s => Φ * Real.exp (lam s)
  have hEnn : ∀ s, 0 ≤ E s := fun s => mul_nonneg hΦ0 (Real.exp_pos _).le
  have hEmono : Monotone E := fun s s' h => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hlam_mono h)) hΦ0
  have hEEE : ∀ s ∈ Icc 0 (T / ε), E s ≤ EE := fun s hs => by
    rw [hEE]; exact mul_le_mul hΦE (Real.exp_le_exp.mpr (hlam_le s hs)) (Real.exp_pos _).le (abs_nonneg _)
  have hentE : ∀ s ∈ Icc 0 (T / ε), F.ent Y y f s ≤ ENNReal.ofReal (E s) := by
    intro s hs
    rw [← ENNReal.ofReal_toReal (hfinE s hs)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (F.ent Y y f s).toReal = G s * Real.exp (lam s) := by
      simp only [G]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hGΦ s hs) (Real.exp_pos _).le
  -- the displacement and the length of `S`
  have hdisp' : ∀ s ∈ Icc 0 (T / ε),
      (∫⁻ x in nearSet (Consts.C₁ ⟨K, c, C₀, q, K₀, b, δ⟩ T) ε y s, ENNReal.ofReal (Approx.z Y ε s x (y s x) ^ 2)) ≤ ENNReal.ofReal (C₅ * E s) ∧
        volume (nearSet (Consts.C₁ ⟨K, c, C₀, q, K₀, b, δ⟩ T) ε y s) ≤ ENNReal.ofReal (2 * C₅ * (1 + EE) / ε) := by
    intro s hs
    obtain ⟨h1, h2, _⟩ := hdisp ε hεe₃ p s U F r Y f f₀ y hbq (setting_mono hS hs) (E s) (hEnn s)
      (fun s' hs' => (hentE s' ⟨hs'.1, hs'.2.trans hs.2⟩).trans (ENNReal.ofReal_le_ofReal (hEmono hs'.2))) s ⟨hs.1, le_rfl⟩
    refine ⟨h1, (near_volume hC₅0.le (hEnn s) hε0 h2).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h3 : E s ≤ EE / ε := (hEEE s hs).trans (by rw [le_div_iff₀ hε0]; nlinarith [hε1.2])
    calc 2 * C₅ * (1 / ε + E s) ≤ 2 * C₅ * (1 / ε + EE / ε) := by gcongr
      _ = _ := by ring
  have hprodD : totalProd f 0 (T / ε) < ⊤ := (lemma_4_1 hS hbq hE0).2.1
  have hψb : ∀ s ∈ Icc 0 (T / ε), ∀ x v, |(F.hat Y s x (y s x)).ψ v| ≤ |K'| * ε * Real.sqrt (1 + (ε ^ (-b)) ^ 2) ^ q := by
    intro s hs x v
    refine ((hP s hs x _).bound v).trans ?_
    have h1 : 0 ≤ angCut (ε ^ (-b)) v := le_min (ang_pos v).le (Real.sqrt_nonneg _)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le) (pow_le_pow_left₀ h1 (min_le_right _ _) _) (by positivity) (by positivity)
  -- the main inequality at a time `t`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = (F.ent Y y f 0).toReal := ⟨_, rfl⟩
  have hx₀0 : 0 ≤ x₀ := by rw [hx₀]; exact ENNReal.toReal_nonneg
  have main : ∀ t ∈ Icc 0 (T / ε), prodInt F Y y f t ≠ ⊤ ∧
      (F.ent Y y f t).toReal + c₁ / 2 * (prodInt F Y y f t).toReal ≤ x₀ + A₂ * (rr ^ 2 / ε) + 5 / 16 * E t := by
    intro t ht
    have hSt := setting_mono hS ht
    have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 (T / ε) := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hDt : totalProd f 0 t < ⊤ := lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right ht.2)) hprodD
    -- finite
    have hfin : prodInt F Y y f t < ⊤ := by
      refine prod_finite hSt hDt (L := 2 * C₅ * (1 + EE) / ε) (Eb := EE) (a := 3 + Cc * ε ^ 2 * (ε ^ (-b)) ^ (2 * q)) (w := Cc * ε ^ 2 * (ε ^ (-b)) ^ (2 * q))
        (Kr := Kr) (Cm := Cm) (m := m) (B := B) (by positivity) (by positivity)
        (fun s hs => (hentE s (hsub s hs)).trans (ENNReal.ofReal_le_ofReal (hEEE s (hsub s hs))))
        (fun s hs => hint s (hsub s hs)) (fun s hs => hnn s (hsub s hs)) (by linarith) hrad (by linarith)
        (fun s hs x => (hP s (hsub s hs) x _).box) ?_ ?_ (fun s hs => (hdisp' s (hsub s hs)).2)
      · intro s hs x g hg
        refine ((hmom ε hεe₂ δ _ (hP s (hsub s hs) x _) g hg).2.2.2.2.2.1).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1.2
        linarith
      · intro s hs x g hg hgD
        obtain ⟨h1, h2, _⟩ := hcmp ε hε1 δ _ (hP s (hsub s hs) x (y s x)) g hg hgD
        exact ⟨h1, h2.trans (le_of_eq (by ring))⟩
    refine ⟨hfin.ne, ?_⟩
    -- one step
    have hstep := ent_step (κ₀ := κ₀) (Cp := Cp) hSt hbq hE0 hc₁ (fun s hs x g hg hgD => by
      obtain ⟨h1, _, h3⟩ := hpt ε hεe₁ T U F r Y hF hS.map s (hsub s hs) x (y s x) g hg hgD
      exact ⟨h1, h3⟩) hCp0.le
    have hrhs := rhs_integral hSt (fun s hs => hint s (hsub s hs)) (fun s hs => hnn s (hsub s hs)) κ₀ (C₅ := C₅) (L := 2 * C₅ * (1 + EE) / ε)
      (Eb := E t) (η := η) hC₅0.le (by positivity) hη0 hrr hrr0 (E := E) (fun s _ => hEnn s) (fun s hs => hEmono hs.2)
      (fun s hs => hentE s (hsub s hs)) (fun s hs => (hdisp' s (hsub s hs)).1) (fun s hs => (hdisp' s (hsub s hs)).2)
    have hgam := gw_integral (k := ⟨K, c, C₀, q, K₀, b, δ⟩) (Φ := Φ) (A := K + C₅) hc0 hM0 hΦ0 (by positivity) ht.1 hγ
    -- the far gas
    have hEt : K * E t ∈ Icc 0 (K * EE) := ⟨mul_nonneg hK0.le (hEnn t), mul_le_mul_of_nonneg_left (hEEE t ht) hK0.le⟩
    have hslice : ∀ s ∈ Icc 0 t, (∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas)) ≤ ENNReal.ofReal (K * E t) := by
      intro s hs
      refine (slice_ent hSt (fun s hs => hint s (hsub s hs)) hs).trans ?_
      rw [ENNReal.ofReal_mul hK0.le]
      exact mul_le_mul_right ((hentE s (hsub s hs)).trans (ENNReal.ofReal_le_ofReal (hEmono hs.2))) _
    have hclampm : ∀ s, clampT t s ∈ Icc 0 (T / ε) := fun s => hsub _ (clampT_mem ht.1 s)
    have hfar' := hfar ε hεe₄ _ hΛ p t δ f f₀ (clampHat F Y y t) hS.hp ht.1 hSt.sol (clampHat_meas hSt).2.2.2.measurable
      (clampHat_gas_meas hSt) (fun s hs x => hP _ (hclampm s) x _) ⟨_, fun s x v => hψb _ (hclampm s) x v⟩ (K * E t) hEt
      (fun s hs => by simp only [clampHat_eq hs]; exact hslice s hs)
    have hf1 : (∫⁻ s in Icc 0 t, ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f s (x, v)) (clampHat F Y y t s x).gas},
        ENNReal.ofReal (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v)))) =
        ∫⁻ s in Icc 0 t, ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas},
          ENNReal.ofReal (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v))) :=
      setLIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [clampHat_eq hs]
    have hf2 : (∫⁻ s in Icc 0 t, ∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f s (x, v)) (clampHat F Y y t s x).gas)) ≤
        ENNReal.ofReal (T / ε * (K * E t)) := by
      calc _ ≤ ∫⁻ _ in Icc 0 t, ENNReal.ofReal (K * E t) :=
            setLIntegral_mono' measurableSet_Icc fun s hs => by simp only [clampHat_eq hs]; exact hslice s hs
        _ = ENNReal.ofReal (K * E t) * ENNReal.ofReal t := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
        _ ≤ ENNReal.ofReal (K * E t) * ENNReal.ofReal (T / ε) := mul_le_mul_right (ENNReal.ofReal_le_ofReal ht.2) _
        _ = _ := by rw [mul_comm, ← ENNReal.ofReal_mul hTe]
    have hf3 : (∫⁻ s in Icc 0 t, ∫⁻ x : ℝ, prodψ (clampHat F Y y t s x).ψ (fun v => f s (x, v))) = prodInt F Y y f t :=
      setLIntegral_congr_fun measurableSet_Icc fun s hs => by simp only [clampHat_eq hs]
    rw [hf1, hf3] at hfar'
    -- all in real numbers
    obtain ⟨d, hd⟩ : ∃ d, d = (prodInt F Y y f t).toReal := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by rw [hd]; exact ENNReal.toReal_nonneg
    have hPd : prodInt F Y y f t = ENNReal.ofReal d := by rw [hd, ENNReal.ofReal_toReal hfin.ne]
    have hEt0 := hEnn t
    have hfar'' : (∫⁻ s in Icc 0 t, ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas},
        ENNReal.ofReal (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v)))) ≤
        ENNReal.ofReal (C₆ * ε ^ (-(1 / 2) : ℝ) * (T / ε * (K * E t)) + C₆ * ((K * E t) ^ 2 + d)) := by
      refine hfar'.trans ?_
      rw [hPd, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ C₆ * ε ^ (-(1 / 2) : ℝ)),
        ENNReal.ofReal_mul hC₆0.le (q := (K * E t) ^ 2 + d), ENNReal.ofReal_add (sq_nonneg _) hd0]
      exact add_le_add (mul_le_mul_right hf2 _) le_rfl
    have htot : ENNReal.ofReal ((F.ent Y y f t).toReal + c₁ * d) ≤ ENNReal.ofReal (x₀ + Cp * ((K + C₅) / M * E t + η * K * E t +
        (1 / (4 * η) + K) * rr ^ 2 * (2 * C₅ * (1 + EE) / ε) +
        σ * (C₆ * ε ^ (-(1 / 2) : ℝ) * (T / ε * (K * E t)) + C₆ * ((K * E t) ^ 2 + d)))) := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_mul hc₁.le, ENNReal.ofReal_toReal (hfinE t ht), ← hPd]
      refine hstep.trans ?_
      rw [ENNReal.ofReal_add hx₀0 (by positivity), hx₀, ENNReal.ofReal_toReal hE0.ne, ENNReal.ofReal_mul hCp0.le]
      refine add_le_add le_rfl (mul_le_mul_right (hrhs.trans ?_) _)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hσ0]
      refine add_le_add (add_le_add (add_le_add hgam le_rfl) le_rfl) ?_
      rw [hσ]
      exact mul_le_mul_right hfar'' _
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
    rw [← hd]
    exact gw_absorb hCp hK1 hC₅0.le hM hη hd0 hEt0 (hEEE t ht) hC₆ hT.le hε0 hσ0 hσν hσΛ hc₁ hν0.le
      (by rw [← hTa, ← hn₁]; exact hν₁) (by rw [← hn₂]; exact hν₂) hν₃ rfl hA₂ hreal
  -- the supremum is small
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = x₀ + A₂ * (rr ^ 2 / ε) := ⟨_, rfl⟩
  have hX₀0 : 0 ≤ X₀ := by rw [hX₀]; positivity
  have hsup : Φ ≤ X₀ + 5 / 16 * Φ := by
    nth_rewrite 1 [hΦ]
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨_, h1⟩ := main s hs
    rw [← hX₀] at h1
    have h2 : (F.ent Y y f s).toReal ≤ X₀ + 5 / 16 * E s := by
      have : 0 ≤ c₁ / 2 * (prodInt F Y y f s).toReal := mul_nonneg (by positivity) ENNReal.toReal_nonneg
      linarith
    have h3 : Real.exp (-lam s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hlam_nn s hs))
    calc G s ≤ (X₀ + 5 / 16 * E s) * Real.exp (-lam s) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = X₀ * Real.exp (-lam s) + 5 / 16 * Φ * (Real.exp (lam s) * Real.exp (-lam s)) := by simp only [E]; ring
      _ = X₀ * Real.exp (-lam s) + 5 / 16 * Φ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ X₀ * 1 + 5 / 16 * Φ := by gcongr
      _ = _ := by rw [mul_one]
  have hΦX : Φ ≤ 2 * X₀ := by linarith
  -- the end
  obtain ⟨h1, h2⟩ := main t₁ ht₁
  rw [← hX₀] at h2
  obtain ⟨d, hd⟩ : ∃ d, d = (prodInt F Y y f t₁).toReal := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; exact ENNReal.toReal_nonneg
  rw [← hd] at h2
  have h3 : E t₁ ≤ 2 * X₀ * Real.exp Λm := mul_le_mul hΦX (Real.exp_le_exp.mpr (hlam_le t₁ ht₁)) (Real.exp_pos _).le (by positivity)
  have h4 : (F.ent Y y f t₁).toReal + c₁ / 2 * d ≤ (1 + Real.exp Λm) * X₀ := by
    have : 0 ≤ X₀ * Real.exp Λm := by positivity
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (F.ent Y y f t₁).toReal := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact ENNReal.toReal_nonneg
  rw [← hx] at h4
  have h5 : x + d ≤ (1 + 2 / c₁) * ((1 + Real.exp Λm) * X₀) := by
    have h6 : (1 + 2 / c₁) * (x + c₁ / 2 * d) = x + d + (2 / c₁ * x + c₁ / 2 * d) := by field_simp; ring
    have h7 : 0 ≤ 2 / c₁ * x + c₁ / 2 * d := by positivity
    have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 + 2 / c₁)
    linarith
  have h9 : X₀ ≤ (1 + A₂) * (x₀ + rr ^ 2 / ε) := by
    rw [hX₀]
    have h10 : 0 ≤ rr ^ 2 / ε := by positivity
    nlinarith [mul_nonneg hA₂0 hx₀0]
  change F.ent Y y f t₁ + prodInt F Y y f t₁ ≤ _
  rw [← ENNReal.ofReal_toReal (hfinE t₁ ht₁), ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal hE0.ne, ← hx, ← hd, ← hx₀,
    ← ENNReal.ofReal_add hx0 hd0, ← ENNReal.ofReal_add hx₀0 (by positivity), ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal (h5.trans ?_)
  rw [hC]
  calc (1 + 2 / c₁) * ((1 + Real.exp Λm) * X₀) ≤ (1 + 2 / c₁) * ((1 + Real.exp Λm) * ((1 + A₂) * (x₀ + rr ^ 2 / ε))) := by gcongr
    _ = _ := by ring

end HilbertExpansion

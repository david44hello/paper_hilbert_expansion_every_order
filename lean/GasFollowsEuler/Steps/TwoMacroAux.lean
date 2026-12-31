-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixedIdentityAuxB

public import GasFollowsEuler.Steps.ChangeRef

public import GasFollowsEuler.Steps.EntropyCrudeAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Section 8.2: the moments of a gas and its entropy relative to a Maxwellian in a box
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The bound in `VelAdm` for a number that is at least one. -/
theorem VelFin.adm {g : Vec3 → ℝ} (hg : VelFin g) : ∃ p > (6 : ℝ), ∃ W ≥ (1 : ℝ), VelAdm p W g := by
  obtain ⟨p, hp, W, h⟩ := hg
  exact ⟨p, hp, max 1 W, le_max_left _ _, h.meas, h.nonneg, h.bound.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

theorem inBox_mono_two {m B B' : ℝ} (h : B ≤ B') {S : State} (hS : S.InBox m B) : S.InBox m B' :=
  ⟨hS.1, hS.2.1.trans h, hS.2.2.1.trans h, hS.2.2.2.1, hS.2.2.2.2.trans h⟩

/-- A larger box with an upper bound that is at least one. -/
theorem inBox_max {m B : ℝ} {S : State} (hS : S.InBox m B) : S.InBox m (max 1 B) := inBox_mono_two (le_max_right _ _) hS

/-- Functions that grow at most like `⟨v⟩²` can be integrated against the gas and against the Maxwellians. -/
theorem velFin_int {g : Vec3 → ℝ} (hg : VelFin g) {φ : Vec3 → ℝ} (hφm : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ v, |φ v| ≤ C * ang v ^ 2) : Integrable fun v => φ v * g v := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  exact ec_g_int hp (by linarith) h hφm hC hφ

/-- A Maxwellian of the box is a function with a finite norm. -/
theorem velFin_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) : VelFin S.gas := by
  obtain ⟨K, hK0, hK⟩ := maxwellian_weighted_bound 7 S.ρ S.θ (S.u • e1) (by norm_num) hρ hθ
  refine ⟨7, by norm_num, K, SFlow.gas_meas S, fun v => (maxwellian_pos hρ hθ _ _).le, ?_⟩
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 < S.gas v := maxwellian_pos hρ hθ _ _
  rw [abs_of_pos hpos]
  exact hK v

theorem one_le_ang_sq (v : Vec3) : 1 ≤ ang v ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖v‖]

theorem wInt_two (φ : Vec3 → ℝ) : wInt 2 φ = ∫ v, ang v ^ 2 * |φ v| := by
  unfold wInt
  simp only [Real.rpow_two]

theorem ang_sq_diff_int {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable fun v => ang v ^ 2 * |g v - S.gas v| := by
  have h1 := velFin_int hg (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  have h2 := velFin_int (velFin_gas hρ hθ) (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  refine (h1.sub h2).abs.congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply]
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]

/-- The integral of `φ (g - M)` for a function `φ` with `|φ| ≤ C ⟨v⟩²`. -/
theorem diff_le_wInt {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) {g : Vec3 → ℝ} (hg : VelFin g) {φ : Vec3 → ℝ}
    (hφm : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ v, |φ v| ≤ C * ang v ^ 2) :
    |(∫ v, φ v * g v) - ∫ v, φ v * S.gas v| ≤ C * wInt 2 (fun v => g v - S.gas v) := by
  have i1 := velFin_int hg hφm hC hφ
  have i2 := velFin_int (velFin_gas hρ hθ) hφm hC hφ
  rw [← integral_sub i1 i2, wInt_two, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((ang_sq_diff_int hρ hθ hg).const_mul C) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hφ v) (abs_nonneg _)

theorem abs_coord_ang (v : Vec3) (i : Fin 3) : |v i| ≤ 1 * ang v ^ 2 := by
  rw [one_mul]; exact (ec_coord_le v i).trans (by nlinarith [one_le_ang v])

theorem one_ang (v : Vec3) : |(fun _ : Vec3 => (1 : ℝ)) v| ≤ 1 * ang v ^ 2 := by
  rw [abs_one, one_mul]; exact one_le_ang_sq v

/-- `|v - u e₁|² ≤ 2 (1 + u²) ⟨v⟩²`. -/
theorem centered_ang (u : ℝ) (v : Vec3) : |‖v - u • e1‖ ^ 2| ≤ 2 * (1 + u ^ 2) * ang v ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), SFlow.norm_sub_e1_sq, ang_sq]
  have h1 := ec_coord_le v 0
  have h2 : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
    have := PiLp.norm_apply_le v 0
    rw [Real.norm_eq_abs] at this
    calc v 0 ^ 2 = |v 0| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) this 2
  nlinarith [sq_nonneg (u + v 0), mul_nonneg (sq_nonneg u) (sq_nonneg ‖v‖), sq_nonneg ‖v‖, sq_nonneg u]

/-! ### Small inequalities, stated apart so that no large context slows them down -/

theorem mac_mul_le (z q : ℝ) : z * q ≤ q ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (z - q), sq_nonneg (z + q)]

theorem mac_sq_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : q ^ 2 ≤ q := by nlinarith

theorem mac_two {K e q : ℝ} (hK : 0 ≤ K) (h : e ≤ q) : K * (e + q) ≤ 2 * K * q := by nlinarith

theorem mac_norm_le {B u : ℝ} (hB : 0 ≤ B) (hu : |u| ≤ B) (v : Vec3) : ‖v - u • e1‖ ≤ (1 + B) * ang v ^ 2 := by
  have h1 := norm_sub_le v (u • e1)
  have h2 : ‖u • e1‖ ≤ B := by rw [norm_smul, EntAux.e1_norm, mul_one, Real.norm_eq_abs]; exact hu
  have h3 := norm_le_ang v
  have h4 := one_le_ang v
  have h5 := one_le_ang_sq v
  have h6 : ang v ≤ ang v ^ 2 := by nlinarith
  have h7 : B ≤ B * ang v ^ 2 := le_mul_of_one_le_right hB h5
  have h8 : (1 + B) * ang v ^ 2 = ang v ^ 2 + B * ang v ^ 2 := by ring
  rw [h8]; linarith

/-- The sum of the errors in the proof of (8.9). -/
theorem mac_sum {C B K₃ K₄ K₅ ε e z q : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (h3 : 0 ≤ K₃) (h4 : 0 ≤ K₄) (h5 : 0 ≤ K₅) (hε : 0 ≤ ε)
    (he : 0 ≤ e) (hzq : z * q ≤ e + z ^ 2) :
    C * ε * (K₅ * e) + B * (2 * C * ε * z) * (K₄ * q) + K₃ * (K₃ ^ 2 * e) * (C * ε) + K₃ * (K₃ * q) * (2 * C * ε * z) ≤
      (1 + C * K₅ + 2 * B * C * K₄ + K₃ * K₃ ^ 2 * C + 2 * K₃ * K₃ * C) * ε * (e + z ^ 2) := by
  have h0 : 0 ≤ e + z ^ 2 := by positivity
  have hee : e ≤ e + z ^ 2 := by linarith [sq_nonneg z]
  calc _ = C * K₅ * ε * e + 2 * B * C * K₄ * ε * (z * q) + K₃ * K₃ ^ 2 * C * ε * e + 2 * K₃ * K₃ * C * ε * (z * q) := by ring
    _ ≤ C * K₅ * ε * (e + z ^ 2) + 2 * B * C * K₄ * ε * (e + z ^ 2) + K₃ * K₃ ^ 2 * C * ε * (e + z ^ 2) +
        2 * K₃ * K₃ * C * ε * (e + z ^ 2) := by gcongr
    _ ≤ ε * (e + z ^ 2) + (C * K₅ * ε * (e + z ^ 2) + 2 * B * C * K₄ * ε * (e + z ^ 2) + K₃ * K₃ ^ 2 * C * ε * (e + z ^ 2) +
        2 * K₃ * K₃ * C * ε * (e + z ^ 2)) := le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

/-! ### Young's inequality -/

theorem velEnt_facts {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (fun v => relDensity (g v) (S.gas v)) ∧ 0 ≤ velEnt g S.gas ∧
      ENNReal.ofReal (velEnt g S.gas) = ∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v)) := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  obtain ⟨K, -, hK⟩ := EntAux.rel_integrable hm (le_max_left 1 B) hp hW
  obtain ⟨h1, h2, -, h4⟩ := hK S (inBox_max hS) g h
  exact ⟨h1, h2, h4.symm⟩

/-- (6.17) in the form `s ∫ ⟨v⟩² |g - M| ≤ 𝖾 + C s²`. -/
theorem young_wInt {m B : ℝ} (hm : 0 < m) : ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
    ∀ s ∈ Icc (0 : ℝ) C⁻¹, s * wInt 2 (fun v => g v - S.gas v) ≤ velEnt g S.gas + C * s ^ 2 := by
  obtain ⟨C, hC, h⟩ := change_reference hm (le_max_left 1 B)
  refine ⟨C, hC, fun S hS g hg s hs => ?_⟩
  have hS' := inBox_max hS
  have hρ := SFlow.inBox_ρ_pos hm hS'
  have hθ := SFlow.inBox_θ_pos hm hS'
  obtain ⟨-, e0, e1⟩ := velEnt_facts hm hS hg
  have h1 := (h S S g hS' hS' hg.meas hg.nonneg).2 s hs
  have hs0 := hs.1
  have h2 : ENNReal.ofReal (s * wInt 2 (fun v => g v - S.gas v)) = ∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |g v - S.gas v|) := by
    rw [wInt_two, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((ang_sq_diff_int hρ hθ hg).const_mul s)
      (Eventually.of_forall fun v => mul_nonneg hs0 (mul_nonneg (sq_nonneg _) (abs_nonneg _)))]
    refine lintegral_congr fun v => ?_
    rw [mul_assoc]
  rw [← h2, ← e1, ← ENNReal.ofReal_add e0 (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- The first bound in (8.6). -/
theorem wInt_le {m B : ℝ} (hm : 0 < m) : ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
    wInt 2 (fun v => g v - S.gas v) ≤ K * (velEnt g S.gas + Real.sqrt (velEnt g S.gas)) := by
  obtain ⟨C, hC, h⟩ := young_wInt (B := B) hm
  have hC0 : 0 < C := by linarith
  have hCi : 0 < C⁻¹ := inv_pos.mpr hC0
  refine ⟨2 * C, by linarith, fun S hS g hg => ?_⟩
  have e0 := (velEnt_facts hm hS hg).2.1
  have hY := h S hS g hg
  set e := velEnt g S.gas
  set w := wInt 2 (fun v => g v - S.gas v)
  have hw0 : 0 ≤ w := integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _)
  have hsq := Real.sqrt_nonneg e
  rcases le_total 1 e with h1 | h1
  · have h2 := hY C⁻¹ ⟨hCi.le, le_rfl⟩
    have h3 : C * C⁻¹ ^ 2 = C⁻¹ := by field_simp
    rw [h3] at h2
    have h4 : w ≤ C * (e + C⁻¹) := by
      calc w = C * (C⁻¹ * w) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC0.le
    have h5 : C * (e + C⁻¹) = C * e + 1 := by field_simp
    nlinarith [mul_nonneg hC0.le hsq]
  · rcases eq_or_lt_of_le e0 with h2 | h2
    · -- for `𝖾 = 0` the inequality for all small `s`
      have h3 : w ≤ 0 := by
        by_contra hneg
        push Not at hneg
        set s := min C⁻¹ (w / (2 * C)) with hs
        have hs0 : 0 < s := lt_min hCi (by positivity)
        have h4 := hY s ⟨hs0.le, min_le_left _ _⟩
        rw [← h2, zero_add] at h4
        have h5 : C * s ≤ w / 2 := by
          calc C * s ≤ C * (w / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
            _ = w / 2 := by field_simp
        nlinarith
      rw [← h2, Real.sqrt_zero]; simpa using h3
    · have hq0 : 0 < Real.sqrt e := Real.sqrt_pos.mpr h2
      have hq1 : Real.sqrt e ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact h1⟩
      have hqq := Real.sq_sqrt e0
      have h4 := hY (C⁻¹ * Real.sqrt e) ⟨by positivity, mul_le_of_le_one_right hCi.le hq1⟩
      set q := Real.sqrt e
      have h5 : C * (C⁻¹ * q) ^ 2 = C⁻¹ * q ^ 2 := by field_simp
      rw [h5, ← hqq] at h4
      have h6 : q * w ≤ q * ((C + 1) * q) := by
        have h7 := mul_le_mul_of_nonneg_left h4 hC0.le
        have h8 : C * (C⁻¹ * q * w) = q * w := by field_simp
        have h9 : C * (q ^ 2 + C⁻¹ * q ^ 2) = q * ((C + 1) * q) := by field_simp
        rw [h8, h9] at h7; exact h7
      have h7 := le_of_mul_le_mul_left h6 hq0
      nlinarith [mul_nonneg hC0.le e0]

/-! ### The entropy in terms of the moments -/

/-- `𝖾 = ∫ g log g + ρ (s̄ + c₀ - 5/2) + (2 θ̄)⁻¹ ∫ |v - ū e₁|² g + ρ̄`. -/
theorem velEnt_eq {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) {g : Vec3 → ℝ} (hg : VelFin g) :
    velEnt g S.gas = (∫ v, g v * Real.log (g v)) +
      dens g * (-Real.log S.ρ + 3 / 2 * Real.log S.θ + entC₀ - 5 / 2) + (2 * S.θ)⁻¹ * (∫ v, ‖v - S.u • e1‖ ^ 2 * g v) + S.ρ := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  obtain ⟨i1, _, _, i4, _⟩ := ec_moments hp (by linarith) h
  have iE : Integrable (fun v : Vec3 => ‖v - S.u • e1‖ ^ 2 * g v) :=
    velFin_int hg (by fun_prop) (by positivity) (centered_ang S.u)
  have iM : Integrable S.gas := (velFin_int (velFin_gas hρ hθ) (φ := fun _ => 1) measurable_const zero_le_one one_ang).congr
    (Eventually.of_forall fun v => one_mul _)
  set a := -Real.log S.ρ + 3 / 2 * Real.log S.θ + entC₀ - 5 / 2 with ha
  have hpt : (fun v => relDensity (g v) (S.gas v)) = fun v => ((g v * Real.log (g v) + a * g v) +
      (2 * S.θ)⁻¹ * (‖v - S.u • e1‖ ^ 2 * g v)) + S.gas v := by
    funext v
    have hgv : S.gas v = maxwellian S.ρ (S.u • e1) S.θ v := rfl
    rw [hgv, ec_relDensity (hg.nonneg v) (maxwellian_pos hρ hθ _ _), ec_log_max hρ hθ, ha]
    unfold entC₀
    field_simp
    ring
  have j1 : Integrable (fun v => g v * Real.log (g v) + a * g v) := i4.add (i1.const_mul _)
  have j2 : Integrable (fun v => (g v * Real.log (g v) + a * g v) + (2 * S.θ)⁻¹ * (‖v - S.u • e1‖ ^ 2 * g v)) :=
    j1.add (iE.const_mul _)
  unfold velEnt
  rw [hpt, integral_add j2 iM, integral_add j1 (iE.const_mul _), integral_add i4 (i1.const_mul _), integral_const_mul,
    integral_const_mul]
  have h1 : ∫ v, S.gas v = S.ρ := integral_maxwellian hθ _
  rw [h1]
  change _ + a * dens g + _ + _ = _
  ring

/-- The second moment of a Maxwellian. -/
theorem gas_energy {S : State} (hθ : 0 < S.θ) : ∫ v, ‖v - S.u • e1‖ ^ 2 * S.gas v = 3 * S.ρ * S.θ :=
  integral_maxwellian_norm_sub_sq hθ _

/-- The energy relative to a velocity `a`. -/
theorem energy_split {g : Vec3 → ℝ} (hg : VelFin g) (hρ : 0 < dens g) (a : Vec3) :
    ∫ v, ‖v - a‖ ^ 2 * g v = 3 * dens g * tempV g + dens g * ‖meanV g - a‖ ^ 2 := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  have hW0 : 0 ≤ W := by linarith
  have i1 : Integrable g := (ec_moments hp hW0 h).1
  have i2 := EntAux.centered_int hp hW0 h 0
  have i3 := EntAux.smul_int hp hW0 h
  set J := ∫ v, g v • v with hJ
  have hmean : dens g • meanV g = J := by
    unfold meanV; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have key : ∀ b : Vec3, ∫ v, ‖v - b‖ ^ 2 * g v = (∫ v, ‖v - 0‖ ^ 2 * g v) - 2 * inner ℝ b J + ‖b‖ ^ 2 * dens g := by
    intro b
    have e1 : (fun v => ‖v - b‖ ^ 2 * g v) = fun v => (‖v - 0‖ ^ 2 * g v - 2 * inner ℝ b (g v • v)) + ‖b‖ ^ 2 * g v := by
      funext v
      rw [norm_sub_sq_real, sub_zero, inner_smul_right, real_inner_comm]; ring
    have i4 : Integrable fun v => 2 * inner ℝ b (g v • v) := (i3.const_inner b).const_mul 2
    have i5 : Integrable fun v => ‖v - 0‖ ^ 2 * g v - 2 * inner ℝ b (g v • v) := i2.sub i4
    rw [e1, integral_add i5 (i1.const_mul _), integral_sub i2 i4, integral_const_mul, integral_const_mul,
      integral_inner i3 b]
    rfl
  have ht : 3 * dens g * tempV g = ∫ v, ‖v - meanV g‖ ^ 2 * g v := by
    unfold tempV; field_simp
  rw [ht, key a, key (meanV g), ← hmean, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm]
  ring

/-- `λ a ≤ h[a|b] + e^λ b`. -/
theorem young_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (l : ℝ) : l * a ≤ relDensity a b + Real.exp l * b := by
  have h1 := relEntropy_integrand_nonneg ha (mul_pos (Real.exp_pos l) hb)
  unfold relDensity
  rcases eq_or_lt_of_le ha with h0 | h0
  · rw [← h0]; simp only [zero_mul, mul_zero, sub_zero, zero_add]; have := mul_pos (Real.exp_pos l) hb; linarith
  · rw [Real.log_div h0.ne' (mul_pos (Real.exp_pos l) hb).ne', Real.log_mul (Real.exp_pos l).ne' hb.ne', Real.log_exp] at h1
    rw [Real.log_div h0.ne' hb.ne']
    nlinarith

/-- The last bound in (8.6): the energy of the fast particles. -/
theorem tail_le {m B : ℝ} (hm : 0 < m) : ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
    ∀ R ≥ (0 : ℝ), (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v) ≤ K * velEnt g S.gas + K * Real.exp (-(K⁻¹ * R ^ 2)) := by
  obtain ⟨B', hB'⟩ : ∃ B', B' = max 1 B := ⟨_, rfl⟩
  have hB1 : 1 ≤ B' := by rw [hB']; exact le_max_left _ _
  have hB0 : 0 < B' := by linarith
  obtain ⟨_, _, Cg, hCg, hbd⟩ := SFlow.box_gas_between hm hB1
  set κ := (4 * B')⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set N₀ := (2 * Real.pi * (2 * B')) ^ (-(3 : ℝ) / 2) with hN₀
  have hN0 : 0 < N₀ := by positivity
  have hgauss : ∀ S : State, S.InBox m B → ∀ v, S.gas v ≤ Cg * N₀ * Real.exp (-(κ * ‖v‖ ^ 2)) := by
    intro S hS v
    refine ((hbd S (by rw [hB']; exact inBox_max hS) v).2).trans (le_of_eq ?_)
    unfold maxwellian
    rw [sub_zero, one_mul, hκ]
    have : -‖v‖ ^ 2 / (2 * (2 * B')) = -((4 * B')⁻¹ * ‖v‖ ^ 2) := by field_simp; ring
    rw [this]; ring
  have hGi : Integrable fun v : Vec3 => Real.exp (-(κ / 4 * ‖v‖ ^ 2)) := by
    have h1 := (integrable_ang_rpow_neg (α := 4) (by norm_num)).const_mul (Real.exp (κ / 4) * (1 + 32 / κ ^ 2) * 4)
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg (ang_pos v).le]
    have h2 : ang v ^ (4 : ℝ) = (1 + ‖v‖ ^ 2) ^ 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← ang_sq]; ring
    rw [h2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    set z := ‖v‖ ^ 2 with hz
    have hz0 : 0 ≤ z := sq_nonneg _
    have h3 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ κ / 4 * z)
    have h4 : 1 ≤ Real.exp (κ / 4) := Real.one_le_exp (by positivity)
    have h5 : (1 + z) ^ 2 ≤ (1 + 32 / κ ^ 2) * 4 * Real.exp (κ / 4 * z) := by
      have h6 : z ^ 2 = 32 / κ ^ 2 * ((κ / 4 * z) ^ 2 / 2) := by field_simp; ring
      have h7 : (κ / 4 * z) ^ 2 / 2 ≤ Real.exp (κ / 4 * z) := by nlinarith [mul_nonneg hκ0.le hz0]
      have h8 : 1 ≤ Real.exp (κ / 4 * z) := Real.one_le_exp (by positivity)
      have h9 : z ^ 2 ≤ 32 / κ ^ 2 * Real.exp (κ / 4 * z) := by rw [h6]; exact mul_le_mul_of_nonneg_left h7 (by positivity)
      nlinarith [sq_nonneg (z - 1)]
    calc Real.exp (-(κ / 4 * z)) * (1 + z) ^ 2 ≤ Real.exp (-(κ / 4 * z)) * ((1 + 32 / κ ^ 2) * 4 * Real.exp (κ / 4 * z)) :=
          mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ = (1 + 32 / κ ^ 2) * 4 * (Real.exp (-(κ / 4 * z)) * Real.exp (κ / 4 * z)) := by ring
      _ = 1 * ((1 + 32 / κ ^ 2) * 4) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
      _ ≤ Real.exp (κ / 4) * ((1 + 32 / κ ^ 2) * 4) := by gcongr
      _ = _ := by ring
  set I := ∫ v : Vec3, Real.exp (-(κ / 4 * ‖v‖ ^ 2)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  set s := κ / 2 with hs
  have hs0 : 0 < s := by positivity
  set K' := s⁻¹ * (Cg * N₀ * Real.exp s * I) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set K := 1 + s⁻¹ + K' + 4 / κ with hK
  have hsi : 0 < s⁻¹ := inv_pos.mpr hs0
  have h4κ : 0 < 4 / κ := by positivity
  have hK0 : 0 < K := by positivity
  refine ⟨K, by linarith, fun S hS g hg R hR => ?_⟩
  obtain ⟨e1, e0, -⟩ := velEnt_facts hm hS hg
  have hρ := SFlow.inBox_ρ_pos hm hS
  have hθ := SFlow.inBox_θ_pos hm hS
  have hTm : MeasurableSet {v : Vec3 | R ≤ ‖v‖} := measurableSet_le measurable_const measurable_norm
  have i1 := velFin_int hg (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  -- Young's inequality with the function `s ⟨v⟩²` on the tail
  have h1 : s * (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v) ≤
      velEnt g S.gas + Cg * N₀ * Real.exp s * Real.exp (-(κ / 4 * R ^ 2)) * I := by
    rw [← integral_const_mul]
    have i2 : IntegrableOn (fun v => relDensity (g v) (S.gas v) +
        Cg * N₀ * Real.exp s * Real.exp (-(κ / 4 * R ^ 2)) * Real.exp (-(κ / 4 * ‖v‖ ^ 2))) {v : Vec3 | R ≤ ‖v‖} :=
      (e1.add (hGi.const_mul _)).integrableOn
    have h2 : (∫ v in {v : Vec3 | R ≤ ‖v‖}, s * (ang v ^ 2 * g v)) ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, (relDensity (g v) (S.gas v) +
        Cg * N₀ * Real.exp s * Real.exp (-(κ / 4 * R ^ 2)) * Real.exp (-(κ / 4 * ‖v‖ ^ 2))) := by
      refine setIntegral_mono_on (i1.const_mul s).integrableOn i2 hTm fun v hv => ?_
      have hgp : 0 < S.gas v := maxwellian_pos hρ hθ _ _
      have h3 := young_exp (hg.nonneg v) hgp (s * ang v ^ 2)
      have h4 : Real.exp (s * ang v ^ 2) * S.gas v ≤
          Cg * N₀ * Real.exp s * Real.exp (-(κ / 4 * R ^ 2)) * Real.exp (-(κ / 4 * ‖v‖ ^ 2)) := by
        calc Real.exp (s * ang v ^ 2) * S.gas v ≤ Real.exp (s * ang v ^ 2) * (Cg * N₀ * Real.exp (-(κ * ‖v‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left (hgauss S hS v) (Real.exp_pos _).le
          _ = Cg * N₀ * Real.exp (s * ang v ^ 2 + -(κ * ‖v‖ ^ 2)) := by rw [Real.exp_add]; ring
          _ ≤ Cg * N₀ * Real.exp (s + -(κ / 4 * R ^ 2) + -(κ / 4 * ‖v‖ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              rw [ang_sq, hs]
              have h5 : R ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hR hv 2
              nlinarith [mul_le_mul_of_nonneg_left h5 hκ0.le]
          _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
      calc s * (ang v ^ 2 * g v) = s * ang v ^ 2 * g v := by ring
        _ ≤ _ := h3.trans (add_le_add le_rfl h4)
    refine h2.trans ?_
    have hnn : 0 ≤ᵐ[volume] fun v => relDensity (g v) (S.gas v) +
        Cg * N₀ * Real.exp s * Real.exp (-(κ / 4 * R ^ 2)) * Real.exp (-(κ / 4 * ‖v‖ ^ 2)) :=
      Eventually.of_forall fun v => add_nonneg (relEntropy_integrand_nonneg (hg.nonneg v) (maxwellian_pos hρ hθ _ _))
        (by positivity)
    refine (setIntegral_le_integral (e1.add (hGi.const_mul _)) hnn).trans (le_of_eq ?_)
    rw [integral_add' e1 (hGi.const_mul _), integral_const_mul]
    rfl
  set t := ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v
  have h6 : t ≤ s⁻¹ * velEnt g S.gas + K' * Real.exp (-(κ / 4 * R ^ 2)) := by
    calc t = s⁻¹ * (s * t) := by field_simp
      _ ≤ s⁻¹ * (velEnt g S.gas + Cg * N₀ * Real.exp s * Real.exp (-(κ / 4 * R ^ 2)) * I) := mul_le_mul_of_nonneg_left h1 hsi.le
      _ = _ := by rw [hK']; ring
  refine h6.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) e0) ?_)
  refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hK0.le
  have h7 : K⁻¹ ≤ κ / 4 := by
    rw [inv_le_comm₀ hK0 (by positivity)]
    calc (κ / 4)⁻¹ = 4 / κ := inv_div _ _
      _ ≤ K := by linarith
  have := mul_le_mul_of_nonneg_right h7 (sq_nonneg R)
  linarith

end GasFollowsEuler

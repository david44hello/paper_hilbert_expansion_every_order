-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixed

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.ChangeRef

public import GasFollowsEuler.Steps.TwoMacroAux

public import GasFollowsEuler.Steps.TwoMacroStress

import Mathlib.Tactic

@[expose] public section

/-!
# The macroscopic terms (Section 8.2, Lemma 8.3)

First the bounds (8.6) and (8.7) for the moments of a gas by its entropy relative to a Maxwellian with parameters in a box. They
hold for every state in the box, and other sections can use them too. Then the bound for the macroscopic terms `𝖡` at one point: `y'` is the mass
coordinate of the gas at the point `(t, x)` and `g` its velocity distribution there.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The moments and the entropy -/

/-- The entropy at a point is a true integral: its integrand is integrable for every `g` with a finite norm. -/
theorem integrable_velEnt {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (fun v => relDensity (g v) (S.gas v)) ∧ 0 ≤ velEnt g S.gas ∧
      ENNReal.ofReal (velEnt g S.gas) = ∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v)) :=
  velEnt_facts hm hS hg

/-- (8.6): the moments. The constant depends only on the box. -/
theorem moment_le {m B : ℝ} (hm : 0 < m) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      wInt 2 (fun v => g v - S.gas v) ≤ K * (velEnt g S.gas + Real.sqrt (velEnt g S.gas)) ∧
      (∫ v, ang v ^ 2 * g v) ≤ K * (1 + velEnt g S.gas) ∧
      ∀ R ≥ (0 : ℝ), (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v) ≤
        K * velEnt g S.gas + K * Real.exp (-(K⁻¹ * R ^ 2)) := by
  obtain ⟨K₁, hK₁, h1⟩ := wInt_le (B := B) hm
  obtain ⟨K₃, hK₃, h3⟩ := tail_le (B := B) hm
  obtain ⟨A, hA, hAb⟩ := SFlow.box_gas_le (m := m) (B := max 1 B) hm (le_max_left _ _) 6 (by norm_num)
  set I := ∫ v : Vec3, ang v ^ (-(4 : ℝ)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hAI : 0 ≤ A * I := by positivity
  refine ⟨K₃ + 2 * K₁ + A * I, by linarith, fun S hS g hg => ?_⟩
  have hρ := SFlow.inBox_ρ_pos hm hS
  have hθ := SFlow.inBox_θ_pos hm hS
  obtain ⟨-, e0, -⟩ := velEnt_facts hm hS hg
  have hw := h1 S hS g hg
  have ht := h3 S hS g hg
  set e := velEnt g S.gas
  have hq := Real.sqrt_nonneg e
  have hqq := Real.sq_sqrt e0
  refine ⟨hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_, fun R hR => (ht R hR).trans ?_⟩
  · have h4 := diff_le_wInt hρ hθ hg (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
      (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
    rw [one_mul] at h4
    have h5 : (∫ v, ang v ^ 2 * S.gas v) ≤ A * I := by
      rw [hI, ← integral_const_mul]
      refine integral_mono (velFin_int (velFin_gas hρ hθ) (ec_ang_meas.pow_const 2) zero_le_one
        (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])) ((integrable_ang_rpow_neg (by norm_num)).const_mul A) fun v => ?_
      have h6 := hAb S (inBox_max hS) v
      have h7 := Real.rpow_pos_of_pos (ang_pos v) 4
      have h8 : ang v ^ (6 : ℝ) = ang v ^ (4 : ℝ) * ang v ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add (ang_pos v)]; norm_num
      simp only
      rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ h7]
      calc ang v ^ 2 * S.gas v * ang v ^ (4 : ℝ) = ang v ^ (6 : ℝ) * S.gas v := by rw [h8]; ring
        _ ≤ A := h6
    have h9 := (abs_le.mp h4).2
    have h10 : Real.sqrt e ≤ 1 + e := by nlinarith [sq_nonneg (Real.sqrt e - 1)]
    have h11 : K₁ * (e + Real.sqrt e) ≤ 2 * K₁ * (1 + e) := by nlinarith
    nlinarith
  · have hle : K₃ ≤ K₃ + 2 * K₁ + A * I := by linarith
    have hK30 : 0 < K₃ := by linarith
    refine add_le_add (mul_le_mul_of_nonneg_right hle e0) (mul_le_mul hle (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith))
    have := mul_le_mul_of_nonneg_right (inv_anti₀ hK30 hle) (sq_nonneg R)
    linarith

/-- (8.7): the entropy per volume `ρ s_f` differs from `ρ s̄` at most by `C (𝖾 + 𝖾^{1/2})`, where `s̄ = -log ρ̄ + (3/2) log θ̄`. -/
theorem entMass_le {m B : ℝ} (hm : 0 < m) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      |entMass g - dens g * (-Real.log S.ρ + 3 / 2 * Real.log S.θ)| ≤ K * (velEnt g S.gas + Real.sqrt (velEnt g S.gas)) := by
  obtain ⟨K₁, hK₁, h1⟩ := wInt_le (B := B) hm
  have hB0 : 0 ≤ max 1 B := by positivity
  set c := 1 + 3 / 2 + (2 * m)⁻¹ * (2 * (1 + (max 1 B) ^ 2)) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨1 + c * K₁, by nlinarith, fun S hS g hg => ?_⟩
  have hρ := SFlow.inBox_ρ_pos hm hS
  have hθ := SFlow.inBox_θ_pos hm hS
  obtain ⟨-, e0, -⟩ := velEnt_facts hm hS hg
  have hw := h1 S hS g hg
  have hE := velEnt_eq hρ hθ hg
  have hEn := gas_energy (S := S) hθ
  have hdS : dens S.gas = S.ρ := SFlow.dens_gas hθ
  -- the differences of the density and of the energy
  have d1 := diff_le_wInt hρ hθ hg (φ := fun _ => 1) measurable_const zero_le_one one_ang
  have d2 := diff_le_wInt hρ hθ hg (φ := fun v => ‖v - S.u • e1‖ ^ 2) (by fun_prop) (by positivity) (centered_ang S.u)
  simp only [one_mul] at d1
  change |dens g - dens S.gas| ≤ _ at d1
  rw [hdS] at d1
  rw [hEn] at d2
  set e := velEnt g S.gas
  set w := wInt 2 (fun v => g v - S.gas v)
  set E := ∫ v, ‖v - S.u • e1‖ ^ 2 * g v
  have hw0 : 0 ≤ w := integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _)
  have hu : S.u ^ 2 ≤ (max 1 B) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (inBox_max hS).2.2.1 2
  have hθi : (2 * S.θ)⁻¹ ≤ (2 * m)⁻¹ := inv_anti₀ (by positivity) (by linarith [hS.2.2.2.1])
  have hid : entMass g - dens g * (-Real.log S.ρ + 3 / 2 * Real.log S.θ) =
      -e - (dens g - S.ρ) - 3 / 2 * (dens g - S.ρ) + (2 * S.θ)⁻¹ * (E - 3 * S.ρ * S.θ) := by
    unfold entMass
    have h2 : (2 * S.θ)⁻¹ * (3 * S.ρ * S.θ) = 3 / 2 * S.ρ := by field_simp
    rw [mul_sub (2 * S.θ)⁻¹, h2, hE]; ring
  rw [hid]
  have h3 : |(2 * S.θ)⁻¹ * (E - 3 * S.ρ * S.θ)| ≤ (2 * m)⁻¹ * (2 * (1 + (max 1 B) ^ 2)) * w := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * S.θ)⁻¹)]
    calc _ ≤ (2 * m)⁻¹ * (2 * (1 + S.u ^ 2) * w) := mul_le_mul hθi d2 (abs_nonneg _) (by positivity)
      _ ≤ (2 * m)⁻¹ * (2 * (1 + (max 1 B) ^ 2) * w) := by gcongr
      _ = _ := by ring
  have h4 : |-e - (dens g - S.ρ) - 3 / 2 * (dens g - S.ρ) + (2 * S.θ)⁻¹ * (E - 3 * S.ρ * S.θ)| ≤ e + c * w := by
    obtain ⟨a1, a2⟩ := abs_le.mp d1
    obtain ⟨b1, b2⟩ := abs_le.mp h3
    rw [abs_le, hc]
    constructor <;> nlinarith
  refine h4.trans ?_
  have hq := Real.sqrt_nonneg e
  have h5 := mul_le_mul_of_nonneg_left hw hc0
  nlinarith

/-- (6.7): `∫ h[g | M_g] dv = ρ (s - s_f)`, where `s` is the entropy `gasEnt g` of the state of `g`. -/
theorem velEnt_locMax_eq {g : Vec3 → ℝ} (hg : VelFin g) (hρ : 0 < dens g) :
    0 < tempV g ∧ velEnt g (locMax g) = dens g * gasEnt g - entMass g := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  obtain ⟨h1, h2⟩ := ec_relEnt hp (by linarith) h hρ
  refine ⟨h1, ?_⟩
  unfold velEnt entMass entC₀
  rw [h2]; ring

/-- (8.7), the second part: `∫ h[g | M_g] dv ≤ 𝖾`, because `M_g` is the Maxwellian that is the nearest one to `g`. -/
theorem velEnt_locMax_le {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) {g : Vec3 → ℝ} (hg : VelFin g) :
    velEnt g (locMax g) ≤ velEnt g S.gas := by
  have hρS := SFlow.inBox_ρ_pos hm hS
  have hθS := SFlow.inBox_θ_pos hm hS
  have hd0 : 0 ≤ dens g := integral_nonneg hg.nonneg
  rcases eq_or_lt_of_le hd0 with h0 | hρ
  · -- vacuum
    obtain ⟨p, hp, W, hW, h⟩ := hg.adm
    have hz := ec_ae_zero hp (by linarith) h h0.symm
    have h1 : velEnt g (locMax g) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with v hv
      have h2 : locMax g v = 0 := by unfold locMax maxwellian; rw [← h0]; ring
      rw [hv, h2]; simp [relDensity]
    rw [h1]; exact (velEnt_facts hm hS hg).2.1
  · obtain ⟨hθ, h1⟩ := velEnt_locMax_eq hg hρ
    rw [h1, velEnt_eq hρS hθS hg, energy_split hg hρ]
    unfold entMass gasEnt
    set ρ := dens g
    set θ := tempV g
    have l1 := Real.log_le_sub_one_of_pos (div_pos hρS hρ)
    have l2 := Real.log_le_sub_one_of_pos (div_pos hθ hθS)
    rw [Real.log_div hρS.ne' hρ.ne'] at l1
    rw [Real.log_div hθ.ne' hθS.ne'] at l2
    have h2 : 0 ≤ (2 * S.θ)⁻¹ * (ρ * ‖meanV g - S.u • e1‖ ^ 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_left l1 hρ.le
    have h4 := mul_le_mul_of_nonneg_left l2 hρ.le
    have h5 : ρ * (S.ρ / ρ - 1) = S.ρ - ρ := by field_simp
    have h6 : (2 * S.θ)⁻¹ * (3 * ρ * θ) = 3 / 2 * (ρ * (θ / S.θ - 1)) + 3 / 2 * ρ := by field_simp; ring
    rw [h5] at h3
    rw [mul_add (2 * S.θ)⁻¹, h6]
    linarith

/-- A gas that is near the reference: density, mean velocity, temperature, and the radius and the center of the bulk. -/
theorem near_params {m B : ℝ} (hm : 0 < m) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g → velEnt g S.gas < κ₀ →
      (K⁻¹ ≤ dens g ∧ dens g ≤ K) ∧ (K⁻¹ ≤ bulkRadius g ∧ bulkRadius g ≤ K) ∧ ‖bulkCenter g‖ ≤ K ∧
      (K⁻¹ ≤ tempV g ∧ tempV g ≤ K) ∧
      |dens g - S.ρ| + ‖meanV g - S.u • e1‖ + |tempV g - S.θ| ≤ K * Real.sqrt (velEnt g S.gas) := by
  obtain ⟨B', hB'⟩ : ∃ B', B' = max 1 B := ⟨_, rfl⟩
  have hB1 : 1 ≤ B' := by rw [hB']; exact le_max_left _ _
  have hB0 : 0 < B' := by linarith
  obtain ⟨K₁, hK₁, h1⟩ := wInt_le (B := B) hm
  obtain ⟨A, hA, hAb⟩ := SFlow.box_gas_le (m := m) (B := B') hm hB1 0 le_rfl
  have hK0 : 0 < K₁ := by linarith
  set δ := min 1 (m / 16) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδm : δ ≤ m / 16 := min_le_right _ _
  set κ₀ := min (1 / 2) ((δ / (2 * K₁)) ^ 2) with hκ
  have hκ0 : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  -- the constants
  set E₀ := 3 * B' ^ 2 + 2 * (1 + B' ^ 2) with hE₀
  have hE0 : 0 < E₀ := by positivity
  set r₀ := Real.sqrt (8 * E₀ / m) with hr₀
  have hr0 : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr0s : r₀ ^ 2 = 8 * E₀ / m := Real.sq_sqrt (by positivity)
  set V₁ := (volume (Metric.ball (0 : Vec3) 1)).toReal with hV₁
  have hV1 : 0 < V₁ := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set r₁ := min 1 (m / (4 * (A * V₁))) with hr₁
  have hr1 : 0 < r₁ := lt_min one_pos (by positivity)
  set K₂ := 2 * (1 + B') / m with hK₂
  set K₃ := (2 * (1 + B' ^ 2) + 3 * B' + 2 * B' * K₂ ^ 2) / m with hK₃
  have hK20 : 0 ≤ K₂ := by positivity
  have hK30 : 0 ≤ K₃ := by positivity
  set θ₁ := m / 2 with hθ₁
  -- how small the entropy has to be for the temperature
  set κ₁ := min κ₀ ((m / (2 * (K₃ + 1) * (2 * K₁))) ^ 2) with hκ₁
  have hκ1 : 0 < κ₁ := lt_min hκ0 (by positivity)
  set K := 1 + 2 / m + 2 * B' + r₀ + r₁⁻¹ + (2 * r₀ + B') + (B' + m) + (1 + K₂ + K₃) * (2 * K₁) with hK
  have hr1i : 0 < r₁⁻¹ := inv_pos.mpr hr1
  have h2m : 0 < 2 / m := by positivity
  have hKp : 0 < (1 + K₂ + K₃) * (2 * K₁) := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hKpos : 0 < K := by linarith
  have hKi : ∀ a : ℝ, 0 < a → a⁻¹ ≤ K → K⁻¹ ≤ a := fun a ha h => (inv_le_comm₀ ha hKpos).mp h
  refine ⟨κ₁, ⟨hκ1, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)⟩, K, hK1, fun S hS g hg he => ?_⟩
  have hS' : S.InBox m B' := by rw [hB']; exact inBox_max hS
  have hρS := SFlow.inBox_ρ_pos hm hS
  have hθS := SFlow.inBox_θ_pos hm hS
  obtain ⟨-, e0, -⟩ := velEnt_facts hm hS hg
  have hw := h1 S hS g hg
  have d1 := diff_le_wInt hρS hθS hg (φ := fun _ => 1) measurable_const zero_le_one one_ang
  have d2 := diff_le_wInt hρS hθS hg (φ := fun v => ‖v - S.u • e1‖ ^ 2) (by fun_prop) (by positivity) (centered_ang S.u)
  simp only [one_mul] at d1
  change |dens g - dens S.gas| ≤ _ at d1
  rw [SFlow.dens_gas hθS] at d1
  rw [gas_energy hθS] at d2
  set e := velEnt g S.gas
  set w := wInt 2 (fun v => g v - S.gas v) with hwd
  set E := ∫ v, ‖v - S.u • e1‖ ^ 2 * g v with hE
  have hw0 : 0 ≤ w := integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _)
  -- the size of `w`
  set q := Real.sqrt e with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg e
  have he1 : e < κ₀ := he.trans_le (min_le_left _ _)
  have hq1 : q ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by
    have := he1.trans_le (min_le_left _ _ : κ₀ ≤ 1 / 2); linarith⟩
  have hqq : q ^ 2 = e := Real.sq_sqrt e0
  have heq' : e ≤ q := by rw [← hqq]; exact mac_sq_le hq0 hq1
  have hwq : w ≤ 2 * K₁ * q := hw.trans (mac_two hK0.le heq')
  have hqs : ∀ a : ℝ, 0 ≤ a → e < a ^ 2 → q ≤ a := fun a ha h =>
    Real.sqrt_le_iff.mpr ⟨ha, h.le⟩
  have hwδ : w ≤ δ := by
    have h2 := hqs (δ / (2 * K₁)) (by positivity) (he1.trans_le (min_le_right _ _))
    calc w ≤ 2 * K₁ * q := hwq
      _ ≤ 2 * K₁ * (δ / (2 * K₁)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ := by field_simp
  have hwm : w ≤ m / 16 := hwδ.trans hδm
  have hw1 : w ≤ 1 := hwδ.trans hδ1
  obtain ⟨a1, a2⟩ := abs_le.mp d1
  have hρl : m / 2 ≤ dens g := by linarith [hS.1]
  have hρ0 : 0 < dens g := by linarith
  have hρu : dens g ≤ 2 * B' := by linarith [hS'.2.1]
  have hu : S.u ^ 2 ≤ B' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS'.2.2.1 2
  have hu1 : ‖S.u • e1‖ ≤ B' := by
    rw [norm_smul, EntAux.e1_norm, mul_one, Real.norm_eq_abs]; exact hS'.2.2.1
  have d2' : |E - 3 * S.ρ * S.θ| ≤ 2 * (1 + B' ^ 2) * w := d2.trans (by gcongr)
  obtain ⟨b1, b2⟩ := abs_le.mp d2'
  -- the mean velocity
  have hmv : ‖meanV g - S.u • e1‖ ≤ K₂ * w := by
    obtain ⟨p, hp, W, hW, h⟩ := hg.adm
    obtain ⟨p', hp', W', hW', h'⟩ := (velFin_gas hρS hθS).adm
    have i1 : Integrable g := (ec_moments hp (by linarith) h).1
    have i1' : Integrable S.gas := (ec_moments hp' (by linarith) h').1
    have i2 := EntAux.smul_int hp (by linarith) h
    have i2' := EntAux.smul_int hp' (by linarith) h'
    have h2 : dens g • (meanV g - S.u • e1) = ∫ v, (g v - S.gas v) • (v - S.u • e1) := by
      have e1' : (fun v => (g v - S.gas v) • (v - S.u • e1)) =
          fun v => (g v • v - g v • (S.u • e1)) - (S.gas v • v - S.gas v • (S.u • e1)) := by
        funext v; rw [sub_smul, smul_sub, smul_sub]
      have j1 : Integrable fun v => g v • v - g v • (S.u • e1) := i2.sub (i1.smul_const _)
      have j2 : Integrable fun v => S.gas v • v - S.gas v • (S.u • e1) := i2'.sub (i1'.smul_const _)
      rw [e1', integral_sub j1 j2, integral_sub i2 (i1.smul_const _), integral_sub i2' (i1'.smul_const _),
        integral_smul_const, integral_smul_const]
      have h3 : ∫ v, S.gas v • v = S.ρ • (S.u • e1) := integral_maxwellian_smul hθS _
      have h4 : ∫ v, S.gas v = S.ρ := integral_maxwellian hθS _
      rw [h3, h4, sub_self, sub_zero, smul_sub]
      unfold meanV
      rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
      rfl
    have h5 : ‖∫ v, (g v - S.gas v) • (v - S.u • e1)‖ ≤ (1 + B') * w := by
      rw [hwd, wInt_two, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((ang_sq_diff_int hρS hθS hg).const_mul _) (Eventually.of_forall fun v => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have h6 : ‖v - S.u • e1‖ ≤ (1 + B') * ang v ^ 2 := mac_norm_le hB0.le hS'.2.2.1 v
      calc |g v - S.gas v| * ‖v - S.u • e1‖ ≤ |g v - S.gas v| * ((1 + B') * ang v ^ 2) :=
            mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
        _ = _ := by ring
    rw [← h2, norm_smul, Real.norm_of_nonneg hρ0.le] at h5
    have h6 : m / 2 * ‖meanV g - S.u • e1‖ ≤ (1 + B') * w := (mul_le_mul_of_nonneg_right hρl (norm_nonneg _)).trans h5
    calc ‖meanV g - S.u • e1‖ = 2 / m * (m / 2 * ‖meanV g - S.u • e1‖) := by field_simp
      _ ≤ 2 / m * ((1 + B') * w) := mul_le_mul_of_nonneg_left h6 h2m.le
      _ = _ := by rw [hK₂]; ring
  -- the temperature
  have hsplit := energy_split hg hρ0 (S.u • e1)
  rw [← hE] at hsplit
  set N := ‖meanV g - S.u • e1‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hNsq : dens g * N ^ 2 ≤ 2 * B' * K₂ ^ 2 * w := by
    have h2 : N ^ 2 ≤ (K₂ * w) ^ 2 := pow_le_pow_left₀ hN0 hmv 2
    have h3 : (K₂ * w) ^ 2 ≤ K₂ ^ 2 * w := by
      have : w ^ 2 ≤ w := mac_sq_le hw0 hw1
      calc (K₂ * w) ^ 2 = K₂ ^ 2 * w ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    calc dens g * N ^ 2 ≤ 2 * B' * (K₂ ^ 2 * w) := mul_le_mul hρu (h2.trans h3) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hNsq0 : 0 ≤ dens g * N ^ 2 := by positivity
  have htemp : |tempV g - S.θ| ≤ K₃ * w := by
    have h2 : 3 * dens g * (tempV g - S.θ) = (E - 3 * S.ρ * S.θ) - dens g * N ^ 2 - 3 * S.θ * (dens g - S.ρ) := by
      rw [hsplit]; ring
    have h3 : |3 * dens g * (tempV g - S.θ)| ≤ (2 * (1 + B' ^ 2) + 3 * B' + 2 * B' * K₂ ^ 2) * w := by
      rw [h2]
      have h4 : |3 * S.θ * (dens g - S.ρ)| ≤ 3 * B' * w := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * S.θ)]
        exact mul_le_mul (by linarith [hS'.2.2.2.2]) d1 (abs_nonneg _) (by positivity)
      have h5 : (2 * (1 + B' ^ 2) + 3 * B' + 2 * B' * K₂ ^ 2) * w = 2 * (1 + B' ^ 2) * w + 2 * B' * K₂ ^ 2 * w + 3 * B' * w := by ring
      rw [h5]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add d2' ?_)) h4)
      rw [abs_of_nonneg hNsq0]; exact hNsq
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * dens g)] at h3
    have h5 : m * |tempV g - S.θ| ≤ 3 * dens g * |tempV g - S.θ| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    rw [hK₃, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have htw : K₃ * w ≤ m / 2 := by
    have h2 := hqs (m / (2 * (K₃ + 1) * (2 * K₁))) (by positivity) (he.trans_le (min_le_right _ _))
    calc K₃ * w ≤ (K₃ + 1) * (2 * K₁ * q) := mul_le_mul (by linarith) hwq hw0 (by linarith)
      _ ≤ (K₃ + 1) * (2 * K₁ * (m / (2 * (K₃ + 1) * (2 * K₁)))) := by gcongr
      _ = m / 2 := by field_simp
  obtain ⟨t1, t2⟩ := abs_le.mp htemp
  -- the radius of the bulk from above
  have hEle : E ≤ E₀ := by
    have h2 : S.ρ * S.θ ≤ B' ^ 2 := by
      rw [sq]; exact mul_le_mul hS'.2.1 hS'.2.2.2.2 hθS.le hB0.le
    have h3 : 2 * (1 + B' ^ 2) * w ≤ 2 * (1 + B' ^ 2) * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
    have h4 : 3 * S.ρ * S.θ = 3 * (S.ρ * S.θ) := by ring
    rw [hE₀]; linarith
  obtain ⟨p, hp, W, hW, hadm⟩ := hg.adm
  have ig : Integrable g := (ec_moments hp (by linarith) hadm).1
  have iE : Integrable fun v => ‖v - S.u • e1‖ ^ 2 * g v :=
    velFin_int hg (by fun_prop) (by positivity) (centered_ang S.u)
  have hfull : IsFull g (S.u • e1) r₀ := by
    unfold IsFull
    have hBm : MeasurableSet (Metric.closedBall (S.u • e1) r₀) := Metric.isClosed_closedBall.measurableSet
    have h2 := integral_add_compl hBm ig
    have h3 : r₀ ^ 2 * (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, g v) ≤ E := by
      rw [← integral_const_mul]
      calc (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, r₀ ^ 2 * g v) ≤
            ∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, ‖v - S.u • e1‖ ^ 2 * g v := by
              refine setIntegral_mono_on (ig.const_mul _).integrableOn iE.integrableOn hBm.compl fun v hv => ?_
              refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le ?_ 2) (hg.nonneg v)
              rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hv
              exact hv.le
        _ ≤ E := setIntegral_le_integral iE (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v))
    have h4 : (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, g v) ≤ m / 8 := by
      have h5 : r₀ ^ 2 * (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, g v) ≤ r₀ ^ 2 * (m / 8) := by
        refine h3.trans (hEle.trans (le_of_eq ?_))
        rw [hr0s]; field_simp
      exact le_of_mul_le_mul_left h5 (by positivity)
    have h6 : ∫ v, g v = dens g := rfl
    rw [h6] at h2
    linarith
  have hrb : bulkRadius g ≤ r₀ := bulkRadius_le hr0.le hfull
  have hrb0 : 0 < bulkRadius g := bulkRadius_pos hg.nonneg hρ0
  have hcent := isFull_bulkCenter hg.nonneg hρ0
  -- the radius of the bulk from below
  have hrl : r₁ ≤ bulkRadius g := by
    by_contra hlt
    push Not at hlt
    set r := bulkRadius g with hr
    have hBm : MeasurableSet (Metric.closedBall (bulkCenter g) r) := Metric.isClosed_closedBall.measurableSet
    have hvol : volume (Metric.closedBall (bulkCenter g) r) = ENNReal.ofReal (r ^ 3 * V₁) := by
      rw [Measure.addHaar_closedBall _ _ hrb0.le, hV₁, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      congr 3
      simp [Vec3]
    have iS : Integrable S.gas := by
      obtain ⟨p', hp', W', hW', h'⟩ := (velFin_gas hρS hθS).adm
      exact (ec_moments hp' (by linarith) h').1
    have h2 : (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) ≤ A * (r ^ 3 * V₁) := by
      calc (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) ≤ ∫ v in Metric.closedBall (bulkCenter g) r, A := by
            refine setIntegral_mono_on iS.integrableOn (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)) hBm fun v _ => ?_
            have := hAb S hS' v
            rwa [Real.rpow_zero, one_mul] at this
        _ = _ := by
            rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
    have h3 : (∫ v in Metric.closedBall (bulkCenter g) r, g v) ≤ (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) + w := by
      have h4 : (∫ v in Metric.closedBall (bulkCenter g) r, g v) - (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) =
          ∫ v in Metric.closedBall (bulkCenter g) r, (g v - S.gas v) := (integral_sub ig.integrableOn iS.integrableOn).symm
      have h5 : (∫ v in Metric.closedBall (bulkCenter g) r, (g v - S.gas v)) ≤ w := by
        rw [hwd, wInt_two]
        calc (∫ v in Metric.closedBall (bulkCenter g) r, (g v - S.gas v)) ≤
              ∫ v in Metric.closedBall (bulkCenter g) r, ang v ^ 2 * |g v - S.gas v| := by
                refine setIntegral_mono_on (ig.sub iS).integrableOn (ang_sq_diff_int hρS hθS hg).integrableOn hBm fun v _ => ?_
                calc g v - S.gas v ≤ |g v - S.gas v| := le_abs_self _
                  _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) (one_le_ang_sq v)
          _ ≤ _ := setIntegral_le_integral (ang_sq_diff_int hρS hθS hg)
              (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      linarith
    have h6 : 3 / 4 * dens g ≤ ∫ v in Metric.closedBall (bulkCenter g) r, g v := hcent
    have h7 : r ^ 3 ≤ r := by
      have hr1' : r ≤ 1 := hlt.le.trans (min_le_left _ _)
      exact pow_le_of_le_one hrb0.le hr1' three_ne_zero
    have h8 : A * (r ^ 3 * V₁) < m / 4 := by
      have h9 : r < m / (4 * (A * V₁)) := hlt.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h9
      have h10 : A * (r ^ 3 * V₁) ≤ A * V₁ * r := by
        calc A * (r ^ 3 * V₁) = A * V₁ * r ^ 3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
      linarith
    linarith
  -- the center of the bulk
  have hcen : ‖bulkCenter g‖ ≤ 2 * r₀ + B' := by
    have hBm : MeasurableSet (Metric.closedBall (bulkCenter g) (bulkRadius g)) := Metric.isClosed_closedBall.measurableSet
    have hBm' : MeasurableSet (Metric.closedBall (S.u • e1) r₀) := Metric.isClosed_closedBall.measurableSet
    by_cases hdis : Disjoint (Metric.closedBall (bulkCenter g) (bulkRadius g)) (Metric.closedBall (S.u • e1) r₀)
    · exfalso
      have h2 := setIntegral_union hdis hBm' ig.integrableOn ig.integrableOn
      have h3 := setIntegral_le_integral (s := Metric.closedBall (bulkCenter g) (bulkRadius g) ∪ Metric.closedBall (S.u • e1) r₀)
        ig (Eventually.of_forall hg.nonneg)
      have h4 : 3 / 4 * dens g ≤ ∫ v in Metric.closedBall (bulkCenter g) (bulkRadius g), g v := hcent
      have h5 : 3 / 4 * dens g ≤ ∫ v in Metric.closedBall (S.u • e1) r₀, g v := hfull
      have h6 : ∫ v, g v = dens g := rfl
      rw [h2, h6] at h3
      linarith
    · rw [Set.not_disjoint_iff] at hdis
      obtain ⟨v, v1, v2⟩ := hdis
      rw [Metric.mem_closedBall, dist_eq_norm] at v1 v2
      have h2 : bulkCenter g = (v - S.u • e1) - (v - bulkCenter g) + S.u • e1 := by abel
      calc ‖bulkCenter g‖ = ‖(v - S.u • e1) - (v - bulkCenter g) + S.u • e1‖ := by rw [← h2]
        _ ≤ ‖v - S.u • e1‖ + ‖v - bulkCenter g‖ + ‖S.u • e1‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ _ := by linarith
  refine ⟨⟨hKi _ hρ0 ?_, ?_⟩, ⟨hKi _ hrb0 ?_, ?_⟩, ?_, ⟨hKi _ ?_ ?_, ?_⟩, ?_⟩
  · calc (dens g)⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ (by positivity) hρl
      _ = 2 / m := inv_div _ _
      _ ≤ K := by rw [hK]; linarith
  · rw [hK]; linarith
  · calc (bulkRadius g)⁻¹ ≤ r₁⁻¹ := inv_anti₀ hr1 hrl
      _ ≤ K := by rw [hK]; linarith
  · rw [hK]; linarith
  · rw [hK]; linarith
  · linarith [hS.2.2.2.1]
  · calc (tempV g)⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith [hS.2.2.2.1])
      _ = 2 / m := inv_div _ _
      _ ≤ K := by rw [hK]; linarith
  · rw [hK]; linarith [hS'.2.2.2.2]
  · calc |dens g - S.ρ| + N + |tempV g - S.θ| ≤ w + K₂ * w + K₃ * w := by linarith
      _ = (1 + K₂ + K₃) * w := by ring
      _ ≤ (1 + K₂ + K₃) * (2 * K₁ * q) := mul_le_mul_of_nonneg_left hwq (by linarith)
      _ = (1 + K₂ + K₃) * (2 * K₁) * q := by ring
      _ ≤ K * q := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hq0

/-- The first component of the mean velocity. -/
theorem meanV_zero {g : Vec3 → ℝ} (hg : VelFin g) : meanV g 0 = velU g := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  have i2 := EntAux.smul_int hp (by linarith) h
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm i2
  have h2 : (∫ v, g v • v) 0 = massFlux g := by
    have h3 : (∫ v, g v • v) 0 = ∫ v : Vec3, (g v • v) 0 := h1.symm
    rw [h3]
    unfold massFlux
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp [mul_comm]
  unfold meanV velU
  rw [PiLp.smul_apply, h2, smul_eq_mul, div_eq_inv_mul]

theorem velU_diff {g : Vec3 → ℝ} (hg : VelFin g) (u : ℝ) : |velU g - u| ≤ ‖meanV g - u • e1‖ := by
  have h1 := PiLp.norm_apply_le (meanV g - u • e1) 0
  have h2 : (meanV g - u • e1) 0 = velU g - u := by
    rw [PiLp.sub_apply, PiLp.smul_apply, meanV_zero hg, ec_e1_zero, smul_eq_mul, mul_one]
  rwa [h2, Real.norm_eq_abs] at h1

/-- The entropy relative to the own Maxwellian is not negative. -/
theorem velEnt_locMax_nonneg {g : Vec3 → ℝ} (hg : VelFin g) (hρ : 0 < dens g) : 0 ≤ velEnt g (locMax g) :=
  integral_nonneg fun v => relEntropy_integrand_nonneg (hg.nonneg v) (maxwellian_pos hρ (velEnt_locMax_eq hg hρ).1 _ _)

/-- The algebra for the pressure: `ρ θ - ρ̄ θ̄ - θ̄ ((2/3) ρ (s - s̄) + (5/3) (ρ - ρ̄))` is of the second order. -/
theorem pressure_second {ρ θ r t : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (hr : 0 < r) (ht : 0 < t) :
    |ρ * θ - r * t - t * (2 / 3 * (ρ * ((-Real.log ρ + 3 / 2 * Real.log θ) - (-Real.log r + 3 / 2 * Real.log t))) + 5 / 3 * (ρ - r))| ≤
      ρ * (θ - t) ^ 2 / θ + t * (ρ - r) ^ 2 / r := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hθ ht)
  have h2 := Real.log_le_sub_one_of_pos (div_pos ht hθ)
  have h3 := Real.log_le_sub_one_of_pos (div_pos hρ hr)
  have h4 := Real.log_le_sub_one_of_pos (div_pos hr hρ)
  rw [Real.log_div hθ.ne' ht.ne'] at h1
  rw [Real.log_div ht.ne' hθ.ne'] at h2
  rw [Real.log_div hρ.ne' hr.ne'] at h3
  rw [Real.log_div hr.ne' hρ.ne'] at h4
  set lθ := Real.log θ
  set lt := Real.log t
  set lρ := Real.log ρ
  set lr := Real.log r
  have e1 : ρ * θ - r * t - t * (2 / 3 * (ρ * ((-lρ + 3 / 2 * lθ) - (-lr + 3 / 2 * lt))) + 5 / 3 * (ρ - r)) =
      ρ * t * (θ / t - 1 - (lθ - lt)) + 2 / 3 * t * (ρ * (lρ - lr) - ρ + r) := by
    field_simp; ring
  rw [e1]
  have hρt : 0 < ρ * t := mul_pos hρ ht
  have a1 : 0 ≤ ρ * t * (θ / t - 1 - (lθ - lt)) := mul_nonneg hρt.le (by linarith)
  have a2 : ρ * t * (θ / t - 1 - (lθ - lt)) ≤ ρ * (θ - t) ^ 2 / θ := by
    calc ρ * t * (θ / t - 1 - (lθ - lt)) ≤ ρ * t * (θ / t - 1 + (t / θ - 1)) := mul_le_mul_of_nonneg_left (by linarith) hρt.le
      _ = _ := by field_simp; ring
  have a3 : 0 ≤ ρ * (lρ - lr) - ρ + r := by
    have h5 := mul_le_mul_of_nonneg_left h4 hρ.le
    have h6 : ρ * (r / ρ - 1) = r - ρ := by field_simp
    rw [h6] at h5; linarith
  have a4 : ρ * (lρ - lr) - ρ + r ≤ (ρ - r) ^ 2 / r := by
    have h5 := mul_le_mul_of_nonneg_left h3 hρ.le
    have h6 : ρ * (ρ / r - 1) - ρ + r = (ρ - r) ^ 2 / r := by field_simp; ring
    linarith
  have a5 : 2 / 3 * t * (ρ * (lρ - lr) - ρ + r) ≤ t * (ρ - r) ^ 2 / r := by
    calc 2 / 3 * t * (ρ * (lρ - lr) - ρ + r) ≤ t * (ρ * (lρ - lr) - ρ + r) := by nlinarith [mul_nonneg ht.le a3]
      _ ≤ t * ((ρ - r) ^ 2 / r) := mul_le_mul_of_nonneg_left a4 ht.le
      _ = _ := by ring
  have a6 : 0 ≤ 2 / 3 * t * (ρ * (lρ - lr) - ρ + r) := by positivity
  rw [abs_of_nonneg (by linarith)]
  linarith

/-! ### The macroscopic terms at one point -/

/-- Lemma 8.3 for all gases: `|𝖡| ≤ C ε (1 + 𝖾)`, however dense, thin, hot or cold the gas is. -/
theorem mixB_all {C : ℝ} (hC : 1 ≤ C) (C₀ : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε T : ℝ) (M : MixRef), IsMixRef C C₀ ε T M → ∀ t ∈ Icc 0 T, ∀ (x y' : ℝ) (g : Vec3 → ℝ), VelFin g →
      |mixB M t x y' g| ≤ K * ε * (1 + velEnt g (M.state t x y').gas) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = C * Real.exp C := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [Real.one_le_exp hC0.le]
  have hB0 : 0 < B := by linarith
  obtain ⟨K₁, hK₁, h1⟩ := moment_le (B := B) (inv_pos.mpr hB0)
  obtain ⟨K₂, hK₂, h2⟩ := entMass_le (B := B) (inv_pos.mpr hB0)
  have hK10 : 0 < K₁ := by linarith
  have hK20 : 0 < K₂ := by linarith
  set K := (K₁ + 2 * C * K₁ + C ^ 2 * K₁ + C) * C + B * C * (4 / 3 * K₂ + 5 / 3 * (K₁ + B)) + (K₁ + C * K₁) * (2 * C) with hK
  have hKC : 1 ≤ K := by
    have h3 : 1 ≤ C * C := by nlinarith
    have h4 : 0 ≤ (K₁ + 2 * C * K₁ + C ^ 2 * K₁) * C := by positivity
    have h5 : 0 ≤ B * C * (4 / 3 * K₂ + 5 / 3 * (K₁ + B)) := by positivity
    have h6 : 0 ≤ (K₁ + C * K₁) * (2 * C) := by positivity
    rw [hK]; nlinarith
  refine ⟨K, hKC, fun ε T M hM t ht x y' g hg => ?_⟩
  have hε := hM.ε_pos
  have hbox : (M.state t x y').InBox B⁻¹ B := by rw [hB]; exact hM.box ht x y'
  obtain ⟨p, hp, W, hW, hadm⟩ := hg.adm
  have e0 := (velEnt_facts (inv_pos.mpr hB0) hbox hg).2.1
  obtain ⟨-, m2, -⟩ := h1 _ hbox g hg
  have m3 := h2 _ hbox g hg
  have hent := hM.entropy ht y'
  change |entMass g - dens g * (-Real.log (M.ρ t y') + 3 / 2 * Real.log (M.θ t y'))| ≤ _ at m3
  rw [← hent] at m3
  set e := velEnt g (M.state t x y').gas
  rw [mixB_eq hp (by linarith) hadm]
  set J := ∫ v, ang v ^ 2 * g v with hJ
  have iJ := velFin_int hg (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  have hmom : ∀ φ : Vec3 → ℝ, Measurable φ → (∀ v, |φ v| ≤ ang v ^ 2) → |∫ v, φ v * g v| ≤ J := by
    intro φ hφ hb
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le iJ (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg v)]
    exact mul_le_mul_of_nonneg_right (hb v) (hg.nonneg v)
  have n1 : |massFlux g| ≤ J := hmom (fun v => v 0) (by fun_prop) (fun v => by have := abs_coord_ang v 0; rwa [one_mul] at this)
  have n2 : |∫ v : Vec3, v 0 ^ 2 * g v| ≤ J := hmom (fun v => v 0 ^ 2) (by fun_prop) (fun v => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ec_coord_le v 0) 2)
  have n3 : |dens g| ≤ J := by
    have h3 := hmom (fun _ => 1) measurable_const (fun v => by rw [abs_one]; exact one_le_ang_sq v)
    simp only [one_mul] at h3
    exact h3
  have hJ0 : 0 ≤ J := (abs_nonneg _).trans n3
  have hF : (-(∫ v, g v * Real.log (g v)) - entC₀ * dens g - dens g * M.s y') = entMass g - dens g * M.s y' := rfl
  rw [hF]
  have hq := Real.sqrt_nonneg e
  have hqq := Real.sq_sqrt e0
  have m4 : |entMass g - dens g * M.s y'| ≤ 2 * K₂ * (1 + e) := by
    refine m3.trans ?_
    have : Real.sqrt e ≤ 1 + e := by nlinarith [sq_nonneg (Real.sqrt e - 1)]
    nlinarith
  have hu := hM.box_u t ht x
  have hux : |M.ux t x| ≤ C * ε := by rw [hM.u_x t ht x]; exact hM.b_le t ht _
  have hb := hM.b_le t ht y'
  have hπ : |M.dp t (M.yE t x) - M.dp t y'| ≤ 2 * (C * ε) := by
    refine (abs_sub _ _).trans ?_
    linarith [hM.dp_le t ht (M.yE t x), hM.dp_le t ht y']
  have hpp : |M.p t y'| ≤ C := by rw [abs_of_pos (hM.p_pos ht y')]; exact (hM.box_p t ht y').2
  have hθ : |M.θ t y'| ≤ B := by rw [abs_of_pos (hM.θ_pos ht y')]; exact hbox.2.2.2.2
  have hρ : |M.ρ t y'| ≤ B := by rw [abs_of_pos (hM.ρ_pos ht y')]; exact hbox.2.1
  have hCε : 0 < C * ε := mul_pos hC0 hε
  -- the three terms
  have t1 : |-((∫ v : Vec3, v 0 ^ 2 * g v) - 2 * M.u t x * massFlux g + M.u t x ^ 2 * dens g - M.p t y') * M.ux t x| ≤
      (J + 2 * C * J + C ^ 2 * J + C) * (C * ε) := by
    rw [abs_mul, abs_neg]
    refine mul_le_mul ?_ hux (abs_nonneg _) (by positivity)
    have a1 : |2 * M.u t x * massFlux g| ≤ 2 * C * J := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
    have a2 : |M.u t x ^ 2 * dens g| ≤ C ^ 2 * J := by
      rw [abs_mul, abs_pow]; gcongr
    obtain ⟨_, _⟩ := abs_le.mp a1
    obtain ⟨_, _⟩ := abs_le.mp a2
    obtain ⟨_, _⟩ := abs_le.mp n2
    obtain ⟨_, _⟩ := abs_le.mp hpp
    rw [abs_le]; constructor <;> linarith
  have t2 : |M.θ t y' * M.b t y' * (2 / 3 * (entMass g - dens g * M.s y') + 5 / 3 * (dens g - M.ρ t y'))| ≤
      B * (C * ε) * (2 / 3 * (2 * K₂ * (1 + e)) + 5 / 3 * (J + B)) := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul hθ hb (abs_nonneg _) hB0.le) ?_ (abs_nonneg _) (by positivity)
    obtain ⟨_, _⟩ := abs_le.mp m4
    obtain ⟨_, _⟩ := abs_le.mp n3
    obtain ⟨_, _⟩ := abs_le.mp hρ
    rw [abs_le]; constructor <;> linarith
  have t3 : |(massFlux g - dens g * M.u t x) * (M.dp t (M.yE t x) - M.dp t y')| ≤ (J + C * J) * (2 * (C * ε)) := by
    rw [abs_mul]
    refine mul_le_mul ?_ hπ (abs_nonneg _) (by positivity)
    have a1 : |dens g * M.u t x| ≤ C * J := by rw [abs_mul, mul_comm]; exact mul_le_mul hu n3 (abs_nonneg _) hC0.le
    obtain ⟨_, _⟩ := abs_le.mp a1
    obtain ⟨_, _⟩ := abs_le.mp n1
    rw [abs_le]; constructor <;> linarith
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
  have hE1 : 1 ≤ 1 + e := by linarith
  have hJe : J ≤ K₁ * (1 + e) := m2
  calc (J + 2 * C * J + C ^ 2 * J + C) * (C * ε) + B * (C * ε) * (2 / 3 * (2 * K₂ * (1 + e)) + 5 / 3 * (J + B)) +
        (J + C * J) * (2 * (C * ε)) ≤
      (K₁ * (1 + e) + 2 * C * (K₁ * (1 + e)) + C ^ 2 * (K₁ * (1 + e)) + C * (1 + e)) * (C * ε) +
        B * (C * ε) * (2 / 3 * (2 * K₂ * (1 + e)) + 5 / 3 * (K₁ * (1 + e) + B * (1 + e))) +
        (K₁ * (1 + e) + C * (K₁ * (1 + e))) * (2 * (C * ε)) := by
          gcongr
          · exact le_mul_of_one_le_right hC0.le hE1
          · exact le_mul_of_one_le_right hB0.le hE1
    _ = K * ε * (1 + e) := by rw [hK]; ring

/-- Outside of the set `S` the macroscopic terms are zero, for every gas. -/
theorem mixB_not_near {C C₀ ε T : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) {x y' : ℝ}
    (hS : ¬ MixNear C₀ ε x y') (g : Vec3 → ℝ) : mixB M t x y' g = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hM.not_near ht hS
  unfold mixB
  rw [h1, h2, h3, h4]; ring

/-- (8.9) in the form in which Section 13.3 uses it: near the reference all linear terms cancel except the stress `σ`,
`𝖡 ≤ -∂_xu^E σ + C ε (𝖾 + 𝗓²)`. Since `|∂_xu^E| ≤ C ε`, this contains (8.9). -/
theorem mixB_stress {C : ℝ} (hC : 1 ≤ C) (C₀ : ℝ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∀ (ε T : ℝ) (M : MixRef), IsMixRef C C₀ ε T M → ∀ t ∈ Icc 0 T,
      ∀ (x y' : ℝ) (g : Vec3 → ℝ), VelFin g → velEnt g (M.state t x y').gas < κ₀ →
        mixB M t x y' g ≤ -(M.ux t x * stress g) +
          K * ε * (velEnt g (M.state t x y').gas + M.z ε t x y' ^ 2) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = C * Real.exp C := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [Real.one_le_exp hC0.le]
  have hB0 : 0 < B := by linarith
  obtain ⟨κ₀, hκ₀, K₃, hK₃, h1⟩ := near_params (B := B) (inv_pos.mpr hB0)
  obtain ⟨K₂, hK₂, h2⟩ := entMass_le (B := B) (inv_pos.mpr hB0)
  have hK30 : 0 < K₃ := by linarith
  have hK20 : 0 < K₂ := by linarith
  set K₄ := 4 / 3 * K₂ + 5 / 3 * K₃ with hK₄
  have hK40 : 0 < K₄ := by positivity
  set K₅ := K₃ * K₃ * K₃ ^ 2 + B * B * K₃ ^ 2 + 2 / 3 * B with hK₅
  have hK50 : 0 < K₅ := by positivity
  set K := 1 + C * K₅ + 2 * B * C * K₄ + K₃ * K₃ ^ 2 * C + 2 * K₃ * K₃ * C with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ C * K₅ + 2 * B * C * K₄ + K₃ * K₃ ^ 2 * C + 2 * K₃ * K₃ * C := by positivity
    rw [hK]; linarith
  refine ⟨κ₀, hκ₀, K, hK1, fun ε T M hM t ht x y' g hg he => ?_⟩
  have hε := hM.ε_pos
  have hbox : (M.state t x y').InBox B⁻¹ B := by rw [hB]; exact hM.box ht x y'
  have e0 := (velEnt_facts (inv_pos.mpr hB0) hbox hg).2.1
  obtain ⟨⟨r1, r2⟩, -, -, ⟨th1, th2⟩, hdiff⟩ := h1 _ hbox g hg he
  have hloc := velEnt_locMax_le (inv_pos.mpr hB0) hbox hg
  have m3 := h2 _ hbox g hg
  have hent := hM.entropy ht y'
  change |entMass g - dens g * (-Real.log (M.ρ t y') + 3 / 2 * Real.log (M.θ t y'))| ≤ _ at m3
  rw [← hent] at m3
  have hρ0 : 0 < dens g := (inv_pos.mpr hK30).trans_le r1
  obtain ⟨hθ0, hloce⟩ := velEnt_locMax_eq hg hρ0
  have hloc0 := velEnt_locMax_nonneg hg hρ0
  change |dens g - M.ρ t y'| + ‖meanV g - M.u t x • e1‖ + |tempV g - M.θ t y'| ≤ _ at hdiff
  set e := velEnt g (M.state t x y').gas
  set q := Real.sqrt e with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg e
  have hqq : q ^ 2 = e := Real.sq_sqrt e0
  have hq1 : q ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact he.le.trans hκ₀.2.le⟩
  have heq : e ≤ q := by rw [← hqq]; exact mac_sq_le hq0 hq1
  have hvu := velU_diff hg (M.u t x)
  have a0 := norm_nonneg (meanV g - M.u t x • e1)
  have a1 := abs_nonneg (dens g - M.ρ t y')
  have a2 := abs_nonneg (tempV g - M.θ t y')
  have d1 : |dens g - M.ρ t y'| ≤ K₃ * q := by linarith
  have d2 : |velU g - M.u t x| ≤ K₃ * q := by linarith
  have d3 : |tempV g - M.θ t y'| ≤ K₃ * q := by linarith
  obtain ⟨z1, z2⟩ := hM.diff_le ht x y'
  have hz0 : 0 ≤ M.z ε t x y' := MixRef.z_nonneg hε.le _ _ _
  set z := M.z ε t x y'
  have hux : |M.ux t x| ≤ C * ε := by rw [hM.u_x t ht x]; exact hM.b_le t ht _
  have hθp := hM.θ_pos ht y'
  have hρp := hM.ρ_pos ht y'
  have hθB : M.θ t y' ≤ B := hbox.2.2.2.2
  have hρB : B⁻¹ ≤ M.ρ t y' := hbox.1
  -- the terms of the first order
  set X := 2 / 3 * (entMass g - dens g * M.s y') + 5 / 3 * (dens g - M.ρ t y') with hX
  have hXb : |X| ≤ K₄ * q := by
    have b1 : |entMass g - dens g * M.s y'| ≤ 2 * K₂ * q := m3.trans (mac_two hK20.le heq)
    obtain ⟨_, _⟩ := abs_le.mp b1
    obtain ⟨_, _⟩ := abs_le.mp d1
    rw [abs_le, hX, hK₄]; constructor <;> linarith
  -- the pressure
  set Y := dens g * tempV g - M.p t y' - M.θ t y' * X with hY
  have hYb : |Y| ≤ K₅ * e := by
    have b1 := pressure_second hρ0 hθ0 hρp hθp
    rw [← hent] at b1
    have b2 : Y = (dens g * tempV g - M.ρ t y' * M.θ t y' - M.θ t y' * (2 / 3 * (dens g * ((-Real.log (dens g) +
        3 / 2 * Real.log (tempV g)) - M.s y')) + 5 / 3 * (dens g - M.ρ t y'))) + 2 / 3 * M.θ t y' * velEnt g (locMax g) := by
      rw [hY, hX, hloce, ← hM.pres ht y']
      unfold gasEnt; ring
    have b3 : dens g * (tempV g - M.θ t y') ^ 2 / tempV g ≤ K₃ * K₃ * K₃ ^ 2 * e := by
      have c1 : (tempV g - M.θ t y') ^ 2 ≤ K₃ ^ 2 * e := by
        rw [← sq_abs, ← hqq]
        calc _ ≤ (K₃ * q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) d3 2
          _ = _ := by ring
      have c2 : (tempV g)⁻¹ ≤ K₃ := inv_le_of_inv_le₀ hK30 th1
      calc dens g * (tempV g - M.θ t y') ^ 2 / tempV g = dens g * (tempV g)⁻¹ * (tempV g - M.θ t y') ^ 2 := by ring
        _ ≤ K₃ * K₃ * (K₃ ^ 2 * e) := by gcongr
        _ = _ := by ring
    have b4 : M.θ t y' * (dens g - M.ρ t y') ^ 2 / M.ρ t y' ≤ B * B * K₃ ^ 2 * e := by
      have c1 : (dens g - M.ρ t y') ^ 2 ≤ K₃ ^ 2 * e := by
        rw [← sq_abs, ← hqq]
        calc _ ≤ (K₃ * q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) d1 2
          _ = _ := by ring
      have c2 : (M.ρ t y')⁻¹ ≤ B := inv_le_of_inv_le₀ hB0 hρB
      calc M.θ t y' * (dens g - M.ρ t y') ^ 2 / M.ρ t y' = M.θ t y' * (M.ρ t y')⁻¹ * (dens g - M.ρ t y') ^ 2 := by ring
        _ ≤ B * B * (K₃ ^ 2 * e) := by gcongr
        _ = _ := by ring
    have b5 : |2 / 3 * M.θ t y' * velEnt g (locMax g)| ≤ 2 / 3 * B * e := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    rw [b2]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (K₃ * K₃ * K₃ ^ 2 * e + B * B * K₃ ^ 2 * e) + 2 / 3 * B * e := add_le_add (b1.trans (add_le_add b3 b4)) b5
      _ = _ := by rw [hK₅]; ring
  -- all together
  have hid : mixB M t x y' g = -(M.ux t x * stress g) + (-(M.ux t x * Y) - M.θ t y' * (M.ux t x - M.b t y') * X -
      dens g * (velU g - M.u t x) ^ 2 * M.ux t x + dens g * (velU g - M.u t x) * (M.dp t (M.yE t x) - M.dp t y')) := by
    have b1 : momP g = stress g + dens g * tempV g := by unfold momP stress; ring
    unfold mixB
    rw [b1, hY, hX]; ring
  rw [hid]
  refine add_le_add le_rfl ?_
  have hCε : 0 < C * ε := mul_pos hC0 hε
  have s1 : |M.ux t x * Y| ≤ C * ε * (K₅ * e) := by
    rw [abs_mul]; exact mul_le_mul hux hYb (abs_nonneg _) hCε.le
  have s2 : |M.θ t y' * (M.ux t x - M.b t y') * X| ≤ B * (2 * C * ε * z) * (K₄ * q) := by
    rw [abs_mul, abs_mul, abs_of_pos hθp]
    exact mul_le_mul (mul_le_mul hθB z1 (abs_nonneg _) hB0.le) hXb (abs_nonneg _) (by positivity)
  have s3 : |dens g * (velU g - M.u t x) ^ 2 * M.ux t x| ≤ K₃ * (K₃ ^ 2 * e) * (C * ε) := by
    rw [abs_mul, abs_mul, abs_of_pos hρ0, abs_of_nonneg (sq_nonneg _)]
    have c1 : (velU g - M.u t x) ^ 2 ≤ K₃ ^ 2 * e := by
      rw [← sq_abs, ← hqq]
      calc _ ≤ (K₃ * q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) d2 2
        _ = _ := by ring
    exact mul_le_mul (mul_le_mul r2 c1 (sq_nonneg _) hK30.le) hux (abs_nonneg _) (by positivity)
  have s4 : |dens g * (velU g - M.u t x) * (M.dp t (M.yE t x) - M.dp t y')| ≤ K₃ * (K₃ * q) * (2 * C * ε * z) := by
    rw [abs_mul, abs_mul, abs_of_pos hρ0]
    exact mul_le_mul (mul_le_mul r2 d2 (abs_nonneg _) hK30.le) z2 (abs_nonneg _) (by positivity)
  have hzq : z * q ≤ e + z ^ 2 := by rw [← hqq]; exact mac_mul_le z q
  obtain ⟨u1, _⟩ := abs_le.mp s1
  obtain ⟨u2, _⟩ := abs_le.mp s2
  obtain ⟨u3, _⟩ := abs_le.mp s3
  obtain ⟨_, u4⟩ := abs_le.mp s4
  refine le_trans ?_ (mac_sum hC0.le hB0.le hK30.le hK40.le hK50.le hε.le e0 hzq)
  linarith

/-- The bound for the stress of a gas near a reference by the entropy production and by the entropy: for every `δ` and small `ε`
`ε |σ| ≤ δ 𝔇 + C ε 𝖾 + C(δ) ε²`. The constant at `ε 𝖾` does not depend on `δ`. -/
theorem stress_le (H : CitedInputs) {m B : ℝ} (hm : 0 < m) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ Kδ ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g → velEnt g S.gas < κ₀ →
        ENNReal.ofReal (ε * |stress g|) ≤ ENNReal.ofReal δ * entProd g +
          ENNReal.ofReal (K * ε * velEnt g S.gas + Kδ * ε ^ 2) := by
  obtain ⟨κ₀, hκ₀, Kp, hKp, h1⟩ := near_params (B := B) hm
  set Kq := max 1 B + Kp with hKq
  have hB1 : 1 ≤ max 1 B := le_max_left _ _
  have hKpq : Kp ≤ Kq := by linarith
  have hKq1 : 1 ≤ Kq := by linarith
  have hKp0 : 0 < Kp := by linarith
  have hKq0 : 0 < Kq := by linarith
  obtain ⟨K₆, hK₆, κ, hκ, R₂, hR₂, h2⟩ := stress_split (B := B) hm hKq1
  obtain ⟨η₀, hη₀, hη1, hη2, ⟨R₀, hR₀, C, hC, h3⟩, -⟩ := near_equilibrium H
  obtain ⟨CN, hCN, h4⟩ := h3 40
  obtain ⟨Ke, hKe, h5⟩ := exp_sq_le hκ
  have hK60 : 0 < K₆ := by linarith
  set Ks := 3 * Kq * Kq with hKs
  have hKs0 : 0 < Ks := by positivity
  refine ⟨κ₀, hκ₀, K₆, hK₆, fun δ hδ => ?_⟩
  have hδ0 := hδ.1
  set δ' := δ / Kq ^ 3 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  set Rm := max R₀ R₂ with hRm
  have hRm1 : 1 ≤ Rm := hR₂.trans (le_max_right _ _)
  have hRm0 : 0 < Rm := by linarith
  set ε₁ := min (Rm ^ (-40 : ℝ)) ((δ' / Ks) ^ (5 / 3 : ℝ)) with hε₁
  have hε10 : 0 < ε₁ := lt_min (by positivity) (by positivity)
  set K₇ := (K₆ * C) ^ 2 / (4 * δ') with hK₇
  have hK70 : 0 ≤ K₇ := by positivity
  set Kδ := 1 + Ks / ε₁ ^ 2 + K₇ + K₆ * (CN + Ke) with hKδ
  have k1 : 0 ≤ Ks / ε₁ ^ 2 := by positivity
  have k2 : 0 ≤ K₆ * (CN + Ke) := by positivity
  refine ⟨Kδ, by linarith, fun ε hε S hS g hg he => ?_⟩
  have hε0 := hε.1
  obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5, ⟨r6, r7⟩, r8⟩ := h1 S hS g hg he
  have e0 := (velEnt_facts hm hS hg).2.1
  have hq1 : Real.sqrt (velEnt g S.gas) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact he.le.trans hκ₀.2.le⟩
  have hinv : Kq⁻¹ ≤ Kp⁻¹ := inv_anti₀ hKp0 hKpq
  have hρ : 0 < dens g := (inv_pos.mpr hKp0).trans_le r1
  have hrb : 0 < bulkRadius g := (inv_pos.mpr hKp0).trans_le r3
  have hmean : ‖meanV g‖ ≤ Kq := by
    have a1 := abs_nonneg (dens g - S.ρ)
    have a2 := abs_nonneg (tempV g - S.θ)
    have a3 : Kp * Real.sqrt (velEnt g S.gas) ≤ Kp := mul_le_of_le_one_right hKp0.le hq1
    have a4 : ‖S.u • e1‖ ≤ max 1 B := by
      rw [norm_smul, EntAux.e1_norm, mul_one, Real.norm_eq_abs]; exact (inBox_max hS).2.2.1
    calc ‖meanV g‖ = ‖(meanV g - S.u • e1) + S.u • e1‖ := by rw [sub_add_cancel]
      _ ≤ ‖meanV g - S.u • e1‖ + ‖S.u • e1‖ := norm_add_le _ _
      _ ≤ Kq := by rw [hKq]; linarith
  -- the stress is bounded
  have hsb : |stress g| ≤ Ks := by
    have a1 := stress_shift hg hρ (meanV g)
    have a2 : stressZ (meanV g) (meanV g) = 0 := by unfold stressZ; simp
    rw [a2, mul_zero, add_zero] at a1
    have a3 := energy_split hg hρ (meanV g)
    rw [sub_self, norm_zero] at a3
    have i1 := velFin_int hg (φ := fun v => ‖v - meanV g‖ ^ 2) (C := 2 * (1 + ‖meanV g‖ ^ 2)) (by fun_prop) (by positivity)
      (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; exact shift_sq_le _ v)
    rw [← a1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i1 (Eventually.of_forall fun v => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg v)]
      exact mul_le_mul_of_nonneg_right (stressZ_le _ v) (hg.nonneg v)
    · rw [a3]
      have hθ0 : 0 < tempV g := (inv_pos.mpr hKp0).trans_le r6
      have a4 : dens g * tempV g ≤ Kq * Kq := mul_le_mul (r2.trans hKpq) (r7.trans hKpq) hθ0.le hKq0.le
      have a5 : 3 * dens g * tempV g + dens g * 0 ^ 2 = 3 * (dens g * tempV g) := by ring
      rw [a5, hKs]; linarith
  set e := velEnt g S.gas
  have hKe0 : 0 ≤ K₆ * ε * e := by positivity
  rcases lt_or_ge ε₁ ε with hεc | hεc
  · -- `ε` is not small
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
    have a1 : ε * |stress g| ≤ Ks := by
      calc ε * |stress g| ≤ 1 * Ks := mul_le_mul hε.2 hsb (abs_nonneg _) zero_le_one
        _ = Ks := one_mul _
    have a2 : Ks ≤ Ks / ε₁ ^ 2 * ε ^ 2 := by
      have a3 : ε₁ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hε10.le hεc.le 2
      calc Ks = Ks / ε₁ ^ 2 * ε₁ ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left a3 k1
    have a4 : Ks / ε₁ ^ 2 * ε ^ 2 ≤ Kδ * ε ^ 2 := mul_le_mul_of_nonneg_right (by rw [hKδ]; linarith) (sq_nonneg _)
    linarith
  -- the radius `R = ε^{-1/40}`
  set R := ε ^ (-(1 / 40) : ℝ) with hR
  have hR40 : R ^ 40 = ε⁻¹ := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le, ← Real.rpow_neg_one]; norm_num
  have hRR : Rm ≤ R := by
    have a1 : ε ≤ Rm ^ (-40 : ℝ) := hεc.trans (min_le_left _ _)
    calc Rm = (Rm ^ (-40 : ℝ)) ^ (-(1 / 40) : ℝ) := by rw [← Real.rpow_mul hRm0.le]; norm_num
      _ ≤ R := Real.rpow_le_rpow_of_nonpos hε0 a1 (by norm_num)
  have hR1 : 1 ≤ R := hRm1.trans hRR
  have hR0 : 0 < R := by linarith
  have hnorm := isNormal_bulkScale hg hρ
  have hprod := entProd_bulkScale hg hρ
  have hρr : Kq⁻¹ ^ 3 ≤ dens g ^ 2 * bulkRadius g := by
    have a1 : 0 < Kq⁻¹ := inv_pos.mpr hKq0
    calc Kq⁻¹ ^ 3 = Kq⁻¹ ^ 2 * Kq⁻¹ := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ a1.le (hinv.trans r1) 2) (hinv.trans r3) a1.le (sq_nonneg _)
  have hδρ : δ' ≤ δ * (dens g ^ 2 * bulkRadius g) := by
    calc δ' = δ * Kq⁻¹ ^ 3 := by rw [hδ', inv_pow]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hρr hδ0.le
  rcases le_or_gt (entProd (bulkScale g)) (ENNReal.ofReal (R ^ 16)⁻¹) with hD | hD
  · -- little entropy production
    obtain ⟨a, U, θ, n1, n2, -, n4⟩ := h4 R ((le_max_left _ _).trans hRR) (bulkScale g) hnorm hD
    have hst := h2 S hS g hg (hinv.trans r1) (r2.trans hKpq) (hinv.trans r3) (r4.trans hKpq) (r5.trans hKpq) hmean R
      ((le_max_right _ _).trans hRR) a U θ (n1.trans hη1) (n1.trans hη2) n2
    have hlin := n4.linear
    have hexp := h5 R hR1
    rw [hR40, inv_inv] at hexp hlin
    have hDt : entProd (bulkScale g) ≠ ⊤ := (hD.trans_lt ENNReal.ofReal_lt_top).ne
    set d := (entProd (bulkScale g)).toReal with hd
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hDd : entProd (bulkScale g) = ENNReal.ofReal d := (ENNReal.ofReal_toReal hDt).symm
    set I := ∫ w in Metric.closedBall (0 : Vec3) R, stressZ U w * bulkScale g w with hI
    have hIb : |I| ≤ C * Real.sqrt d + CN * ε := by
      refine le_trans ?_ hlin
      have c1 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * ‖v - U‖ ^ 2 * bulkScale g v)
      have c2 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 1 - U 1) * bulkScale g v)
      have c3 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 2 - U 2) * bulkScale g v)
      change |∫ v in Metric.closedBall (0 : Vec3) R, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * bulkScale g v| ≤ _
      linarith
    have hreal : ε * |stress g| ≤ δ' * d + (K₆ * ε * e + Kδ * ε ^ 2) := by
      have hsd := Real.sq_sqrt hd0
      set w := Real.sqrt d
      have c1 : ε * |stress g| ≤ ε * (K₆ * ((C * w + CN * ε) + e + Ke * ε)) := by
        refine mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left ?_ hK60.le)) hε0.le
        linarith
      have c2 : K₆ * C * ε * w ≤ δ' * d + K₇ * ε ^ 2 := by
        have c3 : 0 ≤ (2 * δ' * w - K₆ * C * ε) ^ 2 / (4 * δ') := by positivity
        have c4 : (2 * δ' * w - K₆ * C * ε) ^ 2 / (4 * δ') = δ' * w ^ 2 + K₇ * ε ^ 2 - K₆ * C * ε * w := by
          rw [hK₇]; field_simp; ring
        rw [c4, hsd] at c3; linarith
      have c5 : ε * (K₆ * ((C * w + CN * ε) + e + Ke * ε)) = K₆ * C * ε * w + K₆ * ε * e + K₆ * (CN + Ke) * ε ^ 2 := by ring
      have c6 : (K₇ + K₆ * (CN + Ke)) * ε ^ 2 ≤ Kδ * ε ^ 2 := mul_le_mul_of_nonneg_right (by rw [hKδ]; linarith) (sq_nonneg _)
      rw [c5] at c1
      have c7 : (K₇ + K₆ * (CN + Ke)) * ε ^ 2 = K₇ * ε ^ 2 + K₆ * (CN + Ke) * ε ^ 2 := by ring
      linarith
    rw [hprod, hDd, ← mul_assoc, ← ENNReal.ofReal_mul hδ0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hreal.trans (add_le_add (mul_le_mul_of_nonneg_right hδρ hd0) le_rfl))
  · -- much entropy production
    refine le_trans ?_ le_self_add
    rw [hprod, ← mul_assoc, ← ENNReal.ofReal_mul hδ0.le]
    have c1 : ε * |stress g| ≤ δ' * (R ^ 16)⁻¹ := by
      have c2 : ε ^ (3 / 5 : ℝ) ≤ δ' / Ks := by
        calc ε ^ (3 / 5 : ℝ) ≤ ((δ' / Ks) ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) :=
              Real.rpow_le_rpow hε0.le (hεc.trans (min_le_right _ _)) (by norm_num)
          _ = δ' / Ks := by rw [← Real.rpow_mul (by positivity)]; norm_num
      have c3 : (R ^ 16)⁻¹ = ε ^ (2 / 5 : ℝ) := by
        rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le, ← Real.rpow_neg hε0.le]; norm_num
      have c4 : ε = ε ^ (3 / 5 : ℝ) * ε ^ (2 / 5 : ℝ) := by rw [← Real.rpow_add hε0]; norm_num
      have c5 : 0 < ε ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hε0 _
      rw [c3]
      calc ε * |stress g| ≤ ε * Ks := mul_le_mul_of_nonneg_left hsb hε0.le
        _ = ε ^ (3 / 5 : ℝ) * ε ^ (2 / 5 : ℝ) * Ks := by rw [← c4]
        _ ≤ δ' / Ks * ε ^ (2 / 5 : ℝ) * Ks := by gcongr
        _ = _ := by field_simp
    calc ENNReal.ofReal (ε * |stress g|) ≤ ENNReal.ofReal (δ' * (R ^ 16)⁻¹) := ENNReal.ofReal_le_ofReal c1
      _ = ENNReal.ofReal δ' * ENNReal.ofReal (R ^ 16)⁻¹ := ENNReal.ofReal_mul hδ'0.le
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hδρ) hD.le

/-- **Lemma 8.3.** The first part holds for `𝖾 ≥ κ₀`, the second one for `𝖾 < κ₀`. The numbers `κ₀`, `K` and the bound `ε₀` for `ε` do not depend on
`δ`, and `K` and `Kδ` depend only on the constants of the reference. -/
theorem mixB_le (H : CitedInputs) {C : ℝ} (hC : 1 ≤ C) (C₀ : ℝ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∃ ε₀ ∈ Ioc (0 : ℝ) 1,
      (∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (M : MixRef), IsMixRef C C₀ ε T M → ∀ t ∈ Icc 0 T,
        ∀ (x y' : ℝ) (g : Vec3 → ℝ), VelFin g →
          (κ₀ ≤ velEnt g (M.state t x y').gas → |mixB M t x y' g| ≤ K * ε * velEnt g (M.state t x y').gas) ∧
          (velEnt g (M.state t x y').gas < κ₀ →
            (K⁻¹ ≤ dens g ∧ dens g ≤ K) ∧ K⁻¹ ≤ bulkRadius g ∧ bulkRadius g ≤ K)) ∧
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ Kδ ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (M : MixRef), IsMixRef C C₀ ε T M →
        ∀ t ∈ Icc 0 T, ∀ (x y' : ℝ) (g : Vec3 → ℝ), VelFin g → velEnt g (M.state t x y').gas < κ₀ →
          (MixNear C₀ ε x y' → ENNReal.ofReal (mixB M t x y' g) ≤ ENNReal.ofReal δ * entProd g +
            ENNReal.ofReal (K * ε * velEnt g (M.state t x y').gas + (K * ε * M.z ε t x y' ^ 2 + Kδ * ε ^ 2))) ∧
          (¬ MixNear C₀ ε x y' → mixB M t x y' g = 0) := by
  have hC0 : 0 < C := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = C * Real.exp C := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [Real.one_le_exp hC0.le]
  have hB0 : 0 < B := by linarith
  obtain ⟨κ₁, hκ₁, K₁, hK₁, h1⟩ := near_params (B := B) (inv_pos.mpr hB0)
  obtain ⟨κ₂, hκ₂, K₂, hK₂, h2⟩ := mixB_stress hC C₀
  obtain ⟨κ₃, hκ₃, K₃, hK₃, h3⟩ := stress_le H (B := B) (inv_pos.mpr hB0)
  obtain ⟨K₄, hK₄, h4⟩ := mixB_all hC C₀
  have hκ : 0 < min κ₁ (min κ₂ κ₃) := lt_min hκ₁.1 (lt_min hκ₂.1 hκ₃.1)
  have hK10 : 0 < K₁ := by linarith
  have hK20 : 0 < K₂ := by linarith
  have hK30 : 0 < K₃ := by linarith
  have hK40 : 0 < K₄ := by linarith
  set κ₀ := min κ₁ (min κ₂ κ₃) with hκd
  set K := K₁ + K₂ + C * K₃ + K₄ * (1 + κ₀⁻¹) with hK
  have hκi : 0 < κ₀⁻¹ := inv_pos.mpr hκ
  have hKpos : 0 ≤ C * K₃ := by positivity
  have hKpos' : 0 ≤ K₄ * (1 + κ₀⁻¹) := by positivity
  refine ⟨κ₀, ⟨hκ, (min_le_left _ _).trans_lt hκ₁.2⟩, K, by linarith, 1, ⟨one_pos, le_rfl⟩, ?_, ?_⟩
  · intro ε _ T M hM t ht x y' g hg
    have hbox : (M.state t x y').InBox B⁻¹ B := by rw [hB]; exact hM.box ht x y'
    have hε := hM.ε_pos
    refine ⟨fun he => ?_, fun he => ?_⟩
    · refine (h4 ε T M hM t ht x y' g hg).trans ?_
      set e := velEnt g (M.state t x y').gas
      have he0 : 0 < e := hκ.trans_le he
      have h5 : 1 ≤ κ₀⁻¹ * e := by
        calc (1 : ℝ) = κ₀⁻¹ * κ₀ := (inv_mul_cancel₀ hκ.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left he hκi.le
      calc K₄ * ε * (1 + e) ≤ K₄ * ε * (κ₀⁻¹ * e + e) := by gcongr
        _ = K₄ * (1 + κ₀⁻¹) * ε * e := by ring
        _ ≤ _ := by gcongr; linarith
    · obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, -⟩ := h1 _ hbox g hg (he.trans_le (min_le_left _ _))
      have hle : K₁ ≤ K := by linarith
      have hinv : K⁻¹ ≤ K₁⁻¹ := inv_anti₀ hK10 hle
      exact ⟨⟨hinv.trans r1, r2.trans hle⟩, hinv.trans r3, r4.trans hle⟩
  · intro δ hδ
    have hδC : δ / C ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hδ.1 hC0, by
      rw [div_lt_one hC0]; exact hδ.2.trans_le hC⟩
    obtain ⟨Kδ, hKδ, h5⟩ := h3 (δ / C) hδC
    refine ⟨C * Kδ, by nlinarith, fun ε hε T M hM t ht x y' g hg he => ⟨fun _ => ?_, fun hS => mixB_not_near hM ht hS g⟩⟩
    have hbox : (M.state t x y').InBox B⁻¹ B := by rw [hB]; exact hM.box ht x y'
    have s1 := h2 ε T M hM t ht x y' g hg (he.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have s2 := h5 ε hε _ hbox g hg (he.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have e0 := (velEnt_facts (inv_pos.mpr hB0) hbox hg).2.1
    set e := velEnt g (M.state t x y').gas
    set z := M.z ε t x y'
    have hε0 := hε.1
    have hux : |M.ux t x| ≤ C * ε := by rw [hM.u_x t ht x]; exact hM.b_le t ht _
    have s3 : mixB M t x y' g ≤ C * (ε * |stress g|) + K₂ * ε * (e + z ^ 2) := by
      refine s1.trans (add_le_add ?_ le_rfl)
      calc -(M.ux t x * stress g) ≤ |M.ux t x * stress g| := neg_le_abs _
        _ = |M.ux t x| * |stress g| := abs_mul _ _
        _ ≤ C * ε * |stress g| := mul_le_mul_of_nonneg_right hux (abs_nonneg _)
        _ = _ := by ring
    calc ENNReal.ofReal (mixB M t x y' g) ≤ ENNReal.ofReal (C * (ε * |stress g|) + K₂ * ε * (e + z ^ 2)) := ENNReal.ofReal_le_ofReal s3
      _ = ENNReal.ofReal C * ENNReal.ofReal (ε * |stress g|) + ENNReal.ofReal (K₂ * ε * (e + z ^ 2)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hC0.le]
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (δ / C) * entProd g + ENNReal.ofReal (K₃ * ε * e + Kδ * ε ^ 2)) +
          ENNReal.ofReal (K₂ * ε * (e + z ^ 2)) := by gcongr
      _ = ENNReal.ofReal δ * entProd g + ENNReal.ofReal (C * (K₃ * ε * e + Kδ * ε ^ 2) + K₂ * ε * (e + z ^ 2)) := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_mul hC0.le, mul_div_cancel₀ _ hC0.ne',
            add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          have k1 : C * K₃ + K₂ ≤ K := by linarith
          have k2 : K₂ ≤ K := by linarith
          have k3 : (C * K₃ + K₂) * (ε * e) ≤ K * (ε * e) := mul_le_mul_of_nonneg_right k1 (by positivity)
          have k4 : K₂ * (ε * z ^ 2) ≤ K * (ε * z ^ 2) := mul_le_mul_of_nonneg_right k2 (by positivity)
          nlinarith

end GasFollowsEuler

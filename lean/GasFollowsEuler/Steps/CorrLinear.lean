-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CorrBounds

public import GasFollowsEuler.Steps.CorrLinearAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux

open scoped ENNReal Topology

/-- The function `𝖻` on the right side of the equation for the first correction. -/
noncomputable def chapmanSource (F : Ref) (t y : ℝ) (v : Vec3) : ℝ :=
  (F.τ t y)⁻¹ * F.a t y * ((v 0 - F.u t y) ^ 2 - ‖v - F.u t y • e1‖ ^ 2 / 3) +
    (F.τ t y)⁻¹ * (F.b t y / F.θ t y) * ((v 0 - F.u t y) * (‖v - F.u t y • e1‖ ^ 2 / 2 - 5 / 2 * F.θ t y))

private lemma chapman_scaled (F : Ref) (t y : ℝ) (hθ : 0 < F.θ t y) (v : Vec3) :
    chapmanSource F t y v = (F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      (Real.sqrt (F.θ t y) * F.a t y * zeta₁ (scaledV (F.θ t y) (F.u t y) v) +
        F.b t y * zeta₄ (scaledV (F.θ t y) (F.u t y) v)) := by
  have hs : 0 < Real.sqrt (F.θ t y) := Real.sqrt_pos.mpr hθ
  have hsq : Real.sqrt (F.θ t y) ^ 2 = F.θ t y := Real.sq_sqrt hθ.le
  have e0 : scaledV (F.θ t y) (F.u t y) v 0 = (Real.sqrt (F.θ t y))⁻¹ * (v 0 - F.u t y) := by
    unfold scaledV e1
    simp [stdBasis_apply]
  have e1' : ‖scaledV (F.θ t y) (F.u t y) v‖ ^ 2 = ‖v - F.u t y • e1‖ ^ 2 / F.θ t y := by
    unfold scaledV
    rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs.le, inv_pow, hsq]
    ring
  unfold chapmanSource zeta₁ zeta₄
  rw [e0, e1']
  generalize Real.sqrt (F.θ t y) = s at *
  rw [← hsq]
  field_simp

private lemma norm_ang_int {p : ℝ} (hp : 6 < p) {G : Vec3 → ℝ} (hG : Measurable G) (h : weightedSupENNVel p G < ⊤) :
    Integrable fun v => ang v * |G v| := by
  set W := (weightedSupENNVel p G).toReal with hW
  have hae : ∀ᵐ v : Vec3, ang v ^ p * |G v| ≤ W := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |G v|))] with v hv
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hv
  refine ((integrable_ang_rpow_neg (by linarith : (3 : ℝ) < p - 1)).const_mul W).mono'
    (continuous_ang.measurable.mul (continuous_abs.measurable.comp hG)).aestronglyMeasurable ?_
  filter_upwards [hae] with v hv
  have ha := ang_pos v
  have hp0 : 0 < ang v ^ (p - 1) := Real.rpow_pos_of_pos ha _
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ hp0]
  calc _ = ang v ^ p * |G v| := by
        rw [Real.rpow_sub_one ha.ne']
        field_simp
    _ ≤ W := hv

/-- The equation for the first correction, `𝓛_{M̄} φ = -𝖻 + 𝗓`, tested with a function `G` whose norm is finite: `2 ∫ Q(M̄, G) φ = ∫ G (𝖻 - 𝗓)`. -/
theorem corr_linear {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution (growthExp p) zeta₁ χ₁) (h₄ : IsLinSolution (growthExp p) zeta₄ χ₄) :
    ∃ C ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ (β t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), 0 < β → β ≤ 1 / 20 → 1 ≤ t₀ →
      IsRef c t₀ T F A r → ∀ t ∈ Icc t₀ T, ∀ y, ∃ ζ : Vec3 → ℝ, Measurable ζ ∧
        (∀ v, |ζ v| ≤ C * A t y * ang v ^ (growthExp p + 1) *
          ((if κ * cutRadius β t₀ t ≤ ang v then 1 else 0) + Real.exp (-(κ * cutRadius β t₀ t ^ 2)))) ∧
        ∀ G : Vec3 → ℝ, Measurable G → weightedSupENNVel p G < ⊤ →
          2 * ∫ v, Qbilin (F.gas t y) G v * corr F χ₁ χ₄ β t₀ t y v = ∫ v, G v * (chapmanSource F t y v - ζ v) := by
  have hm0 : 0 ≤ growthExp p := by
    unfold growthExp
    exact le_min (by norm_num) (by linarith)
  have hm3 : growthExp p ≤ 3 := min_le_left _ _
  set m := growthExp p with hm
  obtain ⟨K, hK, hKref⟩ := ref_at hc
  obtain ⟨E₁, hE₁, hb₁⟩ := linSol_error hm0 h₁
  obtain ⟨E₄, hE₄, hb₄⟩ := linSol_error hm0 h₄
  obtain ⟨Ka, hKa, hang⟩ := scaledV_ang hc
  obtain ⟨L, hL, hθL⟩ := theta_bounds hc
  have hcm := hc.m_pos
  have hcm1 : 1 ≤ c.m⁻¹ := (one_le_inv₀ hcm).mpr hc.m_le
  set C := c.m⁻¹ * L * (L * K * E₁ + K * E₄) * Ka ^ 4 with hC
  have hC1 : 1 ≤ C := by
    have h3 : (1 : ℝ) ≤ Ka ^ 4 := one_le_pow₀ (by linarith)
    calc (1 : ℝ) ≤ 1 * 1 * (1 * 1 * 1 + 1 * 1) * 1 := by norm_num
      _ ≤ _ := by rw [hC]; gcongr
  have hKa0 : 0 < Ka := by linarith
  refine ⟨C, hC1, min (2 * Ka)⁻¹ (1 / 16), lt_min (by positivity) (by norm_num), ?_⟩
  intro β t₀ T F A r hβ hβ1 ht₀ H t ht y
  obtain ⟨hθ0, hτ0, hτ1⟩ := gas_facts hc H ht y
  obtain ⟨at', bt, θt, ut, ay, by', R⟩ := hKref t₀ T F A r ht₀ H t ht y
  have hρ := one_le_cutRadius ht₀ hβ ht.1
  have hθb := hθL _ (H.box_θ t ht y).1 (H.box_θ t ht y).2
  have hA := R.A0
  set ρ := cutRadius β t₀ t with hρdef
  have hρ0 : 0 < ρ := by linarith
  set s := Real.sqrt (F.θ t y) with hs
  let Z : Vec3 → ℝ := fun w => (F.τ t y)⁻¹ * s * (s * F.a t y * (zeta₁ w - linL stdGas (cutAt ρ χ₁) w) +
    F.b t y * (zeta₄ w - linL stdGas (cutAt ρ χ₄) w))
  have mZ : Measurable Z := by
    have m1 : Measurable zeta₁ := by unfold zeta₁; fun_prop
    have m4 : Measurable zeta₄ := by unfold zeta₄; fun_prop
    have l1 := measurable_linL continuous_stdGas.measurable (cutAt_contDiff hρ0 h₁.smooth).continuous.measurable
    have l4 := measurable_linL continuous_stdGas.measurable (cutAt_contDiff hρ0 h₄.smooth).continuous.measurable
    exact (((m1.sub l1).const_mul _).add ((m4.sub l4).const_mul _)).const_mul _
  have mS : Measurable (scaledV (F.θ t y) (F.u t y)) := by unfold scaledV; fun_prop
  refine ⟨fun v => Z (scaledV (F.θ t y) (F.u t y) v), mZ.comp mS, fun v => ?_, fun G hG hGn => ?_⟩
  · set w := scaledV (F.θ t y) (F.u t y) v with hw
    have hwv : ang w ≤ Ka * ang v := hang _ _ (H.box_θ t ht y).1 (H.box_u t ht y) v
    have hv := ang_pos v
    have hw0 := ang_pos w
    set I := (if ρ / 2 ≤ ‖w‖ then (1 : ℝ) else 0) + Real.exp (-(ρ ^ 2 / 16)) with hI
    set J := (if min (2 * Ka)⁻¹ (1 / 16) * ρ ≤ ang v then (1 : ℝ) else 0) +
      Real.exp (-(min (2 * Ka)⁻¹ (1 / 16) * ρ ^ 2)) with hJ
    have hI0 : 0 ≤ I := by
      rw [hI]
      have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      positivity
    have hIJ : I ≤ J := by
      rw [hI, hJ]
      refine add_le_add ?_ ?_
      · by_cases hS : ρ / 2 ≤ ‖w‖
        · have : min (2 * Ka)⁻¹ (1 / 16) * ρ ≤ ang v := by
            calc _ ≤ (2 * Ka)⁻¹ * ρ := by gcongr; exact min_le_left _ _
              _ = Ka⁻¹ * (ρ / 2) := by field_simp
              _ ≤ Ka⁻¹ * (Ka * ang v) := by
                  gcongr
                  exact (hS.trans (norm_le_ang w)).trans hwv
              _ = ang v := by field_simp
          rw [ite_eq_left hS, ite_eq_left this]
        · rw [ite_eq_right hS]
          split_ifs <;> norm_num
      · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        calc _ ≤ 1 / 16 * ρ ^ 2 := by gcongr; exact min_le_right _ _
          _ = _ := by ring
    have hpow : ang w ^ (m + 1) ≤ Ka ^ 4 * ang v ^ (m + 1) := by
      calc ang w ^ (m + 1) ≤ (Ka * ang v) ^ (m + 1) := by gcongr
        _ = Ka ^ (m + 1) * ang v ^ (m + 1) := Real.mul_rpow hKa0.le hv.le
        _ ≤ Ka ^ (4 : ℝ) * ang v ^ (m + 1) := by
            gcongr
            · linarith
            · linarith
        _ = _ := by
            have : Ka ^ (4 : ℝ) = Ka ^ 4 := by exact_mod_cast Real.rpow_natCast Ka 4
            rw [this]
    have hτb : |(F.τ t y)⁻¹| ≤ c.m⁻¹ := by rw [abs_of_pos hτ0]; exact hτ1
    have t1 := amul (amul hτb hθb.1) (aadd (amul (amul hθb.1 R.ba) (hb₁ ρ hρ w)) (amul R.bb (hb₄ ρ hρ w)))
    refine t1.trans ?_
    calc _ = c.m⁻¹ * L * (L * K * E₁ + K * E₄) * A t y * (ang w ^ (m + 1) * I) := by ring
      _ ≤ c.m⁻¹ * L * (L * K * E₁ + K * E₄) * A t y * (Ka ^ 4 * ang v ^ (m + 1) * J) := by gcongr
      _ = _ := by rw [hC]; ring
  · obtain ⟨mφ, Kφ, hφ⟩ := corr_measurable_bdd hm0 h₁ h₄ F (y := y) hρ
    have iM : Integrable fun v => ang v * |F.gas t y v| := maxwellian_ang_abs hτ0 hθ0 _
    rw [weak_linear (gas_measurable F t y) iM hG (norm_ang_int hp hG hGn) mφ hφ, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Z]
    rw [linL_corr hm0 h₁ h₄ F hρ hθ0, chapman_scaled F t y hθ0]
    ring

end GasFollowsEuler

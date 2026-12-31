-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoCorrAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The two identities for the correction of an admissible reference at a point
-/

namespace GasFollowsEuler

theorem AdmAt.gas_facts {c : RefList} (hc : c.Good) {ε : ℝ} {F : Ref} {t y : ℝ} (H : AdmAt c ε F t y) :
    0 < F.θ t y ∧ 0 < (F.τ t y)⁻¹ ∧ (F.τ t y)⁻¹ ≤ c.m⁻¹ := by
  have hm := hc.m_pos
  have h1 := H.box_θ.1
  have h2 := H.box_τ.1
  exact ⟨by linarith, inv_pos.mpr (by linarith), by gcongr⟩

namespace CorrTwo

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux

open scoped ENNReal Topology

lemma corrD_split (χ₁ χ₄ : Vec3 → ℝ) (ρ a b θ lam a' b' θ' u' : ℝ) (w : Vec3) :
    corrD χ₁ χ₄ ρ a b θ lam a' b' θ' u' w =
      (-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a') * cutAt ρ χ₁ w +
        Real.sqrt θ * a * (θ' / (2 * θ)) * cutDir ρ χ₁ w w + Real.sqrt θ * a * (u' / Real.sqrt θ) * cutDir ρ χ₁ w e1 +
        Real.sqrt θ * a * lam * cutG ρ χ₁ w) +
      (-b' * cutAt ρ χ₄ w + b * (θ' / (2 * θ)) * cutDir ρ χ₄ w w + b * (u' / Real.sqrt θ) * cutDir ρ χ₄ w e1 +
        b * lam * cutG ρ χ₄ w) := by
  unfold corrD
  ring

lemma corrD_split0 (χ₁ χ₄ : Vec3 → ℝ) (ρ a b θ a' b' θ' u' : ℝ) (w : Vec3) :
    corrD χ₁ χ₄ ρ a b θ 0 a' b' θ' u' w =
      (-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a') * cutAt ρ χ₁ w +
        Real.sqrt θ * a * (θ' / (2 * θ)) * cutDir ρ χ₁ w w + Real.sqrt θ * a * (u' / Real.sqrt θ) * cutDir ρ χ₁ w e1) +
      (-b' * cutAt ρ χ₄ w + b * (θ' / (2 * θ)) * cutDir ρ χ₄ w w + b * (u' / Real.sqrt θ) * cutDir ρ χ₄ w e1) := by
  rw [corrD_split]
  ring

/-- All coefficients in the derivative of the correction are at most `2 L² K² (A + r)`. -/
lemma coeff_bounds {L K A r a b θ lam a' b' θ' u' : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hA : 0 ≤ A) (hAr : A ^ 2 ≤ r)
    (hθ : |Real.sqrt θ| ≤ L ∧ ∀ x X : ℝ, |x| ≤ X → |x / (2 * Real.sqrt θ)| ≤ L * X ∧ |x / (2 * θ)| ≤ L * X ∧
      |x / Real.sqrt θ| ≤ L * X)
    (ha : |a| ≤ K * A) (hb : |b| ≤ K * A) (hθ' : |θ'| ≤ K * A) (hu' : |u'| ≤ K * A) (ha' : |a'| ≤ r) (hb' : |b'| ≤ r)
    (hlam : |lam| ≤ 1) {B : ℝ} (hB : B = 2 * L ^ 2 * K ^ 2 * (A + r)) :
    (|-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a')| ≤ B ∧ |Real.sqrt θ * a * (θ' / (2 * θ))| ≤ B ∧
      |Real.sqrt θ * a * (u' / Real.sqrt θ)| ≤ B ∧ |Real.sqrt θ * a * lam| ≤ B) ∧
    |-b'| ≤ B ∧ |b * (θ' / (2 * θ))| ≤ B ∧ |b * (u' / Real.sqrt θ)| ≤ B ∧ |b * lam| ≤ B := by
  have hr : 0 ≤ r := (sq_nonneg A).trans hAr
  obtain ⟨hs, hθ⟩ := hθ
  have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
  have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hK1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have q1 : L ^ 2 * K ^ 2 * A ^ 2 ≤ L ^ 2 * K ^ 2 * (A + r) := by gcongr; linarith
  have q2 : L * K ^ 2 * A ^ 2 ≤ L ^ 2 * K ^ 2 * (A + r) := by gcongr; linarith
  have q3 : L * r ≤ L ^ 2 * K ^ 2 * (A + r) := by
    calc L * r = L * 1 * r := by ring
      _ ≤ _ := by gcongr; linarith
  have q4 : r ≤ L ^ 2 * K ^ 2 * (A + r) := by
    calc r = 1 * 1 * r := by ring
      _ ≤ _ := by gcongr; linarith
  have q5 : L * K * A ≤ L ^ 2 * K ^ 2 * (A + r) := by gcongr; linarith
  have q6 : K * A ≤ L ^ 2 * K ^ 2 * (A + r) := by
    calc K * A = 1 * K * A := by ring
      _ ≤ _ := by gcongr; linarith
  have h0 : 0 ≤ L ^ 2 * K ^ 2 * (A + r) := by positivity
  have hB' : B = 2 * (L ^ 2 * K ^ 2 * (A + r)) := by rw [hB]; ring
  rw [hB']
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine (aneg (aadd (amul (hθ θ' _ hθ').1 ha) (amul hs ha'))).trans ?_
    linarith
  · refine (amul (amul hs ha) (hθ θ' _ hθ').2.1).trans ?_
    linarith
  · refine (amul (amul hs ha) (hθ u' _ hu').2.2).trans ?_
    linarith
  · refine (amul (amul hs ha) hlam).trans ?_
    linarith
  · refine (aneg hb').trans ?_
    linarith
  · refine (amul hb (hθ θ' _ hθ').2.1).trans ?_
    linarith
  · refine (amul hb (hθ u' _ hu').2.2).trans ?_
    linarith
  · refine (amul hb hlam).trans ?_
    linarith

/-- The quadratic form of the correction. -/
lemma quad_eq {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁)
    (h₄ : IsLinSolution m ζ₄ χ₄) (F : Ref) {ρ t y : ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hθ : 0 < F.θ t y)
    (hτ : 0 < (F.τ t y)⁻¹)
    (i11 : Integrable (fun w => stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₁) w)))
    (i14 : Integrable (fun w => stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₄) w)))
    (i41 : Integrable (fun w => stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₁) w)))
    (i44 : Integrable (fun w => stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₄) w))) :
    quadForm (F.θ t y) (cor F χ₁ χ₄ ρ t y) (F.gas t y) = (F.θ t y)⁻¹ * ((F.τ t y)⁻¹ * ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      ((Real.sqrt (F.θ t y) * F.a t y) ^ 2 *
          (∫ w, stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₁) w)) +
        Real.sqrt (F.θ t y) * F.a t y * F.b t y *
          (∫ w, stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₄) w)) +
        Real.sqrt (F.θ t y) * F.a t y * F.b t y *
          (∫ w, stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₁) w)) +
        F.b t y ^ 2 *
          (∫ w, stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₄) w))))) := by
  obtain ⟨mφ, Kφ, hφ⟩ := corr_measurable_bdd₂ hδ hm h₁ h₄ F (y := y) hρ
  have iM : Integrable fun v => ang v * |F.gas t y v| := maxwellian_ang_abs hτ hθ _
  have hq := weak_quad (gas_measurable F t y) iM
    (fun v w σ => maxwellian_mul_post (F.τ t y)⁻¹ (F.θ t y) (F.u t y • e1) v w σ) mφ hφ
  unfold quadForm
  rw [hq]
  have e : ∀ v, F.gas t y v * (cor F χ₁ χ₄ ρ t y v * linL (F.gas t y) (cor F χ₁ χ₄ ρ t y) v) =
      maxwellian (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) v * (fun w => ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w + -F.b t y * cutAt ρ χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) w +
          -F.b t y * linL stdGas (cutAt ρ χ₄) w))) (scaledV (F.θ t y) (F.u t y) v) := by
    intro v
    rw [linL_corr₂ hδ hm h₁ h₄ F hρ hθ v, corr_scaled₂, gas_eq]
    ring
  simp_rw [e]
  rw [integral_gas_scaled hθ _ _ (fun w => ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w + -F.b t y * cutAt ρ χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) w +
          -F.b t y * linL stdGas (cutAt ρ χ₄) w)))]
  have e2 := int_comb4 (f := fun w => stdGas w * (((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w + -F.b t y * cutAt ρ χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) w +
          -F.b t y * linL stdGas (cutAt ρ χ₄) w)))) i11 i14 i41 i44
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y) ^ 2)
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y * F.b t y))
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y * F.b t y))
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * F.b t y ^ 2) (fun w => by ring)
  rw [e2, mul_inv]
  ring

/-- The algebra of the cancellation: the main terms agree. -/
lemma cancel_algebra {p s θ a b I₀ I₁ T₁₁ T₁₄ T₄₁ T₄₄ z₁₁ z₁₄ z₄₁ z₄₄ : ℝ} (hs : 0 < s) (hsθ : s ^ 2 = θ) :
    p * (I₀ + p * s * I₁) - θ⁻¹ * (p * (p * s * ((s * a) ^ 2 * T₁₁ + s * a * b * T₁₄ + s * a * b * T₄₁ + b ^ 2 * T₄₄))) =
      p * I₀ + p * p * s * (I₁ - ((s * a * (b / (2 * θ)) * (2 * z₁₄) + s * a * (a / s) * z₁₁) +
          (b * (b / (2 * θ)) * (2 * z₄₄) + b * (a / s) * z₄₁))) -
        p * p * s * (a * a * (T₁₁ - z₁₁) + a * (b / s) * ((T₁₄ - z₁₄) + (T₄₁ - z₄₁)) +
          b * (b / (2 * θ)) * (2 * (T₄₄ - z₄₄))) := by
  subst hsθ
  field_simp
  ring

lemma chapman_scaled (F : Ref) (t y : ℝ) (hθ : 0 < F.θ t y) (v : Vec3) :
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

lemma norm_ang_int {p : ℝ} (hp : 6 < p) {G : Vec3 → ℝ} (hG : Measurable G) (h : weightedSupENNVel p G < ⊤) :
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

end CorrTwo

end GasFollowsEuler

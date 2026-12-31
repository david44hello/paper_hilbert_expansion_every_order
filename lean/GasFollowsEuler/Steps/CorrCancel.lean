-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CorrBounds

public import GasFollowsEuler.Steps.CorrCancelAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux

open scoped ENNReal Topology

private lemma corrD_split (χ₁ χ₄ : Vec3 → ℝ) (ρ a b θ lam a' b' θ' u' : ℝ) (w : Vec3) :
    corrD χ₁ χ₄ ρ a b θ lam a' b' θ' u' w =
      (-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a') * cutAt ρ χ₁ w +
        Real.sqrt θ * a * (θ' / (2 * θ)) * cutDir ρ χ₁ w w + Real.sqrt θ * a * (u' / Real.sqrt θ) * cutDir ρ χ₁ w e1 +
        Real.sqrt θ * a * lam * cutG ρ χ₁ w) +
      (-b' * cutAt ρ χ₄ w + b * (θ' / (2 * θ)) * cutDir ρ χ₄ w w + b * (u' / Real.sqrt θ) * cutDir ρ χ₄ w e1 +
        b * lam * cutG ρ χ₄ w) := by
  unfold corrD
  ring

private lemma corrD_split0 (χ₁ χ₄ : Vec3 → ℝ) (ρ a b θ a' b' θ' u' : ℝ) (w : Vec3) :
    corrD χ₁ χ₄ ρ a b θ 0 a' b' θ' u' w =
      (-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a') * cutAt ρ χ₁ w +
        Real.sqrt θ * a * (θ' / (2 * θ)) * cutDir ρ χ₁ w w + Real.sqrt θ * a * (u' / Real.sqrt θ) * cutDir ρ χ₁ w e1) +
      (-b' * cutAt ρ χ₄ w + b * (θ' / (2 * θ)) * cutDir ρ χ₄ w w + b * (u' / Real.sqrt θ) * cutDir ρ χ₄ w e1) := by
  rw [corrD_split]
  ring

/-- All coefficients in the derivative of the correction are at most `2 L² K² (A + r)`. -/
private lemma coeff_bounds {L K A r a b θ lam a' b' θ' u' : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hA : 0 ≤ A) (hAr : A ^ 2 ≤ r)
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
private lemma quad_eq {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁)
    (h₄ : IsLinSolution m ζ₄ χ₄) (F : Ref) {β t₀ t y : ℝ} (hρ : 1 ≤ cutRadius β t₀ t) (hθ : 0 < F.θ t y)
    (hτ : 0 < (F.τ t y)⁻¹)
    (i11 : Integrable (fun w => stdGas w * (cutAt (cutRadius β t₀ t) χ₁ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) w)))
    (i14 : Integrable (fun w => stdGas w * (cutAt (cutRadius β t₀ t) χ₁ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) w)))
    (i41 : Integrable (fun w => stdGas w * (cutAt (cutRadius β t₀ t) χ₄ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) w)))
    (i44 : Integrable (fun w => stdGas w * (cutAt (cutRadius β t₀ t) χ₄ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) w))) :
    quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) (F.gas t y) = (F.θ t y)⁻¹ * ((F.τ t y)⁻¹ * ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      ((Real.sqrt (F.θ t y) * F.a t y) ^ 2 *
          (∫ w, stdGas w * (cutAt (cutRadius β t₀ t) χ₁ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) w)) +
        Real.sqrt (F.θ t y) * F.a t y * F.b t y *
          (∫ w, stdGas w * (cutAt (cutRadius β t₀ t) χ₁ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) w)) +
        Real.sqrt (F.θ t y) * F.a t y * F.b t y *
          (∫ w, stdGas w * (cutAt (cutRadius β t₀ t) χ₄ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) w)) +
        F.b t y ^ 2 *
          (∫ w, stdGas w * (cutAt (cutRadius β t₀ t) χ₄ w * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) w))))) := by
  obtain ⟨mφ, Kφ, hφ⟩ := corr_measurable_bdd hm h₁ h₄ F (y := y) hρ
  have iM : Integrable fun v => ang v * |F.gas t y v| := maxwellian_ang_abs hτ hθ _
  have hq := weak_quad (gas_measurable F t y) iM
    (fun v w σ => maxwellian_mul_post (F.τ t y)⁻¹ (F.θ t y) (F.u t y • e1) v w σ) mφ hφ
  unfold quadForm
  rw [hq]
  have e : ∀ v, F.gas t y v * (corr F χ₁ χ₄ β t₀ t y v * linL (F.gas t y) (corr F χ₁ χ₄ β t₀ t y) v) =
      maxwellian (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) v * (fun w => ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt (cutRadius β t₀ t) χ₁ w + -F.b t y * cutAt (cutRadius β t₀ t) χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) w +
          -F.b t y * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) w))) (scaledV (F.θ t y) (F.u t y) v) := by
    intro v
    rw [linL_corr hm h₁ h₄ F hρ hθ v, corr_scaled, gas_eq]
    ring
  simp_rw [e]
  rw [integral_gas_scaled hθ _ _ (fun w => ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt (cutRadius β t₀ t) χ₁ w + -F.b t y * cutAt (cutRadius β t₀ t) χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) w +
          -F.b t y * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) w)))]
  have e2 := int_comb4 (f := fun w => stdGas w * (((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt (cutRadius β t₀ t) χ₁ w + -F.b t y * cutAt (cutRadius β t₀ t) χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) w +
          -F.b t y * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) w)))) i11 i14 i41 i44
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y) ^ 2)
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y * F.b t y))
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y * F.b t y))
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * F.b t y ^ 2) (fun w => by ring)
  rw [e2, mul_inv]
  ring

/-- The algebra of the cancellation: the main terms agree. -/
private lemma cancel_algebra {p s θ a b I₀ I₁ T₁₁ T₁₄ T₄₁ T₄₄ z₁₁ z₁₄ z₄₁ z₄₄ : ℝ} (hs : 0 < s) (hsθ : s ^ 2 = θ) :
    p * (I₀ + p * s * I₁) - θ⁻¹ * (p * (p * s * ((s * a) ^ 2 * T₁₁ + s * a * b * T₁₄ + s * a * b * T₄₁ + b ^ 2 * T₄₄))) =
      p * I₀ + p * p * s * (I₁ - ((s * a * (b / (2 * θ)) * (2 * z₁₄) + s * a * (a / s) * z₁₁) +
          (b * (b / (2 * θ)) * (2 * z₄₄) + b * (a / s) * z₄₁))) -
        p * p * s * (a * a * (T₁₁ - z₁₁) + a * (b / s) * ((T₁₄ - z₁₄) + (T₄₁ - z₄₁)) +
          b * (b / (2 * θ)) * (2 * (T₄₄ - z₄₄))) := by
  subst hsθ
  field_simp
  ring

/-- **Lemma 2.4, second part:** the entropy that the reference itself produces is cancelled. -/
theorem corr_cancel {c : RefConst} (hc : c.Good) {m : ℝ} (hm : 2 < m) (hm3 : m ≤ 3) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution m zeta₁ χ₁) (h₄ : IsLinSolution m zeta₄ χ₄) :
    ∃ C ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ (β t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), 0 < β → β ≤ 1 / 20 → 1 ≤ t₀ →
      IsRef c t₀ T F A r → ∀ t ∈ Icc t₀ T, ∀ y,
        |(∫ v, F.gas t y v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => (F.τ t y)⁻¹ * (v 0 - F.u t y)) v) -
            quadForm (F.θ t y) (corr F χ₁ χ₄ β t₀ t y) (F.gas t y)| ≤
          C * (A t y + r t y) * Real.exp (-(κ * cutRadius β t₀ t ^ 2)) := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨K, hK, hKref⟩ := ref_at hc
  obtain ⟨L, hL, hθL⟩ := theta_bounds hc
  obtain ⟨C₁, hC₁, hp₁⟩ := part_facts hm0 h₁
  obtain ⟨C₄, hC₄, hp₄⟩ := part_facts hm0 h₄
  have b1 : ∀ w, |zeta₁ w| ≤ 3 * ang w ^ (3 : ℝ) := fun w => (poly_bounds w).2.2.2.2.2.1
  have b4 : ∀ w, |zeta₄ w| ≤ 3 * ang w ^ (3 : ℝ) := fun w => (poly_bounds w).2.2.2.2.2.2
  obtain ⟨D₁₁, hD₁₁, t₁₁⟩ := pair_err hm0 h₁ h₁ continuous_zeta₁ b1
  obtain ⟨D₁₄, hD₁₄, t₁₄⟩ := pair_err hm0 h₁ h₄ continuous_zeta₄ b4
  obtain ⟨D₄₁, hD₄₁, t₄₁⟩ := pair_err hm0 h₄ h₁ continuous_zeta₁ b1
  obtain ⟨D₄₄, hD₄₄, t₄₄⟩ := pair_err hm0 h₄ h₄ continuous_zeta₄ b4
  have hcm := hc.m_pos
  set P := c.m⁻¹ with hP
  have hP1 : 1 ≤ P := (one_le_inv₀ hcm).mpr hc.m_le
  set N := P * (C₁ + C₄) + P * P * L * (C₁ + C₄) + P * P * L * (D₁₁ + (D₁₄ + D₄₁) + 2 * D₄₄) with hN
  have hN1 : 1 ≤ N := by
    calc (1 : ℝ) ≤ 1 * (1 + 1) + 1 * 1 * 1 * (1 + 1) + 1 * 1 * 1 * (1 + (1 + 1) + 2 * 1) := by norm_num
      _ ≤ _ := by rw [hN]; gcongr
  refine ⟨N * (2 * L ^ 2 * K ^ 2), ?_, 1 / 16, by norm_num, ?_⟩
  · have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hK1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    calc (1 : ℝ) ≤ 1 * (2 * 1 * 1) := by norm_num
      _ ≤ _ := by gcongr
  intro β t₀ T F A r hβ hβ1 ht₀ H t ht y
  obtain ⟨hθ0, hτ0, hτ1⟩ := gas_facts hc H ht y
  obtain ⟨at', bt, θt, ut, ay, by', R⟩ := hKref t₀ T F A r ht₀ H t ht y
  have hρ := one_le_cutRadius ht₀ hβ ht.1
  have hθb := hθL _ (H.box_θ t ht y).1 (H.box_θ t ht y).2
  have hA := R.A0
  have hr : 0 ≤ r t y := (sq_nonneg _).trans R.Ar
  have hs0 : 0 < Real.sqrt (F.θ t y) := Real.sqrt_pos.mpr hθ0
  have hsq : Real.sqrt (F.θ t y) ^ 2 = F.θ t y := Real.sq_sqrt hθ0.le
  have hlam : |β| ≤ 1 := by rw [abs_of_pos hβ]; linarith
  obtain ⟨i11, u11⟩ := t₁₁ _ hρ
  obtain ⟨i14, u14⟩ := t₁₄ _ hρ
  obtain ⟨i41, u41⟩ := t₄₁ _ hρ
  obtain ⟨i44, u44⟩ := t₄₄ _ hρ
  set B := 2 * L ^ 2 * K ^ 2 * (A t y + r t y) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8⟩ :=
    coeff_bounds hL hK hA R.Ar hθb R.ba R.bb R.bθt R.but R.bat R.bbt hlam hB
  obtain ⟨⟨d1, d2, d3, _⟩, d5, d6, d7, _⟩ :=
    coeff_bounds hL hK hA R.Ar hθb R.ba R.bb R.bb R.ba R.bay R.bby hlam hB
  have hz : |(0 : ℝ)| ≤ B := by rwa [abs_zero]
  obtain ⟨g1, g2, _, _⟩ := hp₁ _ hρ _ _ _ _ B a1 a2 a3 a4
  obtain ⟨g3, g4, _, _⟩ := hp₄ _ hρ _ _ _ _ B a5 a6 a7 a8
  obtain ⟨_, _, g5, g6⟩ := hp₁ _ hρ _ _ _ 0 B d1 d2 d3 hz
  obtain ⟨_, _, g7, g8⟩ := hp₄ _ hρ _ _ _ 0 B d5 d6 d7 hz
  rw [quad_eq hm0 h₁ h₄ F hρ hθ0 hτ0 i11 i14 i41 i44]
  have hexp : Real.exp (-(1 / 16 * cutRadius β t₀ t ^ 2)) = epsR (cutRadius β t₀ t) := by
    unfold epsR
    congr 1
    ring
  rw [hexp]
  have he := epsR_pos (cutRadius β t₀ t)
  -- the integral of the derivatives
  set ρ := cutRadius β t₀ t with hρdef
  set s := Real.sqrt (F.θ t y) with hs
  let D₀ : Vec3 → ℝ := corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) β at' bt θt ut
  let D₁ : Vec3 → ℝ := corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) 0 ay by' (F.b t y) (F.a t y)
  have j0 : Integrable (fun w => stdGas w * D₀ w) := by
    refine (g1.add g3).congr (Eventually.of_forall fun w => ?_)
    simp only [D₀, Pi.add_apply]
    rw [corrD_split]
    ring
  have j1 : Integrable (fun w => stdGas w * (w 0 * D₁ w)) := by
    refine (g5.add g7).congr (Eventually.of_forall fun w => ?_)
    simp only [D₁, Pi.add_apply]
    rw [corrD_split0]
    ring
  have k0 := integral_add g1 g3
  have k1 := integral_add g5 g7
  have k0' : ∫ w, stdGas w * D₀ w = _ := Eq.trans
    (integral_congr_ae (Eventually.of_forall fun w => by simp only [D₀]; rw [corrD_split]; ring)) k0
  have k1' : ∫ w, stdGas w * (w 0 * D₁ w) = _ := Eq.trans
    (integral_congr_ae (Eventually.of_forall fun w => by simp only [D₁]; rw [corrD_split0]; ring)) k1
  have hI : (∫ v, F.gas t y v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => (F.τ t y)⁻¹ * (v 0 - F.u t y)) v) =
      (F.τ t y)⁻¹ * ((∫ w, stdGas w * D₀ w) + (F.τ t y)⁻¹ * s * ∫ w, stdGas w * (w 0 * D₁ w)) := by
    have e : ∀ v, F.gas t y v * corrDeriv F χ₁ χ₄ β t₀ t y (fun v => (F.τ t y)⁻¹ * (v 0 - F.u t y)) v =
        maxwellian (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) v *
          (fun w => D₀ w + (F.τ t y)⁻¹ * s * (w 0 * D₁ w)) (scaledV (F.θ t y) (F.u t y) v) := by
      intro v
      obtain ⟨q1, q2⟩ := corr_partials h₁.smooth h₄.smooth (β := β) ht₀ hθ0 R v
      have e0 : v 0 - F.u t y = s * scaledV (F.θ t y) (F.u t y) v 0 := by
        unfold scaledV e1
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, stdBasis_apply]
        rw [← hs]
        field_simp
        simp
      unfold corrDeriv
      rw [q1, q2, gas_eq]
      simp only [D₀, D₁]
      rw [e0]
      ring
    simp_rw [e]
    rw [integral_gas_scaled hθ0 _ _ (fun w => D₀ w + (F.τ t y)⁻¹ * s * (w 0 * D₁ w))]
    congr 1
    rw [← integral_const_mul, ← integral_add j0 (j1.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  rw [hI, cancel_algebra (z₁₁ := zMom zeta₁ χ₁) (z₁₄ := zMom zeta₄ χ₁) (z₄₁ := zMom zeta₁ χ₄) (z₄₄ := zMom zeta₄ χ₄) hs0 hsq]
  have E0 : |∫ w, stdGas w * D₀ w| ≤ (C₁ + C₄) * B * epsR ρ := by
    rw [k0']
    exact (aadd g2 g4).trans (le_of_eq (by ring))
  have E1 : |(∫ w, stdGas w * (w 0 * D₁ w)) -
      ((s * F.a t y * (F.b t y / (2 * F.θ t y)) * (2 * zMom zeta₄ χ₁) + s * F.a t y * (F.a t y / s) * zMom zeta₁ χ₁) +
        (F.b t y * (F.b t y / (2 * F.θ t y)) * (2 * zMom zeta₄ χ₄) + F.b t y * (F.a t y / s) * zMom zeta₁ χ₄))| ≤
      (C₁ + C₄) * B * epsR ρ := by
    rw [k1', add_sub_add_comm]
    exact (aadd g6 g8).trans (le_of_eq (by ring))
  have hpb : |(F.τ t y)⁻¹| ≤ P := by rw [abs_of_pos hτ0]; exact hτ1
  have v1 : |F.a t y * F.a t y| ≤ B := by
    have e : F.a t y * F.a t y = s * F.a t y * (F.a t y / s) := by field_simp
    rw [e]
    exact d3
  have v2 : |F.a t y * (F.b t y / s)| ≤ B := by
    have e : F.a t y * (F.b t y / s) = F.b t y * (F.a t y / s) := by ring
    rw [e]
    exact d7
  have h2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have fin := asub (aadd (amul hpb E0) (amul (amul (amul hpb hpb) hθb.1) E1))
    (amul (amul (amul hpb hpb) hθb.1) (aadd (aadd (amul v1 u11) (amul v2 (aadd u14 u41))) (amul d6 (amul h2 u44))))
  refine fin.trans (le_of_eq ?_)
  rw [hN, hB]
  ring

end GasFollowsEuler

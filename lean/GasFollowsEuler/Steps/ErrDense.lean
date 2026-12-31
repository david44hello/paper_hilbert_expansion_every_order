-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrMoments

public import GasFollowsEuler.Steps.CorrLinear

public import GasFollowsEuler.Steps.ProdBounds

public import GasFollowsEuler.Steps.ErrDenseAux

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open ErrDenseAux

private lemma smul_e1_zero (u : ℝ) : (u • e1) 0 = u := by
  unfold e1; rw [PiLp.smul_apply, stdBasis_apply]; simp

private lemma smul_e1_one (u : ℝ) : (u • e1) 1 = 0 := by
  unfold e1; rw [PiLp.smul_apply, stdBasis_apply]; simp

private lemma smul_e1_two (u : ℝ) : (u • e1) 2 = 0 := by
  unfold e1; rw [PiLp.smul_apply, stdBasis_apply]; simp

/-- The integral of `g - M_g` against the function `𝖻`. -/
private lemma chapman_integral {p P K : ℝ} {g : Vec3 → ℝ} (h : LocData p P K g) (F : Ref) (t y : ℝ)
    (hU' : ‖F.u t y • e1‖ ≤ P) :
    Integrable (fun v => (g v - locMax g v) * chapmanSource F t y v) volume ∧
    ∫ v, (g v - locMax g v) * chapmanSource F t y v =
      (F.τ t y)⁻¹ * F.a t y * (∫ v, (g v - locMax g v) * v 0 ^ 2) +
        (F.τ t y)⁻¹ * (F.b t y / F.θ t y) / 2 * ∫ v, (g v - locMax g v) * third (F.u t y • e1) v := by
  have hp := h.hp
  set ta := (F.τ t y)⁻¹ * F.a t y with hta
  set tb := (F.τ t y)⁻¹ * (F.b t y / F.θ t y) with htb
  set u := F.u t y with hu
  set θ := F.θ t y with hθ
  have i1 : Integrable (fun v => (g v - locMax g v) * v 0 ^ 2) volume := by
    refine h.bdG.integrable_mul (k := 2) (Φ := 1) (by linarith) (by fun_prop) fun v => ?_
    rw [one_mul, Real.rpow_two, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_ang v 0) 2
  have i2 : Integrable (fun v => (g v - locMax g v) * third (u • e1) v) volume :=
    h.bdG.integrable_mul (k := 3) (by linarith) (measurable_third _) (abs_third_le hU')
  have hpol := h.orth_poly (ta * (u ^ 2 - u ^ 2 / 3) + tb * (5 / 2 * θ) * u)
    (ta * (-2 * u + 2 * u / 3) - tb * (5 / 2 * θ)) 0 0 (-ta / 3)
  have i3 : Integrable (fun v => (g v - locMax g v) *
      ((ta * (u ^ 2 - u ^ 2 / 3) + tb * (5 / 2 * θ) * u) +
        (ta * (-2 * u + 2 * u / 3) - tb * (5 / 2 * θ)) * v 0 + 0 * v 1 + 0 * v 2 + (-ta / 3) * ‖v‖ ^ 2)) volume := by
    refine ((((h.bdG.integrable_self hp).const_mul (ta * (u ^ 2 - u ^ 2 / 3) + tb * (5 / 2 * θ) * u)).add
      ((h.bdG.integrable_apply hp 0).const_mul (ta * (-2 * u + 2 * u / 3) - tb * (5 / 2 * θ)))).add
      ((h.bdG.integrable_norm_sq hp).const_mul (-ta / 3))).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]; ring
  have i12 : Integrable (fun v => ta * ((g v - locMax g v) * v 0 ^ 2) +
      tb / 2 * ((g v - locMax g v) * third (u • e1) v)) volume := (i1.const_mul ta).add (i2.const_mul (tb / 2))
  have e : (fun v => (g v - locMax g v) * chapmanSource F t y v) = fun v =>
      (ta * ((g v - locMax g v) * v 0 ^ 2) + tb / 2 * ((g v - locMax g v) * third (u • e1) v)) +
      (g v - locMax g v) *
      ((ta * (u ^ 2 - u ^ 2 / 3) + tb * (5 / 2 * θ) * u) +
        (ta * (-2 * u + 2 * u / 3) - tb * (5 / 2 * θ)) * v 0 + 0 * v 1 + 0 * v 2 + (-ta / 3) * ‖v‖ ^ 2) := by
    ext v
    unfold chapmanSource third
    rw [← hta, ← htb, ← hu, ← hθ, norm_sq_vec3 (v - u • e1), norm_sq_vec3 v]
    simp only [PiLp.sub_apply, smul_e1_zero, smul_e1_one, smul_e1_two]
    ring
  rw [e]
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, hpol, add_zero, integral_add (i1.const_mul ta) (i2.const_mul (tb / 2)),
    integral_const_mul, integral_const_mul]

set_option maxHeartbeats 2000000 in
/-- The quadratic error in terms of the distance of the parameters, of `g - M_g` and of its relative entropy. -/
private lemma err₂_core {p P K m Ca Cb : ℝ} (hp : 6 < p) (hP : 1 ≤ P) (hm2 : 2 ≤ m) (hm : m + 1 < p - 3)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) :
    ∃ C ≥ (1 : ℝ), ∀ (g : Vec3 → ℝ) (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ t y A : ℝ) (ζ : Vec3 → ℝ),
      LocData p P K g → ParBox P (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) → PBd p K (F.gas t y) → 0 ≤ A →
      |F.a t y| ≤ Ca * A → |F.b t y| ≤ Ca * A → Measurable (corr F χ₁ χ₄ β t₀ t y) →
      (∀ v, |corr F χ₁ χ₄ β t₀ t y v| ≤ Cb * A * ang v ^ m) →
      Integrable (fun v => (g v - locMax g v) * ζ v) volume →
      2 * ∫ v, Qbilin (F.gas t y) (fun v => g v - locMax g v) v * corr F χ₁ χ₄ β t₀ t y v =
        ∫ v, (g v - locMax g v) * (chapmanSource F t y v - ζ v) →
      Integrable (fun v => ang v * relDensity (g v) (locMax g v)) volume →
      |err₂ F χ₁ χ₄ β t₀ t y g| ≤
        C * A * (parDist (dens g) (meanV g) (tempV g) (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) *
            wInt (m + 1) (fun v => g v - locMax g v) + wInt (m + 1) (fun v => g v - locMax g v) ^ 2 +
              ∫ v, ang v * relDensity (g v) (locMax g v)) +
          |∫ v, (g v - locMax g v) * ζ v| := by
  obtain ⟨CM, hCM, hML⟩ := wInt_maxwellian_sub_le hP (k := m + 1) (by linarith)
  have hP0 : 0 < P := by linarith
  have hCM0 : 0 ≤ CM := by linarith
  refine ⟨1 + Ca + Ca * (P ^ 3 * (1 + P) ^ 3 + P ^ 2) + P * Ca * (1 + P) + 8 * Cb * CM + 4 * Cb, ?_, ?_⟩
  · have : 0 ≤ Ca + Ca * (P ^ 3 * (1 + P) ^ 3 + P ^ 2) + P * Ca * (1 + P) + 8 * Cb * CM + 4 * Cb := by positivity
    linarith
  intro g F χ₁ χ₄ β t₀ t y A ζ h hb' hM' hA ha hbb hφ hφb hζ hlin hX
  set φ := corr F χ₁ χ₄ β t₀ t y with hφdef
  set G : Vec3 → ℝ := fun v => g v - locMax g v with hG
  set N := wInt (m + 1) G with hN
  set d := parDist (dens g) (meanV g) (tempV g) (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) with hd
  set X := ∫ v, ang v * relDensity (g v) (locMax g v) with hXdef
  set Z := ∫ v, G v * ζ v with hZ
  set ρ := dens g
  set ρ' := (F.τ t y)⁻¹
  set U := meanV g
  set U' := F.u t y • e1
  set θ := tempV g
  set θ' := F.θ t y
  set a := F.a t y
  set b := F.b t y
  have hN0 : 0 ≤ N := wInt_nonneg _ _
  have hd0 : 0 ≤ d := parDist_nonneg _ _ _ _ _ _
  have hX0 : 0 ≤ X := integral_nonneg fun v => mul_nonneg (ang_pos v).le (h.rel_nonneg v)
  have hi : (0 : ℝ) < P⁻¹ := inv_pos.mpr hP0
  have hθ' : 0 < θ' := hi.trans_le hb'.θ_ge
  have hθ : 0 < θ := h.temp_pos
  have hρ : 0 < ρ := h.dens_pos
  have hinv : ∀ {x : ℝ}, P⁻¹ ≤ x → x⁻¹ ≤ P := by
    intro x hx
    have := inv_anti₀ hi hx
    rwa [inv_inv] at this
  have hd1 : |ρ - ρ'| ≤ d := by
    have h1 := norm_nonneg (U - U'); have h2 := abs_nonneg (θ - θ')
    rw [hd]; unfold parDist; linarith
  have hd2 : ‖U - U'‖ ≤ d := by
    have h1 := abs_nonneg (ρ - ρ'); have h2 := abs_nonneg (θ - θ')
    rw [hd]; unfold parDist; linarith
  have hd3 : |θ - θ'| ≤ d := by
    have h1 := abs_nonneg (ρ - ρ'); have h2 := norm_nonneg (U - U')
    rw [hd]; unfold parDist; linarith
  -- the collision terms
  have hΨ : 0 ≤ Cb * A := mul_nonneg hCb hA
  have hm0 : 0 ≤ m := by linarith
  have hgas : F.gas t y = maxwellian ρ' U' θ' := rfl
  have hexp := collision_expansion (M := locMax g) (M' := F.gas t y) (G := G) h.bdM hM' h.bdG
    (fun v => Q_maxwellian_eq_zero _ _ _ _) hm0 hm hΨ hφ hφb
  have hgG : (fun v => locMax g v + G v) = g := by ext v; rw [hG]; ring
  rw [hgG] at hexp
  set B1 := collB φ (fun v => locMax g v - F.gas t y v) G
  set B2 := collB φ G G
  have hB1 : |B1| ≤ 4 * (Cb * A) * ((CM * d) * N) := by
    refine (abs_collB_le (h.bdM.sub hM') h.bdG hm0 hm hΨ hφ hφb).trans ?_
    have h1 : wInt (m + 1) (fun v => locMax g v - F.gas t y v) ≤ CM * d := hML ρ U θ ρ' U' θ' h.box hb'
    gcongr
  have hB2 : |B2| ≤ 4 * (Cb * A) * (N * N) := abs_collB_le h.bdG h.bdG hm0 hm hΨ hφ hφb
  -- the moments
  obtain ⟨ic, ec⟩ := chapman_integral h F t y hb'.U_le
  set S := ∫ v, (g v - locMax g v) * v 0 ^ 2 with hS
  set T' := ∫ v, (g v - locMax g v) * third (F.u t y • e1) v with hT'
  set T := ∫ v, (g v - locMax g v) * third (meanV g) v with hT
  have hlin2 : 2 * ∫ v, Qbilin (F.gas t y) G v * φ v = ρ' * a * S + ρ' * (b / θ') / 2 * T' - Z := by
    rw [hlin, ← ec, hZ, ← integral_sub ic hζ]
    congr 1; ext v; ring
  obtain ⟨-, eF⟩ := h.entFlux_eq hX
  set I1 := ∫ v, (v 0 - meanV g 0) * relDensity (g v) (locMax g v) with hI1
  have hN2 : wInt 2 G ≤ N := h.bdG.wInt_mono hm (by linarith)
  have hN3 : wInt 3 G ≤ N := h.bdG.wInt_mono hm (by linarith)
  have hSb : |S| ≤ N := by
    refine (h.bdG.abs_integral_mul_le (k := 2) (Φ := 1) (by linarith) fun v => ?_).trans (by rw [one_mul]; exact hN2)
    rw [one_mul, Real.rpow_two, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_ang v 0) 2
  have hTb : |T'| ≤ (1 + P) ^ 3 * N := by
    refine (h.bdG.abs_integral_mul_le (k := 3) (by linarith) (abs_third_le hb'.U_le)).trans ?_
    gcongr
  have hTd : |T' - T| ≤ 2 * d * N := by
    refine (h.third_diff h.box.U_le hb'.U_le).trans ?_
    have h0 : 0 ≤ wInt 2 (fun v => g v - locMax g v) := wInt_nonneg _ _
    gcongr
  have hIb : |I1| ≤ (1 + P) * X := by
    rw [hI1, hXdef, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hX.const_mul (1 + P)) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.rel_nonneg v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_sub_apply_le h.box.U_le v) (h.rel_nonneg v)
  -- the formula
  have hform : err₂ F χ₁ χ₄ β t₀ t y g = (ρ' - ρ) * a * S +
      b * ((ρ' * θ'⁻¹ - ρ * θ⁻¹) * T' + ρ * θ⁻¹ * (T' - T)) / 2 + ρ * b * I1 + 2 * B1 + B2 - Z := by
    unfold err₂
    rw [hexp, hlin2, eF, h.stress_eq]
    have e1 : (2 * tempV g)⁻¹ = θ⁻¹ / 2 := by rw [mul_inv]; ring
    rw [e1, ← hS, div_eq_mul_inv b θ']
    ring
  have hq : |ρ' * θ'⁻¹ - ρ * θ⁻¹| ≤ 2 * P ^ 3 * d := by
    have e1 : ρ' * θ'⁻¹ - ρ * θ⁻¹ = ρ' * (θ'⁻¹ * θ⁻¹ * (θ - θ')) + (ρ' - ρ) * θ⁻¹ := by
      field_simp; ring
    have hρ'0 : 0 < ρ' := hi.trans_le hb'.ρ_ge
    have k1 := hinv hb'.θ_ge
    have k2 := hinv h.box.θ_ge
    have k3 := hb'.ρ_le
    have k4 : 0 < θ⁻¹ := inv_pos.mpr hθ
    have k5 : 0 < θ'⁻¹ := inv_pos.mpr hθ'
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul ρ', abs_mul (θ'⁻¹ * θ⁻¹), abs_mul (ρ' - ρ), abs_of_pos hρ'0, abs_of_pos (mul_pos k5 k4),
      abs_of_pos k4, abs_sub_comm ρ' ρ]
    calc _ ≤ P * (P * P * d) + d * P := by gcongr
      _ = P ^ 3 * d + d * P := by ring
      _ ≤ P ^ 3 * d + d * P ^ 3 := by
        have k6 : P ≤ P ^ 3 := by
          calc P = P ^ 1 := (pow_one P).symm
            _ ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left k6 hd0)
      _ = _ := by ring
  have t1 : |(ρ' - ρ) * a * S| ≤ Ca * (A * (d * N)) := by
    rw [abs_mul, abs_mul, abs_sub_comm]
    calc _ ≤ d * (Ca * A) * N := by gcongr
      _ = _ := by ring
  have t2 : |b * ((ρ' * θ'⁻¹ - ρ * θ⁻¹) * T' + ρ * θ⁻¹ * (T' - T)) / 2| ≤
      Ca * (P ^ 3 * (1 + P) ^ 3 + P ^ 2) * (A * (d * N)) := by
    have k1 : |(ρ' * θ'⁻¹ - ρ * θ⁻¹) * T' + ρ * θ⁻¹ * (T' - T)| ≤
        2 * P ^ 3 * d * ((1 + P) ^ 3 * N) + P * P * (2 * d * N) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; gcongr
      · have k2 := hinv h.box.θ_ge
        have k3 := h.box.ρ_le
        have k4 : 0 < θ⁻¹ := inv_pos.mpr hθ
        rw [abs_mul, abs_of_pos (mul_pos hρ k4)]
        gcongr
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc _ ≤ (Ca * A) * (2 * P ^ 3 * d * ((1 + P) ^ 3 * N) + P * P * (2 * d * N)) / 2 := by gcongr
      _ = _ := by ring
  have t3 : |ρ * b * I1| ≤ P * Ca * (1 + P) * (A * X) := by
    have k3 := h.box.ρ_le
    rw [abs_mul, abs_mul, abs_of_pos hρ]
    calc _ ≤ P * (Ca * A) * ((1 + P) * X) := by gcongr
      _ = _ := by ring
  have t4 : |2 * B1| ≤ 8 * Cb * CM * (A * (d * N)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have t5 : |B2| ≤ 4 * Cb * (A * N ^ 2) := by linarith
  have hsum : |err₂ F χ₁ χ₄ β t₀ t y g| ≤ |(ρ' - ρ) * a * S| +
      |b * ((ρ' * θ'⁻¹ - ρ * θ⁻¹) * T' + ρ * θ⁻¹ * (T' - T)) / 2| + |ρ * b * I1| + |2 * B1| + |B2| + |Z| := by
    rw [hform]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    exact abs_add_le _ _
  refine hsum.trans (add_le_add_left ?_ _)
  set c1 := Ca * (P ^ 3 * (1 + P) ^ 3 + P ^ 2)
  set c2 := P * Ca * (1 + P)
  set c3 := 8 * Cb * CM
  set c4 := 4 * Cb
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  have hc4 : 0 ≤ c4 := by positivity
  set x := A * (d * N)
  set z := A * N ^ 2
  set w := A * X
  have hx : 0 ≤ x := by positivity
  have hz : 0 ≤ z := by positivity
  have hw : 0 ≤ w := by positivity
  have e : (1 + Ca + c1 + c2 + c3 + c4) * A * (d * N + N ^ 2 + X) = (1 + Ca + c1 + c2 + c3 + c4) * (x + z + w) := by
    ring
  rw [e]
  have r1 : 0 ≤ (1 + c2 + c4) * x := by positivity
  have r2 : 0 ≤ (1 + Ca + c1 + c2 + c3) * z := by positivity
  have r3 : 0 ≤ (1 + Ca + c1 + c3 + c4) * w := by positivity
  have e2 : (1 + Ca + c1 + c2 + c3 + c4) * (x + z + w) = Ca * x + c1 * x + c2 * w + c3 * x + c4 * z +
      ((1 + c2 + c4) * x + (1 + Ca + c1 + c2 + c3) * z + (1 + Ca + c1 + c3 + c4) * w) := by ring
  linarith

/-- The last algebraic step: `min {r₁ + r₂, r₃} ≤ r₁ + (r₂ r₃)^{1/2}`. -/
private lemma final_algebra {C₁ C₂ C₃ C₄ C₅ C₆ : ℝ} (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄)
    (h5 : 0 ≤ C₅) (h6 : 0 ≤ C₆) {d N X E x σ ε Y : ℝ} (hN0 : 0 ≤ N) (hE : 0 ≤ E)
    (hx : 0 ≤ x) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hY : 0 ≤ Y) (hd : d ≤ C₅ * E) (hEε : E ≤ C₆ * ε)
    (hN1 : N ≤ C₁ * (x + σ)) (hN2 : N ≤ C₂ * ε) (hX1 : X ≤ C₃ * (2 * Y + σ ^ 2)) (hX2 : X ≤ C₄ * ε ^ 2) :
    d * N + N ^ 2 + X ≤ (C₅ * C₁ + C₅ * C₁ * C₆ + 4 * C₁ ^ 2 + 2 * C₁ * C₂ + 3 * C₃ + C₄) *
      (E * x + x ^ 2 + Y + σ * ε) := by
  have hEx : 0 ≤ E * x := mul_nonneg hE hx
  have hσε : 0 ≤ σ * ε := mul_nonneg hσ hε
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have a1 : d * N ≤ C₅ * C₁ * (E * x) + C₅ * C₁ * C₆ * (σ * ε) := by
    calc d * N ≤ (C₅ * E) * N := mul_le_mul_of_nonneg_right hd hN0
      _ ≤ (C₅ * E) * (C₁ * (x + σ)) := by gcongr
      _ = C₅ * C₁ * (E * x) + C₅ * C₁ * σ * E := by ring
      _ ≤ C₅ * C₁ * (E * x) + C₅ * C₁ * σ * (C₆ * ε) := by gcongr
      _ = _ := by ring
  have a2 : N ^ 2 ≤ 4 * C₁ ^ 2 * x ^ 2 + 2 * C₁ * C₂ * (σ * ε) := by
    rcases le_total σ x with h | h
    · have hb : N ≤ C₁ * (2 * x) := hN1.trans (by gcongr; linarith)
      have := pow_le_pow_left₀ hN0 hb 2
      have h7 : 0 ≤ 2 * C₁ * C₂ * (σ * ε) := by positivity
      calc N ^ 2 ≤ _ := this
        _ = 4 * C₁ ^ 2 * x ^ 2 := by ring
        _ ≤ _ := by linarith
    · have hb : N ≤ C₁ * (2 * σ) := hN1.trans (by gcongr; linarith)
      have h7 : 0 ≤ 4 * C₁ ^ 2 * x ^ 2 := by positivity
      calc N ^ 2 = N * N := by ring
        _ ≤ (C₁ * (2 * σ)) * (C₂ * ε) := mul_le_mul hb hN2 hN0 (by positivity)
        _ = 2 * C₁ * C₂ * (σ * ε) := by ring
        _ ≤ _ := by linarith
  have a3 : X ≤ 3 * C₃ * Y + (3 * C₃ + C₄) * (σ * ε) := by
    rcases le_total (σ ^ 2) Y with h | h
    · have h7 : 0 ≤ (3 * C₃ + C₄) * (σ * ε) := by positivity
      calc X ≤ C₃ * (2 * Y + σ ^ 2) := hX1
        _ ≤ C₃ * (2 * Y + Y) := by gcongr
        _ = 3 * C₃ * Y := by ring
        _ ≤ _ := by linarith
    · have h8 : X ≤ 3 * C₃ * σ ^ 2 := by
        calc X ≤ C₃ * (2 * Y + σ ^ 2) := hX1
          _ ≤ C₃ * (2 * σ ^ 2 + σ ^ 2) := by gcongr
          _ = _ := by ring
      have h9 : X ≤ (3 * C₃ + C₄) * (σ * ε) := by
        rcases le_total σ ε with h10 | h10
        · have : σ ^ 2 ≤ σ * ε := by nlinarith
          calc X ≤ 3 * C₃ * σ ^ 2 := h8
            _ ≤ 3 * C₃ * (σ * ε) := by gcongr
            _ ≤ _ := by nlinarith
        · have : ε ^ 2 ≤ σ * ε := by nlinarith
          calc X ≤ C₄ * ε ^ 2 := hX2
            _ ≤ C₄ * (σ * ε) := by gcongr
            _ ≤ _ := by nlinarith
      have h7 : 0 ≤ 3 * C₃ * Y := by positivity
      linarith
  set k1 := C₅ * C₁
  set k2 := C₅ * C₁ * C₆
  set k3 := 4 * C₁ ^ 2
  set k4 := 2 * C₁ * C₂
  have hk1 : 0 ≤ k1 := by positivity
  have hk2 : 0 ≤ k2 := by positivity
  have hk3 : 0 ≤ k3 := by positivity
  have hk4 : 0 ≤ k4 := by positivity
  have e : (k1 + k2 + k3 + k4 + 3 * C₃ + C₄) * (E * x + x ^ 2 + Y + σ * ε) =
      (k1 * (E * x) + k2 * (σ * ε)) + (k3 * x ^ 2 + k4 * (σ * ε)) + (3 * C₃ * Y + (3 * C₃ + C₄) * (σ * ε)) +
      ((k2 + k3 + k4 + 3 * C₃ + C₄) * (E * x) + (k1 + k2 + k4 + 3 * C₃ + C₄) * x ^ 2 +
        (k1 + k2 + k3 + k4 + C₄) * Y + (k1 + k3) * (σ * ε)) := by ring
  have r : 0 ≤ (k2 + k3 + k4 + 3 * C₃ + C₄) * (E * x) + (k1 + k2 + k4 + 3 * C₃ + C₄) * x ^ 2 +
        (k1 + k2 + k3 + k4 + C₄) * Y + (k1 + k3) * (σ * ε) := by positivity
  rw [e]
  linarith

private lemma corr_measurable' {F : Ref} {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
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

private lemma one_le_cutRadius' {β t₀ t : ℝ} (hβ : 0 < β) (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t) : 1 ≤ cutRadius β t₀ t := by
  have h1 : 1 ≤ t₀ ^ β := Real.one_le_rpow ht₀ hβ.le
  have h2 : 1 ≤ Real.exp (β * (t - t₀)) := Real.one_le_exp (mul_nonneg hβ.le (by linarith))
  unfold cutRadius
  nlinarith

private lemma exp_cut_le' {κ α R : ℝ} (hκ : 0 < κ) (hα : α ≤ 1) (hR : 1 ≤ R) :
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

/-- The cut-off error `𝗓` is at most `C A R^{-α} ⟨v⟩^{m+1+α}`. -/
private lemma cut_weight_le {κ α R k a : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hR : 1 ≤ R) (ha : 1 ≤ a) :
    a ^ k * ((if κ * R ≤ a then 1 else 0) + Real.exp (-(κ * R ^ 2))) ≤
      (κ ^ (-α) + κ⁻¹) * R ^ (-α) * a ^ (k + α) := by
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : (if κ * R ≤ a then (1 : ℝ) else 0) ≤ κ ^ (-α) * R ^ (-α) * a ^ α := by
    split_ifs with h
    · have h2 : (κ * R) ^ α ≤ a ^ α := Real.rpow_le_rpow (by positivity) h hα.le
      have h3 : 0 < (κ * R) ^ α := Real.rpow_pos_of_pos (by positivity) _
      rw [← Real.mul_rpow hκ.le hR0.le, Real.rpow_neg (by positivity)]
      rw [inv_mul_eq_div, one_le_div h3]
      exact h2
    · positivity
  have h2 : Real.exp (-(κ * R ^ 2)) ≤ κ⁻¹ * R ^ (-α) * a ^ α := by
    refine (exp_cut_le' hκ hα1 hR).trans ?_
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ha hα.le)
  have h3 : a ^ (k + α) = a ^ k * a ^ α := Real.rpow_add ha0 _ _
  rw [h3]
  calc _ ≤ a ^ k * (κ ^ (-α) * R ^ (-α) * a ^ α + κ⁻¹ * R ^ (-α) * a ^ α) := by gcongr
    _ = _ := by ring

private lemma wInt_sub_le {p K K' k : ℝ} {a b : Vec3 → ℝ} (ha : PBd p K a) (hb : PBd p K' b) (hk : k < p - 3) :
    wInt k (fun v => a v - b v) ≤ wInt k a + wInt k b := by
  unfold wInt
  rw [← integral_add (ha.integrable hk) (hb.integrable hk)]
  refine integral_mono ((ha.sub hb).integrable hk) ((ha.integrable hk).add (hb.integrable hk)) fun v => ?_
  change _ ≤ ang v ^ k * |a v| + ang v ^ k * |b v|
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (ang_rpow_nonneg v k)

private lemma sqrt_le_rpow {e C α : ℝ} (he : 0 ≤ e) (heC : e ≤ C) (hC : 1 ≤ C) (hα : 0 < α) (hα2 : α ≤ 1 / 2) :
    e ^ (1 / 2 : ℝ) ≤ C * e ^ α := by
  rcases eq_or_lt_of_le he with h | h
  · rw [← h, Real.zero_rpow (by norm_num), Real.zero_rpow hα.ne', mul_zero]
  · have h1 : e ^ (1 / 2 : ℝ) = e ^ (1 / 2 - α) * e ^ α := by rw [← Real.rpow_add h]; congr 1; ring
    have h2 : e ^ (1 / 2 - α) ≤ C := by
      calc e ^ (1 / 2 - α) ≤ C ^ (1 / 2 - α) := Real.rpow_le_rpow he heC (by linarith)
        _ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC (by linarith)
        _ = C := Real.rpow_one C
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg he _)

private lemma rpow_mid_le {D : ℝ} (hD : 0 ≤ D) : D ^ (7 / 9 : ℝ) ≤ D ^ (3 / 4 : ℝ) + D := by
  have h0 : 0 ≤ D ^ (3 / 4 : ℝ) := Real.rpow_nonneg hD _
  rcases eq_or_lt_of_le hD with h | h
  · rw [← h, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
  rcases le_total D 1 with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num : (3 / 4 : ℝ) ≤ 7 / 9)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (7 / 9 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

/-- The reference lies in the box. -/
private lemma ref_parBox {c : RefConst} (hc : c.Good) {P₁ t₀ T t y : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} (hP₁ : 1 ≤ P₁)
    (hR : IsRef c t₀ T F A r) (ht : t ∈ Icc t₀ T) :
    ParBox (P₁ + c.B + c.m⁻¹) (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hmi : 0 < c.m⁻¹ := inv_pos.mpr hm
  obtain ⟨h1, h2⟩ := hR.box_τ t ht y
  obtain ⟨h3, h4⟩ := hR.box_θ t ht y
  have h5 := hR.box_u t ht y
  have hτ : 0 < F.τ t y := hm.trans_le h1
  refine ⟨inv_anti₀ hτ (by linarith), (inv_anti₀ hm h1).trans (by linarith), ?_, ?_, by linarith⟩
  · unfold e1
    rw [norm_smul, stdBasis_norm, mul_one, Real.norm_eq_abs]
    linarith
  · refine le_trans ?_ h3
    have := inv_anti₀ hmi (by linarith : c.m⁻¹ ≤ P₁ + c.B + c.m⁻¹)
    rwa [inv_inv] at this

/-- The choice of the exponent. It depends only on `p` and on the exponent `αm` in the bounds for the moments. -/
private lemma dense_exponent {p αm : ℝ} (hp : 6 < p) (hαm : αm ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ α₀ ∈ Ioc (0 : ℝ) (1 / 2), ∀ α ∈ Ioc (0 : ℝ) α₀, α ∈ Ioc (0 : ℝ) αm ∧ α ≤ 6 / 13 ∧
      growthExp p + 1 + α < p - 3 ∧ ∃ δ : ℝ, 0 < δ ∧ 3 + δ < p - 3 ∧ 2 * α ≤ δ / (1 + δ) := by
  have hmb : growthExp p ≤ (p - 2) / 2 := min_le_right _ _
  set m := growthExp p
  obtain ⟨δ, hδ, hδp⟩ : ∃ δ : ℝ, 0 < δ ∧ 3 + δ < p - 3 := ⟨(p - 6) / 2, by linarith, by linarith⟩
  have hδ' : 0 < δ / (1 + δ) := by positivity
  refine ⟨min (min αm (δ / (1 + δ) / 2)) (min (6 / 13) ((p - 4 - m) / 2)),
    ⟨lt_min (lt_min hαm.1 (by positivity)) (lt_min (by norm_num) (by linarith)),
      (min_le_left _ _).trans ((min_le_left _ _).trans hαm.2)⟩, ?_⟩
  intro α hα
  have h1 := hα.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hα.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨⟨hα.1, h1⟩, h3, by linarith, δ, hδ, hδp, by linarith⟩

set_option maxHeartbeats 2000000 in
/-- The quadratic errors for a fixed exponent `α`, from the bounds for the moments with this exponent. -/
private lemma dense_errors_of (H : CitedInputs) {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13)
    {α δ : ℝ} (hα0 : 0 < α) (hα3 : α ≤ 6 / 13) (hα4 : growthExp p + 1 + α < p - 3) (hδ : 0 < δ) (hδp : 3 + δ < p - 3)
    (hα2 : 2 * α ≤ δ / (1 + δ))
    (Hmom : ∀ W ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        0 ≤ velEnt g (F.gas t y) ∧ velEnt g (F.gas t y) ≤ C ∧
        wInt 2 (fun v => g v - F.gas t y v) ≤ C * velEnt g (F.gas t y) ^ (1 / 2 : ℝ) ∧
        wInt (growthExp p + 1) (fun v => g v - F.gas t y v) ≤ C * velEnt g (F.gas t y) ^ α) :
    ∀ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution (growthExp p) zeta₁ χ₁ →
      IsLinSolution (growthExp p) zeta₄ χ₄ → ∀ W ≥ (1 : ℝ), ∀ ρ₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        ρ₀ ≤ dens g → entProd g ≠ ⊤ →
          let e := velEnt g (F.gas t y)
          let D := (entProd g).toReal
          |err₂ F χ₁ χ₄ β t₀ t y g| ≤ C * A t y * (e ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) + D + D ^ (3 / 4 : ℝ) +
            (Real.exp (-(α * γ * (t - t₀))) + cutRadius β t₀ t ^ (-α)) * e ^ α + cutRadius β t₀ t ^ (-α)) := by
  have hm3 : growthExp p ≤ 3 := min_le_left _ _
  have hmb : growthExp p ≤ (p - 2) / 2 := min_le_right _ _
  have hm2 : 2 < growthExp p := lt_min (by norm_num) (by linarith)
  set m := growthExp p with hmdef
  have hm1 : m + 1 < p - 3 := by linarith
  intro χ₁ χ₄ h₁ h₄ W hW ρ₀ hρ₀
  have hαh : α ≤ 1 / 2 := by linarith
  have hW0 : 0 ≤ W := by linarith
  -- the constants
  obtain ⟨CE, hCE, Hmom⟩ := Hmom W hW
  obtain ⟨P₁, hP₁, Hbox⟩ := parBox_of_adm hp hW hρ₀
  have hmi : 0 < c.m⁻¹ := inv_pos.mpr hc.m_pos
  have hBB := hc.one_le_B
  have hCc1 := hc.one_le_C
  set P := P₁ + c.B + c.m⁻¹ with hPdef
  have hP : 1 ≤ P := by linarith
  obtain ⟨KM, hKM, HM⟩ := maxwellian_pbd hP (q := p) (by linarith)
  set K := W + KM with hK
  have hK0 : 0 ≤ K := by linarith
  set J : ℝ → ℝ := fun k => ∫ v : Vec3, ang v ^ (-(p - k)) with hJ
  have hJ0 : ∀ k, 0 ≤ J k := fun k => integral_nonneg fun v => ang_rpow_nonneg v _
  obtain ⟨CP, hCP, Hpar⟩ := parDist_le hP (mul_nonneg hW0 (hJ0 1))
  obtain ⟨CML, hCML, HML⟩ := wInt_maxwellian_sub_le hP (k := m + 1) (by linarith)
  obtain ⟨CD, hCD, Hdist⟩ := dist_le_entProd H (m := m) hp hp13 hW hρ₀ (by linarith) (by linarith) (by linarith)
  obtain ⟨CR, hCR, Hrel⟩ := relEnt_le_entProd H hp hp13 hW hρ₀
  obtain ⟨CL, hCL, κ, hκ, Hlin⟩ := corr_linear hc hp hp13 h₁ h₄
  obtain ⟨CB, hCB, κB, hκB, Hbd⟩ := corr_bounds hc hm2 hm3 h₁ h₄
  obtain ⟨Cc, hCc, Hcore⟩ := err₂_core (K := K) (Ca := c.C) (Cb := CB) hp hP hm2.le hm1 (by linarith) (by linarith)
  set K₂ := (W + (P + 3 * Real.pi * P + (1 + P) ^ 2 * P)) * (K * J (3 + δ)) + K * J (1 + δ) with hK₂
  have hK₂0 : 0 ≤ K₂ := by
    have := Real.pi_pos
    have := hJ0 (3 + δ)
    have := hJ0 (1 + δ)
    positivity
  set Cz := CL * (κ ^ (-α) + κ⁻¹) * ((K + K) * J (m + 1 + α)) with hCz
  have hCz0 : 0 ≤ Cz := by
    have := hJ0 (m + 1 + α)
    positivity
  set C5 := CP * CE with hC5
  set C2 := CE + CML * (C5 * CE) with hC2
  set C1 := CD * W with hC1
  set C3 := CR * W with hC3
  set C4 := 1 + CE + K₂ with hC4
  have hC50 : 0 ≤ C5 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC10 : 0 ≤ C1 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  set Cf := C5 * C1 + C5 * C1 * CE + 4 * C1 ^ 2 + 2 * C1 * C2 + 3 * C3 + C4 with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  have hCc0 : 0 ≤ Cc := by linarith
  refine ⟨1 + 2 * (Cc * Cf) + Cz, by have := mul_nonneg hCc0 hCf0; linarith, ?_⟩
  intro β γ t₀ T t y F A r g hS hd hD
  -- the data at the point
  have hR := hS.ref
  have ht := hS.t_mem
  have ht₀ := hS.t₀_ge
  have hA0 : 0 ≤ A t y := hR.A_nonneg t ht y
  have hR1 : 1 ≤ cutRadius β t₀ t := one_le_cutRadius' hS.β_pos ht₀ ht.1
  have hgb : PBd p W g := PBd.of_adm hW0 hS.adm
  have hbox : ParBox P (dens g) (meanV g) (tempV g) :=
    (Hbox g hS.adm hd).mono (by linarith) (by linarith)
  have hbox' : ParBox P (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) := ref_parBox hc hP₁ hR ht
  have hM' : PBd p K (F.gas t y) := (HM _ _ _ hbox').mono (by linarith)
  have h : LocData p P K g := ⟨hp, hP, hS.adm.nonneg, hgb.mono (by linarith), (HM _ _ _ hbox).mono (by linarith), hbox⟩
  obtain ⟨he0, heC, hF2, hFm⟩ := Hmom β γ t₀ T t y F A r g hS
  obtain ⟨g₁, g₂, hg₁, hg₂, hsp⟩ := hS.split
  have hγ : 0 < γ := by linarith [hS.β_pos, hS.β_γ]
  set s := Real.exp (-γ * (t - t₀)) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s ≤ 1 := by
    rw [hs, ← Real.exp_zero]
    have h1 : 0 ≤ γ * (t - t₀) := mul_nonneg hγ.le (by linarith [ht.1])
    exact Real.exp_le_exp.mpr (by linarith)
  have hμ0 : 0 ≤ W * s := by positivity
  have hμW : W * s ≤ W := mul_le_of_le_one_right hW0 hs1
  have hN1 := Hdist (W * s) g g₁ g₂ hμ0 hμW hS.adm hd hg₁ hg₂ hsp hD
  obtain ⟨hXi, hX1⟩ := Hrel (W * s) g g₁ g₂ hμ0 hμW hS.adm hd hg₁ hg₂ hsp hD
  have hσs : Real.exp (-(α * γ * (t - t₀))) = s ^ α := by
    rw [hs, ← Real.exp_mul]; congr 1; ring
  have hgW : ∀ᵐ v : Vec3 ∂volume, g v ≤ W := by
    filter_upwards [hgb.bd] with v hv
    have h1 : ang v ^ (-p) ≤ 1 := by
      calc ang v ^ (-p) ≤ ang v ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
        _ = 1 := Real.rpow_zero _
    calc g v ≤ |g v| := le_abs_self _
      _ ≤ W * ang v ^ (-p) := hv
      _ ≤ W * 1 := mul_le_mul_of_nonneg_left h1 hW0
      _ = W := mul_one W
  have hri : Integrable (fun v => relDensity (g v) (locMax g v)) volume := by
    refine hXi.mono' h.measurable_rel.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (h.rel_nonneg v)]
    exact le_mul_of_one_le_left (h.rel_nonneg v) (one_le_ang v)
  obtain ⟨hwi, hwb⟩ := h.rel_weight hW hδp hgW
  have hrE := h.rel_le_velEnt hbox' hM' hri
  have hX2 := interp_ang hδ hα0 hα2 (by linarith : (0 : ℝ) ≤ CE) hK₂0 h.rel_nonneg hri hXi hwi hwb hrE heC
  have hpar := Hpar p K K g _ _ _ hp h.bd hS.adm.nonneg hM' hbox hbox' (hgb.wInt_le (by linarith))
  have hML := HML _ _ _ _ _ _ hbox hbox'
  -- the correction
  obtain ⟨ζ, hζm, hζb, hζ⟩ := Hlin β t₀ T F A r hS.β_pos hS.β_le ht₀ hR t ht y
  have hζG := hζ (fun v => g v - locMax g v) h.bdG.meas h.bdG.sup_lt_top
  have hζb' : ∀ v, |ζ v| ≤ (CL * A t y * ((κ ^ (-α) + κ⁻¹) * cutRadius β t₀ t ^ (-α))) * ang v ^ (m + 1 + α) := by
    intro v
    refine (hζb v).trans ?_
    have h1 := cut_weight_le (k := m + 1) hκ hα0 (by linarith) hR1 (one_le_ang v)
    have h2 : 0 ≤ CL * A t y := by positivity
    calc _ = CL * A t y * (ang v ^ (m + 1) * ((if κ * cutRadius β t₀ t ≤ ang v then 1 else 0) +
          Real.exp (-(κ * cutRadius β t₀ t ^ 2)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  have hζi := h.bdG.integrable_mul hα4 hζm hζb'
  have hRm0 : 0 ≤ cutRadius β t₀ t ^ (-α) := Real.rpow_nonneg (by linarith) _
  have hZ : |∫ v, (g v - locMax g v) * ζ v| ≤ Cz * (A t y * cutRadius β t₀ t ^ (-α)) := by
    refine (h.bdG.abs_integral_mul_le hα4 hζb').trans ?_
    have h1 : wInt (m + 1 + α) (fun v => g v - locMax g v) ≤ (K + K) * J (m + 1 + α) := h.bdG.wInt_le hα4
    calc _ ≤ (CL * A t y * ((κ ^ (-α) + κ⁻¹) * cutRadius β t₀ t ^ (-α))) * ((K + K) * J (m + 1 + α)) := by
          gcongr
      _ = _ := by rw [hCz]; ring
  have hslope := hR.slopes t ht y
  have ha : |F.a t y| ≤ c.C * A t y := by
    have := abs_nonneg (deriv (F.τ t) y); have := abs_nonneg (F.b t y); linarith
  have hb : |F.b t y| ≤ c.C * A t y := by
    have := abs_nonneg (deriv (F.τ t) y); have := abs_nonneg (F.a t y); linarith
  have hφb : ∀ v, |corr F χ₁ χ₄ β t₀ t y v| ≤ CB * A t y * ang v ^ m := by
    intro v
    refine (Hbd β t₀ T F A r hS.β_pos hS.β_le ht₀ hR t ht y v).2.1.trans ?_
    have : min (ang v) (cutRadius β t₀ t) ^ m ≤ ang v ^ m :=
      Real.rpow_le_rpow (le_min (ang_pos v).le (by linarith)) (min_le_left _ _) (by linarith)
    gcongr
  have hcore := Hcore g F χ₁ χ₄ β t₀ t y (A t y) ζ h hbox' hM' hA0 ha hb
    (corr_measurable' h₁.smooth.continuous h₄.smooth.continuous β t₀ t y) hφb hζi hζG hXi
  -- the bound for the norm of `g - M_g` by a power of the entropy
  have hNe : wInt (m + 1) (fun v => g v - locMax g v) ≤
      wInt (m + 1) (fun v => g v - F.gas t y v) + wInt (m + 1) (fun v => locMax g v - F.gas t y v) := by
    have h1 := wInt_sub_le (h.bd.sub hM') (h.bdM.sub hM') hm1
    have h2 : (fun v => (g v - F.gas t y v) - (locMax g v - F.gas t y v)) = fun v => g v - locMax g v := by
      ext v; ring
    rwa [h2] at h1
  intro e D
  change 0 ≤ e at he0
  change e ≤ CE at heC
  set N := wInt (m + 1) (fun v => g v - locMax g v) with hN
  set X := ∫ v, ang v * relDensity (g v) (locMax g v) with hX
  set d := parDist (dens g) (meanV g) (tempV g) (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) with hddef
  set Rm := cutRadius β t₀ t ^ (-α) with hRm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hEε : e ^ (1 / 2 : ℝ) ≤ CE * e ^ α := sqrt_le_rpow he0 heC hCE hα0 hαh
  have hdE : d ≤ C5 * e ^ (1 / 2 : ℝ) := by
    calc d ≤ CP * wInt 2 (fun v => g v - F.gas t y v) := hpar
      _ ≤ CP * (CE * e ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hF2 (by linarith)
      _ = _ := by rw [hC5]; ring
  have hN2 : N ≤ C2 * e ^ α := by
    calc N ≤ CE * e ^ α + CML * d := hNe.trans (add_le_add hFm hML)
      _ ≤ CE * e ^ α + CML * (C5 * (CE * e ^ α)) := by
          gcongr
          exact hdE.trans (by gcongr)
      _ = _ := by rw [hC2]; ring
  have hN1' : N ≤ C1 * (D ^ (1 / 2 : ℝ) + s ^ α) := by
    have h1 : (W * s) ^ (1 - (m + 4) / 13) ≤ W * s ^ α := by
      rw [Real.mul_rpow hW0 hs0.le]
      have h2 : W ^ (1 - (m + 4) / 13) ≤ W := by
        calc W ^ (1 - (m + 4) / 13) ≤ W ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW (by linarith)
          _ = W := Real.rpow_one W
      have h3 : s ^ (1 - (m + 4) / 13) ≤ s ^ α := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
      have h4 : 0 ≤ s ^ (1 - (m + 4) / 13) := Real.rpow_nonneg hs0.le _
      gcongr
    have h5 : 0 ≤ D ^ (1 / 2 : ℝ) := Real.rpow_nonneg hD0 _
    calc N ≤ CD * (D ^ (1 / 2 : ℝ) + (W * s) ^ (1 - (m + 4) / 13)) := hN1
      _ ≤ CD * (W * D ^ (1 / 2 : ℝ) + W * s ^ α) := by
          gcongr
          exact le_mul_of_one_le_left h5 hW
      _ = _ := by rw [hC1]; ring
  have hY0 : 0 ≤ D ^ (3 / 4 : ℝ) + D := add_nonneg (Real.rpow_nonneg hD0 _) hD0
  have hX1' : X ≤ C3 * (2 * (D ^ (3 / 4 : ℝ) + D) + (s ^ α) ^ 2) := by
    have h1 : D ^ (1 - 2 / (13 - 4) : ℝ) ≤ D ^ (3 / 4 : ℝ) + D := by
      have := rpow_mid_le hD0
      norm_num at this ⊢
      exact this
    have h2 : s ≤ (s ^ α) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by push_cast; linarith)
    have h3 : D ≤ D ^ (3 / 4 : ℝ) + D := by have := Real.rpow_nonneg hD0 (3 / 4 : ℝ); linarith
    calc X ≤ CR * (D ^ (1 - 2 / (13 - 4) : ℝ) + D + W * s) := hX1
      _ ≤ CR * ((D ^ (3 / 4 : ℝ) + D) + (D ^ (3 / 4 : ℝ) + D) + W * (s ^ α) ^ 2) := by gcongr
      _ = CR * (2 * (D ^ (3 / 4 : ℝ) + D) + W * (s ^ α) ^ 2) := by ring
      _ ≤ CR * (W * (2 * (D ^ (3 / 4 : ℝ) + D)) + W * (s ^ α) ^ 2) := by
          have h4 : 2 * (D ^ (3 / 4 : ℝ) + D) ≤ W * (2 * (D ^ (3 / 4 : ℝ) + D)) :=
            le_mul_of_one_le_left (by linarith) hW
          exact mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) (by linarith)
      _ = _ := by rw [hC3]; ring
  have hX2' : X ≤ C4 * (e ^ α) ^ 2 := by
    have h1 : (e ^ α) ^ 2 = e ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul he0]; congr 1; push_cast; ring
    rw [h1]; exact hX2
  have hN0 : 0 ≤ N := wInt_nonneg _ _
  have hX0 : 0 ≤ X := integral_nonneg fun v => mul_nonneg (ang_pos v).le (h.rel_nonneg v)
  have hσ0 : 0 ≤ s ^ α := Real.rpow_nonneg hs0.le _
  have hε0 : 0 ≤ e ^ α := Real.rpow_nonneg he0 _
  have hE0 : 0 ≤ e ^ (1 / 2 : ℝ) := Real.rpow_nonneg he0 _
  have hx0 : 0 ≤ D ^ (1 / 2 : ℝ) := Real.rpow_nonneg hD0 _
  have hfin := final_algebra hC10 hC20 hC30 hC40 hC50 (by linarith : (0 : ℝ) ≤ CE) hN0 hE0 hx0 hσ0 hε0 hY0
    hdE hEε hN1' hN2 hX1' hX2'
  have hxD : (D ^ (1 / 2 : ℝ)) ^ 2 = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]; norm_num
  rw [hxD, ← hCf] at hfin
  rw [hσs]
  set E := e ^ (1 / 2 : ℝ)
  set ε := e ^ α
  set σ := s ^ α
  set x := D ^ (1 / 2 : ℝ)
  set y4 := D ^ (3 / 4 : ℝ)
  have hy4 : 0 ≤ y4 := Real.rpow_nonneg hD0 _
  set a := A t y
  have hEx : 0 ≤ E * x := mul_nonneg hE0 hx0
  have hσε : 0 ≤ σ * ε := mul_nonneg hσ0 hε0
  have hRε : 0 ≤ Rm * ε := mul_nonneg hRm0 hε0
  have h1 : Cc * a * (d * N + N ^ 2 + X) ≤ Cc * a * (Cf * (2 * (E * x + D + y4 + σ * ε))) := by
    refine mul_le_mul_of_nonneg_left (hfin.trans (mul_le_mul_of_nonneg_left ?_ hCf0)) (mul_nonneg hCc0 hA0)
    linarith
  have h2 : Cc * a * (Cf * (2 * (E * x + D + y4 + σ * ε))) + Cz * (a * Rm) ≤
      (1 + 2 * (Cc * Cf) + Cz) * a * (E * x + D + y4 + (σ + Rm) * ε + Rm) := by
    have e1 : (1 + 2 * (Cc * Cf) + Cz) * a * (E * x + D + y4 + (σ + Rm) * ε + Rm) =
        (Cc * a * (Cf * (2 * (E * x + D + y4 + σ * ε))) + Cz * (a * Rm)) +
          (2 * (Cc * Cf) * a * (Rm * ε + Rm) + Cz * a * (E * x + D + y4 + (σ * ε + Rm * ε)) +
            a * (E * x + D + y4 + (σ * ε + Rm * ε) + Rm)) := by ring
    have r1 : 0 ≤ 2 * (Cc * Cf) * a * (Rm * ε + Rm) := by positivity
    have r2 : 0 ≤ Cz * a * (E * x + D + y4 + (σ * ε + Rm * ε)) := by positivity
    have r3 : 0 ≤ a * (E * x + D + y4 + (σ * ε + Rm * ε) + Rm) := by positivity
    rw [e1]
    linarith
  exact (hcore.trans (add_le_add h1 hZ)).trans h2

/-- The quadratic errors where the density is bounded from below. -/
theorem dense_errors (H : CitedInputs) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) :
    ∃ α₀ ∈ Ioc (0 : ℝ) (1 / 2), ∀ {c : RefConst}, c.Good → ∀ α ∈ Ioc (0 : ℝ) α₀, ∀ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution (growthExp p) zeta₁ χ₁ →
      IsLinSolution (growthExp p) zeta₄ χ₄ → ∀ W ≥ (1 : ℝ), ∀ ρ₀ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        ρ₀ ≤ dens g → entProd g ≠ ⊤ →
          let e := velEnt g (F.gas t y)
          let D := (entProd g).toReal
          |err₂ F χ₁ χ₄ β t₀ t y g| ≤ C * A t y * (e ^ (1 / 2 : ℝ) * D ^ (1 / 2 : ℝ) + D + D ^ (3 / 4 : ℝ) +
            (Real.exp (-(α * γ * (t - t₀))) + cutRadius β t₀ t ^ (-α)) * e ^ α + cutRadius β t₀ t ^ (-α)) := by
  obtain ⟨αm, hαm, Hmom⟩ := moment_errors hp hp13
  obtain ⟨α₀, hα₀, hch⟩ := dense_exponent hp hαm
  refine ⟨α₀, hα₀, fun {c} hc α hα => ?_⟩
  obtain ⟨h1, h2, h3, δ, hδ, hδp, h4⟩ := hch α hα
  refine dense_errors_of H hc hp hp13 h1.1 h2 h3 hδ hδp h4 fun W hW => ?_
  obtain ⟨C, hC, h⟩ := Hmom hc α h1 W hW 1 one_pos
  refine ⟨C, hC, fun β γ t₀ T t y F A r g hS => ?_⟩
  obtain ⟨a1, a2, a3, a4, -, -⟩ := h β γ t₀ T t y F A r g hS
  exact ⟨a1, a2, a3, a4⟩

end GasFollowsEuler

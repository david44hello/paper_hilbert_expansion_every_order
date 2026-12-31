-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Moments

public import HilbertExpansion.Steps.ProdFast

public import GasFollowsEuler.Steps.Square

public import GasFollowsEuler.Steps.TwoTail

import Mathlib.Tactic

@[expose] public section

/-!
# The modified entropy production `𝔇_ψ` is comparable with `𝔇`, see (3.5)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma pc_quad_scale (s : ℝ) (φ g : Vec3 → ℝ) : quadForm 1 (fun v => s * φ v) g = s ^ 2 * quadForm 1 φ g := by
  unfold quadForm collDiff
  rw [mul_left_comm (s ^ 2), ← integral_const_mul (s ^ 2)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- `ρ ∫ |v - U_b| g ≤ C (ρ² r_b + 𝔇(g))`, which is [L, Lemma 7.1] in the units of the gas. -/
theorem pc_first : ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelFin g → entProd g ≠ ⊤ →
    dens g * ∫ v, ‖v - bulkCenter g‖ * g v ≤ C * (dens g ^ 2 * bulkRadius g + (entProd g).toReal) := by
  obtain ⟨C, hC, h⟩ := firstMoment_le
  refine ⟨C, hC, fun g hg hD => ?_⟩
  have hρ0 : 0 ≤ dens g := integral_nonneg hg.nonneg
  rcases hρ0.eq_or_lt with hρ | hρ
  · rw [← hρ, zero_mul]
    have : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
    have h2 : (0 : ℝ) ^ 2 * bulkRadius g = 0 := by ring
    rw [h2, zero_add]
    positivity
  have hr := bulkRadius_pos hg.nonneg hρ
  have hN := isNormal_bulkScale hg hρ
  have hE := entProd_bulkScale hg hρ
  have hs : 0 < dens g ^ 2 * bulkRadius g := by positivity
  have hE' : entProd (bulkScale g) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne'] at hE
    exact hD hE
  have hEr : (entProd g).toReal = dens g ^ 2 * bulkRadius g * (entProd (bulkScale g)).toReal := by
    rw [hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le]
  have h1 : firstMoment (bulkScale g) ≤ C * (1 + (entProd (bulkScale g)).toReal) := by
    have h2 := h _ hN
    rw [← ENNReal.ofReal_toReal hE', ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by linarith)] at h2
    have h3 : 0 ≤ C * (1 + (entProd (bulkScale g)).toReal) :=
      mul_nonneg (by linarith) (add_nonneg zero_le_one ENNReal.toReal_nonneg)
    exact (ENNReal.ofReal_le_ofReal_iff h3).mp h2
  have h4 : ∫ v, ‖v - bulkCenter g‖ * g v = dens g * (bulkRadius g * firstMoment (bulkScale g)) := by
    rw [integral_rescale hρ (bulkCenter g) hr (fun v => ‖v - bulkCenter g‖)]
    congr 1
    unfold firstMoment
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [bulkScale, mul_assoc]
  rw [h4, hEr]
  calc dens g * (dens g * (bulkRadius g * firstMoment (bulkScale g))) = dens g ^ 2 * bulkRadius g * firstMoment (bulkScale g) := by ring
    _ ≤ dens g ^ 2 * bulkRadius g * (C * (1 + (entProd (bulkScale g)).toReal)) := mul_le_mul_of_nonneg_left h1 hs.le
    _ = _ := by ring

/-- The quadratic form of a function with `|Δφ| ≤ d`. -/
theorem pc_quad {g φ : Vec3 → ℝ} (hg : VelFin g) {d : ℝ} (hd : ∀ (v w : Vec3) (σ : Sphere2), |collDiff φ v w σ.1| ≤ d) :
    quadForm 1 φ g ≤ 1 / 2 * d ^ 2 * (dens g * ∫ v, ‖v - bulkCenter g‖ * g v) := by
  obtain ⟨U, hU⟩ : ∃ U, U = bulkCenter g := ⟨_, rfl⟩
  rw [← hU]
  have hi := hg.integrable
  have hm : Integrable fun v => ‖v - U‖ * g v := by
    refine velFin_int hg (by fun_prop) (C := 1 + ‖U‖) (by positivity) fun v => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    have h1 := norm_sub_le v U
    have h2 := norm_le_ang v
    have h3 := one_le_ang_sq v
    have h4 : ang v ≤ ang v ^ 2 := le_self_pow₀ (one_le_ang v) (by norm_num)
    have h5 : ‖U‖ * 1 ≤ ‖U‖ * ang v ^ 2 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    linarith
  have h1 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 => (‖q.1.1 - U‖ * g q.1.1) * g q.1.2) collMeasure :=
    (hm.mul_prod hi).comp_fst sphereProb
  have h2 : Integrable (fun q : (Vec3 × Vec3) × Sphere2 => g q.1.1 * (‖q.1.2 - U‖ * g q.1.2)) collMeasure :=
    (hi.mul_prod hm).comp_fst sphereProb
  have e1 : ∫ q : (Vec3 × Vec3) × Sphere2, (‖q.1.1 - U‖ * g q.1.1) * g q.1.2 ∂collMeasure = (∫ v, ‖v - U‖ * g v) * dens g := by
    have h := integral_fun_fst (μ := (volume : Measure Vec3).prod volume) (ν := sphereProb)
      (f := fun p : Vec3 × Vec3 => (‖p.1 - U‖ * g p.1) * g p.2)
    rw [h, probReal_univ, one_smul]
    exact integral_prod_mul (fun v => ‖v - U‖ * g v) g
  have e2 : ∫ q : (Vec3 × Vec3) × Sphere2, g q.1.1 * (‖q.1.2 - U‖ * g q.1.2) ∂collMeasure = dens g * ∫ v, ‖v - U‖ * g v := by
    have h := integral_fun_fst (μ := (volume : Measure Vec3).prod volume) (ν := sphereProb)
      (f := fun p : Vec3 × Vec3 => g p.1 * (‖p.2 - U‖ * g p.2))
    rw [h, probReal_univ, one_smul]
    exact integral_prod_mul g (fun v => ‖v - U‖ * g v)
  have h3 : ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure ≤
      ∫ q : (Vec3 × Vec3) × Sphere2, d ^ 2 * ((‖q.1.1 - U‖ * g q.1.1) * g q.1.2 + g q.1.1 * (‖q.1.2 - U‖ * g q.1.2)) ∂collMeasure := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun q => ?_) ((h1.add h2).const_mul _) (Eventually.of_forall fun q => ?_)
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))) (sq_nonneg _)
    · have a1 : ‖q.1.1 - q.1.2‖ ≤ ‖q.1.1 - U‖ + ‖q.1.2 - U‖ := by
        have := norm_sub_le (q.1.1 - U) (q.1.2 - U)
        rwa [sub_sub_sub_cancel_right] at this
      have a2 : collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd _ _ _) 2
      have a3 : 0 ≤ g q.1.1 * g q.1.2 := mul_nonneg (hg.nonneg _) (hg.nonneg _)
      calc ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2
          ≤ (‖q.1.1 - U‖ + ‖q.1.2 - U‖) * (g q.1.1 * g q.1.2) * d ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right a1 a3) a2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
  rw [integral_const_mul, integral_add h1 h2, e1, e2] at h3
  unfold quadForm
  rw [mul_one]
  linarith

/-- (3.5) and (4.5): `𝔇_ψ` and `𝔇` are comparable, and the bound for the integral of `Q(f, f) ψ`. -/
theorem prod_compare {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ, VelFin g → entProd g ≠ ⊤ →
      prodψ P.ψ g ≠ ⊤ ∧
      (prodψ P.ψ g).toReal ≤ 3 * (entProd g).toReal + C * ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g) +
        C * ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (entProd g).toReal ∧
      (entProd g).toReal ≤ 3 * (prodψ P.ψ g).toReal + C * ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g) +
        C * ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (entProd g).toReal ∧
      |∫ v, Q g v * P.ψ v| ≤ 1 / 8 * (entProd g).toReal +
        C * ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g + (entProd g).toReal) := by
  obtain ⟨Cd, hCd, hd⟩ := collDiff_le K q
  obtain ⟨C₁, hC₁, h1⟩ := pc_first
  have hC0 : 1 ≤ Cd ^ 2 * C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCd) hC₁
  refine ⟨5 * (Cd ^ 2 * C₁), by linarith, ?_⟩
  intro ε hε δ P hP g hg hD
  obtain ⟨p, hp, W, hadm⟩ := hg
  have hg : VelFin g := ⟨p, hp, W, hadm⟩
  have hR := one_le_R hb.le hε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ v, |P.ψ v| ≤ M := by
    refine ⟨|K| * ε * (2 * ε ^ (-b)) ^ q, fun v => (hP.bound v).trans ?_⟩
    have a1 : angCut (ε ^ (-b)) v ^ q ≤ (2 * ε ^ (-b)) ^ q := pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_R hR v) q
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hε.1.le) a1 (pow_nonneg (angCut_nonneg _ _) _)
      (mul_nonneg (abs_nonneg _) hε.1.le)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = dens g ^ 2 * bulkRadius g := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ε ^ 2 * (ε ^ (-b)) ^ (2 * q) := ⟨_, rfl⟩
  have hq : quadForm 1 P.ψ g ≤ Cd ^ 2 * C₁ * X * (Z + (entProd g).toReal) := by
    have a1 := pc_quad hg (φ := P.ψ) (d := Cd * ε * (ε ^ (-b)) ^ q) fun v w σ => (hd ε hε b hb m B δ P hP v w σ).2
    have a2 := h1 g hg hD
    rw [← hZ] at a2
    have a3 : 0 ≤ Z + (entProd g).toReal := by
      rw [hZ]; exact add_nonneg (mul_nonneg (sq_nonneg _) (bulkRadius_nonneg g)) ENNReal.toReal_nonneg
    have a4 : (Cd * ε * (ε ^ (-b)) ^ q) ^ 2 = Cd ^ 2 * X := by rw [hX]; ring
    rw [a4] at a1
    have a5 : 0 ≤ Cd ^ 2 * X := by rw [hX]; have := hε.1; positivity
    calc quadForm 1 P.ψ g ≤ 1 / 2 * (Cd ^ 2 * X) * (dens g * ∫ v, ‖v - bulkCenter g‖ * g v) := a1
      _ ≤ 1 / 2 * (Cd ^ 2 * X) * (C₁ * (Z + (entProd g).toReal)) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ ≤ 1 * (Cd ^ 2 * X) * (C₁ * (Z + (entProd g).toReal)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) a5) (mul_nonneg (by linarith) a3)
      _ = _ := by ring
  have hs : ∀ s : ℝ, 0 ≤ (entProd g).toReal + 2 * (s * ∫ v, Q g v * P.ψ v) + s ^ 2 * quadForm 1 P.ψ g := by
    intro s
    have a1 := (complete_square hp one_pos hadm (φ := fun v => s * P.ψ v) (K := |s| * M) (hP.meas.const_mul s)
      (fun v => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM v) (abs_nonneg _)) hD).2.1
    rw [pc_quad_scale] at a1
    have a2 : ∫ v, Q g v * (s * P.ψ v) = s * ∫ v, Q g v * P.ψ v := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      ring
    rw [a2] at a1
    have a3 : 0 ≤ (entProdCorr 1 (fun v => s * P.ψ v) g).toReal := ENNReal.toReal_nonneg
    linarith
  obtain ⟨c1, c2, c3⟩ := complete_square hp one_pos hadm hP.meas hM hD
  have b1 := hs 4
  have b2 := hs (-4)
  have hS : 0 ≤ (prodψ P.ψ g).toReal := ENNReal.toReal_nonneg
  change entProdCorr 1 P.ψ g ≠ ⊤ ∧ _
  unfold prodψ at hS ⊢
  have e1 : 5 * (Cd ^ 2 * C₁) * ε ^ 2 * (ε ^ (-b)) ^ (2 * q) = 5 * (Cd ^ 2 * C₁ * X) := by rw [hX]; ring
  rw [e1, ← hZ]
  have hDn : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  have hY : 0 ≤ Cd ^ 2 * C₁ * X * (Z + (entProd g).toReal) := by
    have a1 : 0 ≤ X := by rw [hX]; have := hε.1; positivity
    have a3 : 0 ≤ Z := by rw [hZ]; exact mul_nonneg (sq_nonneg _) (bulkRadius_nonneg g)
    have a4 : 0 ≤ Cd ^ 2 * C₁ := by linarith
    positivity
  have e2 : 5 * (Cd ^ 2 * C₁ * X) * Z + 5 * (Cd ^ 2 * C₁ * X) * (entProd g).toReal =
      5 * (Cd ^ 2 * C₁ * X * (Z + (entProd g).toReal)) := by ring
  have e3 : 5 * (Cd ^ 2 * C₁ * X) * (Z + (entProd g).toReal) = 5 * (Cd ^ 2 * C₁ * X * (Z + (entProd g).toReal)) := by ring
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Cd ^ 2 * C₁ * X * (Z + (entProd g).toReal) := ⟨_, rfl⟩
  rw [e3, add_assoc, add_assoc, e2, ← hYd]
  rw [← hYd] at hq hY
  refine ⟨c1, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [abs_le]
    constructor <;> linarith

end HilbertExpansion

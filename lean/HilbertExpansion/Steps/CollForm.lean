-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.MomDeriv

import Mathlib.Tactic

@[expose] public section

/-!
# The collision term as an integral over the partner
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### What the imported definitions say -/

private lemma cf_vPost (v w σ : Vec3) : vPost v w σ = (1 / 2 : ℝ) • (v + w) + (‖v - w‖ / 2) • σ := by
  first
  | rfl
  | (unfold vPost; module)

private lemma cf_wPost (v w σ : Vec3) : wPost v w σ = (1 / 2 : ℝ) • (v + w) - (‖v - w‖ / 2) • σ := by
  first
  | rfl
  | (unfold wPost; module)

private lemma cf_diff (ψ : Vec3 → ℝ) (v w σ : Vec3) :
    collDiff ψ v w σ = ψ (vPost v w σ) + ψ (wPost v w σ) - ψ v - ψ w := by
  first
  | rfl
  | (unfold collDiff; ring)

private lemma cf_maxw_def (a θ : ℝ) (x : Vec3) :
    maxwellian a 0 θ x = a * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x - 0‖ ^ 2 / (2 * θ)) := by
  first
  | rfl
  | (unfold maxwellian; ring_nf)

private lemma cf_Q {g : Vec3 → ℝ} {c : Vec3}
    (hAB : Integrable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * (g (vPost c p.1 p.2.1) * g (wPost c p.1 p.2.1) - g c * g p.1)) (volume.prod sphereProb))
    (hB : Integrable fun w : Vec3 => ‖c - w‖ * g w) :
    Q g c = ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * (g (vPost c p.1 p.2.1) * g (wPost c p.1 p.2.1) - g c * g p.1) ∂(volume.prod sphereProb) := by
  have hB2 : Integrable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * g p.1 * g c) (volume.prod sphereProb) := (hB.mul_const (g c)).comp_fst sphereProb
  have hA : Integrable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * (g (vPost c p.1 p.2.1) * g (wPost c p.1 p.2.1))) (volume.prod sphereProb) := by
    refine (hAB.add hB2).congr (Eventually.of_forall fun p => ?_)
    show ‖c - p.1‖ * (g (vPost c p.1 p.2.1) * g (wPost c p.1 p.2.1) - g c * g p.1) + ‖c - p.1‖ * g p.1 * g c = _
    ring
  have e1 : Qplus g g c = ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * (g (vPost c p.1 p.2.1) * g (wPost c p.1 p.2.1)) ∂(volume.prod sphereProb) := (integral_prod _ hA).symm
  have e2 : (∫ p : Vec3 × Sphere2, ‖c - p.1‖ * g p.1 * g c ∂(volume.prod sphereProb)) = nu g c * g c := by
    have h1 := integral_fun_fst (μ := (volume : Measure Vec3)) (ν := sphereProb) (fun w : Vec3 => ‖c - w‖ * g w * g c)
    rw [probReal_univ, one_smul] at h1
    exact h1.trans (integral_mul_const (g c) (fun w : Vec3 => ‖c - w‖ * g w))
  have e3 := integral_sub hA hB2
  unfold Q
  rw [e1, mul_comm (g c), ← e2, ← e3]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show ‖c - p.1‖ * (g (vPost c p.1 p.2.1) * g (wPost c p.1 p.2.1)) - ‖c - p.1‖ * g p.1 * g c = _
  ring

/-! ### The conservation of energy -/

private lemma cf_energy (v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1‖ ^ 2 + ‖wPost v w σ.1‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have hσ : ‖σ.1‖ = 1 := mem_sphere_zero_iff_norm.1 σ.2
  rw [cf_vPost, cf_wPost]
  obtain ⟨a, ha⟩ : ∃ a : Vec3, a = (1 / 2 : ℝ) • (v + w) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Vec3, b = (‖v - w‖ / 2) • σ.1 := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have h1 := parallelogram_law_with_norm ℝ a b
  have h2 := parallelogram_law_with_norm ℝ v w
  have na : ‖a‖ = 1 / 2 * ‖v + w‖ := by
    rw [ha, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have nb : ‖b‖ = ‖v - w‖ / 2 := by
    rw [hb, norm_smul, hσ, mul_one, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by norm_num))]
  rw [na, nb] at h1
  linear_combination h1 + (1 / 2) * h2

private lemma cf_maxw (a θ : ℝ) (v : Vec3) :
    maxwellian a 0 θ v = maxwellian a 0 θ 0 * Real.exp (-(‖v‖ ^ 2 * (2 * θ)⁻¹)) := by
  have e0 : -‖(0 : Vec3) - 0‖ ^ 2 / (2 * θ) = 0 := by simp
  have e1 : -‖v - 0‖ ^ 2 / (2 * θ) = -(‖v‖ ^ 2 * (2 * θ)⁻¹) := by
    rw [sub_zero, div_eq_mul_inv, neg_mul]
  rw [cf_maxw_def a θ v, cf_maxw_def a θ 0, e0, e1, Real.exp_zero, mul_one]

private lemma cf_max_post (a θ : ℝ) (v w : Vec3) (σ : Sphere2) :
    maxwellian a 0 θ (vPost v w σ.1) * maxwellian a 0 θ (wPost v w σ.1) = maxwellian a 0 θ v * maxwellian a 0 θ w := by
  have e := cf_energy v w σ
  have h1 := cf_maxw a θ (vPost v w σ.1)
  have h2 := cf_maxw a θ (wPost v w σ.1)
  have h3 := cf_maxw a θ v
  have h4 := cf_maxw a θ w
  have h : Real.exp (-(‖vPost v w σ.1‖ ^ 2 * (2 * θ)⁻¹)) * Real.exp (-(‖wPost v w σ.1‖ ^ 2 * (2 * θ)⁻¹)) =
      Real.exp (-(‖v‖ ^ 2 * (2 * θ)⁻¹)) * Real.exp (-(‖w‖ ^ 2 * (2 * θ)⁻¹)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    linear_combination (-(2 * θ)⁻¹) * e
  rw [h1, h2, h3, h4]
  linear_combination (maxwellian a 0 θ 0) ^ 2 * h

/-- The integrand at one point. -/
private lemma cf_point (F : Approx) (t y : ℝ) (c w : Vec3) (σ : Sphere2) :
    F.gas t y (vPost c w σ.1) * F.gas t y (wPost c w σ.1) - F.gas t y c * F.gas t y w =
      F.gas t y c * (F.gas t y w * (Real.exp (collDiff (F.ψ t y) c w σ.1) - 1)) := by
  have hm := cf_max_post (F.ρ t y) (F.θ t y) c w σ
  have hd := cf_diff (F.ψ t y) c w σ.1
  have he : Real.exp (F.ψ t y c) * Real.exp (F.ψ t y w) * Real.exp (collDiff (F.ψ t y) c w σ.1) =
      Real.exp (F.ψ t y (vPost c w σ.1)) * Real.exp (F.ψ t y (wPost c w σ.1)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    rw [hd]
    ring
  have hg : ∀ x : Vec3, F.gas t y x = maxwellian (F.ρ t y) 0 (F.θ t y) x * Real.exp (F.ψ t y x) := fun x => rfl
  rw [hg (vPost c w σ.1), hg (wPost c w σ.1), hg c, hg w]
  linear_combination
    (Real.exp (F.ψ t y (vPost c w σ.1)) * Real.exp (F.ψ t y (wPost c w σ.1))) * hm -
      maxwellian (F.ρ t y) 0 (F.θ t y) c * maxwellian (F.ρ t y) 0 (F.θ t y) w * he

/-! ### Continuity -/

private lemma cf_psi_cont {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) : Continuous (F.ψ t y) := by
  have h0 : ExpBound k.K ε k.q F (t, y) := (hF.ψ_near t ht y).self_of_nhds
  have h1 : Continuous (F.ψ₀ t y) := by
    refine continuous_iff_continuousAt.2 fun c => ?_
    have h2 : ContinuousAt (fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) (((t, y) : ℝ × ℝ), c) :=
      (h0 c).1.continuousAt
    have h3 : ContinuousAt (fun x : Vec3 => (((t, y) : ℝ × ℝ), x)) c :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact ContinuousAt.comp (f := fun x : Vec3 => (((t, y) : ℝ × ℝ), x))
      (g := fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) h2 h3
  have h4 : Continuous fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / F.Rs) :=
    Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.div_const _))
  show Continuous fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c
  exact h4.mul h1

private lemma cf_gas_meas (F : Approx) (t y : ℝ) (hψ : Continuous (F.ψ t y)) : Measurable (F.gas t y) := by
  have e : F.gas t y = fun c : Vec3 => maxwellian (F.ρ t y) 0 (F.θ t y) 0 *
      Real.exp (-(‖c‖ ^ 2 * (2 * F.θ t y)⁻¹)) * Real.exp (F.ψ t y c) := by
    funext c
    have h : F.gas t y c = maxwellian (F.ρ t y) 0 (F.θ t y) c * Real.exp (F.ψ t y c) := rfl
    rw [h, ← cf_maxw (F.ρ t y) (F.θ t y) c]
  have h1 : Continuous fun c : Vec3 => Real.exp (-(‖c‖ ^ 2 * (2 * F.θ t y)⁻¹)) :=
    Real.continuous_exp.comp ((continuous_norm.pow 2).mul continuous_const).neg
  rw [e]
  exact ((continuous_const.mul h1).mul (Real.continuous_exp.comp hψ)).measurable

/-! ### The kernel is integrable -/

private lemma cf_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun w : Vec3 => Real.exp (-(b * ‖w‖ ^ 2))) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (2 * b)⁻¹ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    positivity
  have hb2 : (2 * θ)⁻¹ = b := by
    rw [hθ, mul_inv, inv_inv]
    ring
  have h := gauss_int hθ0
  have h1 := gauss_mass hθ0
  have hA : maxwellian 1 0 θ 0 ≠ 0 := by
    intro h0
    have hz : ∀ v : Vec3, maxwellian 1 0 θ v = 0 := fun v => by
      rw [cf_maxw 1 θ v, h0, zero_mul]
    have h2 : (∫ v : Vec3, maxwellian 1 0 θ v) = 0 := by
      simp only [hz, integral_zero]
    exact zero_ne_one (h2.symm.trans h1)
  refine (h.const_mul (maxwellian 1 0 θ 0)⁻¹).congr (Eventually.of_forall fun w => ?_)
  show (maxwellian 1 0 θ 0)⁻¹ * maxwellian 1 0 θ w = Real.exp (-(b * ‖w‖ ^ 2))
  rw [cf_maxw 1 θ w, inv_mul_cancel_left₀ hA, hb2, mul_comm (‖w‖ ^ 2) b]

private lemma cf_ker_le {b : ℝ} (hb : 0 < b) (c w : Vec3) :
    ‖c - w‖ * Real.exp (-(b * ‖w‖ ^ 2)) ≤ (‖c‖ + 1 + 2 / b) * Real.exp (-(b / 2 * ‖w‖ ^ 2)) := by
  have h1 := norm_sub_le c w
  have hc := norm_nonneg c
  have hw := norm_nonneg w
  have hd : 0 ≤ 2 / b := (div_pos two_pos hb).le
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = b / 2 * ‖w‖ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have h2 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h3 : ‖w‖ ^ 2 = 2 / b * s := by
    have e : 2 / b * (b / 2 * ‖w‖ ^ 2) = b * b⁻¹ * ‖w‖ ^ 2 := by ring
    rw [hs, e, mul_inv_cancel₀ hb.ne', one_mul]
  have h4 : ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by nlinarith only [sq_nonneg (‖w‖ - 1), hw]
  have h5 : ‖c - w‖ ≤ (‖c‖ + 1 + 2 / b) * Real.exp s := by
    have h6 : ‖c - w‖ ≤ ‖c‖ + 1 + 2 / b * s := by linarith only [h1, h3, h4]
    have h7 : 0 ≤ (‖c‖ + 1) * s := mul_nonneg (by linarith only [hc]) hs0
    have h8 : ‖c - w‖ ≤ (‖c‖ + 1 + 2 / b) * (1 + s) := by
      have e : (‖c‖ + 1 + 2 / b) * (1 + s) = ‖c‖ + 1 + 2 / b * s + (‖c‖ + 1) * s + 2 / b := by ring
      rw [e]
      linarith only [h6, h7, hd]
    exact h8.trans (mul_le_mul_of_nonneg_left h2 (by linarith only [hc, hd]))
  have e1 : Real.exp (-(b * ‖w‖ ^ 2)) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add, hs]
    refine congrArg Real.exp ?_
    ring
  have e2 : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h9 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (Real.exp_pos (-s)).le (Real.exp_pos (-s)).le)
  have e3 : (‖c‖ + 1 + 2 / b) * Real.exp s * (Real.exp (-s) * Real.exp (-s)) =
      (‖c‖ + 1 + 2 / b) * Real.exp (-s) := by
    linear_combination ((‖c‖ + 1 + 2 / b) * Real.exp (-s)) * e2
  rw [e1, ← hs]
  exact h9.trans e3.le

private lemma cf_ker {b : ℝ} (hb : 0 < b) (c : Vec3) :
    Integrable (fun w : Vec3 => ‖c - w‖ * Real.exp (-(b * ‖w‖ ^ 2))) := by
  have h := (cf_gauss (half_pos hb)).const_mul (‖c‖ + 1 + 2 / b)
  have hc : Continuous fun w : Vec3 => ‖c - w‖ * Real.exp (-(b * ‖w‖ ^ 2)) :=
    (continuous_const.sub continuous_id).norm.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)).neg)
  refine h.mono' hc.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  show ‖‖c - w‖ * Real.exp (-(b * ‖w‖ ^ 2))‖ ≤ (‖c‖ + 1 + 2 / b) * Real.exp (-(b / 2 * ‖w‖ ^ 2))
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  exact cf_ker_le hb c w

/-! ### The integrand -/

private lemma cf_meas {g ψ : Vec3 → ℝ} (hg : Measurable g) (hψ : Measurable ψ) (c : Vec3) :
    Measurable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * (g p.1 * (Real.exp (collDiff ψ c p.1 p.2.1) - 1))) := by
  have hσ : Continuous fun p : Vec3 × Sphere2 => (p.2.1 : Vec3) := continuous_subtypeVal.comp continuous_snd
  have hn : Continuous fun p : Vec3 × Sphere2 => ‖c - p.1‖ := (continuous_const.sub continuous_fst).norm
  have h1 : Continuous fun p : Vec3 × Sphere2 => (1 / 2 : ℝ) • (c + p.1) :=
    (continuous_const.add continuous_fst).const_smul (1 / 2 : ℝ)
  have h2 : Continuous fun p : Vec3 × Sphere2 => (‖c - p.1‖ / 2) • (p.2.1 : Vec3) := (hn.div_const 2).smul hσ
  have hv : Measurable fun p : Vec3 × Sphere2 => vPost c p.1 p.2.1 := by
    simp only [cf_vPost]
    exact (h1.add h2).measurable
  have hw : Measurable fun p : Vec3 × Sphere2 => wPost c p.1 p.2.1 := by
    simp only [cf_wPost]
    exact (h1.sub h2).measurable
  have hd : Measurable fun p : Vec3 × Sphere2 => collDiff ψ c p.1 p.2.1 := by
    simp only [cf_diff]
    exact (((hψ.comp hv).add (hψ.comp hw)).sub measurable_const).sub (hψ.comp measurable_fst)
  exact hn.measurable.mul ((hg.comp measurable_fst).mul ((Real.measurable_exp.comp hd).sub measurable_const))

private lemma cf_exp_le {ψ : Vec3 → ℝ} {C : ℝ} (hψ : ∀ w, |ψ w| ≤ C) (v w σ : Vec3) :
    |Real.exp (collDiff ψ v w σ) - 1| ≤ Real.exp (4 * C) + 1 := by
  have h1 := (abs_le.1 (hψ (vPost v w σ))).2
  have h2 := (abs_le.1 (hψ (wPost v w σ))).2
  have h3 := (abs_le.1 (hψ v)).1
  have h4 := (abs_le.1 (hψ w)).1
  have h5 : collDiff ψ v w σ ≤ 4 * C := by
    rw [cf_diff]
    linarith only [h1, h2, h3, h4]
  have h6 := Real.exp_le_exp.2 h5
  have h7 := Real.exp_pos (collDiff ψ v w σ)
  have h8 := Real.exp_pos (4 * C)
  exact abs_le.2 ⟨by linarith only [h7, h8], by linarith only [h6]⟩

private lemma cf_int {g ψ : Vec3 → ℝ} {C β : ℝ} (hβ : 0 < β) (hg : Measurable g) (hψ : Measurable ψ) (h0 : ∀ w, 0 ≤ g w)
    (hb : ∀ w, g w ≤ C * Real.exp (-(β * ‖w‖ ^ 2))) (hC : ∀ w, |ψ w| ≤ C) (c : Vec3) :
    Integrable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * (g p.1 * (Real.exp (collDiff ψ c p.1 p.2.1) - 1)))
      (volume.prod sphereProb) := by
  have hdom : Integrable (fun p : Vec3 × Sphere2 =>
      (Real.exp (4 * C) + 1) * C * (‖c - p.1‖ * Real.exp (-(β * ‖p.1‖ ^ 2)))) (volume.prod sphereProb) :=
    ((cf_ker hβ c).comp_fst sphereProb).const_mul _
  refine hdom.mono' (cf_meas hg hψ c).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  show ‖‖c - p.1‖ * (g p.1 * (Real.exp (collDiff ψ c p.1 p.2.1) - 1))‖ ≤
    (Real.exp (4 * C) + 1) * C * (‖c - p.1‖ * Real.exp (-(β * ‖p.1‖ ^ 2)))
  have e : ‖‖c - p.1‖ * (g p.1 * (Real.exp (collDiff ψ c p.1 p.2.1) - 1))‖ =
      ‖c - p.1‖ * (g p.1 * |Real.exp (collDiff ψ c p.1 p.2.1) - 1|) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (c - p.1)), abs_of_nonneg (h0 p.1)]
  have h1 : g p.1 * |Real.exp (collDiff ψ c p.1 p.2.1) - 1| ≤
      C * Real.exp (-(β * ‖p.1‖ ^ 2)) * (Real.exp (4 * C) + 1) :=
    mul_le_mul (hb p.1) (cf_exp_le hC c p.1 p.2.1) (abs_nonneg _) ((h0 p.1).trans (hb p.1))
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (c - p.1))
  rw [e]
  refine h2.trans (le_of_eq ?_)
  ring

/-- The collision term of `F = M e^ψ`: `Q(F, F)(c) = F(c) ∫∫ |c - w| F(w) (e^{Δψ} - 1) dσ dw`. -/
theorem coll_form {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    Integrable (fun p : Vec3 × Sphere2 => ‖c - p.1‖ * (F.gas t y p.1 * (Real.exp (collDiff (F.ψ t y) c p.1 p.2.1) - 1))) (volume.prod sphereProb) ∧
      Q (F.gas t y) c = F.gas t y c * ∫ p : Vec3 × Sphere2, ‖c - p.1‖ * (F.gas t y p.1 * (Real.exp (collDiff (F.ψ t y) c p.1 p.2.1) - 1)) ∂(volume.prod sphereProb) := by
  obtain ⟨C, _, β, hβ, h⟩ := pre_gas k.K k.C₀ k.q
  have hp := (h k ⟨rfl, rfl, rfl⟩ T ε U F hF t ht y).self_of_nhds
  have hψ := cf_psi_cont hF ht y
  have h0 : ∀ w : Vec3, 0 ≤ F.gas t y w := fun w => (hp w).2.1.le
  have hC : ∀ w : Vec3, |F.ψ t y w| ≤ C := fun w => (hp w).2.2.1
  have hb : ∀ w : Vec3, F.gas t y w ≤ C * Real.exp (-(β * ‖w‖ ^ 2)) := fun w => (hp w).2.2.2.1
  have hi := cf_int hβ (cf_gas_meas F t y hψ) hψ.measurable h0 hb hC c
  refine ⟨hi, ?_⟩
  have he : ∀ p : Vec3 × Sphere2, ‖c - p.1‖ * (F.gas t y (vPost c p.1 p.2.1) * F.gas t y (wPost c p.1 p.2.1) - F.gas t y c * F.gas t y p.1) =
      F.gas t y c * (‖c - p.1‖ * (F.gas t y p.1 * (Real.exp (collDiff (F.ψ t y) c p.1 p.2.1) - 1))) := fun p => by
    linear_combination ‖c - p.1‖ * cf_point F t y c p.1 p.2
  have hAB := (hi.const_mul (F.gas t y c)).congr (Eventually.of_forall fun p => (he p).symm)
  have hB : Integrable fun w : Vec3 => ‖c - w‖ * F.gas t y w := by
    refine ((cf_ker hβ c).const_mul C).mono' ((continuous_const.sub continuous_id).norm.measurable.mul (cf_gas_meas F t y hψ)).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    show ‖‖c - w‖ * F.gas t y w‖ ≤ C * (‖c - w‖ * Real.exp (-(β * ‖w‖ ^ 2)))
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (h0 w))]
    calc ‖c - w‖ * F.gas t y w ≤ ‖c - w‖ * (C * Real.exp (-(β * ‖w‖ ^ 2))) := mul_le_mul_of_nonneg_left (hb w) (norm_nonneg _)
      _ = _ := by ring
  rw [cf_Q hAB hB, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall he)

end HilbertExpansion

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Series

public import HilbertExpansion.Steps.FirstFields

public import HilbertExpansion.Steps.FirstExp

import Mathlib.Tactic

@[expose] public section

/-!
# The first step of the expansion exists for every smooth flow
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma ez_coef_zero (f : ℝ → ℝ) : coef 0 f = f 0 := by
  unfold coef; rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]

private lemma ez_coef_one {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) : coef 1 f = d := by
  unfold coef; rw [iteratedDeriv_one, h.deriv, Nat.factorial_one, Nat.cast_one, div_one]

/-- The series with the fields of the flow and the first correction. -/
private noncomputable def ezSeries (G : Ref) (χ₁ χ₄ : Vec3 → ℝ) : Series where
  τ := fun _ => G.τ
  u := fun _ => G.u
  θ := fun _ => G.θ
  ψ := fun _ t y c => firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) c

private lemma ez_first (G : Ref) (χ₁ χ₄ : Vec3 → ℝ) :
    firstApprox G χ₁ χ₄ 1 1 = ⟨G.τ, G.u, G.θ, fun t y c => firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) c, 1⟩ := by
  unfold firstApprox; simp only [one_mul]

private lemma ez_sums (G : Ref) (χ₁ χ₄ : Vec3 → ℝ) (e : ℝ) : (ezSeries G χ₁ χ₄).τs 0 e = G.τ ∧ (ezSeries G χ₁ χ₄).us 0 e = G.u ∧ (ezSeries G χ₁ χ₄).θs 0 e = G.θ ∧
    (ezSeries G χ₁ χ₄).ψs (0 + 1) e = fun t y c => e * firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext t y
  · unfold Series.τs; simp [ezSeries]
  · unfold Series.us; simp [ezSeries]
  · unfold Series.θs; simp [ezSeries]
  · funext c; unfold Series.ψs; simp [ezSeries]

private lemma ez_diff (e : ℝ) (φ : Vec3 → ℝ) (v w σ : Vec3) : collDiff (fun c => e * φ c) v w σ = e * collDiff φ v w σ := by unfold collDiff; ring

private lemma ez_euler {T m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hG : FlowUnit T m B K U G X) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) (c : Vec3) :
    -((deriv (fun s => G.τ s y) t + (G.τ t y)⁻¹ * c 0 * deriv (G.τ t) y) / G.τ t y) +
        (‖c‖ ^ 2 / (2 * G.θ t y) - 3 / 2) * ((deriv (fun s => G.θ s y) t + (G.τ t y)⁻¹ * c 0 * deriv (G.θ t) y) / G.θ t y) +
        (deriv (fun s => G.u s y) t + (G.τ t y)⁻¹ * c 0 * deriv (G.u t) y) * (c 0 / G.θ t y) =
      (G.τ t y)⁻¹ * deriv (G.u t) y * (c 0 ^ 2 - ‖c‖ ^ 2 / 3) / G.θ t y + (G.τ t y)⁻¹ * deriv (G.θ t) y / G.θ t y ^ 2 * (c 0 * (‖c‖ ^ 2 / 2 - 5 / 2 * G.θ t y)) := by
  have hτ : G.τ t y ≠ 0 := (hG.m_pos.trans_le (hG.box_τ t ht y).1).ne'
  have hθ : G.θ t y ≠ 0 := (hG.m_pos.trans_le (hG.box_θ t ht y).1).ne'
  have h1 : deriv (fun s => G.τ s y) t = deriv (G.u t) y := hG.mass t ht y
  have h2 : deriv (fun s => G.θ s y) t = -(2 / 3) * (G.θ t y / G.τ t y) * deriv (G.u t) y := hG.energy t ht y
  have d1 := (mix_sections ((hG.smooth_θ t ht y).differentiableAt (by norm_num))).2.hasDerivAt
  have d2 := (mix_sections ((hG.smooth_τ t ht y).differentiableAt (by norm_num))).2.hasDerivAt
  have h3 : deriv (fun s => G.u s y) t = -((deriv (G.θ t) y * G.τ t y - G.θ t y * deriv (G.τ t) y) / G.τ t y ^ 2) := by
    have h4 : deriv (fun s => G.u s y) t + deriv (G.pres t) y = 0 := hG.momentum t ht y
    have h5 : deriv (G.pres t) y = (deriv (G.θ t) y * G.τ t y - G.θ t y * deriv (G.τ t) y) / G.τ t y ^ 2 := (d1.fun_div d2 hτ).deriv
    linarith only [h4, h5]
  rw [h1, h2, h3]
  field_simp
  ring

/-- **The first step of Lemma 2.2.** For every smooth flow of Euler there is an expansion of the order zero for the fields, with its function `ψ_1`: it solves the equation (2.1) at the
first order, it is orthogonal to `1`, `c`, `|c|²`, and it grows at most like a power of `⟨c⟩`. -/
theorem expansion_zero (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) : ∃ X : Series, IsExpansion T U X 0 := by
  obtain ⟨m, B, K, G, Xm, hG⟩ := flowUnit_exists hU
  obtain ⟨χ₁, χ₄, hχ₁, hχ₄⟩ := exists_linSolutions₂ H (m := 3) (by norm_num)
  have h₁ := hχ₁.toIsLinSolution
  have h₄ := hχ₄.toIsLinSolution
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hF := ez_first G χ₁ χ₄
  obtain ⟨C, hC, hexp⟩ := first_exp hG h₁ h₄
  have hexp := hexp 1 h1 1
  rw [hF] at hexp
  simp only [div_one] at hexp
  have hlin := fun {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) => first_lin hG h₁ h₄ h1 1 hF.symm (t := t) (by rwa [div_one]) y
  have hsum := ez_sums G χ₁ χ₄
  refine ⟨ezSeries G χ₁ χ₄, ?_⟩
  refine
    { smooth_τ := fun _ _ => hG.smooth_τ, smooth_u := fun _ _ => hG.smooth_u, smooth_θ := fun _ _ => hG.smooth_θ
      flow := fun t ht x => (first_mass hU hG t ht x).2
      mass := fun _ _ => hG.mass
      far := ⟨K + 1, fun j a b => absurd (a.trans b) (by norm_num), fun _ _ _ t ht y hy c => (hexp t ht y).2 hy c⟩
      growth := ⟨3 * C, 3, fun _ _ _ t ht y => ?_⟩
      fields := fun j hj hj' t ht y => ?_
      eq := fun j hj t ht y c => ?_ }
  · filter_upwards [(hexp t ht y).1] with p hp
    intro c
    obtain ⟨a1, a2, a3, a4⟩ := hp c
    refine ⟨a1, ?_⟩
    simp only [mul_one, one_pow] at a2 a3 a4
    refine (add_le_add (add_le_add a2 a3) a4).trans (le_of_eq ?_)
    ring
  · obtain rfl : j = 1 := le_antisymm hj' hj
    obtain ⟨o1, o2, o3⟩ := (hlin ht y).2
    have hco : ∀ c, coef 1 (fun e => (ezSeries G χ₁ χ₄).pert 0 e t y c) = maxwellian (G.τ t y)⁻¹ 0 (G.θ t y) c * firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) c := by
      intro c
      refine ez_coef_one ?_
      have h5 : (fun e => (ezSeries G χ₁ χ₄).pert 0 e t y c) = fun e =>
          maxwellian (G.τ t y)⁻¹ 0 (G.θ t y) c * (Real.exp (e * firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) c) - 1) := by
        funext e
        obtain ⟨s1, -, s3, s4⟩ := hsum e
        unfold Series.pert
        rw [s1, s3, s4]
      rw [h5]
      have h6 := (((hasDerivAt_id (0 : ℝ)).mul_const (firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) c)).exp.sub_const 1).const_mul (maxwellian (G.τ t y)⁻¹ 0 (G.θ t y) c)
      simp only [id, zero_mul, Real.exp_zero, one_mul] at h6
      exact h6
    simp only [hco]
    refine ⟨fun i => ?_, ?_⟩
    · cases i with
      | none => simp only [wt, one_mul]; exact o1
      | some i => refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) (o2 i); exact mul_comm _ _
    · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun c => ?_)) o3
      exact mul_comm _ _
  · obtain rfl : j = 0 := Nat.le_zero.1 hj
    have hco : ∀ (w : Vec3) (σ : Sphere2), coef (0 + 1) (fun e => (ezSeries G χ₁ χ₄).coll 0 e t y c w σ) =
        maxwellian (G.τ t y)⁻¹ 0 (G.θ t y) w * collDiff (firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y)) c w σ.1 := by
      intro w σ
      refine ez_coef_one ?_
      have h5 : (fun e => (ezSeries G χ₁ χ₄).coll 0 e t y c w σ) = fun e => maxwellian (G.τ t y)⁻¹ 0 (G.θ t y) w * Real.exp (e * firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) w) *
          (Real.exp (e * collDiff (firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y)) c w σ.1) - 1) := by
        funext e
        obtain ⟨s1, -, s3, s4⟩ := hsum e
        unfold Series.coll
        rw [s1, s3, s4, ez_diff]
      rw [h5]
      have a1 := (((hasDerivAt_id (0 : ℝ)).mul_const (firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y) w)).exp).const_mul (maxwellian (G.τ t y)⁻¹ 0 (G.θ t y) w)
      have a2 := ((hasDerivAt_id (0 : ℝ)).mul_const (collDiff (firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y)) c w σ.1)).exp.sub_const 1
      have a3 := a1.mul a2
      simp only [id, zero_mul, Real.exp_zero, one_mul, mul_one, sub_self, mul_zero, zero_add] at a3
      exact a3
    have hL := (hlin ht y).1 c
    have hR : (∫ w : Vec3, ∫ σ : Sphere2, ‖c - w‖ * coef (0 + 1) (fun e => (ezSeries G χ₁ χ₄).coll 0 e t y c w σ) ∂sphereProb) =
        -linL (maxwellian (G.τ t y)⁻¹ 0 (G.θ t y)) (firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y)) c := by
      unfold linL
      rw [neg_neg]
      refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae (Eventually.of_forall fun σ => ?_))
      show ‖c - w‖ * coef (0 + 1) (fun e => (ezSeries G χ₁ χ₄).coll 0 e t y c w σ) = _
      rw [hco w σ]; ring
    have hL' : linL (maxwellian (G.τ t y)⁻¹ 0 (G.θ t y)) (firstExp χ₁ χ₄ (G.a t y) (G.b t y) (G.θ t y)) c = -((G.τ t y)⁻¹ * deriv (G.u t) y * (c 0 ^ 2 - ‖c‖ ^ 2 / 3) / G.θ t y +
        (G.τ t y)⁻¹ * deriv (G.θ t) y / G.θ t y ^ 2 * (c 0 * (‖c‖ ^ 2 / 2 - 5 / 2 * G.θ t y))) := hL
    rw [hR, hL', neg_neg, ez_coef_zero, ← ez_euler hG ht y c]
    obtain ⟨s1, s2, s3, s4⟩ := hsum 0
    have s5 : (ezSeries G χ₁ χ₄).ψs (0 + 1) 0 = fun _ _ _ => 0 := by rw [s4]; funext t y c; exact zero_mul _
    unfold Series.transport Series.drift
    rw [s1, s2, s3, s5]
    simp only [deriv_const, mul_zero, add_zero]
    have h7 : fderiv ℝ (fun _ : Vec3 => (0 : ℝ)) c e1 = 0 := by simp
    rw [h7, sub_zero]

end HilbertExpansion

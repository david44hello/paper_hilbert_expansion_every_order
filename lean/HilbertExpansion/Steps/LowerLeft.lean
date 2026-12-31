-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

import Mathlib.Tactic

@[expose] public section

/-!
# The state on the left, and a Maxwellian is determined by fast particles
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Two parabolas that agree at three points -/

private lemma lf_poly {B B' p q u u' a : ℝ} (hp : 0 < p)
    (h0 : B - (a - u) ^ 2 * p = B' - (a - u') ^ 2 * q)
    (h1 : B - (a + 1 - u) ^ 2 * p = B' - (a + 1 - u') ^ 2 * q)
    (h2 : B - (a + 2 - u) ^ 2 * p = B' - (a + 2 - u') ^ 2 * q) :
    p = q ∧ u = u' ∧ B = B' := by
  have hpq : p = q := by
    linear_combination (-1 / 2 : ℝ) * h0 + h1 + (-1 / 2 : ℝ) * h2
  rw [← hpq] at h0 h1
  have hu0 : (u - u') * p = 0 := by
    linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h0
  have hu : u = u' := by
    rcases mul_eq_zero.mp hu0 with h | h
    · linarith only [h]
    · exact absurd h hp.ne'
  refine ⟨hpq, hu, ?_⟩
  rw [hu] at h0
  linarith only [h0]

private lemma lf_log {A A' u u' θ θ' s : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (h : A * Real.exp (-(s - u) ^ 2 / (2 * θ)) = A' * Real.exp (-(s - u') ^ 2 / (2 * θ'))) :
    Real.log A - (s - u) ^ 2 * (2 * θ)⁻¹ = Real.log A' - (s - u') ^ 2 * (2 * θ')⁻¹ := by
  have h1 : Real.log (A * Real.exp (-(s - u) ^ 2 / (2 * θ))) =
      Real.log A + -(s - u) ^ 2 / (2 * θ) := by
    rw [Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp]
  have h2 : Real.log (A' * Real.exp (-(s - u') ^ 2 / (2 * θ'))) =
      Real.log A' + -(s - u') ^ 2 / (2 * θ') := by
    rw [Real.log_mul hA'.ne' (Real.exp_ne_zero _), Real.log_exp]
  have h3 : Real.log A + -(s - u) ^ 2 / (2 * θ) = Real.log A' + -(s - u') ^ 2 / (2 * θ') := by
    rw [← h1, ← h2, h]
  have h4 : -(s - u) ^ 2 / (2 * θ) = -((s - u) ^ 2 * (2 * θ)⁻¹) := by
    rw [div_eq_mul_inv, neg_mul]
  have h5 : -(s - u') ^ 2 / (2 * θ') = -((s - u') ^ 2 * (2 * θ')⁻¹) := by
    rw [div_eq_mul_inv, neg_mul]
  rw [h4, h5] at h3
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h3

private lemma lf_core {A A' u u' θ θ' a : ℝ} (hA : 0 < A) (hA' : 0 < A')
    (hθ : 0 < θ)
    (h : ∀ s : ℝ, a ≤ s →
      A * Real.exp (-(s - u) ^ 2 / (2 * θ)) = A' * Real.exp (-(s - u') ^ 2 / (2 * θ'))) :
    θ = θ' ∧ u = u' ∧ A = A' := by
  have hp : 0 < (2 * θ)⁻¹ := inv_pos.mpr (mul_pos two_pos hθ)
  have h0 := lf_log hA hA' (h a le_rfl)
  have h1 := lf_log hA hA' (h (a + 1) (by linarith))
  have h2 := lf_log hA hA' (h (a + 2) (by linarith))
  obtain ⟨e1', e2', e3'⟩ := lf_poly hp h0 h1 h2
  have h3 : 2 * θ = 2 * θ' := inv_injective e1'
  refine ⟨by linarith only [h3], e2', ?_⟩
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr hA) (Set.mem_Ioi.mpr hA') e3'

/-! ### The Maxwellian on the axis -/

private lemma lf_e1_zero : (e1 : Vec3) 0 = 1 := by
  first
  | (simp [e1, stdBasis]; done)
  | (simp [e1, stdBasis, Pi.single_apply]; done)
  | (simp [e1, stdBasis, PiLp.single_apply]; done)
  | (unfold e1 stdBasis; rfl)
  | (norm_num [e1, stdBasis]; done)

private lemma lf_e1_one : (e1 : Vec3) 1 = 0 := by
  first
  | (simp [e1, stdBasis]; done)
  | (simp [e1, stdBasis, Pi.single_apply]; done)
  | (simp [e1, stdBasis, PiLp.single_apply]; done)
  | (unfold e1 stdBasis; rfl)
  | (norm_num [e1, stdBasis]; done)

private lemma lf_e1_two : (e1 : Vec3) 2 = 0 := by
  first
  | (simp [e1, stdBasis]; done)
  | (simp [e1, stdBasis, Pi.single_apply]; done)
  | (simp [e1, stdBasis, PiLp.single_apply]; done)
  | (unfold e1 stdBasis; rfl)
  | (norm_num [e1, stdBasis]; done)

private lemma lf_e1_norm : ‖(e1 : Vec3)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, lf_e1_zero, lf_e1_one, lf_e1_two]
  norm_num

private lemma lf_coord (s : ℝ) : (s • e1 : Vec3) 0 = s := by
  have h : (s • e1 : Vec3) 0 = s * (e1 : Vec3) 0 := by
    first
    | rfl
    | simp
  rw [h, lf_e1_zero, mul_one]

private lemma lf_dist (s u : ℝ) : ‖(s • e1 - u • e1 : Vec3)‖ ^ 2 = (s - u) ^ 2 := by
  rw [← sub_smul, norm_smul, lf_e1_norm, mul_one, Real.norm_eq_abs, sq_abs]

/-- On the axis the Maxwellian is `ρ k(θ) exp (-(s - u)² / (2θ))` with a positive factor `k(θ)`. -/
private lemma lf_gas : ∃ k : ℝ → ℝ, (∀ θ : ℝ, 0 < θ → 0 < k θ) ∧
    ∀ S : State, 0 < S.θ → ∀ s : ℝ,
      S.gas (s • e1) = S.ρ * k S.θ * Real.exp (-(s - S.u) ^ 2 / (2 * S.θ)) := by
  first
  | refine ⟨fun θ => maxwellian 1 (0 : Vec3) θ 0, ?_, ?_⟩
    · intro θ hθ
      simp only [maxwellian]
      positivity
    · intro S hS s
      have h := lf_dist s S.u
      have h0 : ‖(0 - 0 : Vec3)‖ ^ 2 = 0 := by simp
      change maxwellian S.ρ (S.u • e1) S.θ (s • e1) =
        S.ρ * maxwellian 1 (0 : Vec3) S.θ 0 * Real.exp (-(s - S.u) ^ 2 / (2 * S.θ))
      unfold maxwellian
      rw [h, h0]
      simp only [neg_zero, zero_div, mul_zero, zero_mul, Real.exp_zero, mul_one, one_mul]
      first
      | done
      | ring
      | (ring_nf; done)

private lemma lf_ext {S S' : State} (hρ : S.ρ = S'.ρ) (hu : S.u = S'.u) (hθ : S.θ = S'.θ) :
    S = S' := by
  exact State.ext hρ hu hθ

/-! ### What is used of the flow -/

private lemma lf_time {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) : 0 ≤ T := by
  exact hU.T_pos.le

private lemma lf_left {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ S : State, ∀ x ≤ -L₀, U 0 x = S := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, lf_time hU⟩
  obtain ⟨S, hS⟩ := hU.left
  exact ⟨S, fun x hx => hS 0 h0 x hx⟩

private lemma lf_pos {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : 0 < (U t x).ρ ∧ 0 < (U t x).θ := by
  exact hU.pos t ht x

/-! ### The theorem -/

/-- The state of the flow on the left side, and: a Maxwellian of the flow that agrees with this state for all large `v₁` is this state. -/
theorem lower_flow_left {T L₀ : ℝ} {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U) :
    ∃ (S : State) (L : ℝ), (∀ x ≤ -L, U 0 x = S) ∧
      ∀ t ∈ Icc 0 T, ∀ x a : ℝ,
        (∀ v : Vec3, a ≤ v 0 → (U t x).gas v = S.gas v) → U t x = S := by
  obtain ⟨S, hS⟩ := lf_left hU
  refine ⟨S, L₀, hS, ?_⟩
  intro t ht x a h
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, lf_time hU⟩
  have hSpos : 0 < S.ρ ∧ 0 < S.θ := by
    have h0 := lf_pos hU h00 (-L₀)
    rw [hS (-L₀) le_rfl] at h0
    exact h0
  obtain ⟨hρ, hθ⟩ := lf_pos hU ht x
  obtain ⟨k, hk, hg⟩ := lf_gas
  have heq : ∀ s : ℝ, a ≤ s →
      (U t x).ρ * k (U t x).θ * Real.exp (-(s - (U t x).u) ^ 2 / (2 * (U t x).θ)) =
        S.ρ * k S.θ * Real.exp (-(s - S.u) ^ 2 / (2 * S.θ)) := by
    intro s hs
    have hv : a ≤ (s • e1 : Vec3) 0 := by
      rw [lf_coord]
      exact hs
    exact (hg (U t x) hθ s).symm.trans ((h (s • e1) hv).trans (hg S hSpos.2 s))
  obtain ⟨h1, h2, h3⟩ := lf_core (mul_pos hρ (hk _ hθ)) (mul_pos hSpos.1 (hk _ hSpos.2)) hθ heq
  have h4 : (U t x).ρ = S.ρ := by
    rw [h1] at h3
    exact mul_right_cancel₀ (hk _ hSpos.2).ne' h3
  exact lf_ext h4 h2 h1

end HilbertExpansion

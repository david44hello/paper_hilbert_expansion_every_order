-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ChangeRef

public import BoltzmannRelaxation.Proofs.PartB_Core

public import BoltzmannRelaxation.Proofs.PartB_L1

import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

/-!
# Tools for Theorem 1.2: Maxwellians

Maxwellians with parameters in a box, integrals over the velocity, and the entropy relative to Maxwellians whose
parameters depend on `x`.
-/

namespace GasFollowsEuler

namespace SFlow

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Maxwellians with parameters in a box -/

theorem norm_sub_e1_sq (v : Vec3) (u : ℝ) : ‖v - u • e1‖ ^ 2 = ‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm]
  unfold e1
  rw [inner_stdBasis_left, stdBasis_norm, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The logarithm of a Maxwellian as a function of its parameters. -/
noncomputable def gasLog (ρ u θ : ℝ) (v : Vec3) : ℝ :=
  Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - (‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2) / (2 * θ)

theorem gas_eq_exp {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = Real.exp (gasLog S.ρ S.u S.θ v) := by
  have h2 : 0 < 2 * Real.pi * S.θ := by positivity
  unfold State.gas maxwellian gasLog
  have e1 : Real.exp (Real.log (2 * Real.pi * S.θ) * (-(3 : ℝ) / 2)) =
      (Real.exp (3 / 2 * Real.log (2 * Real.pi * S.θ)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [norm_sub_e1_sq, Real.exp_sub, Real.exp_sub, Real.exp_log hρ, Real.rpow_def_of_pos h2, e1, neg_div,
    Real.exp_neg]
  simp only [div_eq_mul_inv]

theorem inBox_θ_pos {m B : ℝ} (hm : 0 < m) {S : State} (h : S.InBox m B) : 0 < S.θ := hm.trans_le h.2.2.2.1

theorem inBox_ρ_pos {m B : ℝ} (hm : 0 < m) {S : State} (h : S.InBox m B) : 0 < S.ρ := hm.trans_le h.1

theorem gas_meas (S : State) : Measurable S.gas := core_M_meas _ _ _

/-- A Maxwellian with parameters in a box lies between two fixed Gaussians. -/
theorem box_gas_between {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v,
      c * maxwellian 1 0 (m / 2) v ≤ S.gas v ∧ S.gas v ≤ C * maxwellian 1 0 (2 * B) v := by
  have hB0 : 0 < B := by linarith
  let N : ℝ → ℝ := fun θ => (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hN : ∀ θ, 0 < θ → 0 < N θ := fun θ hθ => by unfold N; positivity
  have hNanti : ∀ a b, 0 < a → a ≤ b → N b ≤ N a := by
    intro a b ha hab
    unfold N
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have hcancel : ∀ a n e : ℝ, 0 < n → a / n * (n * e) = a * e := by
    intro a n e hn
    field_simp
  refine ⟨m * N B * Real.exp (-(B ^ 2 / m)) / N (m / 2), by
    have := hN B hB0; have := hN (m / 2) (by positivity); positivity,
    B * N m * Real.exp (B / 2) / N (2 * B), by
    have := hN m hm; have := hN (2 * B) (by positivity); positivity, ?_⟩
  intro S hS v
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hρ : 0 < S.ρ := hm.trans_le h1
  have hθ : 0 < S.θ := hm.trans_le h4
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hu2 : S.u ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hsq := norm_sub_e1_sq v S.u
  have hcr : |2 * S.u * v 0| ≤ S.u ^ 2 * 2 + ‖v‖ ^ 2 / 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h6 : |S.u| * |v 0| ≤ |S.u| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg _)
    nlinarith [sq_nonneg (2 * |S.u| - ‖v‖), sq_abs S.u]
  have hcr2 : |2 * S.u * v 0| ≤ S.u ^ 2 + ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h6 : |S.u| * |v 0| ≤ |S.u| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg _)
    nlinarith [sq_nonneg (|S.u| - ‖v‖), sq_abs S.u]
  have hlo : ‖v‖ ^ 2 / 2 - B ^ 2 ≤ ‖v - S.u • e1‖ ^ 2 := by
    rw [hsq]; nlinarith [abs_le.1 hcr]
  have hup : ‖v - S.u • e1‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * B ^ 2 := by
    rw [hsq]; nlinarith [abs_le.1 hcr2]
  have hx : 0 ≤ ‖v - S.u • e1‖ ^ 2 := sq_nonneg _
  have hgas : S.gas v = S.ρ * N S.θ * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) := rfl
  have hG : ∀ θ, maxwellian 1 0 θ v = N θ * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
    intro θ; unfold maxwellian N; rw [sub_zero, one_mul]
  have hNm := hN (m / 2) (by positivity)
  have hNB := hN (2 * B) (by positivity)
  rw [hgas, hG, hG]
  constructor
  · have h7 : m * N B * Real.exp (-(B ^ 2 / m)) / N (m / 2) *
        (N (m / 2) * Real.exp (-‖v‖ ^ 2 / (2 * (m / 2)))) =
        m * N B * Real.exp (-(B ^ 2 / m) + -‖v‖ ^ 2 / (2 * (m / 2))) := by
      rw [Real.exp_add, hcancel _ _ _ hNm]; ring
    rw [h7]
    have hNn := (hN B hB0).le
    have h8 : m * N B ≤ S.ρ * N S.θ := mul_le_mul h1 (hNanti _ _ hθ h5) hNn hρ.le
    apply mul_le_mul h8 _ (Real.exp_pos _).le (mul_nonneg hρ.le (hN _ hθ).le)
    apply Real.exp_le_exp.2
    have h9 : ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ (2 * ‖v‖ ^ 2 + 2 * B ^ 2) / (2 * m) := by
      apply div_le_div₀ (by positivity) hup (by positivity) (by linarith)
    have h10 : (2 * ‖v‖ ^ 2 + 2 * B ^ 2) / (2 * m) = B ^ 2 / m + ‖v‖ ^ 2 / (2 * (m / 2)) := by
      field_simp; ring
    rw [neg_div, neg_div]
    linarith
  · have h7 : B * N m * Real.exp (B / 2) / N (2 * B) * (N (2 * B) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * B)))) =
        B * N m * Real.exp (B / 2 + -‖v‖ ^ 2 / (2 * (2 * B))) := by
      rw [Real.exp_add, hcancel _ _ _ hNB]; ring
    rw [h7]
    have h8 : S.ρ * N S.θ ≤ B * N m := mul_le_mul h2 (hNanti _ _ hm h4) (hN _ hθ).le hB0.le
    apply mul_le_mul h8 _ (Real.exp_pos _).le (mul_nonneg hB0.le (hN _ hm).le)
    apply Real.exp_le_exp.2
    have h9 : ‖v - S.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by
      apply div_le_div_of_nonneg_left hx (by positivity) (by linarith)
    have h10 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B) := by
      apply div_le_div_of_nonneg_right hlo (by positivity)
    have h11 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) = ‖v‖ ^ 2 / (2 * (2 * B)) - B / 2 := by
      field_simp
    rw [neg_div, neg_div]
    linarith

theorem box_gas_le {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℝ) (hk : 0 ≤ k) :
    ∃ A > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, ang v ^ k * S.gas v ≤ A := by
  obtain ⟨_, _, C, hC, h⟩ := box_gas_between hm hB
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound k 1 (2 * B) 0 hk one_pos (by linarith)
  refine ⟨C * K, by positivity, ?_⟩
  intro S hS v
  have ha : 0 ≤ ang v ^ k := Real.rpow_nonneg (ang_pos v).le _
  calc ang v ^ k * S.gas v ≤ ang v ^ k * (C * maxwellian 1 0 (2 * B) v) := mul_le_mul_of_nonneg_left (h S hS v).2 ha
    _ = C * (ang v ^ k * maxwellian 1 0 (2 * B) v) := by ring
    _ ≤ C * K := mul_le_mul_of_nonneg_left (hb v) hC.le

theorem box_gas_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (inBox_ρ_pos hm hS) (inBox_θ_pos hm hS) _ _

theorem abs_exp_sub_le (x y : ℝ) : |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
  have key : ∀ a b : ℝ, b ≤ a → |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
    intro a b hab
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h3 := Real.exp_pos a
    have h4 := Real.exp_pos b
    nlinarith [mul_nonneg (sub_nonneg.2 hab) h4.le, mul_le_mul_of_nonneg_left h1 h3.le]
  rcases le_total y x with h | h
  · exact key x y h
  · rw [abs_sub_comm, abs_sub_comm x y, add_comm]; exact key y x h

theorem abs_log_sub_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have key : ∀ x y : ℝ, a ≤ x → a ≤ y → y ≤ x → |Real.log x - Real.log y| ≤ |x - y| / a := by
    intro x y hx hy hxy
    have hy0 := ha.trans_le hy
    have hx0 := ha.trans_le hx
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy0 hxy)), abs_of_nonneg (sub_nonneg.2 hxy),
      ← Real.log_div hx0.ne' hy0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.2 hxy) ha hy)
  rcases le_total y x with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x hy hx h

/-- Maxwellians with parameters in a box depend Lipschitz continuously on the parameters, in every weighted norm. -/
theorem box_gas_dist {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℝ) (hk : 0 ≤ k) :
    ∃ C > (0 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v,
      ang v ^ k * |S.gas v - S'.gas v| ≤ C * stateDist S S' := by
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB (k + 2) (by linarith)
  let D := 1 / m + 3 / 2 / m + 2 * B / m + 2 * B ^ 2 / m ^ 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * (2 * A), by positivity, ?_⟩
  intro S S' hS hS' v
  have hρ := inBox_ρ_pos hm hS
  have hθ := inBox_θ_pos hm hS
  have hρ' := inBox_ρ_pos hm hS'
  have hθ' := inBox_θ_pos hm hS'
  have hav := ang_pos v
  have hav1 := one_le_ang v
  have hsq := ang_sq v
  have hv0 : |v 0| ≤ ang v := core_coord_le v
  have hvsq : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [hsq]; linarith
  have h1 : |gasLog S.ρ S.u S.θ v - gasLog S'.ρ S'.u S'.θ v| ≤ D * stateDist S S' * ang v ^ 2 := by
    have e1 := abs_log_sub_le hm hS.1 hS'.1
    have e2 : |Real.log (2 * Real.pi * S.θ) - Real.log (2 * Real.pi * S'.θ)| ≤ |S.θ - S'.θ| / m := by
      rw [Real.log_mul (by positivity) hθ.ne', Real.log_mul (by positivity) hθ'.ne', add_sub_add_left_eq_sub]
      exact abs_log_sub_le hm hS.2.2.2.1 hS'.2.2.2.1
    have hu := hS.2.2.1
    have hu' := hS'.2.2.1
    have e3 : |(‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ)| ≤
        (2 * B / m * |S.u - S'.u| + 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ|) * ang v ^ 2 := by
      have g0 : (‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ) =
          (S.u - S'.u) * (S.u + S'.u - 2 * v 0) / (2 * S.θ) +
            (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) * (S'.θ - S.θ) / (2 * S.θ * S'.θ) := by
        field_simp
        ring
      rw [g0]
      refine (abs_add_le _ _).trans ?_
      have g1 : |(S.u - S'.u) * (S.u + S'.u - 2 * v 0) / (2 * S.θ)| ≤ 2 * B / m * |S.u - S'.u| * ang v ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * S.θ)]
        have g2 : |S.u + S'.u - 2 * v 0| ≤ 4 * B * ang v ^ 2 := by
          have : |S.u + S'.u - 2 * v 0| ≤ |S.u| + |S'.u| + 2 * |v 0| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_two]
            linarith [abs_add_le S.u S'.u]
          nlinarith [mul_le_mul hB hav1 zero_le_one (by linarith)]
        rw [div_le_iff₀ (by positivity)]
        have g3 : 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * m) ≤ 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * S.θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hS.2.2.2.1]
        refine le_trans ?_ g3
        have g4 : 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * m) = |S.u - S'.u| * (4 * B * ang v ^ 2) := by
          field_simp; ring
        rw [g4]
        exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)
      have g5 : |(‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) * (S'.θ - S.θ) / (2 * S.θ * S'.θ)| ≤
          2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * S.θ * S'.θ), ← norm_sub_e1_sq,
          abs_of_nonneg (sq_nonneg _), norm_sub_e1_sq, abs_sub_comm S'.θ]
        have g6 : ‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2 ≤ 4 * B ^ 2 * ang v ^ 2 := by
          have q1 : |2 * S'.u * v 0| ≤ 2 * B * ang v := by
            rw [abs_mul, abs_mul, abs_two]
            have := mul_le_mul hu' hv0 (abs_nonneg _) (by linarith)
            linarith
          have q2 : S'.u ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
          have q3 := abs_le.1 q1
          have q4 : 1 ≤ ang v ^ 2 := by nlinarith
          have q5 : 1 ≤ B ^ 2 := by nlinarith
          have q6 : ang v ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_left (by positivity) q5
          have q7 : B ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_right (by positivity) q4
          have q8 : 2 * B * ang v ≤ B ^ 2 + ang v ^ 2 := by nlinarith [sq_nonneg (B - ang v)]
          nlinarith
        rw [div_le_iff₀ (by positivity)]
        have g3 : 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * m * m) ≤
            2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * S.θ * S'.θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hS'.2.2.2.1 hm.le (by positivity)
          linarith [hS.2.2.2.1]
        refine le_trans ?_ g3
        have g4 : 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * m * m) =
            (4 * B ^ 2 * ang v ^ 2) * |S.θ - S'.θ| := by
          field_simp; ring
        rw [g4]
        exact mul_le_mul_of_nonneg_right g6 (abs_nonneg _)
      calc _ ≤ _ := add_le_add g1 g5
        _ = _ := by ring
    have e4 : gasLog S.ρ S.u S.θ v - gasLog S'.ρ S'.u S'.θ v =
        (Real.log S.ρ - Real.log S'.ρ) - 3 / 2 * (Real.log (2 * Real.pi * S.θ) - Real.log (2 * Real.pi * S'.θ)) -
        ((‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ)) := by
      unfold gasLog; ring
    rw [e4]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have q4 : 1 ≤ ang v ^ 2 := by nlinarith
    have hd1 := abs_nonneg (S.ρ - S'.ρ)
    have hd2 := abs_nonneg (S.u - S'.u)
    have hd3 := abs_nonneg (S.θ - S'.θ)
    have f1 : |S.ρ - S'.ρ| / m ≤ 1 / m * stateDist S S' * ang v ^ 2 := by
      have : |S.ρ - S'.ρ| ≤ stateDist S S' * ang v ^ 2 := by
        unfold stateDist; nlinarith
      calc _ ≤ (stateDist S S' * ang v ^ 2) / m := div_le_div_of_nonneg_right this hm.le
        _ = _ := by ring
    have f2 : 3 / 2 * (|S.θ - S'.θ| / m) ≤ 3 / 2 / m * stateDist S S' * ang v ^ 2 := by
      have : |S.θ - S'.θ| ≤ stateDist S S' * ang v ^ 2 := by
        unfold stateDist; nlinarith
      calc _ ≤ 3 / 2 * ((stateDist S S' * ang v ^ 2) / m) := by gcongr
        _ = _ := by ring
    have f3 : (2 * B / m * |S.u - S'.u| + 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ|) * ang v ^ 2 ≤
        (2 * B / m + 2 * B ^ 2 / m ^ 2) * stateDist S S' * ang v ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have t1 : |S.u - S'.u| ≤ stateDist S S' := by unfold stateDist; linarith
      have t2 : |S.θ - S'.θ| ≤ stateDist S S' := by unfold stateDist; linarith
      rw [add_mul]
      gcongr
    have : D * stateDist S S' * ang v ^ 2 = 1 / m * stateDist S S' * ang v ^ 2 + 3 / 2 / m * stateDist S S' * ang v ^ 2 +
        (2 * B / m + 2 * B ^ 2 / m ^ 2) * stateDist S S' * ang v ^ 2 := by unfold D; ring
    rw [this]
    linarith
  have h2 := abs_exp_sub_le (gasLog S.ρ S.u S.θ v) (gasLog S'.ρ S'.u S'.θ v)
  rw [← gas_eq_exp hρ hθ, ← gas_eq_exp hρ' hθ'] at h2
  have hsd : 0 ≤ stateDist S S' := by unfold stateDist; positivity
  have ha : 0 ≤ ang v ^ k := Real.rpow_nonneg hav.le _
  have hs := (box_gas_pos hm hS v).le
  have hs' := (box_gas_pos hm hS' v).le
  have hak : ang v ^ (k + 2) = ang v ^ k * ang v ^ 2 := by
    rw [Real.rpow_add hav, Real.rpow_two]
  calc ang v ^ k * |S.gas v - S'.gas v|
      ≤ ang v ^ k * (D * stateDist S S' * ang v ^ 2 * (S.gas v + S'.gas v)) := by
        apply mul_le_mul_of_nonneg_left _ ha
        exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
    _ = D * stateDist S S' * (ang v ^ (k + 2) * S.gas v + ang v ^ (k + 2) * S'.gas v) := by rw [hak]; ring
    _ ≤ D * stateDist S S' * (A + A) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (hAb S hS v) (hAb S' hS' v)) (by positivity)
    _ = _ := by ring

theorem dens_gas {S : State} (hθ : 0 < S.θ) : dens S.gas = S.ρ := integral_maxwellian hθ _

theorem integrable_ang_mul_of_le {A : ℝ} {g : Vec3 → ℝ} (hg : Measurable g) {k : ℝ} (hk : k + 3 < 6)
    (h : ∀ᵐ v : Vec3, ang v ^ (6 : ℝ) * |g v| ≤ A) : Integrable (fun v => ang v ^ k * |g v|) := by
  have hi := (integrable_ang_rpow_neg (α := 6 - k) (by linarith)).const_mul A
  have hmeas : Measurable (fun v => ang v ^ k * |g v|) := (core_ang_meas.pow_const _).mul (core_meas_abs hg)
  apply hi.mono' hmeas.aestronglyMeasurable
  filter_upwards [h] with v hv
  have hav := ang_pos v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hav.le _) (abs_nonneg _))]
  have h1 := core_weight_unwrap hv
  calc ang v ^ k * |g v| ≤ ang v ^ k * (A * ang v ^ (-6 : ℝ)) := by gcongr
    _ = A * (ang v ^ k * ang v ^ (-6 : ℝ)) := by ring
    _ = A * ang v ^ (-(6 - k)) := by rw [← Real.rpow_add hav]; congr 2; ring

theorem massFlux_gas {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) {S : State} (hS : S.InBox m B) :
    massFlux S.gas = S.ρ * S.u := by
  have hθ := inBox_θ_pos hm hS
  have h := integral_maxwellian_smul (ρ := S.ρ) hθ (S.u • e1)
  have h1 : (∫ v : Vec3, S.gas v • v) = S.ρ • (S.u • e1) := h
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB 6 (by norm_num)
  have hm1 := gas_meas S
  have hi : Integrable (fun v : Vec3 => S.gas v • v) := by
    have h2 := integrable_ang_mul_of_le (k := 1) hm1 (by norm_num) (Eventually.of_forall fun v => by
      rw [abs_of_nonneg (box_gas_pos hm hS v).le]; exact hAb S hS v)
    apply h2.mono' (by fun_prop)
    filter_upwards with v
    rw [norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_ang v) (abs_nonneg _)
  have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm hi
  rw [h1] at h3
  have h4 : massFlux S.gas = ∫ v : Vec3, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (S.gas v • v) := by
    unfold massFlux
    apply integral_congr_ae
    filter_upwards with v
    simp [mul_comm]
  rw [h4, h3]
  simp [e1, stdBasis]

/-! ### Integrals over the velocity -/

/-- The integral of `⟨v⟩^{-5}`. -/
noncomputable def velConst : ℝ := ∫ v : Vec3, ang v ^ (-5 : ℝ)

theorem velConst_nonneg : 0 ≤ velConst := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _

theorem vel_bounds {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : Measurable g)
    (h : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ W) :
    Integrable g ∧ Integrable (fun v : Vec3 => v 0 * g v) ∧ |dens g| ≤ W * velConst ∧ |massFlux g| ≤ W * velConst := by
  have hi : Integrable (fun v : Vec3 => W * ang v ^ (-5 : ℝ)) :=
    (integrable_ang_rpow_neg (α := 5) (by norm_num)).const_mul W
  have h1 : ∀ᵐ v : Vec3, ang v * |g v| ≤ W * ang v ^ (-5 : ℝ) := by
    filter_upwards [h] with v hv
    have ha := ang_pos v
    have ha1 := one_le_ang v
    have h2 : ang v ^ (6 : ℝ) * |g v| ≤ W := by
      refine le_trans ?_ hv
      gcongr
    have h3 : ang v * |g v| = ang v ^ (-5 : ℝ) * (ang v ^ (6 : ℝ) * |g v|) := by
      rw [← mul_assoc, ← Real.rpow_add ha]
      norm_num
    rw [h3, mul_comm W]
    gcongr
  have h4 : ∀ᵐ v : Vec3, ‖g v‖ ≤ W * ang v ^ (-5 : ℝ) := by
    filter_upwards [h1] with v hv
    refine le_trans ?_ hv
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)
  have h5 : ∀ᵐ v : Vec3, ‖v 0 * g v‖ ≤ W * ang v ^ (-5 : ℝ) := by
    filter_upwards [h1] with v hv
    refine le_trans ?_ hv
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (core_coord_le v) (abs_nonneg _)
  have hc : W * velConst = ∫ v : Vec3, W * ang v ^ (-5 : ℝ) := (integral_const_mul _ _).symm
  refine ⟨hi.mono' hg.aestronglyMeasurable h4, hi.mono' (by fun_prop) h5, ?_, ?_⟩
  · rw [hc]; exact norm_integral_le_of_norm_le hi h4
  · rw [hc]; exact norm_integral_le_of_norm_le hi h5

theorem phase_slice {p W : ℝ} (hW : 0 ≤ W) {g : Phase → ℝ} (h : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |g (x, v)| ≤ W := by
  have h1 : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g z| ≤ W := by
    have h2 : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := by
      unfold phaseNorm
      exact ae_le_essSup ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
    filter_upwards [h2] with z hz
    exact (ENNReal.ofReal_le_ofReal_iff hW).1 (hz.trans h)
  rw [Measure.volume_eq_prod] at h1
  exact Measure.ae_ae_of_ae_prod h1

theorem measurable_dens {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => dens (fun v => f q.1 (q.2, v))) := by
  have h : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2)) :=
    (hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem measurable_massFlux {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => massFlux (fun v => f q.1 (q.2, v))) := by
  have h : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => q.2 0 * f q.1.1 (q.1.2, q.2)) :=
    ((by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0).mul
      (hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))).stronglyMeasurable
  exact h.integral_prod_right.measurable

/-- The difference of the densities and of the fluxes is bounded by a weighted distance. -/
theorem moment_diff {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) {S : State} (hS : S.InBox m B) {g : Vec3 → ℝ}
    (hg : Integrable g) (hg' : Integrable (fun v : Vec3 => v 0 * g v)) :
    ENNReal.ofReal |dens g - S.ρ| ≤ (∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g v - S.gas v|)) ∧
    ENNReal.ofReal |massFlux g - S.ρ * S.u| ≤ (∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g v - S.gas v|)) := by
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB 7 (by norm_num)
  obtain ⟨h1, h2, -, -⟩ := vel_bounds (p := 7) (by norm_num) hA.le (gas_meas S) (Eventually.of_forall fun v => by
    rw [abs_of_nonneg (box_gas_pos hm hS v).le]; exact hAb S hS v)
  constructor
  · rw [← dens_gas (inBox_θ_pos hm hS)]
    unfold dens
    rw [← integral_sub hg h1, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) ?_)
    exact one_le_pow₀ (one_le_ang v)
  · rw [← massFlux_gas hm hB hS]
    unfold massFlux
    rw [← integral_sub hg' h2, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
    rw [Real.eNorm_eq_ofReal_abs, ← mul_sub, abs_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have h3 := one_le_ang v
    exact (core_coord_le v).trans (by nlinarith)

/-! ### The entropy relative to Maxwellians that depend on `x` -/

/-- The parameters are measurable functions of `x`. -/
def StateMeas (S : ℝ → State) : Prop :=
  Measurable (fun x => (S x).ρ) ∧ Measurable (fun x => (S x).u) ∧ Measurable (fun x => (S x).θ)

theorem gas_field_meas {S : ℝ → State} (hS : StateMeas S) : Measurable (fun z : Phase => (S z.1).gas z.2) := by
  obtain ⟨h1, h2, h3⟩ := hS
  have h1' : Measurable fun z : Phase => (S z.1).ρ := h1.comp measurable_fst
  have h2' : Measurable fun z : Phase => (S z.1).u := h2.comp measurable_fst
  have h3' : Measurable fun z : Phase => (S z.1).θ := h3.comp measurable_fst
  have h4 : Measurable fun z : Phase => (S z.1).u • e1 := h2'.smul_const e1
  have h5 : Measurable fun z : Phase => ‖z.2 - (S z.1).u • e1‖ ^ 2 := ((measurable_snd.sub h4).norm).pow_const 2
  unfold State.gas maxwellian
  exact (h1'.mul ((h3'.const_mul (2 * Real.pi)).pow_const (-(3 : ℝ) / 2))).mul
    (Real.measurable_exp.comp (h5.neg.div (h3'.const_mul 2)))

theorem relDensity_meas {g k : Phase → ℝ} (hg : Measurable g) (hk : Measurable k) :
    Measurable (fun z => relDensity (g z) (k z)) := by
  unfold relDensity
  fun_prop

theorem relEnt_eq {S : ℝ → State} (hS : StateMeas S) {g : Phase → ℝ} (hg : Measurable g) :
    relEnt g (fun z => (S z.1).gas z.2) =
      ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v)) := by
  unfold relEnt
  rw [Measure.volume_eq_prod, lintegral_prod _ (relDensity_meas hg (gas_field_meas hS)).ennreal_ofReal.aemeasurable]

theorem relEnt_change {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (S S' : ℝ → State) (g : Phase → ℝ), StateMeas S → StateMeas S' → (∀ x, (S x).InBox m B) →
      (∀ x, (S' x).InBox m B) → Measurable g → (∀ z, 0 ≤ g z) → ∀ e D : ℝ, 0 ≤ e → 0 ≤ D →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e →
      (∫⁻ x, ENNReal.ofReal (stateDist (S x) (S' x) ^ 2)) ≤ ENNReal.ofReal D →
        relEnt g (fun z => (S' z.1).gas z.2) ≤ ENNReal.ofReal (C * e + C * D) := by
  obtain ⟨C, hC, h⟩ := change_reference hm hB
  refine ⟨C, hC, fun S S' g hS hS' hb hb' hg hg0 e D he hD h1 h2 => ?_⟩
  have hC0 : 0 ≤ C := by linarith
  have hsd : Measurable fun x => stateDist (S x) (S' x) := by
    obtain ⟨a1, a2, a3⟩ := hS
    obtain ⟨b1, b2, b3⟩ := hS'
    have habs : ∀ {k k' : ℝ → ℝ}, Measurable k → Measurable k' → Measurable fun x => |k x - k' x| :=
      fun hk hk' => continuous_abs.measurable.comp (hk.sub hk')
    exact ((habs a1 b1).add (habs a2 b2)).add (habs a3 b3)
  rw [relEnt_eq hS' hg]
  rw [relEnt_eq hS hg] at h1
  calc _ ≤ ∫⁻ x : ℝ, (ENNReal.ofReal C * (∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
          ENNReal.ofReal C * ENNReal.ofReal (stateDist (S x) (S' x) ^ 2)) := by
        refine lintegral_mono fun x => ?_
        have h3 := (h (S x) (S' x) (fun v => g (x, v)) (hb x) (hb' x) (hg.comp measurable_prodMk_left)
          (fun v => hg0 _)).1
        rwa [ENNReal.ofReal_mul hC0] at h3
    _ = ENNReal.ofReal C * (∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
          ENNReal.ofReal C * ∫⁻ x : ℝ, ENNReal.ofReal (stateDist (S x) (S' x) ^ 2) := by
        rw [lintegral_add_right _ ((hsd.pow_const 2).ennreal_ofReal.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal e + ENNReal.ofReal C * ENNReal.ofReal D := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- On an interval, for a small entropy too, the distance in the norm of `L¹` is at most
`C (e + (e |B|)^{1/2})`. -/
theorem young_interval {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (S : ℝ → State) (g : Phase → ℝ), StateMeas S → (∀ x, (S x).InBox m B) → Measurable g →
      (∀ z, 0 ≤ g z) → ∀ e : ℝ, 0 < e → relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e →
      ∀ a b : ℝ, a ≤ b → (∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|)) ≤
        ENNReal.ofReal (C * (e + Real.sqrt (e * (b - a)))) := by
  obtain ⟨C, hC, h⟩ := change_reference hm hB
  refine ⟨2 * C, by linarith, fun S g hS hb hg hg0 e he h1 a b hab => ?_⟩
  have hC0 : 0 < C := by linarith
  set l := b - a with hl
  have hl0 : 0 ≤ l := by linarith
  set w := Real.sqrt (e * (e + l)) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hws : w ^ 2 = e * (e + l) := Real.sq_sqrt (by positivity)
  have hew : e ≤ w := Real.le_sqrt_of_sq_le (by nlinarith)
  set s := C⁻¹ * (e / w) with hs
  have hs0 : 0 < s := by positivity
  have hsC : s ≤ C⁻¹ := mul_le_of_le_one_right (by positivity) ((div_le_one hw0).2 hew)
  rw [relEnt_eq hS hg] at h1
  set J := ∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|) with hJ
  have hsum : ENNReal.ofReal s * J ≤ ENNReal.ofReal (2 * e) := by
    calc ENNReal.ofReal s * J = ∫⁻ x in Icc a b, ENNReal.ofReal s *
          ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in Icc a b, ((∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
            ENNReal.ofReal (C * s ^ 2)) := by
          refine lintegral_mono fun x => ?_
          have h3 := (h (S x) (S x) (fun v => g (x, v)) (hb x) (hb x) (hg.comp measurable_prodMk_left)
            (fun v => hg0 _)).2 s ⟨hs0.le, hsC⟩
          refine le_trans (le_of_eq ?_) h3
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun v => ?_
          rw [← ENNReal.ofReal_mul hs0.le, mul_assoc s]
      _ ≤ (∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
            ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal l := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal e + ENNReal.ofReal e := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          gcongr
          have h4 : C * s ^ 2 * l = C⁻¹ * (e * (l / (e + l))) := by
            rw [hs, mul_pow, div_pow, hws]
            have : e + l ≠ 0 := by positivity
            field_simp
          rw [h4]
          have h5 : l / (e + l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          calc C⁻¹ * (e * (l / (e + l))) ≤ 1 * (e * 1) :=
                mul_le_mul (inv_le_one_of_one_le₀ hC) (mul_le_mul_of_nonneg_left h5 he.le) (by positivity) zero_le_one
            _ = e := by ring
      _ = _ := by rw [← ENNReal.ofReal_add he.le he.le, two_mul]
  have h6 : ENNReal.ofReal s⁻¹ * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs0.ne', ENNReal.ofReal_one]
  calc J = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * J) := by rw [← mul_assoc, h6, one_mul]
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (2 * e) := by gcongr
    _ = ENNReal.ofReal (s⁻¹ * (2 * e)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : s⁻¹ * (2 * e) = 2 * C * w := by rw [hs]; field_simp
        have h8 : w ≤ e + Real.sqrt (e * l) := by
          rw [hw, Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ e * l), Real.sqrt_nonneg (e * l)]
        rw [h7]
        exact mul_le_mul_of_nonneg_left h8 (by positivity)

end SFlow

end GasFollowsEuler

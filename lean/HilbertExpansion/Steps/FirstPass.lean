-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Moments

public import GasFollowsEuler.Steps.TwoFlowMain

import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Tactic

@[expose] public section

/-!
# The first bound for the entropy (Section 5.3)

The entropies relative to the approximate solution and to the flow of Euler differ at most by a factor and `C ε²` in the original units. With
the bound `C (H₀ + ε)` for the flow of Euler this gives a bound for `𝓔` that does not depend on `ε`.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Leaves: what the imported definitions say -/

/-- The part of (A1) and (A2) that the comparison with the Maxwellian of the flow needs. A truncated series has these properties before it is normalized. -/
structure IsClose (k : Consts) (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) : Prop where
  T_pos : 0 < T
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  radius : F.Rs = k.δ * k.R ε
  smooth_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.τ) (t, y)
  smooth_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.u) (t, y)
  smooth_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, ContDiffAt ℝ 2 (Function.uncurry F.θ) (t, y)
  box_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, k.K⁻¹ ≤ F.τ t y ∧ F.τ t y ≤ k.K
  box_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, |F.u t y| ≤ k.K
  box_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, k.K⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ k.K
  near : ∀ t ∈ Icc 0 (T / ε), ∀ x, |F.ρ t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).ρ| ≤ k.K * ε ∧
    |F.u t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).u| ≤ k.K * ε ∧
    |F.θ t (flowMass (scaleFlow ε U) t x) - (scaleFlow ε U t x).θ| ≤ k.K * ε
  first_τ : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.τ s y) t| ≤ k.K * ε ∧ |deriv (F.τ t) y| ≤ k.K * ε
  first_u : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.u s y) t| ≤ k.K * ε ∧ |deriv (F.u t) y| ≤ k.K * ε
  first_θ : ∀ t ∈ Icc 0 (T / ε), ∀ y, |deriv (fun s => F.θ s y) t| ≤ k.K * ε ∧ |deriv (F.θ t) y| ≤ k.K * ε
  left : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≤ -(k.C₀ / ε), scaleFlow ε U t x = S) ∧ ∀ y ≤ -(k.C₀ / ε), F.state t y = S
  right : ∃ S : State, ∀ t ∈ Icc 0 (T / ε), (∀ x ≥ k.C₀ / ε, scaleFlow ε U t x = S) ∧ ∀ y ≥ k.C₀ / ε, F.state t y = S
  ψ_le : ∀ t ∈ Icc 0 (T / ε), ∀ y c, |F.ψ₀ t y c| + ‖fderiv ℝ (F.ψ₀ t y) c‖ ≤ k.K * ε * ang c ^ k.q
  ψ_far : ∀ t ∈ Icc 0 (T / ε), ∀ y, k.C₀ / ε ≤ |y| → ∀ c, F.ψ₀ t y c = 0

theorem IsApprox.close {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (h : IsApprox k T ε U F r) : IsClose k T ε U F :=
  { T_pos := h.T_pos, ε_pos := h.ε_pos, ε_le := h.ε_le, radius := h.radius, smooth_τ := h.smooth_τ, smooth_u := h.smooth_u, smooth_θ := h.smooth_θ
    box_τ := h.box_τ, box_u := h.box_u, box_θ := h.box_θ, near := h.near, first_τ := h.first_τ, first_u := h.first_u, first_θ := h.first_θ
    left := h.left, right := h.right, ψ_le := h.ψ_le, ψ_far := h.ψ_far }

private lemma fc_relEnt (g k : Phase → ℝ) :
    relEnt g k = ∫⁻ z : Phase, ENNReal.ofReal (relDensity (g z) (k z)) := by
  first
    | rfl
    | (unfold relEnt; rfl)

private lemma fc_rel_exp {a M s : ℝ} (ha : 0 ≤ a) (hM : 0 < M) :
    relDensity a (M * Real.exp s) = relDensity a M - a * s + M * Real.exp s - M := by
  have hE : 0 < Real.exp s := Real.exp_pos s
  have h1 : a * Real.log (a / (M * Real.exp s)) = a * Real.log (a / M) - a * s := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' (mul_pos hM hE).ne', Real.log_div h.ne' hM.ne', Real.log_mul hM.ne' hE.ne', Real.log_exp]
      ring
  unfold relDensity
  first
    | linarith only [h1]
    | (rw [h1]; ring)

private lemma fc_gas (S : State) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = S.ρ * ((2 * Real.pi * S.θ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(‖v - S.u • e1‖ ^ 2 / (2 * S.θ))) := by
  have hx : 0 ≤ 2 * Real.pi * S.θ := by positivity
  have hr : (2 * Real.pi * S.θ) ^ (-(3 / 2) : ℝ) = ((2 * Real.pi * S.θ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hx _
  have hr' : (2 * Real.pi * S.θ) ^ (-3 / 2 : ℝ) = ((2 * Real.pi * S.θ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← hr]; congr 1; norm_num
  first
    | rfl
    | (simp only [State.gas, maxwellian, div_eq_mul_inv, neg_mul]; done)
    | (simp only [State.gas, maxwellian, hr, neg_div]; done)
    | (simp only [State.gas, maxwellian, hr', neg_div]; done)
    | (simp only [State.gas, maxwellian, hr]; ring_nf; done)
    | (simp only [State.gas, maxwellian, hr']; ring_nf; done)
    | (simp only [State.gas, maxwellian]; ring_nf; done)

private lemma fc_maxw_shift (F : Approx) (t y : ℝ) (v : Vec3) :
    maxwellian (F.ρ t y) 0 (F.θ t y) (v - F.u t y • e1) = (F.state t y).gas v := by
  first
    | (simp only [State.gas, Approx.state, maxwellian, sub_zero]; done)
    | (unfold State.gas Approx.state maxwellian; simp; done)
    | (simp [State.gas, Approx.state, maxwellian]; done)

private lemma fc_flowGas (U : ℝ → ℝ → State) (t : ℝ) (z : Phase) : flowGas U t z = (U t z.1).gas z.2 := by
  first
    | rfl
    | (unfold flowGas; rfl)

private lemma fc_box_mk {m B : ℝ} {S : State} (h1 : m ≤ S.ρ) (h2 : S.ρ ≤ B) (h3 : |S.u| ≤ B) (h4 : m ≤ S.θ) (h5 : S.θ ≤ B) :
    S.InBox m B := by
  first
    | exact ⟨h1, h2, h3, h4, h5⟩
    | exact ⟨⟨h1, h2⟩, h3, h4, h5⟩
    | exact ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩⟩
    | exact ⟨⟨h1, h2⟩, ⟨h4, h5⟩, h3⟩
    | (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption)
    | (constructor <;> assumption)
    | (simp only [State.InBox, Set.mem_Icc]; tauto)

private lemma fc_box_elim {m B : ℝ} {S : State} (h : S.InBox m B) :
    m ≤ S.ρ ∧ S.ρ ≤ B ∧ |S.u| ≤ B ∧ m ≤ S.θ ∧ S.θ ≤ B := by
  first
    | exact h
    | (obtain ⟨a1, a2, a3, a4, a5⟩ := h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption)
    | (obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption)
    | (obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption)
    | (simp only [State.InBox, Set.mem_Icc] at h; tauto)

private lemma fc_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  have h : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
  unfold ang angR
  exact Real.le_sqrt_of_sq_le h

private lemma fc_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  have hv := norm_nonneg v
  have h0 : 0 ≤ 1 + ‖v‖ := by linarith
  have h : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith only [hv]
  unfold ang angR
  exact Real.sqrt_le_iff.2 ⟨h0, h⟩

/-- A solution is not negative. -/
private lemma fc_sol {ε p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution ε p 0 (Icc 0 T) f f₀) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Measurable (f t) ∧ ∀ z, 0 ≤ f t z := by
  first
    | exact ⟨hf.meas.of_uncurry_left, hf.nonneg t ht⟩
    | exact ⟨hf.meas.comp (measurable_prodMk_left (x := t)), hf.nonneg t ht⟩

/-! ### Velocities and `ψ` -/

private lemma fc_one_le_ang (v : Vec3) : 1 ≤ ang v := (one_le_angCut 1 v).trans (angCut_le_ang 1 v)

private lemma fc_shift_norm {B u : ℝ} (hu : |u| ≤ B) (v : Vec3) : ‖v - u • e1‖ ≤ (1 + |B| * ‖e1‖) * ang v := by
  have h1 : ‖v - u • e1‖ ≤ ‖v‖ + |u| * ‖e1‖ := by
    have h := norm_sub_le v (u • e1)
    rwa [norm_smul, Real.norm_eq_abs] at h
  have h2 : |u| * ‖e1‖ ≤ |B| * ‖e1‖ := mul_le_mul_of_nonneg_right (hu.trans (le_abs_self B)) (norm_nonneg _)
  have h3 : |B| * ‖e1‖ * 1 ≤ |B| * ‖e1‖ * ang v := mul_le_mul_of_nonneg_left (fc_one_le_ang v) (by positivity)
  have h4 := fc_norm_le_ang v
  calc ‖v - u • e1‖ ≤ ang v + |B| * ‖e1‖ * ang v := by linarith
    _ = (1 + |B| * ‖e1‖) * ang v := by ring

private lemma fc_ang_shift {B u : ℝ} (hu : |u| ≤ B) (v : Vec3) : ang (v - u • e1) ≤ (2 + |B| * ‖e1‖) * ang v := by
  have h1 := fc_ang_le (v - u • e1)
  have h2 := fc_shift_norm hu v
  have h3 := fc_one_le_ang v
  calc ang (v - u • e1) ≤ ang v + (1 + |B| * ‖e1‖) * ang v := by linarith
    _ = (2 + |B| * ‖e1‖) * ang v := by ring

private lemma fc_psi {k : Consts} (hk : k.Good) (hbq : k.b * k.q ≤ 1 / 2) {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx}
    (h : IsClose k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    |F.ψ t y c| ≤ k.K * 3 ^ k.q ∧ |F.ψ t y c| ≤ k.K * ε * ang c ^ k.q := by
  have hK : 0 ≤ k.K := by linarith [hk.one_le_K]
  have hε : 0 < ε := h.ε_pos
  have hang : 1 ≤ ang c := fc_one_le_ang c
  have h0 : |F.ψ₀ t y c| ≤ k.K * ε * ang c ^ k.q := by
    have h1 := h.ψ_le t ht y c
    have h2 := norm_nonneg (fderiv ℝ (F.ψ₀ t y) c)
    linarith
  have hσ0 := Real.smoothTransition.nonneg (2 - ‖c‖ / F.Rs)
  have hσ1 := Real.smoothTransition.le_one (2 - ‖c‖ / F.Rs)
  have e : |F.ψ t y c| = Real.smoothTransition (2 - ‖c‖ / F.Rs) * |F.ψ₀ t y c| := by
    unfold Approx.ψ
    rw [abs_mul, abs_of_nonneg hσ0]
  have h2 : |F.ψ t y c| ≤ |F.ψ₀ t y c| := by
    rw [e]; exact mul_le_of_le_one_left (abs_nonneg _) hσ1
  refine ⟨?_, h2.trans h0⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ε ^ (-k.b) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact one_le_R hk.b_pos.le ⟨hε, h.ε_le⟩
  have hRs : F.Rs = k.δ * R := by rw [hR]; exact h.radius
  have hRs0 : 0 < F.Rs := by rw [hRs]; exact mul_pos hk.δ_pos (by linarith)
  by_cases hc : 2 * F.Rs ≤ ‖c‖
  · have h3 : 2 ≤ ‖c‖ / F.Rs := (le_div_iff₀ hRs0).2 hc
    have h4 : Real.smoothTransition (2 - ‖c‖ / F.Rs) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [e, h4, zero_mul]
    positivity
  · have hc' : ‖c‖ < 2 * F.Rs := not_le.1 hc
    have hRs1 : F.Rs ≤ R := by rw [hRs]; exact mul_le_of_le_one_left (by linarith) hk.δ_le
    have ha : ang c ≤ 3 * R := by linarith [fc_ang_le c]
    have hp : ang c ^ k.q ≤ (3 * R) ^ k.q := pow_le_pow_left₀ (by linarith) ha _
    have hz : ε ^ 1 * R ^ k.q ≤ 1 := by
      rw [hR, eps_R_pow hε 1 k.q]
      exact Real.rpow_le_one hε.le h.ε_le (by push_cast; linarith)
    calc |F.ψ t y c| ≤ k.K * ε * ang c ^ k.q := h2.trans h0
      _ ≤ k.K * ε * (3 * R) ^ k.q := mul_le_mul_of_nonneg_left hp (mul_nonneg hK hε.le)
      _ = k.K * 3 ^ k.q * (ε ^ 1 * R ^ k.q) := by rw [mul_pow]; ring
      _ ≤ k.K * 3 ^ k.q * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = k.K * 3 ^ k.q := mul_one _

/-! ### The logarithm of the quotient of two Maxwellians -/

private lemma fc_logdiff {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) : |Real.log x - Real.log y| ≤ m⁻¹ * |x - y| := by
  have key : ∀ x y : ℝ, m ≤ x → m ≤ y → Real.log x - Real.log y ≤ m⁻¹ * |x - y| := by
    intro x y hx hy
    have hx0 : 0 < x := hm.trans_le hx
    have hy0 : 0 < y := hm.trans_le hy
    rw [← Real.log_div hx0.ne' hy0.ne']
    calc Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
      _ = y⁻¹ * (x - y) := by rw [mul_sub, inv_mul_cancel₀ hy0.ne']; ring
      _ ≤ y⁻¹ * |x - y| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 hy0.le)
      _ ≤ m⁻¹ * |x - y| := mul_le_mul_of_nonneg_right (inv_anti₀ hm hy) (abs_nonneg _)
  have h1 := key x y hx hy
  have h2 := key y x hy hx
  rw [abs_sub_comm y x] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

private lemma fc_quad {m η θ₁ θ₂ n₁ n₂ P Q : ℝ} (hm : 0 < m) (h1 : m ≤ θ₁) (h2 : m ≤ θ₂) (hP : |n₁ - n₂| ≤ P) (hn : 0 ≤ n₂)
    (hQ : n₂ ≤ Q) (hη : |θ₁ - θ₂| ≤ η) : |n₁ / (2 * θ₁) - n₂ / (2 * θ₂)| ≤ P * m⁻¹ + Q * (η * (m⁻¹ * m⁻¹)) := by
  have t1 : 0 < θ₁ := hm.trans_le h1
  have t2 : 0 < θ₂ := hm.trans_le h2
  have i1 : θ₁⁻¹ ≤ m⁻¹ := inv_anti₀ hm h1
  have i2 : θ₂⁻¹ ≤ m⁻¹ := inv_anti₀ hm h2
  have j1 : 0 ≤ θ₁⁻¹ := (inv_pos.2 t1).le
  have j2 : 0 ≤ θ₂⁻¹ := (inv_pos.2 t2).le
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  have hP0 : 0 ≤ P := (abs_nonneg _).trans hP
  have hQ0 : 0 ≤ Q := hn.trans hQ
  have eq : n₁ / (2 * θ₁) - n₂ / (2 * θ₂) = (n₁ - n₂) * (θ₁⁻¹ / 2) + n₂ * ((θ₂ - θ₁) * (θ₁⁻¹ * θ₂⁻¹)) / 2 := by
    have k1 : θ₁ * θ₁⁻¹ = 1 := mul_inv_cancel₀ t1.ne'
    have k2 : θ₂ * θ₂⁻¹ = 1 := mul_inv_cancel₀ t2.ne'
    rw [div_eq_mul_inv n₁, div_eq_mul_inv n₂, mul_inv, mul_inv]
    generalize θ₁⁻¹ = i at k1 ⊢
    generalize θ₂⁻¹ = j at k2 ⊢
    linear_combination (n₂ * j / 2) * k1 - (n₂ * i / 2) * k2
  have hA : |(n₁ - n₂) * (θ₁⁻¹ / 2)| ≤ P * m⁻¹ := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ θ₁⁻¹ / 2)]
    exact mul_le_mul hP (by linarith) (by linarith) hP0
  have hB : |n₂ * ((θ₂ - θ₁) * (θ₁⁻¹ * θ₂⁻¹)) / 2| ≤ Q * (η * (m⁻¹ * m⁻¹)) := by
    have hij : 0 ≤ θ₁⁻¹ * θ₂⁻¹ := mul_nonneg j1 j2
    have hij' : θ₁⁻¹ * θ₂⁻¹ ≤ m⁻¹ * m⁻¹ := mul_le_mul i1 i2 j2 (inv_pos.2 hm).le
    have b1 : |θ₂ - θ₁| * (θ₁⁻¹ * θ₂⁻¹) ≤ η * (m⁻¹ * m⁻¹) := by
      rw [abs_sub_comm]
      exact mul_le_mul hη hij' hij hη0
    have b0 : 0 ≤ |θ₂ - θ₁| * (θ₁⁻¹ * θ₂⁻¹) := mul_nonneg (abs_nonneg _) hij
    have b2 : n₂ * (|θ₂ - θ₁| * (θ₁⁻¹ * θ₂⁻¹)) ≤ Q * (η * (m⁻¹ * m⁻¹)) := mul_le_mul hQ b1 b0 hQ0
    have b3 : 0 ≤ n₂ * (|θ₂ - θ₁| * (θ₁⁻¹ * θ₂⁻¹)) := mul_nonneg hn b0
    have b4 : |n₂ * ((θ₂ - θ₁) * (θ₁⁻¹ * θ₂⁻¹)) / 2| = n₂ * (|θ₂ - θ₁| * (θ₁⁻¹ * θ₂⁻¹)) / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hij, abs_two]
    rw [b4]
    linarith
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add hA hB)

private lemma fc_gas_exp (S : State) (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = Real.exp (Real.log S.ρ + -(3 / 2 * (Real.log (2 * Real.pi) + Real.log S.θ)) + -(‖v - S.u • e1‖ ^ 2 / (2 * S.θ))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hx : 0 < 2 * Real.pi * S.θ := mul_pos hpi hθ
  have h1 : ((2 * Real.pi * S.θ) ^ (3 / 2 : ℝ))⁻¹ = Real.exp (-(3 / 2 * (Real.log (2 * Real.pi) + Real.log S.θ))) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_neg, Real.log_mul hpi.ne' hθ.ne']
    congr 1
    ring
  rw [fc_gas S hθ v, h1, Real.exp_add, Real.exp_add, Real.exp_log hρ]

private lemma fc_log {m : ℝ} (B : ℝ) (hm : 0 < m) : ∃ C ≥ (0 : ℝ), ∀ S₁ S₂ : State, S₁.InBox m B → S₂.InBox m B → ∀ η ≥ (0 : ℝ),
    |S₁.ρ - S₂.ρ| ≤ η → |S₁.u - S₂.u| ≤ η → |S₁.θ - S₂.θ| ≤ η → ∀ v : Vec3,
      ∃ σ : ℝ, S₁.gas v = S₂.gas v * Real.exp σ ∧ |σ| ≤ C * η * ang v ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ‖e1‖ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + |B| * ‖e1‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  refine ⟨5 / 2 * m⁻¹ + 2 * N * E * m⁻¹ + E ^ 2 * (m⁻¹ * m⁻¹), by positivity, ?_⟩
  intro S₁ S₂ hS₁ hS₂ η hη hρ hu hθ v
  obtain ⟨a1, -, a3, a4, -⟩ := fc_box_elim hS₁
  obtain ⟨b1, -, b3, b4, -⟩ := fc_box_elim hS₂
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ang v := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [ha]; exact fc_one_le_ang v
  have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
  have ha3 : 1 ≤ a ^ 2 := ha1.trans ha2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ‖v - S₁.u • e1‖ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ‖v - S₂.u • e1‖ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact norm_nonneg _
  have hy0 : 0 ≤ y := by rw [hy]; exact norm_nonneg _
  have hxE : x ≤ E * a := by rw [hx, hE, ha]; exact fc_shift_norm a3 v
  have hyE : y ≤ E * a := by rw [hy, hE, ha]; exact fc_shift_norm b3 v
  have hxy : |x - y| ≤ η * N := by
    have h1 : (v - S₁.u • e1) - (v - S₂.u • e1) = (S₂.u - S₁.u) • e1 := by rw [sub_smul]; abel
    have h2 := abs_norm_sub_norm_le (v - S₁.u • e1) (v - S₂.u • e1)
    rw [h1, norm_smul, Real.norm_eq_abs, abs_sub_comm S₂.u S₁.u, ← hx, ← hy, ← hN] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hu hN0)
  have hP : |x ^ 2 - y ^ 2| ≤ η * N * (2 * E * a) := by
    have h1 : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
    exact mul_le_mul hxy (by linarith) (add_nonneg hx0 hy0) (mul_nonneg hη hN0)
  have hQ : y ^ 2 ≤ E ^ 2 * a ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy0 hyE 2
  have q := fc_quad hm a4 b4 hP (sq_nonneg y) hQ hθ
  have l1 := (fc_logdiff hm a1 b1).trans (mul_le_mul_of_nonneg_left hρ hmi.le)
  have l2 := (fc_logdiff hm a4 b4).trans (mul_le_mul_of_nonneg_left hθ hmi.le)
  have p1 : m⁻¹ * η * 1 ≤ m⁻¹ * η * a ^ 2 := mul_le_mul_of_nonneg_left ha3 (mul_nonneg hmi.le hη)
  have p2 : 2 * N * E * m⁻¹ * η * a ≤ 2 * N * E * m⁻¹ * η * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
  refine ⟨(Real.log S₁.ρ - Real.log S₂.ρ) - 3 / 2 * (Real.log S₁.θ - Real.log S₂.θ) - (x ^ 2 / (2 * S₁.θ) - y ^ 2 / (2 * S₂.θ)), ?_, ?_⟩
  · rw [fc_gas_exp S₁ (hm.trans_le a1) (hm.trans_le a4) v, fc_gas_exp S₂ (hm.trans_le b1) (hm.trans_le b4) v, ← Real.exp_add, ← hx, ← hy]
    congr 1
    ring
  · rw [← ha]
    have total : m⁻¹ * η + 3 / 2 * (m⁻¹ * η) + (η * N * (2 * E * a) * m⁻¹ + E ^ 2 * a ^ 2 * (η * (m⁻¹ * m⁻¹))) ≤
        (5 / 2 * m⁻¹ + 2 * N * E * m⁻¹ + E ^ 2 * (m⁻¹ * m⁻¹)) * η * a ^ 2 := by
      nlinarith only [p1, p2]
    have c1 := abs_le.1 l1
    have c2 := abs_le.1 l2
    have c3 := abs_le.1 q
    exact abs_le.2 ⟨by linarith [c1.1, c2.2, c3.2], by linarith [c1.2, c2.1, c3.1]⟩

/-! ### Two references at one velocity -/

private lemma fc_rel_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ relDensity a b := by
  have h := young_rel ha hb (le_refl (0 : ℝ))
  rw [zero_mul, Real.exp_zero] at h
  linarith

private lemma fc_exp_rem (x : ℝ) : Real.exp x - 1 - x ≤ x ^ 2 * (1 + Real.exp x) := by
  have he := Real.exp_pos x
  rcases le_total 0 x with hx | hx
  · have h := exp_rem_le hx
    have h' := sq_nonneg x
    linarith
  · have h1 : Real.exp x * (1 - x) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) he.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      linarith
    have h2 : 1 ≤ (1 + x + x ^ 2) * (1 - x) := by
      have h := mul_nonneg (sq_nonneg x) (neg_nonneg.2 hx)
      nlinarith only [h]
    have h3 : Real.exp x ≤ 1 + x + x ^ 2 := le_of_mul_le_mul_right (h1.trans h2) (by linarith : (0 : ℝ) < 1 - x)
    have h4 := mul_nonneg (sq_nonneg x) he.le
    linarith

private lemma fc_rel {a M s σ D X X' : ℝ} (ha : 0 ≤ a) (hM : 0 < M) (hs : 0 ≤ s) (hD : 0 ≤ D) (hσ : |σ| ≤ D * s)
    (hX : M * (s ^ 2 * Real.exp s) ≤ X) (hX' : σ ^ 2 * (M + M * Real.exp σ) ≤ X') :
    relDensity a (M * Real.exp σ) ≤ (1 + D) * relDensity a M + (D * X + X') := by
  have h1 := fc_rel_exp (s := σ) ha hM
  have h2 := young_rel ha hM hs
  have h3 : M * (Real.exp s - 1 - s) ≤ X := (mul_le_mul_of_nonneg_left (exp_rem_le hs) hM.le).trans hX
  have h4 : M * (Real.exp σ - 1 - σ) ≤ X' := by
    calc M * (Real.exp σ - 1 - σ) ≤ M * (σ ^ 2 * (1 + Real.exp σ)) := mul_le_mul_of_nonneg_left (fc_exp_rem σ) hM.le
      _ = σ ^ 2 * (M + M * Real.exp σ) := by ring
      _ ≤ X' := hX'
  have h5 : -((a - M) * σ) ≤ D * (s * |a - M|) := by
    calc -((a - M) * σ) ≤ |(a - M) * σ| := neg_le_abs _
      _ = |σ| * |a - M| := by rw [abs_mul, mul_comm]
      _ ≤ D * s * |a - M| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
      _ = D * (s * |a - M|) := by ring
  have h6 : D * (s * |a - M|) ≤ D * (relDensity a M + X) := mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hD
  rw [h1]
  nlinarith only [h4, h5, h6]

/-- One Gaussian function for all states of the box. -/
private lemma fc_gauss {m : ℝ} (B : ℝ) (hm : 0 < m) (q : ℕ) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∃ G : Vec3 → ℝ, Integrable G ∧ (∀ v, 0 ≤ G v) ∧ ∀ S : State, S.InBox m B → ∀ v,
      ang v ^ (2 * q) * S.gas v ≤ G v ∧ ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * S.gas v ≤ G v ∧ ang v ^ 4 * S.gas v ≤ G v := by
  obtain ⟨s₀, hs₀, θ₂, hθ₂, A₀, hA₀, hG⟩ := gauss_bound (B := B) hm (2 * q + 4)
  refine ⟨s₀, hs₀, fun v => A₀ * |maxwellian 1 0 θ₂ v|, (gauss_int hθ₂).abs.const_mul A₀, fun v => mul_nonneg hA₀.le (abs_nonneg _), ?_⟩
  intro S hS v
  have hw := gas_nonneg hm hS v
  have ha := fc_one_le_ang v
  have ha0 : 0 ≤ ang v := by linarith
  have hx : 1 ≤ Real.exp (s₀ * ang v ^ 2) := Real.one_le_exp (mul_nonneg hs₀.1.le (sq_nonneg _))
  have base : ang v ^ (2 * q + 4) * Real.exp (s₀ * ang v ^ 2) * S.gas v ≤ A₀ * |maxwellian 1 0 θ₂ v| :=
    (hG S hS v).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA₀.le)
  have p1 : ang v ^ (2 * q) ≤ ang v ^ (2 * q + 4) := pow_le_pow_right₀ ha (by omega)
  have p2 : ang v ^ 4 ≤ ang v ^ (2 * q + 4) := pow_le_pow_right₀ ha (by omega)
  have pos : 0 ≤ ang v ^ (2 * q + 4) := pow_nonneg ha0 _
  have e1' : ang v ^ (2 * q + 4) ≤ ang v ^ (2 * q + 4) * Real.exp (s₀ * ang v ^ 2) := le_mul_of_one_le_right pos hx
  refine ⟨(mul_le_mul_of_nonneg_right (p1.trans e1') hw.le).trans base, ?_, (mul_le_mul_of_nonneg_right (p2.trans e1') hw.le).trans base⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p2 (Real.exp_pos _).le) hw.le).trans base

/-- Two Maxwellians whose parameters differ at most by `d ε`. -/
private lemma fc_states {m d s₀ : ℝ} {B : ℝ} (hm : 0 < m) (hd : 0 ≤ d) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {q : ℕ} {G : Vec3 → ℝ} (hG0 : ∀ v, 0 ≤ G v)
    (hG : ∀ S : State, S.InBox m B → ∀ v,
      ang v ^ (2 * q) * S.gas v ≤ G v ∧ ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * S.gas v ≤ G v ∧ ang v ^ 4 * S.gas v ≤ G v) :
    ∃ A ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ S₁ S₂ : State, S₁.InBox m B → S₂.InBox m B →
      |S₁.ρ - S₂.ρ| ≤ d * ε → |S₁.u - S₂.u| ≤ d * ε → |S₁.θ - S₂.θ| ≤ d * ε → ∀ (v : Vec3) (a : ℝ), 0 ≤ a →
        relDensity a (S₁.gas v) ≤ A * relDensity a (S₂.gas v) + A * (ε ^ 2 * G v) := by
  obtain ⟨C, hC, hlog⟩ := fc_log B hm
  have hs := hs₀.1
  have hC0 : 0 ≤ C := hC
  obtain ⟨D, hDe⟩ : ∃ D : ℝ, D = C * d / s₀ := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDe]; positivity
  have hDs : D * s₀ = C * d := by rw [hDe]; exact div_mul_cancel₀ _ hs.ne'
  refine ⟨1 + D + 2 * (C * d) ^ 2, by nlinarith only [hD, sq_nonneg (C * d)], ?_⟩
  intro ε hε S₁ S₂ hS₁ hS₂ hρ hu hθ v a ha
  have hε0 := hε.1
  obtain ⟨σ, hσ, hσb⟩ := hlog S₁ S₂ hS₁ hS₂ (d * ε) (by positivity) hρ hu hθ v
  have w1 := gas_nonneg hm hS₁ v
  have w2 := gas_nonneg hm hS₂ v
  have hr := fc_rel_nonneg ha w2
  have hsq : 0 ≤ ang v ^ 2 := sq_nonneg _
  have hX : S₂.gas v * ((s₀ * ε * ang v ^ 2) ^ 2 * Real.exp (s₀ * ε * ang v ^ 2)) ≤ ε ^ 2 * G v := by
    have e1' : Real.exp (s₀ * ε * ang v ^ 2) ≤ Real.exp (s₀ * ang v ^ 2) := by
      apply Real.exp_le_exp.2
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs.le hε.2) hsq
    have e2 : s₀ ^ 2 ≤ 1 := pow_le_one₀ hs.le hs₀.2.le
    have e3 : 0 ≤ ε ^ 2 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * S₂.gas v) := by
      have := (Real.exp_pos (s₀ * ang v ^ 2)).le
      have h4 : 0 ≤ ang v ^ 4 := by positivity
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg h4 this) w2.le)
    calc S₂.gas v * ((s₀ * ε * ang v ^ 2) ^ 2 * Real.exp (s₀ * ε * ang v ^ 2))
        ≤ S₂.gas v * ((s₀ * ε * ang v ^ 2) ^ 2 * Real.exp (s₀ * ang v ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1' (sq_nonneg _)) w2.le
      _ = s₀ ^ 2 * (ε ^ 2 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * S₂.gas v)) := by ring
      _ ≤ 1 * (ε ^ 2 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * S₂.gas v)) := mul_le_mul_of_nonneg_right e2 e3
      _ = ε ^ 2 * (ang v ^ 4 * Real.exp (s₀ * ang v ^ 2) * S₂.gas v) := one_mul _
      _ ≤ ε ^ 2 * G v := mul_le_mul_of_nonneg_left (hG S₂ hS₂ v).2.1 (sq_nonneg _)
  have hX' : σ ^ 2 * (S₂.gas v + S₂.gas v * Real.exp σ) ≤ 2 * (C * d) ^ 2 * (ε ^ 2 * G v) := by
    rw [← hσ]
    have b1 : σ ^ 2 ≤ (C * (d * ε) * ang v ^ 2) ^ 2 := by
      rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) hσb 2
    have g1 := (hG S₁ hS₁ v).2.2
    have g2 := (hG S₂ hS₂ v).2.2
    calc σ ^ 2 * (S₂.gas v + S₁.gas v) ≤ (C * (d * ε) * ang v ^ 2) ^ 2 * (S₂.gas v + S₁.gas v) :=
          mul_le_mul_of_nonneg_right b1 (by linarith)
      _ = (C * d) ^ 2 * ε ^ 2 * (ang v ^ 4 * S₂.gas v + ang v ^ 4 * S₁.gas v) := by ring
      _ ≤ (C * d) ^ 2 * ε ^ 2 * (G v + G v) := mul_le_mul_of_nonneg_left (add_le_add g2 g1) (by positivity)
      _ = 2 * (C * d) ^ 2 * (ε ^ 2 * G v) := by ring
  have hσb' : |σ| ≤ D * (s₀ * ε * ang v ^ 2) := by
    calc |σ| ≤ C * (d * ε) * ang v ^ 2 := hσb
      _ = C * d * ε * ang v ^ 2 := by ring
      _ = D * s₀ * ε * ang v ^ 2 := by rw [hDs]
      _ = D * (s₀ * ε * ang v ^ 2) := by ring
  have h := fc_rel ha w2 (by positivity : 0 ≤ s₀ * ε * ang v ^ 2) hD hσb' hX hX'
  rw [← hσ] at h
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ε ^ 2 * G v := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; exact mul_nonneg (sq_nonneg _) (hG0 v)
  rw [← hg] at h ⊢
  have k1 : 0 ≤ 2 * (C * d) ^ 2 * relDensity a (S₂.gas v) := mul_nonneg (by positivity) hr
  linarith

/-- The factor `e^p` with a bounded number `p`. -/
private lemma fc_factor {a w p P Z : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hp : |p| ≤ P) (hZ : p ^ 2 * w ≤ Z) :
    relDensity a (w * Real.exp p) ≤ 2 * relDensity a w + (1 + 2 * Real.exp P + Real.exp P ^ 2) * Z ∧
      relDensity a w ≤ 2 * relDensity a (w * Real.exp p) + (1 + 2 * Real.exp P + Real.exp P ^ 2) * Z := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp P := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have x1 : Real.exp p ≤ E := by rw [hE]; exact Real.exp_le_exp.2 ((le_abs_self p).trans hp)
  have x3 : Real.exp |p| ≤ E := by rw [hE]; exact Real.exp_le_exp.2 hp
  have y1 := Real.exp_pos p
  have y3 := Real.exp_pos |p|
  have hu : 0 ≤ p ^ 2 * w := mul_nonneg (sq_nonneg _) hw.le
  have hZ0 : 0 ≤ Z := hu.trans hZ
  have z1 : p ^ 2 * w * Real.exp p ≤ Z * E := mul_le_mul hZ x1 y1.le hZ0
  have z3 : p ^ 2 * w * Real.exp |p| ≤ Z * E := mul_le_mul hZ x3 y3.le hZ0
  have z4 : p ^ 2 * w * Real.exp p * Real.exp |p| ≤ Z * E * E := mul_le_mul z1 x3 y3.le (mul_nonneg hZ0 hE0.le)
  have n1 : 0 ≤ Z * E := mul_nonneg hZ0 hE0.le
  have n2 : 0 ≤ Z * E * E := mul_nonneg n1 hE0.le
  rw [← hE]
  constructor
  · have h := fc_rel (s := |p|) (σ := p) (D := 1) (X := Z * E) (X' := Z + Z * E) ha hw (abs_nonneg p) zero_le_one (by rw [one_mul])
      (by rw [sq_abs]; linarith) (by linarith)
    linarith
  · have hM : 0 < w * Real.exp p := mul_pos hw y1
    have hback : w * Real.exp p * Real.exp (-p) = w := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h := fc_rel (s := |p|) (σ := -p) (D := 1) (X := Z * E * E) (X' := Z * E + Z) ha hM (abs_nonneg p) zero_le_one
      (by rw [one_mul, abs_neg]) (by rw [sq_abs]; linarith) (by rw [hback, neg_sq]; linarith)
    rw [hback] at h
    linarith

/-- The two references at one velocity. -/
private lemma fc_point {m d P₁ P₂ : ℝ} (B : ℝ) (hm : 0 < m) (hd : 0 ≤ d) (hP₂ : 0 ≤ P₂) (q : ℕ) :
    ∃ A ≥ (1 : ℝ), ∃ G : Vec3 → ℝ, Integrable G ∧ (∀ v, 0 ≤ G v) ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ S₁ S₂ : State, S₁.InBox m B → S₂.InBox m B →
      |S₁.ρ - S₂.ρ| ≤ d * ε → |S₁.u - S₂.u| ≤ d * ε → |S₁.θ - S₂.θ| ≤ d * ε →
      ∀ (v : Vec3) (p a : ℝ), |p| ≤ P₁ → |p| ≤ P₂ * ε * ang v ^ q → 0 ≤ a →
        relDensity a (S₁.gas v * Real.exp p) ≤ A * relDensity a (S₂.gas v) + A * (ε ^ 2 * G v) ∧
        relDensity a (S₂.gas v) ≤ A * relDensity a (S₁.gas v * Real.exp p) + A * (ε ^ 2 * G v) := by
  obtain ⟨s₀, hs₀, G, hGi, hG0, hG⟩ := fc_gauss B hm q
  obtain ⟨A₂, hA₂, h2⟩ := fc_states hm hd hs₀ hG0 hG
  have hA₂' : 1 ≤ A₂ := hA₂
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (1 + 2 * Real.exp P₁ + Real.exp P₁ ^ 2) * P₂ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hAK : 0 ≤ A₂ * K₁ := mul_nonneg (by linarith) hK0
  refine ⟨3 * A₂ + K₁ + A₂ * K₁, by linarith, G, hGi, hG0, ?_⟩
  intro ε hε S₁ S₂ hS₁ hS₂ hρ hu hθ v p a hp1 hp2 ha
  have w1 := gas_nonneg hm hS₁ v
  have w2 := gas_nonneg hm hS₂ v
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ε ^ 2 * G v := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; exact mul_nonneg (sq_nonneg _) (hG0 v)
  have hZ : p ^ 2 * S₁.gas v ≤ P₂ ^ 2 * g := by
    have b1 : p ^ 2 ≤ (P₂ * ε * ang v ^ q) ^ 2 := by
      rw [← sq_abs p]; exact pow_le_pow_left₀ (abs_nonneg _) hp2 2
    calc p ^ 2 * S₁.gas v ≤ (P₂ * ε * ang v ^ q) ^ 2 * S₁.gas v := mul_le_mul_of_nonneg_right b1 w1.le
      _ = P₂ ^ 2 * (ε ^ 2 * (ang v ^ (2 * q) * S₁.gas v)) := by rw [mul_comm 2 q, pow_mul]; ring
      _ ≤ P₂ ^ 2 * (ε ^ 2 * G v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG S₁ hS₁ v).1 (sq_nonneg _)) (sq_nonneg _)
      _ = P₂ ^ 2 * g := by rw [hg]
  obtain ⟨f1, f2⟩ := fc_factor ha w1 hp1 hZ
  have hKg : (1 + 2 * Real.exp P₁ + Real.exp P₁ ^ 2) * (P₂ ^ 2 * g) = K₁ * g := by rw [hK₁]; ring
  rw [hKg] at f1 f2
  have s1 := h2 ε hε S₁ S₂ hS₁ hS₂ hρ hu hθ v a ha
  have s2 := h2 ε hε S₂ S₁ hS₂ hS₁ (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) v a ha
  rw [← hg] at s1 s2 ⊢
  have r1 := fc_rel_nonneg ha w2
  have r2 := fc_rel_nonneg ha (mul_pos w1 (Real.exp_pos p))
  have hA0 : 0 ≤ A₂ := by linarith
  have m1 := mul_nonneg hA0 r1
  have m2 := mul_nonneg hK0 r1
  have m3 := mul_nonneg hAK r1
  have m4 := mul_nonneg hA0 r2
  have m5 := mul_nonneg hK0 r2
  have m6 := mul_nonneg hAK r2
  have m7 := mul_nonneg hA0 hg0
  have m8 := mul_nonneg hK0 hg0
  have m9 := mul_nonneg hAK hg0
  constructor
  · linarith
  · have f3 := mul_le_mul_of_nonneg_left f2 hA0
    linarith

/-! ### The mass coordinates -/

private lemma fc_flowMass {C C₀ ε T : ℝ} {U : ℝ → ℝ → State} {M : MixRef} (hM : IsFlowMix C C₀ ε T U M) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (x : ℝ) : flowMass (scaleFlow ε U) t x = M.yE t x := by
  have hρ : ∀ s ∈ Icc 0 (T / ε), ∀ z, (scaleFlow ε U s z).ρ = M.ρ s (M.yE s z) :=
    fun s hs z => (congrArg State.ρ (hM.flow s hs z)).symm
  have hu : ∀ s ∈ Icc 0 (T / ε), ∀ z, (scaleFlow ε U s z).u = M.u s z :=
    fun s hs z => (congrArg State.u (hM.flow s hs z)).symm
  have hcρ : ∀ s ∈ Icc 0 (T / ε), ∀ y, ContinuousAt (Function.uncurry M.ρ) (s, y) :=
    fun s hs y => (mi_smooth_ρ hM.toIsMixRef hs y).continuousAt
  have hx : ∫ z in (0 : ℝ)..x, (scaleFlow ε U t z).ρ = M.yE t x - M.yE t 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hM.yE_x t ht z) (Continuous.intervalIntegrable ?_ _ _)
    have e : (fun z => (scaleFlow ε U t z).ρ) = fun z => M.ρ t (M.yE t z) := funext (hρ t ht)
    rw [e]
    exact continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (f := fun z => (t, M.yE t z)) (g := Function.uncurry M.ρ) (hcρ t ht _)
        (continuousAt_const.prodMk (hM.yE_x t ht z).continuousAt)
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 (T / ε) := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hyc : ContinuousOn (fun s => M.yE s 0) (Icc 0 t) := fun s hs =>
    ((hM.yE_t s (hsub s hs) 0).continuousWithinAt).mono (Icc_subset_Icc le_rfl ht.2)
  have hft : ContinuousOn (fun s => (scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u) (Icc 0 t) := by
    have h1 : ContinuousOn (fun s => M.ρ s (M.yE s 0)) (Icc 0 t) := fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := fun s => (s, M.yE s 0)) (g := Function.uncurry M.ρ) (hcρ s (hsub s hs) _)
        (continuousWithinAt_id.prodMk (hyc s hs))
    have h2 : ContinuousOn (fun s => M.u s 0) (Icc 0 t) := fun s hs =>
      ContinuousAt.comp_continuousWithinAt (f := fun s => (s, (0 : ℝ))) (g := Function.uncurry M.u)
        (hM.smooth_u s (hsub s hs) 0).continuousAt (continuousWithinAt_id.prodMk continuousWithinAt_const)
    refine (h1.mul h2).congr fun s hs => ?_
    show (scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u = M.ρ s (M.yE s 0) * M.u s 0
    rw [hρ s (hsub s hs) 0, hu s (hsub s hs) 0]
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => M.yE s 0)
    (f' := fun s => -((scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u)) ht.1 hyc
    (fun s hs => (hM.yE_t s (hsub s ⟨hs.1.le, hs.2.le⟩) 0).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    (hft.neg.intervalIntegrable_of_Icc ht.1)
  simp only [intervalIntegral.integral_neg, hM.yE_zero] at h3
  unfold flowMass
  rw [hx]
  linarith

private lemma fc_lip {k : ℝ → ℝ → ℝ} {t L : ℝ} (hd : ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) (hb : ∀ y, |deriv (k t) y| ≤ L)
    (y y' : ℝ) : |k t y - k t y'| ≤ L * |y - y'| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := k t) (s := univ) (C := L)
    (fun z _ => (mix_sections ((hd z).differentiableAt two_ne_zero)).2) (fun z _ => by rw [Real.norm_eq_abs]; exact hb z)
    convex_univ (mem_univ y') (mem_univ y)
  simpa only [Real.norm_eq_abs] using h

private lemma fc_inv {K a b : ℝ} (hK : 1 ≤ K) (ha : K⁻¹ ≤ a) (hb : K⁻¹ ≤ b) : |a⁻¹ - b⁻¹| ≤ K ^ 2 * |a - b| := by
  have hK0 : 0 < K := by linarith
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have ha0 : 0 < a := hKi.trans_le ha
  have hb0 : 0 < b := hKi.trans_le hb
  have ia : a⁻¹ ≤ K := by have h := inv_anti₀ hKi ha; rwa [inv_inv] at h
  have ib : b⁻¹ ≤ K := by have h := inv_anti₀ hKi hb; rwa [inv_inv] at h
  have ja : 0 ≤ a⁻¹ := (inv_pos.2 ha0).le
  have jb : 0 ≤ b⁻¹ := (inv_pos.2 hb0).le
  have h1 : a⁻¹ - b⁻¹ = (b - a) * (a⁻¹ * b⁻¹) := by
    rw [inv_sub_inv ha0.ne' hb0.ne', div_eq_mul_inv, mul_inv]
  rw [h1, abs_mul, abs_of_nonneg (mul_nonneg ja jb), abs_sub_comm b a]
  calc |a - b| * (a⁻¹ * b⁻¹) ≤ |a - b| * (K * K) := mul_le_mul_of_nonneg_left (mul_le_mul ia ib jb hK0.le) (abs_nonneg _)
    _ = K ^ 2 * |a - b| := by ring

private lemma fc_rho {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hk : k.Good) (h : IsClose k T ε U F) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) : k.K⁻¹ ≤ F.ρ t y ∧ F.ρ t y ≤ k.K := by
  have hK0 : 0 < k.K := by linarith [hk.one_le_K]
  have hKi : 0 < k.K⁻¹ := inv_pos.2 hK0
  obtain ⟨h1, h2⟩ := h.box_τ t ht y
  constructor
  · exact inv_anti₀ (hKi.trans_le h1) h2
  · have h3 := inv_anti₀ hKi h1
    rw [inv_inv] at h3
    exact h3

/-- The fields at a mass coordinate `y` and the flow at the point `x`. -/
private lemma fc_rates {k : Consts} (hk : k.Good) {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (h : IsClose k T ε U F)
    {C C₀ : ℝ} {M : MixRef} (hM : IsFlowMix C C₀ ε T U M) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y : ℝ) :
    |F.ρ t y - (scaleFlow ε U t x).ρ| ≤ 3 * k.K ^ 4 * ε * |y - M.yE t x| + 3 * k.K ^ 4 * ε ∧
    |F.u t y - (scaleFlow ε U t x).u| ≤ 3 * k.K ^ 4 * ε * |y - M.yE t x| + 3 * k.K ^ 4 * ε ∧
    |F.θ t y - (scaleFlow ε U t x).θ| ≤ 3 * k.K ^ 4 * ε * |y - M.yE t x| + 3 * k.K ^ 4 * ε ∧
    |F.ρ t y * F.u t y - (scaleFlow ε U t x).ρ * (scaleFlow ε U t x).u| ≤ 3 * k.K ^ 4 * ε * |y - M.yE t x| + 3 * k.K ^ 4 * ε := by
  have hK := hk.one_le_K
  have hε := h.ε_pos
  have hε1 := h.ε_le
  obtain ⟨n1, n2, n3⟩ := h.near t ht x
  rw [fc_flowMass hM ht x] at n1 n2 n3
  have l1 := fc_lip (h.smooth_τ t ht) (fun z => (h.first_τ t ht z).2) y (M.yE t x)
  have l2 := fc_lip (h.smooth_u t ht) (fun z => (h.first_u t ht z).2) y (M.yE t x)
  have l3 := fc_lip (h.smooth_θ t ht) (fun z => (h.first_θ t ht z).2) y (M.yE t x)
  have l0 : |F.ρ t y - F.ρ t (M.yE t x)| ≤ k.K ^ 2 * |F.τ t y - F.τ t (M.yE t x)| :=
    fc_inv hK (h.box_τ t ht y).1 (h.box_τ t ht (M.yE t x)).1
  have bu := h.box_u t ht y
  have bρ := fc_rho hk h ht (M.yE t x)
  obtain ⟨K, hKe⟩ : ∃ K : ℝ, K = k.K := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = |y - M.yE t x| := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; exact abs_nonneg _
  rw [← hKe] at hK n1 n2 n3 l0 l1 l2 l3 bu bρ ⊢
  rw [← hw] at l1 l2 l3 ⊢
  have hK0 : 0 < K := by linarith
  have hεw : 0 ≤ ε * w := mul_nonneg hε.le hw0
  have k14 : K ≤ K ^ 4 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have k24 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have k34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have k04 : 0 ≤ K ^ 4 := by positivity
  have s1 := mul_le_mul_of_nonneg_right k14 hεw
  have s2 := mul_le_mul_of_nonneg_right k24 hεw
  have s3 := mul_le_mul_of_nonneg_right k34 hεw
  have s0 := mul_nonneg k04 hεw
  have e1' := mul_le_mul_of_nonneg_right k14 hε.le
  have e2 := mul_le_mul_of_nonneg_right k24 hε.le
  have e0 := mul_nonneg k04 hε.le
  have dρ : |F.ρ t y - (scaleFlow ε U t x).ρ| ≤ K ^ 3 * (ε * w) + K * ε := by
    have h1 := abs_sub_le (F.ρ t y) (F.ρ t (M.yE t x)) (scaleFlow ε U t x).ρ
    have h2 := mul_le_mul_of_nonneg_left l1 (sq_nonneg K)
    have h3 : K ^ 2 * (K * ε * w) = K ^ 3 * (ε * w) := by ring
    linarith
  have du : |F.u t y - (scaleFlow ε U t x).u| ≤ K * (ε * w) + K * ε := by
    have h1 := abs_sub_le (F.u t y) (F.u t (M.yE t x)) (scaleFlow ε U t x).u
    linarith
  have dθ : |F.θ t y - (scaleFlow ε U t x).θ| ≤ K * (ε * w) + K * ε := by
    have h1 := abs_sub_le (F.θ t y) (F.θ t (M.yE t x)) (scaleFlow ε U t x).θ
    linarith
  have hρE : |(scaleFlow ε U t x).ρ| ≤ 2 * K := by
    have h1 := abs_le.1 n1
    have h2 : K * ε ≤ K := mul_le_of_le_one_right hK0.le hε1
    have h3 : 0 < K⁻¹ := inv_pos.2 hK0
    exact abs_le.2 ⟨by linarith [h1.2, bρ.1], by linarith [h1.1, bρ.2]⟩
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h1 : F.ρ t y * F.u t y - (scaleFlow ε U t x).ρ * (scaleFlow ε U t x).u =
      (F.ρ t y - (scaleFlow ε U t x).ρ) * F.u t y + (scaleFlow ε U t x).ρ * (F.u t y - (scaleFlow ε U t x).u) := by ring
  have h2 : |(F.ρ t y - (scaleFlow ε U t x).ρ) * F.u t y| ≤ (K ^ 3 * (ε * w) + K * ε) * K := by
    rw [abs_mul]; exact mul_le_mul dρ bu (abs_nonneg _) (by positivity)
  have h3 : |(scaleFlow ε U t x).ρ * (F.u t y - (scaleFlow ε U t x).u)| ≤ 2 * K * (K * (ε * w) + K * ε) := by
    rw [abs_mul]; exact mul_le_mul hρE du (abs_nonneg _) (by positivity)
  rw [h1]
  calc |(F.ρ t y - (scaleFlow ε U t x).ρ) * F.u t y + (scaleFlow ε U t x).ρ * (F.u t y - (scaleFlow ε U t x).u)|
      ≤ (K ^ 3 * (ε * w) + K * ε) * K + 2 * K * (K * (ε * w) + K * ε) := (abs_add_le _ _).trans (add_le_add h2 h3)
    _ = K ^ 4 * (ε * w) + 2 * (K ^ 2 * (ε * w)) + 3 * (K ^ 2 * ε) := by ring
    _ ≤ 3 * (K ^ 4 * (ε * w)) + 3 * (K ^ 4 * ε) := by linarith
    _ = 3 * K ^ 4 * ε * w + 3 * K ^ 4 * ε := by ring

/-! ### Gronwall's lemma -/

private lemma fc_gron {f f' : ℝ → ℝ} {δ L b : ℝ} (hL : 0 < L) (hf : ContinuousOn f (Icc 0 b))
    (hf' : ∀ x ∈ Ico 0 b, HasDerivWithinAt f (f' x) (Ici x) x) (h0 : |f 0| ≤ δ)
    (hb : ∀ x ∈ Ico 0 b, |f' x| ≤ L * |f x| + L) : ∀ x ∈ Icc 0 b, |f x| ≤ (δ + 1) * Real.exp (L * x) := by
  intro x hx
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := δ) (K := L) (ε := L) hf hf'
    (by simpa only [Real.norm_eq_abs] using h0) (by simpa only [Real.norm_eq_abs] using hb) x hx
  simp only [gronwallBound_of_K_ne_0 hL.ne', sub_zero, div_self hL.ne', one_mul, Real.norm_eq_abs] at h
  linarith

private lemma fc_two_sided {D D' : ℝ → ℝ} {δ L b : ℝ} (hL : 0 < L) (hD : ∀ x, HasDerivAt D (D' x) x) (h0 : |D 0| ≤ δ)
    (hB : ∀ x, |D' x| ≤ L * |D x| + L) (x : ℝ) (hx : |x| ≤ b) : |D x| ≤ (δ + 1) * Real.exp (L * b) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  have hmono : ∀ y : ℝ, y ≤ b → (δ + 1) * Real.exp (L * y) ≤ (δ + 1) * Real.exp (L * b) := fun y hy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy hL.le)) (by linarith)
  rcases le_total 0 x with h | h
  · have h1 := fc_gron (f := D) (f' := D') (b := x) hL (fun y _ => (hD y).continuousAt.continuousWithinAt)
      (fun y _ => (hD y).hasDerivWithinAt) h0 (fun y _ => hB y) x ⟨h, le_rfl⟩
    exact h1.trans (hmono x ((le_abs_self x).trans hx))
  · have hN : ∀ y, HasDerivAt (fun z => D (-z)) (-D' (-y)) y := by
      intro y
      have h1 := HasDerivAt.comp (h₂ := D) (h := fun z : ℝ => -z) y (hD (-y)) (hasDerivAt_neg y)
      have h2 : D' (-y) * -1 = -D' (-y) := by ring
      rw [h2] at h1
      exact h1
    have h1 := fc_gron (f := fun z => D (-z)) (f' := fun z => -D' (-z)) (b := -x) (δ := δ) hL
      (fun y _ => (hN y).continuousAt.continuousWithinAt) (fun y _ => (hN y).hasDerivWithinAt)
      (by simpa only [neg_zero] using h0) (fun y _ => by simpa only [abs_neg] using hB (-y)) (-x) ⟨by linarith, le_rfl⟩
    simp only [neg_neg] at h1
    exact h1.trans (hmono (-x) ((neg_le_abs x).trans hx))

private lemma fc_C₁_pos {k : Consts} (hk : k.Good) (T : ℝ) : 0 < k.C₁ T := by
  have h1 : 0 < k.K := by linarith [hk.one_le_K]
  have h2 := hk.C₀_pos
  unfold Consts.C₁
  positivity

/-- On a bounded interval (in the original units) the parameters differ at most by `d ε`. -/
private lemma fc_near {k : Consts} (hk : k.Good) (T : ℝ) :
    ∃ d ≥ (0 : ℝ), ∀ (ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (Y : ℝ → ℝ → ℝ) (C C₀ : ℝ) (M : MixRef),
      IsClose k T ε U F → IsMassMap F (T / ε) Y → IsFlowMix C C₀ ε T U M → ∀ t ∈ Icc 0 (T / ε), ∀ x, |x| ≤ k.C₁ T / ε →
        |F.ρ t (Y t x) - (scaleFlow ε U t x).ρ| ≤ d * ε ∧ |F.u t (Y t x) - (scaleFlow ε U t x).u| ≤ d * ε ∧
        |F.θ t (Y t x) - (scaleFlow ε U t x).θ| ≤ d * ε := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 3 * k.K ^ 4 := ⟨_, rfl⟩
  have hK0 : 0 < k.K := by linarith [hk.one_le_K]
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = (Real.exp (κ * T) + 1) * Real.exp (κ * k.C₁ T) := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  refine ⟨κ * (Δ + 1), by positivity, ?_⟩
  intro ε U F Y C C₀ M hF hY hM t ht x hx
  have hε := hF.ε_pos
  have hL : 0 < κ * ε := mul_pos hκ0 hε
  have rates := fun (s : ℝ) (hs : s ∈ Icc 0 (T / ε)) (x y : ℝ) => fc_rates hk hF hM hs x y
  rw [← hκ] at rates
  have h0 : |Y t 0 - M.yE t 0| ≤ Real.exp (κ * T) := by
    have h := fc_gron (f := fun s => Y s 0 - M.yE s 0)
      (f' := fun s => -(F.ρ s (Y s 0) * F.u s (Y s 0)) - -((scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u)) (δ := 0) (b := T / ε) hL
      (fun s hs => ((hY.time s hs 0).continuousWithinAt).sub ((hM.yE_t s hs 0).continuousWithinAt))
      (fun s hs => ((hY.time s ⟨hs.1, hs.2.le⟩ 0).sub (hM.yE_t s ⟨hs.1, hs.2.le⟩ 0)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (by simp [hY.zero, hM.yE_zero])
      (fun s hs => by
        show |-(F.ρ s (Y s 0) * F.u s (Y s 0)) - -((scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u)| ≤ κ * ε * |Y s 0 - M.yE s 0| + κ * ε
        have e : -(F.ρ s (Y s 0) * F.u s (Y s 0)) - -((scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u) =
          -(F.ρ s (Y s 0) * F.u s (Y s 0) - (scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u) := by ring
        rw [e, abs_neg]
        exact (rates s ⟨hs.1, hs.2.le⟩ 0 (Y s 0)).2.2.2) t ht
    have h1 : t * ε ≤ T := (le_div_iff₀ hε).1 ht.2
    have h2 : κ * ε * t ≤ κ * T := by
      calc κ * ε * t = κ * (t * ε) := by ring
        _ ≤ κ * T := mul_le_mul_of_nonneg_left h1 hκ0.le
    calc |Y t 0 - M.yE t 0| ≤ (0 + 1) * Real.exp (κ * ε * t) := h
      _ = Real.exp (κ * ε * t) := by ring
      _ ≤ Real.exp (κ * T) := Real.exp_le_exp.2 h2
  have hD : |Y t x - M.yE t x| ≤ Δ := by
    have h := fc_two_sided (D := fun x => Y t x - M.yE t x) (D' := fun x => F.ρ t (Y t x) - (scaleFlow ε U t x).ρ) (b := k.C₁ T / ε) hL
      (fun x => (hY.space t ht x).sub (hM.yE_x t ht x)) h0 (fun x => (rates t ht x (Y t x)).1) x hx
    have e : κ * ε * (k.C₁ T / ε) = κ * k.C₁ T := by rw [mul_assoc, mul_div_cancel₀ _ hε.ne']
    rw [e, ← hΔ] at h
    exact h
  have hfin : κ * ε * |Y t x - M.yE t x| + κ * ε ≤ κ * (Δ + 1) * ε := by
    have h := mul_le_mul_of_nonneg_left hD hL.le
    linarith
  obtain ⟨a1, a2, a3, -⟩ := rates t ht x (Y t x)
  exact ⟨a1.trans hfin, a2.trans hfin, a3.trans hfin⟩

/-- Outside of this interval both references are the same constant state. -/
private lemma fc_far {k : Consts} (hk : k.Good) {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {Y : ℝ → ℝ → ℝ}
    (hF : IsClose k T ε U F) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x : ℝ} (hx : k.C₁ T / ε < |x|) :
    F.state t (Y t x) = scaleFlow ε U t x ∧ k.C₀ / ε ≤ |Y t x| := by
  have hK := hk.one_le_K
  have hK0 : 0 < k.K := by linarith
  have hKi : 0 < k.K⁻¹ := inv_pos.2 hK0
  have hC := hk.C₀_pos
  have hε := hF.ε_pos
  have hT := hF.T_pos
  have hTε : 0 ≤ T / ε := (div_pos hT hε).le
  have hY0 : |Y t 0| ≤ k.K ^ 2 * (T / ε) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Y s 0)
      (f' := fun s => -(F.ρ s (Y s 0) * F.u s (Y s 0))) (s := Icc 0 (T / ε)) (C := k.K ^ 2) (fun s hs => hY.time s hs 0)
      (fun s hs => by
        show ‖-(F.ρ s (Y s 0) * F.u s (Y s 0))‖ ≤ k.K ^ 2
        rw [Real.norm_eq_abs, abs_neg, abs_mul, sq]
        have b := fc_rho hk hF hs (Y s 0)
        exact mul_le_mul (abs_le.2 ⟨by linarith [b.1], b.2⟩) (hF.box_u s hs _) (abs_nonneg _) hK0.le)
      (convex_Icc _ _) (⟨le_rfl, hTε⟩ : (0 : ℝ) ∈ Icc 0 (T / ε)) ht
    simp only [hY.zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
  have grow : ∀ a b : ℝ, a ≤ b → k.K⁻¹ * (b - a) ≤ Y t b - Y t a := fun a b hab =>
    mul_sub_le_image_sub_of_le_deriv (f := Y t) (fun z => (hY.space t ht z).differentiableAt)
      (fun z => by rw [(hY.space t ht z).deriv]; exact (fc_rho hk hF ht _).1) hab
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = (k.C₀ + k.K ^ 2 * T) / ε := ⟨_, rfl⟩
  have hS : S = k.C₀ / ε + k.K ^ 2 * (T / ε) := by rw [hSd]; ring
  have hC1 : k.C₁ T / ε = k.C₀ / ε + k.K * S := by
    unfold Consts.C₁
    rw [abs_of_pos hT, hSd]
    ring
  have hCε : 0 < k.C₀ / ε := div_pos hC hε
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := mul_nonneg (sq_nonneg k.K) hTε
    linarith
  have hKS : 0 ≤ k.K * S := mul_nonneg hK0.le hS0
  have hSx : S ≤ k.K⁻¹ * |x| := by
    have h1 : k.K * S ≤ |x| := by linarith
    calc S = k.K⁻¹ * (k.K * S) := by rw [← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul]
      _ ≤ k.K⁻¹ * |x| := mul_le_mul_of_nonneg_left h1 hKi.le
  have hY1 := abs_le.1 hY0
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx hSx
    have g := grow 0 x h
    rw [sub_zero] at g
    have hy : k.C₀ / ε ≤ Y t x := by linarith [hY1.1]
    obtain ⟨S', hS'⟩ := hF.right
    refine ⟨((hS' t ht).2 _ hy).trans ((hS' t ht).1 x (by linarith)).symm, hy.trans (le_abs_self _)⟩
  · rw [abs_of_nonpos h] at hx hSx
    have g := grow x 0 h
    rw [zero_sub] at g
    have hy : Y t x ≤ -(k.C₀ / ε) := by linarith [hY1.2]
    obtain ⟨S', hS'⟩ := hF.left
    refine ⟨((hS' t ht).2 _ hy).trans ((hS' t ht).1 x (by linarith)).symm, ?_⟩
    linarith [neg_le_abs (Y t x)]

/-! ### Integration -/

private lemma fc_integrate {g k₁ k₂ : Phase → ℝ} {G : Vec3 → ℝ} {A L ε : ℝ} (hA : 0 ≤ A) (hGi : Integrable G) (hG0 : ∀ v, 0 ≤ G v)
    (hr : ∀ z, 0 ≤ relDensity (g z) (k₂ z))
    (h1 : ∀ z : Phase, |z.1| ≤ L → relDensity (g z) (k₁ z) ≤ A * relDensity (g z) (k₂ z) + A * (ε ^ 2 * G z.2))
    (h2 : ∀ z : Phase, L < |z.1| → relDensity (g z) (k₁ z) ≤ A * relDensity (g z) (k₂ z)) :
    relEnt g k₁ ≤ ENNReal.ofReal A * relEnt g k₂ + ENNReal.ofReal (2 * L) * ENNReal.ofReal (A * (ε ^ 2 * ∫ v, G v)) := by
  obtain ⟨i, hi⟩ : ∃ i : ℝ → ℝ≥0∞, i = (Icc (-L) L).indicator (fun _ => (1 : ℝ≥0∞)) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Vec3 → ℝ≥0∞, j = fun v => ENNReal.ofReal (A * (ε ^ 2 * G v)) := ⟨_, rfl⟩
  have hint : Integrable (fun v => A * (ε ^ 2 * G v)) := (hGi.const_mul _).const_mul _
  have him : AEMeasurable i (volume : Measure ℝ) := by
    rw [hi]; exact (measurable_const.indicator measurableSet_Icc).aemeasurable
  have hjm : AEMeasurable j (volume : Measure Vec3) := by
    rw [hj]; exact hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hm' : AEMeasurable (fun z : ℝ × Vec3 => i z.1 * j z.2) ((volume : Measure ℝ).prod (volume : Measure Vec3)) :=
    him.comp_fst.mul hjm.comp_snd
  have hm : AEMeasurable (fun z : Phase => i z.1 * j z.2) (volume : Measure Phase) := hm'
  have hprod : ∫⁻ z : Phase, i z.1 * j z.2 = (∫⁻ x, i x) * ∫⁻ v, j v := lintegral_prod_mul him hjm
  have hiv : ∫⁻ x, i x = ENNReal.ofReal (2 * L) := by
    rw [hi, lintegral_indicator_const measurableSet_Icc, one_mul, Real.volume_Icc]
    congr 1
    ring
  have hjv : ∫⁻ v, j v = ENNReal.ofReal (A * (ε ^ 2 * ∫ v, G v)) := by
    simp only [hj]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun v => mul_nonneg hA (mul_nonneg (sq_nonneg _) (hG0 v))), integral_const_mul, integral_const_mul]
  have hpt : ∀ z : Phase, ENNReal.ofReal (relDensity (g z) (k₁ z)) ≤
      ENNReal.ofReal A * ENNReal.ofReal (relDensity (g z) (k₂ z)) + i z.1 * j z.2 := by
    intro z
    rw [← ENNReal.ofReal_mul hA]
    by_cases hz : |z.1| ≤ L
    · have hz' : i z.1 = 1 := by
        rw [hi]; exact Set.indicator_of_mem (show z.1 ∈ Icc (-L) L from abs_le.1 hz) _
      have hj' : j z.2 = ENNReal.ofReal (A * (ε ^ 2 * G z.2)) := by rw [hj]
      rw [hz', one_mul, hj', ← ENNReal.ofReal_add (mul_nonneg hA (hr z)) (mul_nonneg hA (mul_nonneg (sq_nonneg _) (hG0 _)))]
      exact ENNReal.ofReal_le_ofReal (h1 z hz)
    · exact (ENNReal.ofReal_le_ofReal (h2 z (not_le.1 hz))).trans le_self_add
  rw [fc_relEnt, fc_relEnt]
  calc ∫⁻ z : Phase, ENNReal.ofReal (relDensity (g z) (k₁ z))
      ≤ ∫⁻ z : Phase, (ENNReal.ofReal A * ENNReal.ofReal (relDensity (g z) (k₂ z)) + i z.1 * j z.2) := lintegral_mono hpt
    _ = (∫⁻ z : Phase, ENNReal.ofReal A * ENNReal.ofReal (relDensity (g z) (k₂ z))) + ∫⁻ z : Phase, i z.1 * j z.2 :=
        lintegral_add_right' _ hm
    _ = ENNReal.ofReal A * (∫⁻ z : Phase, ENNReal.ofReal (relDensity (g z) (k₂ z))) +
          ENNReal.ofReal (2 * L) * ENNReal.ofReal (A * (ε ^ 2 * ∫ v, G v)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod, hiv, hjv]

private lemma fc_finish {A Λ I ε : ℝ} (hA : 0 ≤ A) (hΛ : 0 ≤ Λ) (hI : 0 ≤ I) (hε : 0 < ε) {X R : ℝ≥0∞}
    (h : X ≤ ENNReal.ofReal A * R + ENNReal.ofReal (2 * (Λ / ε)) * ENNReal.ofReal (A * (ε ^ 2 * I))) :
    X ≤ ENNReal.ofReal (A * (1 + 2 * Λ * I)) * (R + ENNReal.ofReal ε) := by
  have h0 : 0 ≤ 2 * Λ * I := by positivity
  have h1 : ENNReal.ofReal (2 * (Λ / ε)) * ENNReal.ofReal (A * (ε ^ 2 * I)) = ENNReal.ofReal (A * (2 * Λ * I)) * ENNReal.ofReal ε := by
    have n1 : 0 ≤ 2 * (Λ / ε) := by positivity
    have hq : Λ / ε * ε = Λ := div_mul_cancel₀ _ hε.ne'
    have e : 2 * (Λ / ε) * (A * (ε ^ 2 * I)) = A * (2 * Λ * I) * ε := by
      calc 2 * (Λ / ε) * (A * (ε ^ 2 * I)) = 2 * A * I * ε * (Λ / ε * ε) := by ring
        _ = A * (2 * Λ * I) * ε := by rw [hq]; ring
    rw [← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul (mul_nonneg hA h0), e]
  have h2 : A ≤ A * (1 + 2 * Λ * I) := le_mul_of_one_le_right hA (by linarith)
  have h3 : A * (2 * Λ * I) ≤ A * (1 + 2 * Λ * I) := mul_le_mul_of_nonneg_left (by linarith) hA
  rw [h1] at h
  rw [mul_add]
  exact h.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) le_rfl))

private lemma fc_field (F : Approx) (Y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) :
    F.field Y t z = (F.state t (Y t z.1)).gas z.2 * Real.exp (F.ψ t (Y t z.1) (z.2 - F.u t (Y t z.1) • e1)) := by
  have e : F.field Y t z = maxwellian (F.ρ t (Y t z.1)) 0 (F.θ t (Y t z.1)) (z.2 - F.u t (Y t z.1) • e1) *
      Real.exp (F.ψ t (Y t z.1) (z.2 - F.u t (Y t z.1) • e1)) := rfl
  rw [e, fc_maxw_shift]

private lemma fc_box_weaken {m m' B B' : ℝ} {S : State} (h : S.InBox m B) (hm : m' ≤ m) (hB : B ≤ B') : S.InBox m' B' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fc_box_elim h
  exact fc_box_mk (hm.trans h1) (h2.trans hB) (h3.trans hB) (hm.trans h4) (h5.trans hB)

/-- The comparison of the approximate solution with the Maxwellian of the flow of Euler, in the units of the mean free path. -/
theorem close_compare {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (k : Consts) (hk : k.Good) (hbq : k.b * k.q ≤ 1 / 2) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (F : Approx) (Y : ℝ → ℝ → ℝ), IsClose k T ε U F → IsMassMap F (T / ε) Y →
      ∀ t ∈ Icc 0 (T / ε), ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
        relEnt g (F.field Y t) ≤ ENNReal.ofReal C * (relEnt g (flowGas (scaleFlow ε U) t) + ENNReal.ofReal ε) ∧
        relEnt g (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal C * (relEnt g (F.field Y t) + ENNReal.ofReal ε) := by
  obtain ⟨C, hC, C₀, hC₀, hmix⟩ := exists_flowMix hU
  have hC' : 0 < C := lt_of_lt_of_le one_pos hC
  have hK0 : 0 < k.K := by linarith [hk.one_le_K]
  have hCe : 0 < C * Real.exp C := mul_pos hC' (Real.exp_pos _)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (C * Real.exp C)⁻¹ k.K⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (C * Real.exp C) k.K := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min (inv_pos.2 hCe) (inv_pos.2 hK0)
  have hm1 : m ≤ (C * Real.exp C)⁻¹ := by rw [hm]; exact min_le_left _ _
  have hm2 : m ≤ k.K⁻¹ := by rw [hm]; exact min_le_right _ _
  have hB1 : C * Real.exp C ≤ B := by rw [hB]; exact le_max_left _ _
  have hB2 : k.K ≤ B := by rw [hB]; exact le_max_right _ _
  obtain ⟨d, hd, hnear⟩ := fc_near hk T
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 + |k.K| * ‖e1‖ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨A, hA, G, hGi, hG0, hpt⟩ := fc_point (P₁ := k.K * 3 ^ k.q) (P₂ := k.K * E ^ k.q) B hm0 hd (by positivity) k.q
  have hA1 : 1 ≤ A := hA
  have hA0 : 0 ≤ A := by linarith
  have hΛ := fc_C₁_pos hk T
  have hI : 0 ≤ ∫ v, G v := integral_nonneg hG0
  have hI' : 0 ≤ 2 * k.C₁ T * ∫ v, G v := by positivity
  refine ⟨A * (1 + 2 * k.C₁ T * ∫ v, G v), hA1.trans (le_mul_of_one_le_right hA0 (by linarith)), ?_⟩
  intro ε hε F Y hF hY t ht g _ hg
  obtain ⟨M, hM⟩ := hmix ε hε
  have box1 : ∀ x, (F.state t (Y t x)).InBox m B := by
    intro x
    have b1 := fc_rho hk hF ht (Y t x)
    have b2 := hF.box_u t ht (Y t x)
    have b3 := hF.box_θ t ht (Y t x)
    exact fc_box_mk (hm2.trans b1.1) (b1.2.trans hB2) (b2.trans hB2) (hm2.trans b3.1) (b3.2.trans hB2)
  have box2 : ∀ x, (scaleFlow ε U t x).InBox m B := by
    intro x
    have b := hM.toIsMixRef.box ht x (M.yE t x)
    rw [hM.flow t ht x] at b
    exact fc_box_weaken b hm1 hB1
  have pos1 : ∀ z : Phase, 0 < F.field Y t z := by
    intro z
    rw [fc_field]
    exact mul_pos (gas_nonneg hm0 (box1 z.1) z.2) (Real.exp_pos _)
  have pos2 : ∀ z : Phase, 0 < flowGas (scaleFlow ε U) t z := by
    intro z
    rw [fc_flowGas]
    exact gas_nonneg hm0 (box2 z.1) z.2
  have near : ∀ z : Phase, |z.1| ≤ k.C₁ T / ε →
      relDensity (g z) (F.field Y t z) ≤ A * relDensity (g z) (flowGas (scaleFlow ε U) t z) + A * (ε ^ 2 * G z.2) ∧
      relDensity (g z) (flowGas (scaleFlow ε U) t z) ≤ A * relDensity (g z) (F.field Y t z) + A * (ε ^ 2 * G z.2) := by
    intro z hz
    obtain ⟨n1, n2, n3⟩ := hnear ε U F Y C C₀ M hF hY hM t ht z.1 hz
    obtain ⟨p1, p2⟩ := fc_psi hk hbq hF ht (Y t z.1) (z.2 - F.u t (Y t z.1) • e1)
    have p3 : |F.ψ t (Y t z.1) (z.2 - F.u t (Y t z.1) • e1)| ≤ k.K * E ^ k.q * ε * ang z.2 ^ k.q := by
      have h1 : ang (z.2 - F.u t (Y t z.1) • e1) ≤ E * ang z.2 := by
        rw [hE]; exact fc_ang_shift (hF.box_u t ht (Y t z.1)) z.2
      have h2 : 0 ≤ ang (z.2 - F.u t (Y t z.1) • e1) := by linarith [fc_one_le_ang (z.2 - F.u t (Y t z.1) • e1)]
      calc |F.ψ t (Y t z.1) (z.2 - F.u t (Y t z.1) • e1)| ≤ k.K * ε * ang (z.2 - F.u t (Y t z.1) • e1) ^ k.q := p2
        _ ≤ k.K * ε * (E * ang z.2) ^ k.q :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 _) (mul_nonneg hK0.le hε.1.le)
        _ = k.K * E ^ k.q * ε * ang z.2 ^ k.q := by rw [mul_pow]; ring
    rw [fc_field, fc_flowGas]
    exact hpt ε hε (F.state t (Y t z.1)) (scaleFlow ε U t z.1) (box1 _) (box2 _) n1 n2 n3 z.2 _ (g z) p1 p3 (hg z)
  have far : ∀ z : Phase, k.C₁ T / ε < |z.1| → F.field Y t z = flowGas (scaleFlow ε U) t z := by
    intro z hz
    obtain ⟨s1, s2⟩ := fc_far hk hF hY ht hz
    have hψ : F.ψ t (Y t z.1) (z.2 - F.u t (Y t z.1) • e1) = 0 := by
      unfold Approx.ψ
      rw [hF.ψ_far t ht (Y t z.1) s2, mul_zero]
    rw [fc_field, fc_flowGas, hψ, Real.exp_zero, mul_one, s1]
  have big : ∀ x : ℝ, 0 ≤ x → x ≤ A * x := fun x hx => le_mul_of_one_le_left hx hA1
  constructor
  · refine fc_finish hA0 hΛ.le hI hε.1 (fc_integrate hA0 hGi hG0 (fun z => fc_rel_nonneg (hg z) (pos2 z)) (fun z hz => (near z hz).1) ?_)
    intro z hz
    rw [far z hz]
    exact big _ (fc_rel_nonneg (hg z) (pos2 z))
  · refine fc_finish hA0 hΛ.le hI hε.1 (fc_integrate hA0 hGi hG0 (fun z => fc_rel_nonneg (hg z) (pos1 z)) (fun z hz => (near z hz).2) ?_)
    intro z hz
    rw [far z hz]
    exact big _ (fc_rel_nonneg (hg z) (pos2 z))

/-! ### The original units -/

private lemma fp_field_units (F : Approx) (Y : ℝ → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    mfpAt ε (F.fieldEps Y ε t) = F.field Y (t / ε) := by
  funext z
  have h : ε * z.1 / ε = z.1 := mul_div_cancel_left₀ _ hε.ne'
  exact congrArg (fun x : ℝ => F.field Y (t / ε) (x, z.2)) h

private lemma fp_flow_units (U : ℝ → ℝ → State) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    mfpAt ε (flowGas U t) = flowGas (scaleFlow ε U) (t / ε) := by
  have h : ε * (t / ε) = t := mul_div_cancel₀ _ hε.ne'
  rw [← mfp_flowGas ε U, mfp_eq ε (flowGas U) (t / ε), h]

private lemma fp_rescale {C ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {g k₁ k₂ : Phase → ℝ}
    (h : relEnt (mfpAt ε g) (mfpAt ε k₁) ≤ ENNReal.ofReal C * (relEnt (mfpAt ε g) (mfpAt ε k₂) + ENNReal.ofReal ε)) :
    relEnt g k₁ ≤ ENNReal.ofReal C * (relEnt g k₂ + ENNReal.ofReal ε) := by
  have h1 : ENNReal.ofReal ε ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε.2
  have h2 : ENNReal.ofReal ε * ENNReal.ofReal ε ≤ ENNReal.ofReal ε := by
    calc ENNReal.ofReal ε * ENNReal.ofReal ε ≤ 1 * ENNReal.ofReal ε := mul_le_mul' h1 le_rfl
      _ = ENNReal.ofReal ε := one_mul _
  calc relEnt g k₁ = ENNReal.ofReal ε * relEnt (mfpAt ε g) (mfpAt ε k₁) := (relEnt_mfpAt hε.1 g k₁).symm
    _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal C * (relEnt (mfpAt ε g) (mfpAt ε k₂) + ENNReal.ofReal ε)) := mul_le_mul' le_rfl h
    _ = ENNReal.ofReal C * (ENNReal.ofReal ε * relEnt (mfpAt ε g) (mfpAt ε k₂) + ENNReal.ofReal ε * ENNReal.ofReal ε) := by ring
    _ = ENNReal.ofReal C * (relEnt g k₂ + ENNReal.ofReal ε * ENNReal.ofReal ε) := by rw [relEnt_mfpAt hε.1]
    _ ≤ ENNReal.ofReal C * (relEnt g k₂ + ENNReal.ofReal ε) := mul_le_mul' le_rfl (add_le_add le_rfl h2)

private lemma fp_chain {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {X₀ X₁ X₂ X₃ e : ℝ≥0∞} (h1 : X₁ ≤ ENNReal.ofReal a * (X₀ + e))
    (h2 : X₂ ≤ ENNReal.ofReal b * (X₁ + e)) (h3 : X₃ ≤ ENNReal.ofReal a * (X₂ + e)) :
    X₃ ≤ ENNReal.ofReal (a * (b * (a + 1) + 1)) * (X₀ + e) := by
  have he : e ≤ X₀ + e := le_add_self
  have hc : ENNReal.ofReal (a * (b * (a + 1) + 1)) = ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) := by
    have n1 : 0 ≤ b * (a + 1) := mul_nonneg hb (by linarith)
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_add n1 zero_le_one, ENNReal.ofReal_mul hb,
      ENNReal.ofReal_add ha zero_le_one, ENNReal.ofReal_one]
  have s1 : X₁ + e ≤ (ENNReal.ofReal a + 1) * (X₀ + e) := by
    calc X₁ + e ≤ ENNReal.ofReal a * (X₀ + e) + (X₀ + e) := add_le_add h1 he
      _ = (ENNReal.ofReal a + 1) * (X₀ + e) := by ring
  have s2 : X₂ + e ≤ (ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) * (X₀ + e) := by
    calc X₂ + e ≤ ENNReal.ofReal b * ((ENNReal.ofReal a + 1) * (X₀ + e)) + (X₀ + e) :=
          add_le_add (h2.trans (mul_le_mul' le_rfl s1)) he
      _ = (ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) * (X₀ + e) := by ring
  calc X₃ ≤ ENNReal.ofReal a * ((ENNReal.ofReal b * (ENNReal.ofReal a + 1) + 1) * (X₀ + e)) := h3.trans (mul_le_mul' le_rfl s2)
    _ = ENNReal.ofReal (a * (b * (a + 1) + 1)) * (X₀ + e) := by rw [hc]; ring

/-- The bound `H(f(t) | F^A(t)) ≤ C (H(f₀ | F^A(0)) + ε)` in the original units, for all `ε ≤ 1` in the original units. -/
theorem close_first_pass (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (k : Consts) (hk : k.Good) (hbq : k.b * k.q ≤ 1 / 2) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (F : Approx) (Y : ℝ → ℝ → ℝ), IsClose k T ε U F → IsMassMap F (T / ε) Y →
      ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
        IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
          relEnt (f t) (F.fieldEps Y ε t) ≤ ENNReal.ofReal C * (relEnt f₀ (F.fieldEps Y ε 0) + ENNReal.ofReal ε) := by
  obtain ⟨a, ha, hcomp⟩ := close_compare hU k hk hbq
  obtain ⟨b', hflow⟩ := flow_first_pass H hU
  have ha1 : 1 ≤ a := ha
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = max b' 0 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; exact le_max_right _ _
  have hbb : b' ≤ b := by rw [hb]; exact le_max_left _ _
  have hC1 : 1 ≤ a * (b * (a + 1) + 1) :=
    ha1.trans (le_mul_of_one_le_right ha0 (by linarith [mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ a + 1)]))
  refine ⟨a * (b * (a + 1) + 1), hC1, ?_⟩
  intro ε hε F Y hF hY p hp f f₀ hf₀ hf₀' hn hf t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  -- the comparison in the original units
  have comp : ∀ s ∈ Icc 0 T, ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) →
      relEnt g (F.fieldEps Y ε s) ≤ ENNReal.ofReal a * (relEnt g (flowGas U s) + ENNReal.ofReal ε) ∧
      relEnt g (flowGas U s) ≤ ENNReal.ofReal a * (relEnt g (F.fieldEps Y ε s) + ENNReal.ofReal ε) := by
    intro s hs g hg hg0
    have hs' : s / ε ∈ Icc 0 (T / ε) := ⟨div_nonneg hs.1 hε.1.le, div_le_div_of_nonneg_right hs.2 hε.1.le⟩
    have h := hcomp ε hε F Y hF hY (s / ε) hs' (mfpAt ε g) (measurable_mfpAt hg) (fun z => hg0 _)
    rw [← fp_field_units F Y hε.1 s, ← fp_flow_units U hε.1 s] at h
    exact ⟨fp_rescale hε h.1, fp_rescale hε h.2⟩
  by_cases htop : relEnt f₀ (F.fieldEps Y ε 0) = ⊤
  · have hpos : ENNReal.ofReal (a * (b * (a + 1) + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    rw [htop, top_add, ENNReal.mul_top hpos]
    exact le_top
  · have h0 := (comp 0 ⟨le_rfl, hT⟩ f₀ hf₀ hf₀').2
    have hfin : relEnt f₀ (flowGas U 0) < ⊤ :=
      lt_of_le_of_lt h0 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 htop, ENNReal.ofReal_lt_top⟩))
    obtain ⟨u, -, huniq, hbound⟩ := hflow p hp ε hε f₀ hf₀ hf₀' hn hfin
    have hae : f t =ᵐ[volume] u t := huniq f hf t ht
    have hsame : relEnt (f t) (flowGas U t) = relEnt (u t) (flowGas U t) := by
      rw [fc_relEnt, fc_relEnt]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with z hz
      rw [hz]
    have h2 : relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal b * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) := by
      rw [hsame]
      exact (hbound t ht).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hbb) le_rfl)
    obtain ⟨m1, m2⟩ := fc_sol hf ht
    exact fp_chain ha0 hb0 h0 h2 (comp t ht (f t) m1 m2).1

/-- The bound (5.1) with `ε` in place of `ε²`, for an approximate solution. -/
theorem first_pass (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (k : Consts) (hk : k.Good) (hbq : k.b * k.q ≤ 1 / 2) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ), IsApprox k T ε U F r → IsMassMap F (T / ε) Y →
      ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
        IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
          relEnt (f t) (F.fieldEps Y ε t) ≤ ENNReal.ofReal C * (relEnt f₀ (F.fieldEps Y ε 0) + ENNReal.ofReal ε) := by
  obtain ⟨C, hC, h⟩ := close_first_pass H hU k hk hbq
  exact ⟨C, hC, fun ε hε F _ Y hF => h ε hε F Y hF.close⟩

end HilbertExpansion

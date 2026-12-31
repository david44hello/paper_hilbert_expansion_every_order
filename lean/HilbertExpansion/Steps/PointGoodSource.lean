-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointGoodAux

public import HilbertExpansion.Steps.PointResid

import Mathlib.Tactic

@[expose] public section

/-!
# Proposition 4.2: the terms with the errors
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Bridges to the definitions

Each of these lemmas only unfolds a definition. -/

private lemma ps_velfin {g : Vec3 → ℝ} (h : VelFin g) : Integrable g ∧ ∀ v, 0 ≤ g v := by
  first
    | exact ⟨h.integrable, h.nonneg⟩
    | (obtain ⟨h1, h2, h3⟩ := h
       refine ⟨?_, ?_⟩ <;>
         first
           | exact h1
           | exact h2
           | exact h3
           | exact h3.1
           | exact h3.2
           | exact h3.2.1)

private lemma ps_ang (v : Vec3) : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  first
    | rfl
    | simp [ang]

private lemma ps_max (a : ℝ) (U : Vec3) {θ : ℝ} (hθ : 0 < θ) (v : Vec3) :
    maxwellian a U θ v = a * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v - U‖ ^ 2 / (2 * θ))) := by
  first
    | rfl
    | (unfold maxwellian; ring)
    | (unfold maxwellian; rw [neg_div])
    | (unfold maxwellian; rw [neg_div, neg_div])
    | (unfold maxwellian
       rw [neg_div, Real.rpow_neg (by positivity)]
       ring)

private lemma ps_gas (P : Loc) (v : Vec3) : P.gas v = maxwellian P.S.ρ (P.S.u • e1) P.S.θ v * Real.exp (P.ψ v) := by
  first
    | rfl
    | simp [Loc.gas, State.gas]

private lemma ps_loc (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ) (v : Vec3) : P.locGas a V ϑ v = maxwellian a V ϑ v * Real.exp (P.ψ v) := by
  first
    | rfl
    | simp [Loc.locGas]

private lemma ps_adm {P : Loc} {m B K b δ ε : ℝ} {q : ℕ} (h : P.Adm m B K q b δ ε) : P.S.InBox m B ∧ Measurable P.ψ := by
  first
    | exact ⟨h.1, h.2.1⟩
    | exact ⟨h.1, h.2⟩
    | (cases h; constructor <;> assumption)

private lemma ps_box {S : State} {m B : ℝ} (h : S.InBox m B) : m ≤ S.ρ ∧ S.ρ ≤ B ∧ |S.u| ≤ B ∧ m ≤ S.θ ∧ S.θ ≤ B := by
  first
    | exact h
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := h; exact ⟨h1, h2, h3, h4, h5⟩)
    | (obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h; exact ⟨h1, h2, h3, h4, h5⟩)
    | (obtain ⟨⟨h1, h2⟩, ⟨h4, h5⟩, h3⟩ := h; exact ⟨h1, h2, h3, h4, h5⟩)

private lemma ps_tt (P : Loc) (ε : ℝ) (N : ℕ) (g : Vec3 → ℝ) : P.tt ε N g = (prodψ P.ψ g).toReal + ε ^ N := by
  first
    | rfl
    | (unfold Loc.tt; ring)
    | simp [Loc.tt]

private lemma ps_near_ent {P : Loc} {κ R : ℝ} {A : ℕ} {g : Vec3 → ℝ} (h : P.Near κ A R g) : velEnt g P.gas < κ := by
  first
    | exact h.2.1
    | exact h.1
    | exact h.2.2.1
    | exact h.2.2
    | (cases h; assumption)

private lemma ps_near_exp {P : Loc} {κ R : ℝ} {A A' : ℕ} {g : Vec3 → ℝ} (hR : 1 ≤ R) (hA : A' ≤ A) (h : P.Near κ A R g) :
    P.Near κ A' R g := by
  have hp : (R ^ A)⁻¹ ≤ (R ^ A')⁻¹ :=
    inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hR) A') (pow_le_pow_right₀ hR hA)
  first
    | (obtain ⟨h1, h2, h3⟩ := h
       exact ⟨h1, h2, h3.trans (by gcongr)⟩)
    | (obtain ⟨h1, h2, h3, h4⟩ := h
       exact ⟨h1, h2, h3, h4.trans (by gcongr)⟩)

private lemma ps_ball {R : ℝ} {g : Vec3 → ℝ} {v : Vec3} (h : v ∈ ballB R g) : ‖v - bulkCenter g‖ ≤ |R * bulkRadius g| := by
  first
    | exact le_trans (le_of_lt h) (le_abs_self _)
    | exact le_trans h (le_abs_self _)
    | (rw [← dist_eq_norm]; exact le_trans h (le_abs_self _))
    | (rw [← dist_eq_norm]; exact le_trans (le_of_lt h) (le_abs_self _))

/-! ### The weight -/

private lemma ps_one_le (v : Vec3) : 1 ≤ ang v := by
  rw [ps_ang]
  exact Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg ‖v‖])

private lemma ps_ang0 (v : Vec3) : 0 ≤ ang v := le_trans zero_le_one (ps_one_le v)

private lemma ps_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [ps_ang]
  exact Real.sq_sqrt (by positivity)

private lemma ps_norm_le (v : Vec3) : ‖v‖ ≤ ang v := by
  rw [ps_ang]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith only [sq_nonneg ‖v‖]))

private lemma ps_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  rw [ps_ang]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [norm_nonneg v]⟩

private lemma ps_ang_cont : Continuous (ang : Vec3 → ℝ) := by
  have h : (ang : Vec3 → ℝ) = fun v => Real.sqrt (1 + ‖v‖ ^ 2) := funext ps_ang
  rw [h]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

private lemma ps_ball_ang {R : ℝ} {g : Vec3 → ℝ} : ∀ v ∈ ballB R g, ang v ≤ 1 + (|R * bulkRadius g| + ‖bulkCenter g‖) := by
  intro v hv
  have h1 := ps_ball hv
  have h2 := norm_add_le (v - bulkCenter g) (bulkCenter g)
  rw [sub_add_cancel] at h2
  have h3 := ps_ang_le v
  linarith only [h1, h2, h3]

/-! ### Elementary inequalities for the Maxwellians -/

private lemma ps_exp_one (x y : ℝ) : Real.exp x - Real.exp y ≤ (x - y) * Real.exp x := by
  have h := Real.add_one_le_exp (y - x)
  have h2 : Real.exp x * Real.exp (y - x) = Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  rw [h2] at h3
  nlinarith only [h3]

private lemma ps_exp_diff (x y : ℝ) : |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
  have h1 := ps_exp_one x y
  have h4 := ps_exp_one y x
  have ha := abs_nonneg (x - y)
  have k1 := mul_le_mul_of_nonneg_right (le_abs_self (x - y)) (Real.exp_pos x).le
  have k2 := mul_le_mul_of_nonneg_right (neg_abs_le (x - y)) (Real.exp_pos y).le
  have k3 := mul_nonneg ha (Real.exp_pos x).le
  have k4 := mul_nonneg ha (Real.exp_pos y).le
  rw [abs_le]
  constructor
  · nlinarith only [h4, k2, k3]
  · nlinarith only [h1, k1, k4]

private lemma ps_log_one {Λ x y : ℝ} (hΛ : 0 < Λ) (hx : Λ⁻¹ ≤ x) (hy : Λ⁻¹ ≤ y) : Real.log x - Real.log y ≤ Λ * |x - y| := by
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hΛ) hx
  have hy0 : 0 < y := lt_of_lt_of_le (inv_pos.mpr hΛ) hy
  have hi : y⁻¹ ≤ Λ := inv_le_of_inv_le₀ hΛ hy
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hx0.ne' hy0.ne'] at h
  have h2 : x / y - 1 = (x - y) * y⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hy0.ne', div_eq_mul_inv]
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (x - y)) (inv_pos.mpr hy0).le
  have h4 := mul_le_mul_of_nonneg_left hi (abs_nonneg (x - y))
  rw [h2] at h
  nlinarith only [h, h3, h4]

private lemma ps_log_diff {Λ x y : ℝ} (hΛ : 0 < Λ) (hx : Λ⁻¹ ≤ x) (hy : Λ⁻¹ ≤ y) : |Real.log x - Real.log y| ≤ Λ * |x - y| := by
  have h1 := ps_log_one hΛ hx hy
  have h2 := ps_log_one hΛ hy hx
  rw [abs_sub_comm y x] at h2
  rw [abs_le]
  constructor
  · linarith only [h2]
  · exact h1

private lemma ps_inv_diff {Λ x y : ℝ} (hΛ : 0 < Λ) (hx : Λ⁻¹ ≤ x) (hy : Λ⁻¹ ≤ y) : |x⁻¹ - y⁻¹| ≤ Λ ^ 2 * |x - y| := by
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hΛ) hx
  have hy0 : 0 < y := lt_of_lt_of_le (inv_pos.mpr hΛ) hy
  have hix : x⁻¹ ≤ Λ := inv_le_of_inv_le₀ hΛ hx
  have hiy : y⁻¹ ≤ Λ := inv_le_of_inv_le₀ hΛ hy
  have px : 0 < x⁻¹ := inv_pos.mpr hx0
  have py : 0 < y⁻¹ := inv_pos.mpr hy0
  have h1 : x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by
    rw [inv_sub_inv hx0.ne' hy0.ne', div_eq_mul_inv, mul_inv]
  have h2 : x⁻¹ * y⁻¹ ≤ Λ * Λ := mul_le_mul hix hiy py.le hΛ.le
  have h3 : |y - x| = |x - y| := abs_sub_comm y x
  rw [h1, abs_mul, h3, abs_of_pos (mul_pos px py)]
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (x - y))
  nlinarith only [h4]

private lemma ps_quad {Λ n n' τ τ' s d a : ℝ} (hΛ : 1 ≤ Λ) (ha : 1 ≤ a) (hn : 0 ≤ n) (hn' : 0 ≤ n') (h1 : n ≤ 2 * Λ * a)
    (h2 : n' ≤ 2 * Λ * a) (hs : |n - n'| ≤ s) (hτ0 : 0 ≤ τ) (hτ : τ ≤ Λ) (hd : |τ - τ'| ≤ Λ ^ 2 * d) :
    |n ^ 2 * τ / 2 - n' ^ 2 * τ' / 2| ≤ 2 * (Λ ^ 2 * a ^ 2 * s) + 2 * (Λ ^ 4 * a ^ 2 * d) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs
  have hsum : 0 ≤ n + n' := add_nonneg hn hn'
  have k1 : |(n - n') * ((n + n') * τ)| ≤ s * (4 * Λ * a * Λ) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hsum hτ0)]
    exact mul_le_mul hs (mul_le_mul (by linarith only [h1, h2]) hτ hτ0 (by positivity)) (mul_nonneg hsum hτ0) hs0
  have k2 : |n' ^ 2 * (τ - τ')| ≤ (2 * Λ * a) ^ 2 * (Λ ^ 2 * d) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg n')]
    exact mul_le_mul (pow_le_pow_left₀ hn' h2 2) hd (abs_nonneg _) (by positivity)
  have k3 : Λ ^ 2 * s * a ≤ Λ ^ 2 * s * a ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [ha]) (mul_nonneg (sq_nonneg Λ) hs0)
  have k1' := abs_le.mp k1
  have k2' := abs_le.mp k2
  rw [abs_le]
  constructor
  · nlinarith only [k1'.1, k2'.1, k3]
  · nlinarith only [k1'.2, k2'.2, k3]

/-- The box for the parameters of a Maxwellian. -/
private structure PsBox (Λ a : ℝ) (U : Vec3) (θ : ℝ) : Prop where
  a1 : Λ⁻¹ ≤ a
  a2 : a ≤ Λ
  u : ‖U‖ ≤ Λ
  t1 : Λ⁻¹ ≤ θ
  t2 : θ ≤ Λ

/-- The logarithm of the Maxwellian. -/
private noncomputable def psL (a : ℝ) (U : Vec3) (θ : ℝ) (v : Vec3) : ℝ :=
  Real.log a - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ)

private lemma ps_max_exp {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U v : Vec3) : maxwellian a U θ v = Real.exp (psL a U θ v) := by
  have hp : 0 < 2 * Real.pi * θ := mul_pos (mul_pos two_pos Real.pi_pos) hθ
  calc maxwellian a U θ v
      = a * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v - U‖ ^ 2 / (2 * θ))) := ps_max a U hθ v
    _ = Real.exp (Real.log a) * Real.exp (Real.log (2 * Real.pi * θ) * (-(3 : ℝ) / 2)) *
          Real.exp (-(‖v - U‖ ^ 2 / (2 * θ))) := by
        rw [Real.exp_log ha, Real.rpow_def_of_pos hp]
    _ = Real.exp (psL a U θ v) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold psL
        ring

private lemma ps_max_cont {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U : Vec3) : Continuous (fun v => maxwellian a U θ v) := by
  have h : (fun v => maxwellian a U θ v) = fun v => Real.exp (psL a U θ v) := funext fun v => ps_max_exp ha hθ U v
  rw [h]
  have h2 : Continuous (fun v : Vec3 => ‖v - U‖ ^ 2 / (2 * θ)) :=
    ((continuous_id.sub continuous_const).norm.pow 2).div_const _
  exact Real.continuous_exp.comp (continuous_const.sub h2)

private lemma ps_L_upper {Λ a θ : ℝ} {U : Vec3} (hΛ : 1 ≤ Λ) (h : PsBox Λ a U θ) (v : Vec3) :
    psL a U θ v ≤ (5 / 2 * Real.log Λ + Λ / 2) + -(‖v‖ ^ 2 / (4 * Λ)) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.a1
  have hθ0 : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.t1
  have k1 : Real.log a ≤ Real.log Λ := Real.log_le_log ha0 h.a2
  have k2 : -Real.log Λ ≤ Real.log (2 * Real.pi * θ) := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.mpr hΛ0) (h.t1.trans ?_)
    nlinarith only [Real.two_le_pi, hθ0, mul_nonneg (sub_nonneg.mpr Real.two_le_pi) hθ0.le]
  have k3 : ‖v - U‖ ^ 2 / (2 * Λ) ≤ ‖v - U‖ ^ 2 / (2 * θ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [h.t2])
  have k4 : ‖v‖ ≤ ‖v - U‖ + Λ := by
    have h1 := norm_add_le (v - U) U
    rw [sub_add_cancel] at h1
    linarith only [h1, h.u]
  have k5 : ‖v‖ ^ 2 ≤ 2 * ‖v - U‖ ^ 2 + 2 * Λ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg v) k4 2
    nlinarith only [h1, sq_nonneg (‖v - U‖ - Λ)]
  have k6 : ‖v‖ ^ 2 / (4 * Λ) ≤ (2 * ‖v - U‖ ^ 2 + 2 * Λ ^ 2) / (4 * Λ) :=
    div_le_div_of_nonneg_right k5 (by positivity)
  have k7 : (2 * ‖v - U‖ ^ 2 + 2 * Λ ^ 2) / (4 * Λ) = ‖v - U‖ ^ 2 / (2 * Λ) + Λ / 2 := by
    first
      | (field_simp; ring)
      | field_simp
  unfold psL
  linarith only [k1, k2, k3, k6, k7]

private lemma ps_L_diff {Λ a θ a' θ' : ℝ} {U U' : Vec3} (hΛ : 1 ≤ Λ) (h : PsBox Λ a U θ) (h' : PsBox Λ a' U' θ') (v : Vec3) :
    |psL a U θ v - psL a' U' θ' v| ≤ 4 * (Λ ^ 4 * ang v ^ 2) * (|a - a'| + ‖U - U'‖ + |θ - θ'|) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hθ0 : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.t1
  have hθ0' : 0 < θ' := lt_of_lt_of_le (inv_pos.mpr hΛ0) h'.t1
  have hA := ps_one_le v
  have hvA := ps_norm_le v
  have h2p : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hΛA : Λ ≤ Λ * ang v := le_mul_of_one_le_right hΛ0.le hA
  have hAΛ : ang v ≤ Λ * ang v := le_mul_of_one_le_left (ps_ang0 v) hΛ
  have n1 : ‖v - U‖ ≤ 2 * Λ * ang v := by
    have := norm_sub_le v U
    linarith only [this, h.u, hvA, hΛA, hAΛ]
  have n2 : ‖v - U'‖ ≤ 2 * Λ * ang v := by
    have := norm_sub_le v U'
    linarith only [this, h'.u, hvA, hΛA, hAΛ]
  have n3 : |‖v - U‖ - ‖v - U'‖| ≤ ‖U - U'‖ := by
    have h1 := abs_norm_sub_norm_le (v - U) (v - U')
    have h2 : (v - U) - (v - U') = U' - U := by abel
    rw [h2, norm_sub_rev U' U] at h1
    exact h1
  have k := ps_quad hΛ hA (norm_nonneg (v - U)) (norm_nonneg (v - U')) n1 n2 n3 (inv_pos.mpr hθ0).le
    (inv_le_of_inv_le₀ hΛ0 h.t1) (ps_inv_diff hΛ0 h.t1 h'.t1)
  have l1 := ps_log_diff hΛ0 h.a1 h'.a1
  have l2 := ps_log_diff hΛ0 h.t1 h'.t1
  have e2 : psL a U θ v - psL a' U' θ' v = (Real.log a - Real.log a') - 3 / 2 * (Real.log θ - Real.log θ') -
      (‖v - U‖ ^ 2 * θ⁻¹ / 2 - ‖v - U'‖ ^ 2 * θ'⁻¹ / 2) := by
    unfold psL
    rw [Real.log_mul h2p hθ0.ne', Real.log_mul h2p hθ0'.ne']
    ring
  have hA2 : 1 ≤ ang v ^ 2 := one_le_pow₀ hA
  obtain ⟨W, hW⟩ : ∃ W, W = Λ ^ 4 * ang v ^ 2 := ⟨_, rfl⟩
  have w1 : Λ ≤ W := by
    rw [hW]
    exact (le_self_pow₀ hΛ (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hA2)
  have w2 : Λ ^ 2 * ang v ^ 2 ≤ W := by
    rw [hW]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (by norm_num)) (sq_nonneg _)
  have hW0 : 0 ≤ W := hΛ0.le.trans w1
  rw [← hW] at k ⊢
  have x0 := abs_nonneg (a - a')
  have y0 := abs_nonneg (θ - θ')
  have s0 := norm_nonneg (U - U')
  have m1 := mul_le_mul_of_nonneg_right w1 x0
  have m2 := mul_le_mul_of_nonneg_right w1 y0
  have m3 := mul_le_mul_of_nonneg_right w2 s0
  have p1 := mul_nonneg hW0 x0
  have p2 := mul_nonneg hW0 y0
  have p3 := mul_nonneg hW0 s0
  have l1' := abs_le.mp l1
  have l2' := abs_le.mp l2
  have k' := abs_le.mp k
  rw [e2, abs_le]
  constructor
  · linarith only [l1'.1, l2'.2, k'.2, m1, m2, m3, p1, p2, p3]
  · linarith only [l1'.2, l2'.1, k'.1, m1, m2, m3, p1, p2, p3]

/-- Two Maxwellians with parameters in a box. -/
private lemma ps_max_point {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ D ≥ (0 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), PsBox Λ a U θ → ∀ v : Vec3,
      (0 ≤ maxwellian a U θ v ∧ maxwellian a U θ v ≤ D * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) ∧
      ∀ (a' : ℝ) (U' : Vec3) (θ' : ℝ), PsBox Λ a' U' θ' →
        |maxwellian a U θ v - maxwellian a' U' θ' v| ≤
          D * (|a - a'| + ‖U - U'‖ + |θ - θ'|) * (ang v ^ 2 * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp (5 / 2 * Real.log Λ + Λ / 2) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact Real.exp_pos _
  have hL4 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ
  have up : ∀ (a : ℝ) (U : Vec3) (θ : ℝ), PsBox Λ a U θ → ∀ v : Vec3,
      Real.exp (psL a U θ v) ≤ M * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))) := by
    intro a U θ h v
    rw [hM, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (ps_L_upper hΛ h v)
  refine ⟨8 * Λ ^ 4 * M, (by positivity : (0 : ℝ) ≤ 8 * Λ ^ 4 * M), fun a U θ h v => ⟨?_, fun a' U' θ' h' => ?_⟩⟩
  · have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.a1
    have hθ0 : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.t1
    rw [ps_max_exp ha0 hθ0]
    refine ⟨(Real.exp_pos _).le, (up a U θ h v).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith only [mul_le_mul_of_nonneg_right hL4 hM0.le, hM0]
  · have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.a1
    have hθ0 : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.t1
    have ha0' : 0 < a' := lt_of_lt_of_le (inv_pos.mpr hΛ0) h'.a1
    have hθ0' : 0 < θ' := lt_of_lt_of_le (inv_pos.mpr hΛ0) h'.t1
    rw [ps_max_exp ha0 hθ0, ps_max_exp ha0' hθ0']
    have k1 := ps_exp_diff (psL a U θ v) (psL a' U' θ' v)
    have k2 := ps_L_diff hΛ h h' v
    have k3 : Real.exp (psL a U θ v) + Real.exp (psL a' U' θ' v) ≤ 2 * (M * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) := by
      linarith only [up a U θ h v, up a' U' θ' h' v]
    have k4 := mul_le_mul k2 k3 (add_pos (Real.exp_pos _) (Real.exp_pos _)).le ((abs_nonneg _).trans k2)
    refine k1.trans (k4.trans (le_of_eq ?_))
    ring

/-! ### Gaussian moments -/

private lemma ps_gauss {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    Integrable (fun v : Vec3 => ang v ^ k * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) := by
  have hL : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨β, hβ⟩ : ∃ β, β = (8 * Λ)⁻¹ := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hG : Integrable (fun v : Vec3 => Real.exp (-(β * ‖v‖ ^ 2))) := by
    have h4 : (0 : ℝ) < 4 * Λ := by positivity
    obtain ⟨p, hp⟩ : ∃ p, p = (2 * Real.pi * (4 * Λ)) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
    have hp0 : 0 < p := by
      rw [hp]
      exact Real.rpow_pos_of_pos (by positivity) _
    refine ((gauss_int h4).const_mul p⁻¹).congr (Filter.Eventually.of_forall fun v => ?_)
    have h3 := ps_max 1 (0 : Vec3) h4 v
    have h5 : ‖v - 0‖ ^ 2 / (2 * (4 * Λ)) = β * ‖v‖ ^ 2 := by
      have h6 : 2 * (4 * Λ) = 8 * Λ := by ring
      rw [sub_zero, hβ, h6, div_eq_inv_mul]
    rw [← hp, h5] at h3
    show p⁻¹ * maxwellian 1 0 (4 * Λ) v = Real.exp (-(β * ‖v‖ ^ 2))
    rw [h3, one_mul, ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hE : Continuous (fun v : Vec3 => Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) :=
    Real.continuous_exp.comp ((continuous_norm.pow 2).div_const _).neg
  refine (hG.const_mul ((β⁻¹) ^ k * (k.factorial : ℝ) * Real.exp β)).mono'
    ((ps_ang_cont.pow k).mul hE).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have hs0 : 0 ≤ β * (1 + ‖v‖ ^ 2) := by positivity
  have h1 : (β * (1 + ‖v‖ ^ 2)) ^ k / (k.factorial : ℝ) ≤ Real.exp (β * (1 + ‖v‖ ^ 2)) := by
    first
      | exact Real.pow_div_factorial_le_exp hs0 k
      | exact Real.pow_div_factorial_le_exp _ hs0 k
  have h2 : (β * (1 + ‖v‖ ^ 2)) ^ k ≤ Real.exp (β * (1 + ‖v‖ ^ 2)) * (k.factorial : ℝ) := (div_le_iff₀ hfac).mp h1
  have h3 : ang v ≤ 1 + ‖v‖ ^ 2 := by
    have := ps_ang_sq v
    nlinarith only [this, ps_one_le v]
  have h4 : ang v ^ k ≤ (β⁻¹) ^ k * (β * (1 + ‖v‖ ^ 2)) ^ k := by
    rw [← mul_pow, inv_mul_cancel_left₀ hβ0.ne']
    exact pow_le_pow_left₀ (ps_ang0 v) h3 k
  have h5 : ang v ^ k ≤ (β⁻¹) ^ k * (Real.exp (β * (1 + ‖v‖ ^ 2)) * (k.factorial : ℝ)) :=
    h4.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_pos.mpr hβ0).le k))
  have h6 : Real.exp (β * (1 + ‖v‖ ^ 2)) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))) = Real.exp β * Real.exp (-(β * ‖v‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hβ]
    first
      | (field_simp; ring)
      | field_simp
  show ‖ang v ^ k * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))‖ ≤ (β⁻¹) ^ k * (k.factorial : ℝ) * Real.exp β * Real.exp (-(β * ‖v‖ ^ 2))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (ps_ang0 v) k) (Real.exp_pos _).le)]
  calc ang v ^ k * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))
      ≤ (β⁻¹) ^ k * (Real.exp (β * (1 + ‖v‖ ^ 2)) * (k.factorial : ℝ)) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = (β⁻¹) ^ k * (k.factorial : ℝ) * (Real.exp (β * (1 + ‖v‖ ^ 2)) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) := by ring
    _ = (β⁻¹) ^ k * (k.factorial : ℝ) * Real.exp β * Real.exp (-(β * ‖v‖ ^ 2)) := by rw [h6]; ring

/-- `M e^ψ` is integrable. -/
private lemma ps_int {Λ a θ : ℝ} {U : Vec3} {ψ : Vec3 → ℝ} (hΛ : 1 ≤ Λ) (h : PsBox Λ a U θ) (hm : Measurable ψ) (hψ : ∀ v, |ψ v| ≤ 1) :
    Integrable (fun v => maxwellian a U θ v * Real.exp (ψ v)) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.a1
  have hθ0 : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hΛ0) h.t1
  obtain ⟨D, hD, hpt⟩ := ps_max_point hΛ
  refine ((ps_gauss hΛ 0).const_mul (D * Real.exp 1)).mono'
    ((ps_max_cont ha0 hθ0 U).measurable.mul (Real.measurable_exp.comp hm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  obtain ⟨h0, h1⟩ := (hpt a U θ h v).1
  have h2 : Real.exp (ψ v) ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp (hψ v)).2
  show ‖maxwellian a U θ v * Real.exp (ψ v)‖ ≤ D * Real.exp 1 * (ang v ^ 0 * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))))
  rw [Real.norm_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le), pow_zero, one_mul]
  have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (h0.trans h1)
  nlinarith only [h3]

/-! ### Integrals -/

private lemma ps_ball_int {g : Vec3 → ℝ} (hg : Integrable g) {s : Set Vec3} (hs : MeasurableSet s) {M : ℝ}
    (hM : ∀ v ∈ s, ang v ≤ M) (n : ℕ) : IntegrableOn (fun v => ang v ^ n * |g v|) s := by
  have h1 : IntegrableOn (fun v => M ^ n * |g v|) s := (hg.abs.const_mul (M ^ n)).integrableOn
  have h2 : AEStronglyMeasurable (fun v => ang v ^ n * |g v|) volume :=
    (ps_ang_cont.pow n).aestronglyMeasurable.mul hg.abs.aestronglyMeasurable
  refine Integrable.mono' h1 h2.restrict ?_
  filter_upwards [ae_restrict_mem hs] with v hv
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (ps_ang0 v) n) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ps_ang0 v) (hM v hv) n) (abs_nonneg _)

private lemma ps_real {f : Vec3 → ℝ} {s : Set Vec3} {X : ℝ} (hX : 0 ≤ X) (h0 : ∀ v, 0 ≤ f v)
    (hm : AEStronglyMeasurable f (volume.restrict s)) (h : (∫⁻ v in s, ENNReal.ofReal (f v)) ≤ ENNReal.ofReal X) :
    IntegrableOn f s ∧ (∫ v in s, f v) ≤ X := by
  have h1 : 0 ≤ᵐ[volume.restrict s] f := Filter.Eventually.of_forall h0
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h1).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h1 hm]
  exact ENNReal.toReal_le_of_le_ofReal hX h

/-- The integral of the errors beside `g - F`. -/
private lemma ps_int_bound {g G X : Vec3 → ℝ} {B S : Set Vec3} {θ c₁ c₂ : ℝ} {n : ℕ} (hB : MeasurableSet B) (hS : MeasurableSet S)
    (hθ : 0 ≤ θ) (hc₂ : 0 ≤ c₂) (hg : ∀ v, 0 ≤ g v) (hG : ∀ v, 0 ≤ G v)
    (h1 : IntegrableOn (fun v => ang v ^ n * |g v - G v|) B) (h2 : IntegrableOn (fun v => ang v * (g v + G v)) S)
    (hX : ∀ v ∈ B, |X v| ≤ c₁ * ang v ^ n + c₂ * S.indicator ang v) :
    (∫ v in B, -(θ * ((g v - G v) * X v))) ≤
      θ * (c₁ * (∫ v in B, ang v ^ n * |g v - G v|) + c₂ * ∫ v in S, ang v * (g v + G v)) := by
  obtain ⟨J, hJ⟩ : ∃ J : Vec3 → ℝ, J = S.indicator (fun v => ang v * (g v + G v)) := ⟨_, rfl⟩
  have hJi : Integrable J := by
    rw [hJ]
    exact (integrable_indicator_iff hS).mpr h2
  have hJ0 : ∀ v, 0 ≤ J v := by
    intro v
    rw [hJ]
    exact Set.indicator_nonneg (fun w _ => mul_nonneg (ps_ang0 w) (add_nonneg (hg w) (hG w))) v
  have hJI : (∫ v in B, J v) ≤ ∫ v in S, ang v * (g v + G v) := by
    refine (setIntegral_le_integral hJi (Filter.Eventually.of_forall hJ0)).trans (le_of_eq ?_)
    rw [hJ]
    exact integral_indicator hS
  have i1 : Integrable (fun v => c₁ * (ang v ^ n * |g v - G v|)) (volume.restrict B) := Integrable.const_mul h1 c₁
  have i2 : Integrable (fun v => c₂ * J v) (volume.restrict B) := Integrable.const_mul (μ := volume.restrict B) hJi.integrableOn c₂
  have i3 : Integrable (fun v => θ * (c₁ * (ang v ^ n * |g v - G v|) + c₂ * J v)) (volume.restrict B) := (i1.add i2).const_mul θ
  have k1 : (∫ v in B, -(θ * ((g v - G v) * X v))) ≤ ∫ v in B, ‖-(θ * ((g v - G v) * X v))‖ :=
    (Real.le_norm_self _).trans (norm_integral_le_integral_norm (μ := volume.restrict B) (fun v => -(θ * ((g v - G v) * X v))))
  have k2 : (∫ v in B, ‖-(θ * ((g v - G v) * X v))‖) ≤ ∫ v in B, θ * (c₁ * (ang v ^ n * |g v - G v|) + c₂ * J v) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _) i3 ?_
    filter_upwards [ae_restrict_mem hB] with v hv
    have x1 := hX v hv
    have x2 : |g v - G v| * S.indicator ang v ≤ J v := by
      rw [hJ]
      by_cases hvS : v ∈ S
      · rw [Set.indicator_of_mem hvS, Set.indicator_of_mem hvS, mul_comm]
        show ang v * |g v - G v| ≤ ang v * (g v + G v)
        refine mul_le_mul_of_nonneg_left ?_ (ps_ang0 v)
        rw [abs_le]
        constructor
        · linarith only [hg v, hG v]
        · linarith only [hg v, hG v]
      · rw [Set.indicator_of_notMem hvS, Set.indicator_of_notMem hvS, mul_zero]
    have x3 := mul_le_mul_of_nonneg_left x1 (abs_nonneg (g v - G v))
    have x4 := mul_le_mul_of_nonneg_left x2 hc₂
    show ‖-(θ * ((g v - G v) * X v))‖ ≤ θ * (c₁ * (ang v ^ n * |g v - G v|) + c₂ * J v)
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hθ]
    refine mul_le_mul_of_nonneg_left ?_ hθ
    nlinarith only [x3, x4]
  refine k1.trans (k2.trans ?_)
  have k3 : (∫ v in B, θ * (c₁ * (ang v ^ n * |g v - G v|) + c₂ * J v)) =
      θ * (c₁ * (∫ v in B, ang v ^ n * |g v - G v|) + c₂ * ∫ v in B, J v) := by
    rw [integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul]
  rw [k3]
  refine mul_le_mul_of_nonneg_left ?_ hθ
  have k4 := mul_le_mul_of_nonneg_left hJI hc₂
  linarith only [k4]

/-! ### The gas at a point -/

private lemma ps_bq {b : ℝ} {q : ℕ} (hb : 0 < b) (h : b ≤ 1 / (2 * ((q : ℝ) + 1))) : b * q ≤ 1 / 2 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : b * (2 * ((q : ℝ) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h
  nlinarith only [h1, hb]

private lemma ps_gas0 {P : Loc} {m B : ℝ} (hm : 0 < m) (h : P.S.InBox m B) (v : Vec3) : 0 ≤ P.gas v := by
  obtain ⟨h1, -, -, h4, -⟩ := ps_box h
  rw [ps_gas, ps_max_exp (lt_of_lt_of_le hm h1) (lt_of_lt_of_le hm h4)]
  exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

/-- One box for all parameters. -/
private lemma ps_big_box {m B : ℝ} (hm : 0 < m) (Cb : ℝ) (hCb : 1 ≤ Cb) :
    ∃ Λ ≥ (1 : ℝ), Cb ≤ Λ ∧ ∀ S : State, S.InBox m B → PsBox Λ S.ρ (S.u • e1) S.θ := by
  have hmi : 0 < m⁻¹ := inv_pos.mpr hm
  have hb := abs_nonneg B
  have he := mul_nonneg hb (norm_nonneg (e1 : Vec3))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Cb + |B| + m⁻¹ + |B| * ‖(e1 : Vec3)‖ := ⟨_, rfl⟩
  have h1 : Cb ≤ Λ := by linarith only [hΛ, hmi, hb, he]
  have hm' : Λ⁻¹ ≤ m := inv_le_of_inv_le₀ hm (by linarith only [hΛ, hCb, hb, he])
  have hB' : B ≤ Λ := by linarith only [hΛ, hCb, hmi, he, le_abs_self B]
  refine ⟨Λ, hCb.trans h1, h1, fun S hS => ?_⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := ps_box hS
  refine ⟨hm'.trans s1, s2.trans hB', ?_, hm'.trans s4, s5.trans hB'⟩
  rw [norm_smul, Real.norm_eq_abs]
  have h2 := mul_le_mul_of_nonneg_right (s3.trans (le_abs_self B)) (norm_nonneg (e1 : Vec3))
  linarith only [h2, hΛ, hCb, hb, hmi]

/-- `∫_B ⟨v⟩^(q+4) |g - F̂| ≤ C (√𝗍 + √𝖾)`. -/
private lemma ps_dist (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ N : ℕ, 1 ≤ N →
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε →
        ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g →
          IntegrableOn (fun v => ang v ^ (q + 4) * |g v - P.gas v|) (ballB (ε ^ (-b)) g) ∧
          (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.gas v|) ≤
            C * (Real.sqrt (P.tt ε N g) + Real.sqrt (velEnt g P.gas)) := by
  obtain ⟨Cb, hCb, κ₀, hκ, δ₀, hδ, A₀, h1⟩ := pg_local H (m := m) (B := B) hm K q
  obtain ⟨Λ, hΛ, hCΛ, hbox⟩ := ps_big_box (B := B) hm Cb hCb
  obtain ⟨D, hD, hpt⟩ := ps_max_point hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hCb0 : 0 < Cb := lt_of_lt_of_le one_pos hCb
  refine ⟨κ₀, hκ, δ₀, hδ, A₀, fun A hA => ?_⟩
  obtain ⟨b₁, hb₁, h2⟩ := h1 A hA
  refine ⟨min b₁ (1 / (2 * ((q : ℝ) + 1))), lt_min hb₁ (by positivity), fun b hb N hN => ?_⟩
  obtain ⟨C₁, hC₁, ε₁, hε₁, h3⟩ := h2 b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ N hN
  obtain ⟨ε₂, hε₂, h4⟩ := psi_small K q hb.1 (ps_bq hb.1 (hb.2.trans (min_le_right _ _))) (η := 1) one_pos
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ v : Vec3, ang v ^ (q + 6) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact integral_nonneg fun v => mul_nonneg (pow_nonneg (ps_ang0 v) _) (Real.exp_pos _).le
  have hT0 : 0 ≤ Real.exp 1 * D * Cb := mul_nonneg (mul_nonneg (Real.exp_pos 1).le hD) hCb0.le
  refine ⟨C₁ + Real.exp 1 * D * Cb * J, ?_, min ε₁ ε₂, ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  · have := mul_nonneg hT0 hJ0
    show (1 : ℝ) ≤ _
    linarith only [this, hC₁]
  intro ε hε δ hδ' P hP g hN'
  obtain ⟨a, V, ϑ, a1, a2, v1, t1, t2, hd, hI, -⟩ :=
    h3 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ' P hP g hN'
  have hψ : ∀ v, |P.ψ v| ≤ 1 := (h4 ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ m B δ P hP).1
  obtain ⟨hS, hψm⟩ := ps_adm hP
  have hi : Λ⁻¹ ≤ Cb⁻¹ := inv_anti₀ hCb0 hCΛ
  have bx1 : PsBox Λ a V ϑ := ⟨hi.trans a1, a2.trans hCΛ, v1.trans hCΛ, hi.trans t1, t2.trans hCΛ⟩
  have bx2 := hbox P.S hS
  have ig : Integrable g := (ps_velfin (pg_near_fin hN')).1
  have il : Integrable (fun v => P.locGas a V ϑ v) :=
    (ps_int hΛ bx1 hψm hψ).congr (Filter.Eventually.of_forall fun v => (ps_loc P a V ϑ v).symm)
  have ih : Integrable (fun v => P.gas v) :=
    (ps_int hΛ bx2 hψm hψ).congr (Filter.Eventually.of_forall fun v => (ps_gas P v).symm)
  have hBm := pg_ball_meas (ε ^ (-b)) g
  have j1 : IntegrableOn (fun v => ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) (ballB (ε ^ (-b)) g) :=
    ps_ball_int (ig.sub il) hBm ps_ball_ang (q + 4)
  have j0 : IntegrableOn (fun v => ang v ^ (q + 4) * |g v - P.gas v|) (ballB (ε ^ (-b)) g) :=
    ps_ball_int (ig.sub ih) hBm ps_ball_ang (q + 4)
  refine ⟨j0, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (velEnt g P.gas) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  rw [← hs] at hd ⊢
  have hTs : 0 ≤ Real.exp 1 * D * Cb * s := mul_nonneg hT0 hs0
  have j2 : Integrable (fun v : Vec3 => Real.exp 1 * D * Cb * s * (ang v ^ (q + 6) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))))) :=
    (ps_gauss hΛ (q + 6)).const_mul _
  have hpw : ∀ v, ang v ^ (q + 4) * |g v - P.gas v| ≤ ang v ^ (q + 4) * |g v - P.locGas a V ϑ v| +
      Real.exp 1 * D * Cb * s * (ang v ^ (q + 6) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) := by
    intro v
    have w0 : 0 ≤ ang v ^ (q + 4) := pow_nonneg (ps_ang0 v) _
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(‖v‖ ^ 2 / (4 * Λ))) := ⟨_, rfl⟩
    have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
    have z1 : |P.locGas a V ϑ v - P.gas v| ≤ Real.exp 1 * D * Cb * s * (ang v ^ 2 * E) := by
      rw [ps_loc, ps_gas, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have y1 := (hpt a V ϑ bx1 v).2 _ _ _ bx2
      rw [← hE] at y1
      have y2 : Real.exp (P.ψ v) ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp (hψ v)).2
      have y3 : 0 ≤ ang v ^ 2 * E := mul_nonneg (sq_nonneg _) hE0.le
      have y4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hD) y3
      have y5 := mul_le_mul (y1.trans y4) y2 (Real.exp_pos _).le ((abs_nonneg _).trans (y1.trans y4))
      refine y5.trans (le_of_eq ?_)
      ring
    have z2 : |g v - P.gas v| ≤ |g v - P.locGas a V ϑ v| + |P.locGas a V ϑ v - P.gas v| := abs_sub_le _ _ _
    have z4 : |g v - P.gas v| ≤ |g v - P.locGas a V ϑ v| + Real.exp 1 * D * Cb * s * (ang v ^ 2 * E) := by linarith only [z1, z2]
    have z3 := mul_le_mul_of_nonneg_left z4 w0
    rw [← hE]
    refine z3.trans (le_of_eq ?_)
    ring
  have k1 : (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.gas v|) ≤
      ∫ v in ballB (ε ^ (-b)) g, (ang v ^ (q + 4) * |g v - P.locGas a V ϑ v| +
        Real.exp 1 * D * Cb * s * (ang v ^ (q + 6) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))))) :=
    integral_mono j0 (Integrable.add j1 j2.integrableOn) hpw
  have k2 : (∫ v in ballB (ε ^ (-b)) g, (ang v ^ (q + 4) * |g v - P.locGas a V ϑ v| +
        Real.exp 1 * D * Cb * s * (ang v ^ (q + 6) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))))) =
      (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) +
        ∫ v in ballB (ε ^ (-b)) g, Real.exp 1 * D * Cb * s * (ang v ^ (q + 6) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ)))) :=
    integral_add j1 j2.integrableOn
  have k3 : (∫ v in ballB (ε ^ (-b)) g, Real.exp 1 * D * Cb * s * (ang v ^ (q + 6) * Real.exp (-(‖v‖ ^ 2 / (4 * Λ))))) ≤
      Real.exp 1 * D * Cb * s * J := by
    refine (setIntegral_le_integral j2 (Filter.Eventually.of_forall fun v =>
      mul_nonneg hTs (mul_nonneg (pow_nonneg (ps_ang0 v) _) (Real.exp_pos _).le))).trans (le_of_eq ?_)
    rw [integral_const_mul, hJ]
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (P.tt ε N g) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; exact Real.sqrt_nonneg _
  rw [← hw] at hI ⊢
  have p1 := mul_nonneg (mul_nonneg hT0 hJ0) hw0
  have p2 := mul_nonneg (zero_le_one.trans hC₁) hs0
  rw [k2] at k1
  nlinarith only [k1, k3, hI, p1, p2]

/-- The velocities with `|v - u e₁| ≥ X`. -/
private def psFar (P : Loc) (X : ℝ) : Set Vec3 := {v | X ≤ ‖v - P.S.u • e1‖}

private lemma ps_far_meas (P : Loc) (X : ℝ) : MeasurableSet (psFar P X) := by
  show MeasurableSet {v : Vec3 | X ≤ ‖v - P.S.u • e1‖}
  exact measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable

/-- The fast particles, from Lemma 3.1. -/
private lemma ps_tail (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ N : ℕ,
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ P : Loc, P.Adm m B K q b δ ε →
        ∀ g : Vec3 → ℝ, P.Near κ₀ A₀ (ε ^ (-b)) g →
          IntegrableOn (fun v => ang v * (g v + P.gas v)) (psFar P (δ / 2 * ε ^ (-b))) ∧
          (∫ v in psFar P (δ / 2 * ε ^ (-b)), ang v * (g v + P.gas v)) ≤ C * P.tt ε N g := by
  obtain ⟨κ₁, hκ₁, δ₁, hδ₁, A₁, -, A₀, b₁, hb₁, h1⟩ := lemma_3_1 H (m := m) (B := B) hm K q
  obtain ⟨κ₂, hκ₂, δ₂, hδ₂, Kn, hKn, h2⟩ := loc_near (m := m) (B := B) hm
  obtain ⟨Λ, hΛ, -, hbox⟩ := ps_big_box (B := B) hm 1 le_rfl
  refine ⟨min κ₁ κ₂, ⟨lt_min hκ₁.1 hκ₂.1, (min_le_left _ _).trans_lt hκ₁.2⟩, min δ₁ δ₂,
    ⟨lt_min hδ₁.1 hδ₂.1, (min_le_left _ _).trans_lt hδ₁.2⟩, A₀, min b₁ (1 / (2 * ((q : ℝ) + 1))),
    lt_min hb₁ (by positivity), fun b hb δ hδ N => ?_⟩
  have hbq := ps_bq hb.1 (hb.2.trans (min_le_right _ _))
  have hδ0 : 0 < δ := hδ.1
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨C, hC, ε₁, hε₁, h3⟩ := h1 b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ N (δ / 4) hδ4
  obtain ⟨ε₂, hε₂, h4⟩ := h2 K q b hb.1 hbq
  obtain ⟨ε₃, hε₃, h5⟩ := R_large hb.1 ((Λ + Kn) / (δ / 4))
  obtain ⟨ε₄, hε₄, h6⟩ := psi_small K q hb.1 hbq (η := 1) one_pos
  refine ⟨C, hC, min (min ε₁ ε₂) (min ε₃ ε₄), ⟨lt_min (lt_min hε₁.1 hε₂.1) (lt_min hε₃.1 hε₄.1),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε P hP g hN
  have e1' : ε ≤ ε₁ := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2' : ε ≤ ε₂ := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3' : ε ≤ ε₃ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4' : ε ≤ ε₄ := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hS, hψm⟩ := ps_adm hP
  have hfin := pg_near_fin hN
  obtain ⟨ig, g0⟩ := ps_velfin hfin
  have hψ : ∀ v, |P.ψ v| ≤ 1 := (h6 ε ⟨hε.1, e4'⟩ m B δ P hP).1
  have bx := hbox P.S hS
  have ih : Integrable (fun v => P.gas v) :=
    (ps_int hΛ bx hψm hψ).congr (Filter.Eventually.of_forall fun v => (ps_gas P v).symm)
  have G0 : ∀ v, 0 ≤ P.gas v := ps_gas0 hm hS
  have hent : velEnt g P.gas < κ₂ := (ps_near_ent hN).trans_le (min_le_right _ _)
  have hcen : ‖bulkCenter g‖ ≤ Kn :=
    (h4 ε ⟨hε.1, e2'⟩ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ P hP g hfin hent).2.2.1
  have hbig : Λ + Kn ≤ ε ^ (-b) * (δ / 4) := (div_le_iff₀ hδ4).mp (h5 ε ⟨hε.1, e3'⟩)
  have hsub : psFar P (δ / 2 * ε ^ (-b)) ⊆ {v : Vec3 | δ / 4 * ε ^ (-b) ≤ ‖v - bulkCenter g‖} := by
    intro v hv
    have hv' : δ / 2 * ε ^ (-b) ≤ ‖v - P.S.u • e1‖ := hv
    show δ / 4 * ε ^ (-b) ≤ ‖v - bulkCenter g‖
    have n1 : v - P.S.u • e1 = (v - bulkCenter g) + (bulkCenter g - P.S.u • e1) := by abel
    have n2 := norm_add_le (v - bulkCenter g) (bulkCenter g - P.S.u • e1)
    rw [← n1] at n2
    have n3 := norm_sub_le (bulkCenter g) (P.S.u • e1)
    linarith only [hv', n2, n3, bx.u, hcen, hbig]
  have hl := (h3 ε ⟨hε.1, e1'⟩ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ P hP g (pg_near_mono (min_le_left _ _) hN)).1
  have htt : 0 ≤ P.tt ε N g := by
    rw [ps_tt]
    exact add_nonneg ENNReal.toReal_nonneg (pow_nonneg hε.1.le N)
  refine ps_real (mul_nonneg (zero_le_one.trans hC) htt)
    (fun v => mul_nonneg (ps_ang0 v) (add_nonneg (g0 v) (G0 v)))
    (AEStronglyMeasurable.restrict (ps_ang_cont.aestronglyMeasurable.mul (ig.add ih).aestronglyMeasurable)) ?_
  refine le_trans ?_ ((lintegral_mono_set hsub).trans hl)
  refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ (ps_ang0 v)
  have := mul_nonneg (abs_nonneg (Real.log (g v))) (g0 v)
  nlinarith only [this]

/-! ### The errors at one velocity -/

/-- (4.6) with (A4) and the bound for `𝖱₁`, at a velocity of the ball. -/
private lemma ps_point (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ),
          (F.hat Y t x y').Near κ₀ A (ε ^ (-b)) g →
            0 ≤ r t ∧ ∀ v ∈ ballB (ε ^ (-b)) g,
              |F.logRate Y t x y' g v - Q (F.hat Y t x y').gas v / (F.hat Y t x y').gas v| ≤
                C * (ε * (Real.sqrt (velEnt g (F.hat Y t x y').gas) + |Approx.z Y ε t x y'|) + r t) * ang v ^ (q + 4) +
                C * (ε * (ε ^ (-b)) ^ q) * (psFar (F.hat Y t x y') (δ / 2 * ε ^ (-b))).indicator ang v :=
  rs_point K c C₀ q K₀

/-! ### The sum -/

private lemma ps_alg {p k ε y z s w r η ζ : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) (hε : 0 ≤ ε) (hη : 0 < η)
    (hεζ : ε ≤ ζ) (hyζ : y ≤ ζ) (h1 : p * ζ ≤ η / 3) (h2 : k * ζ ≤ η / 3) :
    p * ((ε * (s + z) + r) * (w + s)) + k * y * w ^ 2 ≤
      η * w ^ 2 + 2 * p * ε * (s ^ 2 + z ^ 2) + p * (r * s) + 3 * p ^ 2 / (4 * η) * r ^ 2 := by
  have a1 : (s + z) * (w + s) ≤ 2 * (s ^ 2 + z ^ 2) + w ^ 2 := by
    nlinarith only [sq_nonneg (s - w), sq_nonneg (z - w), sq_nonneg (z - s), sq_nonneg z]
  have a2 := mul_le_mul_of_nonneg_left a1 (mul_nonneg hp hε)
  have a3 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hεζ hp).trans h1) (sq_nonneg w)
  have a4 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hyζ hk).trans h2) (sq_nonneg w)
  have a5 : η / 3 * w ^ 2 + 3 * p ^ 2 / (4 * η) * r ^ 2 - p * r * w = η / 3 * (w - 3 * p * r / (2 * η)) ^ 2 := by
    have hη' : η ≠ 0 := hη.ne'
    first
      | (field_simp; ring)
      | field_simp
  have a6 : 0 ≤ η / 3 * (w - 3 * p * r / (2 * η)) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have a7 : 0 ≤ η / 3 * w ^ 2 + 3 * p ^ 2 / (4 * η) * r ^ 2 - p * r * w := by
    rw [a5]
    exact a6
  nlinarith only [a2, a3, a4, a7]

private lemma ps_final {p k ε y z s w r η ζ d n E L X : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) (hε : 0 ≤ ε) (hη : 0 < η) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hE : 0 ≤ E) (hn : 0 ≤ n) (hεζ : ε ≤ ζ) (hyζ : y ≤ ζ) (h1 : p * ζ ≤ η / 3) (h2 : k * ζ ≤ η / 3) (hw : w ^ 2 = d + n)
    (hX : X ≤ p * ((ε * (s + z) + r) * (w + s)) + k * y * w ^ 2) (hL : L = 1 + 2 * p + 3 * p ^ 2 / (4 * η) + η) :
    X ≤ η * d + L * (ε + E) * (s ^ 2 + z ^ 2) + L * (r * s + r ^ 2) + L * n := by
  have h := ps_alg (z := z) (s := s) (w := w) (r := r) hp hk hε hη hεζ hyζ h1 h2
  obtain ⟨P, hP⟩ : ∃ P, P = 3 * p ^ 2 / (4 * η) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  rw [← hP] at h hL
  rw [hw] at h hX
  have hsz : 0 ≤ s ^ 2 + z ^ 2 := add_nonneg (sq_nonneg s) (sq_nonneg z)
  have L0 : 0 ≤ L := by linarith only [hL, hp, hP0, hη]
  have l1 : 2 * p ≤ L := by linarith only [hL, hP0, hη]
  have l2 : p ≤ L := by linarith only [hL, hp, hP0, hη]
  have l3 : P ≤ L := by linarith only [hL, hp, hη]
  have l4 : η ≤ L := by linarith only [hL, hp, hP0]
  have b1 := mul_le_mul_of_nonneg_right l1 (mul_nonneg hε hsz)
  have b2 := mul_nonneg L0 (mul_nonneg hE hsz)
  have b3 := mul_le_mul_of_nonneg_right l2 (mul_nonneg hr hs)
  have b4 := mul_le_mul_of_nonneg_right l3 (sq_nonneg r)
  have b5 := mul_le_mul_of_nonneg_right l4 hn
  linarith only [h, hX, b1, b2, b3, b4, b5]

/-- `ε R^q ≤ ε^{1/2}`. -/
private lemma ps_eps_R {b ε : ℝ} {q : ℕ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hbq : b * q ≤ 1 / 2) :
    ε * (ε ^ (-b)) ^ q ≤ ε ^ (1 / 2 : ℝ) := by
  have h := eps_R_pow (b := b) hε.1 1 q
  rw [pow_one] at h
  rw [h]
  refine Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 ?_
  rw [Nat.cast_one]
  linarith only [hbq]

/-- The terms with `𝖱₀` and `𝖱₁`, that is `𝓣 log F̂ - Q̂/F̂`, beside `g - F̂`. The proof uses (4.6), (A4) and `pg_local`. -/
theorem pg_source (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), entProd g ≠ ⊤ →
          (F.hat Y t x y').Near κ₀ A (ε ^ (-b)) g →
            (∫ v in ballB (ε ^ (-b)) g, -(F.θ t y' * ((g v - (F.hat Y t x y').gas v) *
              (F.logRate Y t x y' g v - Q (F.hat Y t x y').gas v / (F.hat Y t x y').gas v)))) ≤
              η * (prodψ (F.hat Y t x y').ψ g).toReal +
              C * (ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t))) * (velEnt g (F.hat Y t x y').gas + Approx.z Y ε t x y' ^ 2) +
              C * (r t * Real.sqrt (velEnt g (F.hat Y t x y').gas) + r t ^ 2) + C * ε ^ (2 * K₀ + 10) := by
  obtain ⟨m, hm, B, K', hAdm⟩ := hat_adm K c C₀ q K₀
  obtain ⟨m', hm', Θ, hΘ⟩ := pg_theta K c C₀ q K₀
  obtain ⟨κ₁, hκ₁, δ₁, hδ₁, A₁, h1⟩ := ps_dist H (m := m) (B := B) hm K' q
  obtain ⟨κ₂, hκ₂, δ₂, hδ₂, A₂, b₂, hb₂, h2⟩ := ps_tail H (m := m) (B := B) hm K' q
  obtain ⟨κ₃, hκ₃, δ₃, hδ₃, A₃, h3⟩ := ps_point K c C₀ q K₀
  refine ⟨min κ₁ (min κ₂ κ₃), ⟨lt_min hκ₁.1 (lt_min hκ₂.1 hκ₃.1), (min_le_left _ _).trans_lt hκ₁.2⟩,
    min δ₁ (min δ₂ δ₃), ⟨lt_min hδ₁.1 (lt_min hδ₂.1 hδ₃.1), (min_le_left _ _).trans_lt hδ₁.2⟩, A₁ + A₂ + A₃, fun A hA => ?_⟩
  obtain ⟨b₁, hb₁, h1⟩ := h1 A (by omega)
  obtain ⟨b₃, hb₃, h3⟩ := h3 A (by omega)
  refine ⟨min (min b₁ b₂) (min b₃ (1 / (2 * ((q : ℝ) + 1)))), lt_min (lt_min hb₁ hb₂) (lt_min hb₃ (by positivity)),
    fun b hb δ hδ => ?_⟩
  have hbq := ps_bq hb.1 (hb.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨C₁, hC₁, ε₁, hε₁, h1⟩ := h1 b ⟨hb.1, hb.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ (2 * K₀ + 10) (by omega)
  obtain ⟨C₂, hC₂, ε₂, hε₂, h2⟩ := h2 b ⟨hb.1, hb.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ δ
    ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ (2 * K₀ + 10)
  obtain ⟨C₃, hC₃, ε₃, hε₃, h3⟩ := h3 b ⟨hb.1, hb.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ δ
    ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have c1 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have c2 : 0 ≤ C₂ := zero_le_one.trans hC₂
  have c3 : 0 ≤ C₃ := zero_le_one.trans hC₃
  obtain ⟨p, hp⟩ : ∃ p, p = |Θ| * C₃ * C₁ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = |Θ| * C₃ * C₂ := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact mul_nonneg (mul_nonneg (abs_nonneg Θ) c3) c1
  have hk0 : 0 ≤ k := by rw [hk]; exact mul_nonneg (mul_nonneg (abs_nonneg Θ) c3) c2
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = η / (3 * (p + k + 1)) := ⟨_, rfl⟩
  have hd0 : 0 < 3 * (p + k + 1) := by linarith only [hp0, hk0]
  have hζ0 : 0 < ζ := by rw [hζ]; exact div_pos hη hd0
  have hζe : ζ * (3 * (p + k + 1)) = η := by rw [hζ]; exact div_mul_cancel₀ η hd0.ne'
  have z1 : p * ζ ≤ η / 3 := by nlinarith only [hζe, hζ0, mul_nonneg hk0 hζ0.le]
  have z2 : k * ζ ≤ η / 3 := by nlinarith only [hζe, hζ0, mul_nonneg hp0 hζ0.le]
  obtain ⟨ε₄, hε₄, h4⟩ := eps_small (a := 1 / 2) (by norm_num) hζ0
  obtain ⟨Cm, _, ε₅, hε₅, h5⟩ := loc_moments (m := m) (B := B) hm K' q hb.1 hbq
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + 2 * p + 3 * p ^ 2 / (4 * η) + η := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 3 * p ^ 2 / (4 * η) := by positivity
    linarith only [hL, this, hp0, hη]
  refine ⟨L, hL1, min (min ε₁ ε₂) (min ε₃ (min ε₄ ε₅)), ⟨lt_min (lt_min hε₁.1 hε₂.1) (lt_min hε₃.1 (lt_min hε₄.1 hε₅.1)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε T U F r Y hF t ht x y' g _ hN
  have e1' : ε ≤ ε₁ := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2' : ε ≤ ε₂ := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3' : ε ≤ ε₃ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4' : ε ≤ ε₄ := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e5' : ε ≤ ε₅ := hε.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, e1'.trans hε₁.2.le⟩
  have hR := one_le_R hb.1.le hε1
  have hR0 : 0 ≤ ε ^ (-b) := zero_le_one.trans hR
  have hP := hAdm b δ T ε U F r Y hF t ht x y'
  have hθ := hΘ b δ T ε U F r Y hF t ht x y'
  obtain ⟨hr, h3⟩ := h3 ε ⟨hε.1, e3'⟩ T U F r Y hF t ht x y' g
    (pg_near_mono ((min_le_right _ _).trans (min_le_right _ _)) hN)
  obtain ⟨P, hPe⟩ : ∃ P : Loc, P = F.hat Y t x y' := ⟨_, rfl⟩
  rw [← hPe] at hP hN h3 ⊢
  obtain ⟨i1, h1⟩ := h1 ε ⟨hε.1, e1'⟩ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ P hP g (pg_near_mono (min_le_left _ _) hN)
  obtain ⟨i2, h2⟩ := h2 ε ⟨hε.1, e2'⟩ P hP g
    (ps_near_exp hR (by omega) (pg_near_mono ((min_le_right _ _).trans (min_le_left _ _)) hN))
  have g0 := (ps_velfin (pg_near_fin hN)).2
  have G0 : ∀ v, 0 ≤ P.gas v := ps_gas0 hm (ps_adm hP).1
  have hθ0 : 0 ≤ F.θ t y' := hm'.le.trans hθ.1
  have hy0 : 0 ≤ ε * (ε ^ (-b)) ^ q := mul_nonneg hε.1.le (pow_nonneg hR0 q)
  have key := ps_int_bound (X := fun v => F.logRate Y t x y' g v - Q P.gas v / P.gas v) (pg_ball_meas (ε ^ (-b)) g)
    (ps_far_meas P (δ / 2 * ε ^ (-b))) hθ0 (mul_nonneg c3 hy0) g0 G0 i1 i2 h3
  have htt : 0 ≤ P.tt ε (2 * K₀ + 10) g := by
    rw [ps_tt]
    exact add_nonneg ENNReal.toReal_nonneg (pow_nonneg hε.1.le _)
  have hw2 : Real.sqrt (P.tt ε (2 * K₀ + 10) g) ^ 2 = (prodψ P.ψ g).toReal + ε ^ (2 * K₀ + 10) := by
    rw [Real.sq_sqrt htt, ps_tt]
  have hyζ : ε * (ε ^ (-b)) ^ q ≤ ζ := (ps_eps_R hε1 hbq).trans (h4 ε ⟨hε.1, e4'⟩)
  have hεζ : ε ≤ ζ := (le_mul_of_one_le_right hε.1.le (one_le_pow₀ hR)).trans hyζ
  have he0 : 0 ≤ velEnt g P.gas := (h5 ε ⟨hε.1, e5'⟩ δ P hP g (pg_near_fin hN)).2.1
  have hs0 := Real.sqrt_nonneg (velEnt g P.gas)
  have hz0 := abs_nonneg (Approx.z Y ε t x y')
  have hκ0 : 0 ≤ ε * (Real.sqrt (velEnt g P.gas) + |Approx.z Y ε t x y'|) + r t :=
    add_nonneg (mul_nonneg hε.1.le (add_nonneg hs0 hz0)) hr
  have I1 : 0 ≤ ∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.gas v| :=
    integral_nonneg fun v => mul_nonneg (pow_nonneg (ps_ang0 v) _) (abs_nonneg _)
  have I2 : 0 ≤ ∫ v in psFar P (δ / 2 * ε ^ (-b)), ang v * (g v + P.gas v) :=
    integral_nonneg fun v => mul_nonneg (ps_ang0 v) (add_nonneg (g0 v) (G0 v))
  have q1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg c3 hκ0)
  have q2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg c3 hy0)
  have q3 := mul_le_mul (hθ.2.trans (le_abs_self Θ)) (add_le_add q1 q2)
    (add_nonneg (mul_nonneg (mul_nonneg c3 hκ0) I1) (mul_nonneg (mul_nonneg c3 hy0) I2)) (abs_nonneg Θ)
  have hE0 : 0 ≤ ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) :=
    mul_nonneg (mul_nonneg hε.1.le (pow_nonneg hR0 _)) (Real.exp_pos _).le
  have hX := (key.trans q3).trans (le_of_eq (show
    |Θ| * (C₃ * (ε * (Real.sqrt (velEnt g P.gas) + |Approx.z Y ε t x y'|) + r t) *
        (C₁ * (Real.sqrt (P.tt ε (2 * K₀ + 10) g) + Real.sqrt (velEnt g P.gas))) +
      C₃ * (ε * (ε ^ (-b)) ^ q) * (C₂ * P.tt ε (2 * K₀ + 10) g)) =
    p * ((ε * (Real.sqrt (velEnt g P.gas) + |Approx.z Y ε t x y'|) + r t) *
        (Real.sqrt (P.tt ε (2 * K₀ + 10) g) + Real.sqrt (velEnt g P.gas))) +
      k * (ε * (ε ^ (-b)) ^ q) * Real.sqrt (P.tt ε (2 * K₀ + 10) g) ^ 2 by
    rw [Real.sq_sqrt htt, hp, hk]
    ring))
  have h := ps_final hp0 hk0 hε.1.le hη hr hs0 hE0 (pow_nonneg hε.1.le (2 * K₀ + 10)) hεζ hyζ z1 z2 hw2 hX hL
  rw [sq_abs, Real.sq_sqrt he0] at h
  exact h

end HilbertExpansion

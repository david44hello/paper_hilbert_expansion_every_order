-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocalAux

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.2: the collision integrals of the first claim
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Integrals of nonnegative functions -/

private lemma q1_dom {f h : Vec3 → ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (hh : Integrable h) (hb : ∀ v, f v ≤ h v) :
    Integrable f ∧ (∫ v, f v) ≤ ∫ v, h v := by
  have hi : Integrable f := by
    refine hh.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (h0 v)]
    exact hb v
  exact ⟨hi, integral_mono hi hh hb⟩

private lemma q1_real {μ : Measure Vec3} {f : Vec3 → ℝ} {X : ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (hX : 0 ≤ X)
    (h : (∫⁻ v, ENNReal.ofReal (f v) ∂μ) ≤ ENNReal.ofReal X) : Integrable f μ ∧ (∫ v, f v ∂μ) ≤ X := by
  have h0' : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall h0
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · exact (hasFiniteIntegral_iff_ofReal h0').2 (h.trans_lt ENNReal.ofReal_lt_top)
  · rw [integral_eq_lintegral_of_nonneg_ae h0' hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hX h

private lemma q1_comb {f f1 f2 f3 : Vec3 → ℝ} {w s y T A : ℝ} (i1 : Integrable f1) (i2 : Integrable f2) (i3 : Integrable f3)
    (b1 : (∫ v, f1 v) ≤ y) (b2 : (∫ v, f2 v) ≤ T) (b3 : (∫ v, f3 v) ≤ A) (hw : 0 ≤ w) (hs : 0 ≤ s) (hf : Measurable f)
    (h0 : ∀ v, 0 ≤ f v) (hb : ∀ v, f v ≤ f1 v + w * f2 v + s * f3 v) :
    Integrable f ∧ (∫ v, f v) ≤ y + w * T + s * A := by
  have j2 : Integrable (fun v => w * f2 v) := i2.const_mul w
  have j3 : Integrable (fun v => s * f3 v) := i3.const_mul s
  have j12 : Integrable (fun v => f1 v + w * f2 v) := i1.add j2
  have j : Integrable (fun v => f1 v + w * f2 v + s * f3 v) := j12.add j3
  have e : (∫ v, (f1 v + w * f2 v + s * f3 v)) = (∫ v, f1 v) + w * (∫ v, f2 v) + s * ∫ v, f3 v := by
    have e1 : (∫ v, (f1 v + w * f2 v + s * f3 v)) = (∫ v, (f1 v + w * f2 v)) + ∫ v, s * f3 v := integral_add j12 j3
    have e2 : (∫ v, (f1 v + w * f2 v)) = (∫ v, f1 v) + ∫ v, w * f2 v := integral_add i1 j2
    rw [e1, e2, integral_const_mul, integral_const_mul]
  obtain ⟨i, b⟩ := q1_dom hf h0 j hb
  refine ⟨i, b.trans ?_⟩
  rw [e]
  exact add_le_add (add_le_add b1 (mul_le_mul_of_nonneg_left b2 hw)) (mul_le_mul_of_nonneg_left b3 hs)

/-! ### Exponentials and Gaussian moments -/

private lemma q1_exp (k : ℕ) : ∀ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ s ≥ (0 : ℝ), (1 + s) ^ k ≤ K * Real.exp (c * s) := by
  induction k with
  | zero =>
    intro c hc
    refine ⟨1, le_rfl, fun s hs => ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_exp (mul_nonneg (le_of_lt hc) hs)
  | succ k ih =>
    intro c hc
    have hc' : 0 < c := hc
    obtain ⟨K, hK, h⟩ := ih (c / 2) (half_pos hc')
    have hK1 : (1 : ℝ) ≤ K := hK
    have hq : 0 < 2 / c := div_pos two_pos hc'
    refine ⟨K * (1 + 2 / c), ?_, fun s hs => ?_⟩
    · exact one_le_mul_of_one_le_of_one_le hK1 (by linarith)
    · have hs' : 0 ≤ s := hs
      have hcs : 0 ≤ c / 2 * s := mul_nonneg (half_pos hc').le hs'
      have e1 : c / 2 * s + 1 ≤ Real.exp (c / 2 * s) := Real.add_one_le_exp _
      have h1 : 2 / c * (c / 2) = 1 := by
        rw [div_mul_div_comm, mul_comm 2 c]
        exact div_self (mul_pos hc' two_pos).ne'
      have e2 : 2 / c * (c / 2 * s) = s := by rw [← mul_assoc, h1, one_mul]
      have e3 : 2 / c * (c / 2 * s) ≤ 2 / c * Real.exp (c / 2 * s) :=
        mul_le_mul_of_nonneg_left (by linarith) hq.le
      rw [e2] at e3
      have e5 : (1 + 2 / c) * Real.exp (c / 2 * s) = Real.exp (c / 2 * s) + 2 / c * Real.exp (c / 2 * s) := by ring
      have e4 : 1 + s ≤ (1 + 2 / c) * Real.exp (c / 2 * s) := by
        rw [e5]
        linarith
      have hE : c / 2 * s + c / 2 * s = c * s := by ring
      calc (1 + s) ^ (k + 1) = (1 + s) ^ k * (1 + s) := pow_succ _ _
        _ ≤ (K * Real.exp (c / 2 * s)) * ((1 + 2 / c) * Real.exp (c / 2 * s)) :=
            mul_le_mul (h s hs) e4 (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
        _ = K * (1 + 2 / c) * (Real.exp (c / 2 * s) * Real.exp (c / 2 * s)) := by ring
        _ = K * (1 + 2 / c) * Real.exp (c * s) := by rw [← Real.exp_add, hE]

private lemma q1_e5 {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 5 := by
  have h := (abs_le.1 (exp_rem_abs hx)).2
  obtain ⟨l, u⟩ := abs_le.1 hx
  have h3 : x ^ 2 ≤ 1 := by nlinarith only [l, u]
  linarith

private lemma q1_e4 {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 4 * |x| := by
  obtain ⟨l, u⟩ := abs_le.1 (exp_rem_abs hx)
  have h2 : |x| ^ 2 ≤ |x| := by nlinarith only [abs_nonneg x, hx]
  have h3 : x ^ 2 ≤ |x| := by
    rw [← sq_abs x]
    exact h2
  have a1 := neg_abs_le x
  have a2 := le_abs_self x
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma q1_cancel {A X p : ℝ} (hp : p ≠ 0) : A * p⁻¹ * (1 * p * X) = A * X := by
  have h : A * p⁻¹ * (1 * p * X) = A * X * (p⁻¹ * p) := by ring
  rw [h, inv_mul_cancel₀ hp, mul_one]

private lemma q1_expo {Cb c θ N s : ℝ} (hc : 8 * Cb * c = 1) (hc0 : 0 < c) (hCb : 0 < Cb) (hθ : 0 < θ) (hθC : θ ≤ Cb)
    (hN : s ≤ 2 * N ^ 2 + 2 * Cb ^ 2) : -(N ^ 2) / (2 * θ) ≤ Cb - 2 * (c * s) := by
  have h1 : 4 * c * N ^ 2 ≤ N ^ 2 / (2 * θ) := by
    rw [le_div_iff₀ (by linarith)]
    have h2 : 8 * c * θ ≤ 1 := by
      calc 8 * c * θ ≤ 8 * c * Cb := mul_le_mul_of_nonneg_left hθC (by linarith)
        _ = 8 * Cb * c := by ring
        _ = 1 := hc
    calc 4 * c * N ^ 2 * (2 * θ) = (8 * c * θ) * N ^ 2 := by ring
      _ ≤ 1 * N ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg N)
      _ = N ^ 2 := one_mul _
  have h3 : c * s ≤ c * (2 * N ^ 2 + 2 * Cb ^ 2) := mul_le_mul_of_nonneg_left hN hc0.le
  have h4 : 4 * c * Cb ^ 2 = Cb / 2 := by
    have h5 : 4 * c * Cb ^ 2 = 8 * Cb * c * (Cb / 2) := by ring
    rw [h5, hc, one_mul]
  have h6 : c * (2 * N ^ 2 + 2 * Cb ^ 2) = 2 * c * N ^ 2 + 4 * c * Cb ^ 2 / 2 := by ring
  rw [neg_div]
  obtain ⟨D, hD⟩ : ∃ D, D = N ^ 2 / (2 * θ) := ⟨_, rfl⟩
  rw [← hD] at h1 ⊢
  have h7 : 4 * c * N ^ 2 = 2 * (2 * c * N ^ 2) := by ring
  rw [h6, h4] at h3
  rw [h7] at h1
  linarith

private lemma q1_ang (v : Vec3) : ang v ≤ 1 + ‖v‖ ^ 2 := by
  rw [lb_ang_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith only [sq_nonneg ‖v‖, sq_nonneg (‖v‖ ^ 2)]

private lemma q1_gauss {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), LbPar Cb a V ϑ →
      Integrable (fun v => ang v ^ k * maxwellian a V ϑ v) ∧ (∫ v, ang v ^ k * maxwellian a V ϑ v) ≤ A := by
  have hCb0 : 0 < Cb := by linarith
  obtain ⟨L, hL, hM⟩ := lb_max hCb
  have hL1 : (1 : ℝ) ≤ L := hL
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (8 * Cb)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hc8 : 8 * Cb * c = 1 := by
    rw [hc]
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨K, hK, hpow⟩ := q1_exp k c hc0
  have hK1 : (1 : ℝ) ≤ K := hK
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (2 * Real.pi * (4 * Cb)) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = K * L * Real.exp Cb := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.exp_pos _)
  have h4 : 0 < 4 * Cb := by linarith
  have hAp : 0 < A * p⁻¹ := mul_pos hA0 (inv_pos.2 hp0)
  refine ⟨A * p⁻¹ + 1, by linarith, fun a V ϑ hpar => ?_⟩
  obtain ⟨hMm, hMb⟩ := hM a V ϑ hpar
  have hϑ : 0 < ϑ := lt_of_lt_of_le (inv_pos.2 hCb0) hpar.t_lo
  have hP := (hMb V).2.1
  have h0 : Real.exp (-(‖V - V‖ ^ 2) / (2 * ϑ)) = 1 := by
    rw [sub_self, norm_zero]
    simp
  rw [lb_max_eq, h0, mul_one] at hP
  have hgi : Integrable (fun v => A * p⁻¹ * maxwellian 1 0 (4 * Cb) v) := (gauss_int h4).const_mul _
  have hb : ∀ v, ang v ^ k * maxwellian a V ϑ v ≤ A * p⁻¹ * maxwellian 1 0 (4 * Cb) v := by
    intro v
    have hx : ‖v‖ ≤ ‖v - V‖ + Cb := by
      calc ‖v‖ = ‖(v - V) + V‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - V‖ + ‖V‖ := norm_add_le _ _
        _ ≤ ‖v - V‖ + Cb := add_le_add (le_refl _) hpar.V_le
    have hx2 : ‖v‖ ^ 2 ≤ 2 * ‖v - V‖ ^ 2 + 2 * Cb ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg v) hx 2
      nlinarith only [h, sq_nonneg (‖v - V‖ - Cb)]
    have hMle : maxwellian a V ϑ v ≤ L * Real.exp (Cb - 2 * (c * ‖v‖ ^ 2)) := by
      rw [lb_max_eq]
      exact mul_le_mul hP (Real.exp_le_exp.2 (q1_expo hc8 hc0 hCb0 hϑ hpar.t_hi hx2)) (Real.exp_pos _).le (by linarith)
    have hang : ang v ^ k ≤ K * Real.exp (c * ‖v‖ ^ 2) :=
      (pow_le_pow_left₀ (lb_ang_nonneg v) (q1_ang v) k).trans (hpow _ (sq_nonneg _))
    have hE : Real.exp (c * ‖v‖ ^ 2) * Real.exp (Cb - 2 * (c * ‖v‖ ^ 2)) = Real.exp Cb * Real.exp (-(c * ‖v‖ ^ 2)) := by
      have h : c * ‖v‖ ^ 2 + (Cb - 2 * (c * ‖v‖ ^ 2)) = Cb + -(c * ‖v‖ ^ 2) := by ring
      rw [← Real.exp_add, h, Real.exp_add]
    have hex : -(‖v‖ ^ 2) / (2 * (4 * Cb)) = -(c * ‖v‖ ^ 2) := by
      rw [hc]
      ring
    have hT : maxwellian 1 0 (4 * Cb) v = 1 * p * Real.exp (-(c * ‖v‖ ^ 2)) := by
      rw [lb_max_eq, ← hp, sub_zero, hex]
    calc ang v ^ k * maxwellian a V ϑ v
        ≤ (K * Real.exp (c * ‖v‖ ^ 2)) * (L * Real.exp (Cb - 2 * (c * ‖v‖ ^ 2))) :=
          mul_le_mul hang hMle (hMb v).1.le (mul_nonneg (by linarith) (Real.exp_pos _).le)
      _ = K * L * (Real.exp (c * ‖v‖ ^ 2) * Real.exp (Cb - 2 * (c * ‖v‖ ^ 2))) := by ring
      _ = K * L * (Real.exp Cb * Real.exp (-(c * ‖v‖ ^ 2))) := by rw [hE]
      _ = A * Real.exp (-(c * ‖v‖ ^ 2)) := by
          rw [hA]
          ring
      _ = A * p⁻¹ * (1 * p * Real.exp (-(c * ‖v‖ ^ 2))) := (q1_cancel hp0.ne').symm
      _ = A * p⁻¹ * maxwellian 1 0 (4 * Cb) v := by rw [hT]
  obtain ⟨h1, h2⟩ := q1_dom ((lb_ang_meas.pow_const k).mul hMm)
    (fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) k) (hMb v).1.le) hgi hb
  refine ⟨h1, h2.trans ?_⟩
  rw [integral_const_mul, gauss_mass h4, mul_one]
  linarith

private lemma q1_F {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ), Measurable P.ψ → (∀ v, |P.ψ v| ≤ 1) → LbPar Cb a V ϑ →
      Integrable (fun v => ang v ^ k * P.locGas a V ϑ v) ∧ (∫ v, ang v ^ k * P.locGas a V ϑ v) ≤ A := by
  obtain ⟨A, hA, h⟩ := q1_gauss hCb k
  have hA1 : (1 : ℝ) ≤ A := hA
  obtain ⟨L, -, hM⟩ := lb_max hCb
  obtain ⟨L', -, hF⟩ := lb_locGas hCb
  refine ⟨5 * A, by linarith, fun P a V ϑ hm h1 hp => ?_⟩
  obtain ⟨i, b⟩ := h a V ϑ hp
  obtain ⟨hFm, hFb⟩ := hF P a V ϑ hm h1 hp
  have hb : ∀ v, ang v ^ k * P.locGas a V ϑ v ≤ 5 * (ang v ^ k * maxwellian a V ϑ v) := by
    intro v
    have m := ((hM a V ϑ hp).2 v).1
    have e2 : P.locGas a V ϑ v ≤ maxwellian a V ϑ v * 5 := by
      show maxwellian a V ϑ v * Real.exp (P.ψ v) ≤ maxwellian a V ϑ v * 5
      exact mul_le_mul_of_nonneg_left (q1_e5 (h1 v)) m.le
    calc ang v ^ k * P.locGas a V ϑ v ≤ ang v ^ k * (maxwellian a V ϑ v * 5) :=
          mul_le_mul_of_nonneg_left e2 (pow_nonneg (lb_ang_nonneg v) k)
      _ = 5 * (ang v ^ k * maxwellian a V ϑ v) := by ring
  obtain ⟨i', b'⟩ := q1_dom ((lb_ang_meas.pow_const k).mul hFm)
    (fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) k) (hFb v).1.le) (i.const_mul 5) hb
  refine ⟨i', b'.trans ?_⟩
  rw [integral_const_mul]
  linarith

/-! ### Bounds with a weight -/

/-- The integrals of `⟨v⟩ |f|` and of `⟨v⟩ μ |f|` are at most `X`. -/
private structure Q1Bd (μ f : Vec3 → ℝ) (X : ℝ) : Prop where
  i0 : Integrable (fun v => ang v * |f v|)
  b0 : (∫ v, ang v * |f v|) ≤ X
  i1 : Integrable (fun v => ang v * μ v * |f v|)
  b1 : (∫ v, ang v * μ v * |f v|) ≤ X

private lemma q1_mono {μ f : Vec3 → ℝ} {X Y : ℝ} (h : Q1Bd μ f X) (hXY : X ≤ Y) : Q1Bd μ f Y :=
  ⟨h.i0, h.b0.trans hXY, h.i1, h.b1.trans hXY⟩

private lemma q1_abs_meas {f : Vec3 → ℝ} (hf : Measurable f) : Measurable (fun v => |f v|) :=
  continuous_abs.measurable.comp hf

private lemma q1_mk {μ f : Vec3 → ℝ} {X : ℝ} (hμ1 : ∀ v, 1 ≤ μ v) (hf : Measurable f)
    (h : Integrable (fun v => ang v * μ v * |f v|) ∧ (∫ v, ang v * μ v * |f v|) ≤ X) : Q1Bd μ f X := by
  obtain ⟨i, b⟩ := h
  have hb : ∀ v, ang v * |f v| ≤ ang v * μ v * |f v| := fun v =>
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (lb_ang_nonneg v) (hμ1 v)) (abs_nonneg _)
  obtain ⟨i', b'⟩ := q1_dom (lb_ang_meas.mul (q1_abs_meas hf))
    (fun v => mul_nonneg (lb_ang_nonneg v) (abs_nonneg _)) i hb
  exact ⟨i', b'.trans b, i, b⟩

private lemma q1_gen {μ f M : Vec3 → ℝ} {e A : ℝ} {j : ℕ} (hμm : Measurable μ) (hμ1 : ∀ v, 1 ≤ μ v)
    (hμx : ∀ v, μ v ≤ ang v ^ j) (hf : Measurable f) (he : 0 ≤ e) (hfM : ∀ v, |f v| ≤ e * M v)
    (i : Integrable (fun v => ang v ^ (j + 1) * M v)) (b : (∫ v, ang v ^ (j + 1) * M v) ≤ A) : Q1Bd μ f (e * A) := by
  have hb : ∀ v, ang v * μ v * |f v| ≤ e * (ang v ^ (j + 1) * M v) := by
    intro v
    have h1 : ang v * μ v ≤ ang v ^ (j + 1) := by
      rw [pow_succ' (ang v) j]
      exact mul_le_mul_of_nonneg_left (hμx v) (lb_ang_nonneg v)
    calc ang v * μ v * |f v| ≤ ang v ^ (j + 1) * (e * M v) :=
          mul_le_mul h1 (hfM v) (abs_nonneg _) (pow_nonneg (lb_ang_nonneg v) _)
      _ = e * (ang v ^ (j + 1) * M v) := by ring
  obtain ⟨i', b'⟩ := q1_dom ((lb_ang_meas.mul hμm).mul (q1_abs_meas hf))
    (fun v => mul_nonneg (mul_nonneg (lb_ang_nonneg v) (zero_le_one.trans (hμ1 v))) (abs_nonneg _)) (i.const_mul e) hb
  refine q1_mk hμ1 hf ⟨i', b'.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b he

private lemma q1_bil {μ a b : Vec3 → ℝ} {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {S X Y : ℝ} (hS : 0 ≤ S) (ha : Measurable a)
    (hb : Measurable b) (hΨ : Measurable Ψ) (hμ : ∀ v, 0 ≤ μ v) (hΨb : ∀ p, |Ψ p| ≤ S * (μ p.1.1 + μ p.1.2)) (hX : 0 ≤ X)
    (hA : Q1Bd μ a X) (hB : Q1Bd μ b Y) : lbI a b Ψ ≤ 4 * S * (X * Y) := by
  have h := (ErrAux.bilin_bound hS ha hb hΨ hμ hΨb hA.i0 hA.i1 hB.i0 hB.i1).2
  have h' := (le_abs_self _).trans h
  have n1 : 0 ≤ ∫ v, ang v * |b v| := integral_nonneg fun v => mul_nonneg (lb_ang_nonneg v) (abs_nonneg _)
  have n2 : 0 ≤ ∫ v, ang v * μ v * |b v| :=
    integral_nonneg fun v => mul_nonneg (mul_nonneg (lb_ang_nonneg v) (hμ v)) (abs_nonneg _)
  have h1 : (∫ v, ang v * μ v * |a v|) * (∫ v, ang v * |b v|) ≤ X * Y := mul_le_mul hA.b1 hB.b0 n1 hX
  have h2 : (∫ v, ang v * |a v|) * (∫ v, ang v * μ v * |b v|) ≤ X * Y := mul_le_mul hA.b0 hB.b1 n2 hX
  have h3 : 2 * S * ((∫ v, ang v * μ v * |a v|) * (∫ v, ang v * |b v|) + (∫ v, ang v * |a v|) * ∫ v, ang v * μ v * |b v|) ≤
      2 * S * (X * Y + X * Y) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith)
  have h4 : 2 * S * (X * Y + X * Y) = 4 * S * (X * Y) := by ring
  rw [h4] at h3
  exact le_trans h' h3

/-! ### The weight -/

private noncomputable def q1W (Ct R : ℝ) (q : ℕ) (v : Vec3) : ℝ := angCut (3 * Ct * R) v ^ (q + 3)

private lemma q1W_meas (Ct R : ℝ) (q : ℕ) : Measurable (q1W Ct R q) := by
  have h : Measurable (angCut (3 * Ct * R)) := lb_ang_meas.min measurable_const
  exact h.pow_const (q + 3)

private lemma q1W_one (Ct R : ℝ) (q : ℕ) (v : Vec3) : 1 ≤ q1W Ct R q v := one_le_pow₀ (one_le_angCut _ v)

private lemma q1W_ang (Ct R : ℝ) (q : ℕ) (v : Vec3) : q1W Ct R q v ≤ ang v ^ (q + 3) :=
  pow_le_pow_left₀ (angCut_nonneg _ v) (angCut_le_ang _ v) _

private lemma q1_rho {Ct R : ℝ} (hCt : 2 ≤ Ct) (hR : 1 ≤ R) : 1 ≤ 3 * Ct * R :=
  one_le_mul_of_one_le_of_one_le (by linarith) hR

private lemma q1W_le {Ct R : ℝ} (hCt : 2 ≤ Ct) (hR : 1 ≤ R) (q : ℕ) (v : Vec3) :
    q1W Ct R q v ≤ (2 * (3 * Ct * R)) ^ (q + 3) :=
  pow_le_pow_left₀ (angCut_nonneg _ v) (angCut_le_R (q1_rho hCt hR) v) _

/-! ### Outside of the ball -/

private lemma q1_out {R : ℝ} {g : Vec3 → ℝ} {v : Vec3} (hv : v ∉ ballB R g) : R * bulkRadius g ≤ ‖v - bulkCenter g‖ := by
  by_contra h
  apply hv
  show v ∈ Metric.closedBall (bulkCenter g) (R * bulkRadius g)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (not_le.1 h).le

private lemma q1_low {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {v : Vec3}
    (hv : v ∉ ballB R g) : R ≤ 2 * Ct ^ 2 * ang v := by
  have hCt := hc.two_le
  have hR := hc.one_le_R
  have h0 : 0 < Ct := by linarith
  have h1 : R * Ct⁻¹ ≤ ang v + Ct := by
    calc R * Ct⁻¹ ≤ R * bulkRadius g := mul_le_mul_of_nonneg_left hc.rad_lo (by linarith)
      _ ≤ ‖v - bulkCenter g‖ := q1_out hv
      _ ≤ ‖v‖ + ‖bulkCenter g‖ := norm_sub_le _ _
      _ ≤ ang v + Ct := add_le_add (lb_norm_le v) hc.center
  have h2 : Ct * (R * Ct⁻¹) = R := by
    rw [mul_comm R, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  have h3 : Ct * (R * Ct⁻¹) ≤ Ct * (ang v + Ct) := mul_le_mul_of_nonneg_left h1 h0.le
  rw [h2] at h3
  have ha := lb_one_le_ang v
  have p1 : 0 ≤ Ct ^ 2 * (ang v - 1) := mul_nonneg (sq_nonneg Ct) (by linarith)
  have p2 : 0 ≤ Ct * ang v * (Ct - 1) := mul_nonneg (mul_nonneg h0.le (by linarith)) (by linarith)
  nlinarith only [h3, p1, p2]

private lemma q1_tail {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) :
    Integrable (Set.indicator (ballB R g)ᶜ (fun v => ang v * g v)) ∧
      (∫ v, Set.indicator (ballB R g)ᶜ (fun v => ang v * g v) v) ≤ Ct * t := by
  obtain ⟨hgm, hg0, -⟩ := lb_velfin hc.fin
  have hs : MeasurableSet (ballB R g)ᶜ := (lb_ball_meas R g).compl
  have ht := lb_t_nonneg hc
  have hCt := hc.two_le
  have hR := hc.one_le_R
  have hr : 0 ≤ bulkRadius g := (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ Ct)).trans hc.rad_lo
  have hRr : 0 ≤ R * bulkRadius g := mul_nonneg (by linarith) hr
  have hsub : (ballB R g)ᶜ ⊆ {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} := by
    intro v hv
    have hv' : v ∉ ballB R g := hv
    have h := q1_out hv'
    have e : 1 / 2 * R * bulkRadius g = R * bulkRadius g / 2 := by ring
    show 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖
    rw [e]
    linarith
  obtain ⟨i, b⟩ := q1_real (μ := volume.restrict (ballB R g)ᶜ) (f := fun v => ang v * g v) (X := Ct * t)
    (lb_ang_meas.mul hgm) (fun v => mul_nonneg (lb_ang_nonneg v) (hg0 v)) (mul_nonneg (by linarith) ht)
    ((lintegral_mono_set hsub).trans hc.tail)
  refine ⟨(integrable_indicator_iff hs).2 i, ?_⟩
  rw [integral_indicator hs]
  exact b

/-! ### The bounds at one velocity -/

private lemma q1_abs_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |x - y| ≤ x + y :=
  abs_le.2 ⟨by linarith, by linarith⟩

private lemma q1_pt_G {B : Set Vec3} {g F : Vec3 → ℝ} {m w s : ℝ} {j n : ℕ} (v : Vec3) (hg : 0 ≤ g v) (hF : 0 ≤ F v)
    (hw : 0 ≤ w) (hs : 0 ≤ s) (hmw : m ≤ w) (hmx : m ≤ ang v ^ j) (hout : v ∉ B → 1 ≤ s * ang v ^ n) :
    ang v * m * |g v - F v| ≤ Set.indicator B (fun v => ang v ^ (j + 1) * |g v - F v|) v +
      w * Set.indicator Bᶜ (fun v => ang v * g v) v + w * s * (ang v ^ (n + 1) * F v) := by
  have x0 := lb_ang_nonneg v
  have hr : 0 ≤ w * s * (ang v ^ (n + 1) * F v) := mul_nonneg (mul_nonneg hw hs) (mul_nonneg (pow_nonneg x0 _) hF)
  by_cases hv : v ∈ B
  · have e1 : Set.indicator B (fun v => ang v ^ (j + 1) * |g v - F v|) v = ang v ^ (j + 1) * |g v - F v| :=
      Set.indicator_of_mem hv _
    have e2 : Set.indicator Bᶜ (fun v => ang v * g v) v = 0 :=
      Set.indicator_apply_eq_zero.2 fun h => absurd hv h
    rw [e1, e2, mul_zero, add_zero]
    have h1 : ang v * m ≤ ang v ^ (j + 1) := by
      rw [pow_succ' (ang v) j]
      exact mul_le_mul_of_nonneg_left hmx x0
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (le_add_of_nonneg_right hr)
  · have e1 : Set.indicator B (fun v => ang v ^ (j + 1) * |g v - F v|) v = 0 :=
      Set.indicator_apply_eq_zero.2 fun h => absurd h hv
    have e2 : Set.indicator Bᶜ (fun v => ang v * g v) v = ang v * g v :=
      Set.indicator_of_mem (show v ∈ Bᶜ from hv) _
    rw [e1, e2, zero_add]
    have a1 : ang v * m ≤ w * ang v := by
      rw [mul_comm w]
      exact mul_le_mul_of_nonneg_left hmw x0
    have a2 : ang v * m * |g v - F v| ≤ w * ang v * (g v + F v) :=
      mul_le_mul a1 (q1_abs_le hg hF) (abs_nonneg _) (mul_nonneg hw x0)
    have a3 : ang v * 1 ≤ ang v * (s * ang v ^ n) := mul_le_mul_of_nonneg_left (hout hv) x0
    have a4 : ang v * 1 * (w * F v) ≤ ang v * (s * ang v ^ n) * (w * F v) :=
      mul_le_mul_of_nonneg_right a3 (mul_nonneg hw hF)
    have a5 : ang v * (s * ang v ^ n) * (w * F v) = w * s * (ang v ^ (n + 1) * F v) := by ring
    have a6 : w * ang v * (g v + F v) = w * (ang v * g v) + ang v * 1 * (w * F v) := by ring
    calc ang v * m * |g v - F v| ≤ w * ang v * (g v + F v) := a2
      _ = w * (ang v * g v) + ang v * 1 * (w * F v) := a6
      _ ≤ w * (ang v * g v) + w * s * (ang v ^ (n + 1) * F v) := add_le_add (le_refl _) (a4.trans a5.le)

private lemma q1_pt_g {B : Set Vec3} {g F : Vec3 → ℝ} {m w : ℝ} {j : ℕ} (v : Vec3) (hg : 0 ≤ g v) (hF : 0 ≤ F v)
    (hw : 0 ≤ w) (hm : 0 ≤ m) (hmw : m ≤ w) (hmx : m ≤ ang v ^ j) :
    ang v * m ^ 2 * g v ≤ ang v ^ (2 * j + 1) * F v + w * Set.indicator B (fun v => ang v ^ (j + 1) * |g v - F v|) v +
      w ^ 2 * Set.indicator Bᶜ (fun v => ang v * g v) v := by
  have x0 := lb_ang_nonneg v
  by_cases hv : v ∈ B
  · have e1 : Set.indicator B (fun v => ang v ^ (j + 1) * |g v - F v|) v = ang v ^ (j + 1) * |g v - F v| :=
      Set.indicator_of_mem hv _
    have e2 : Set.indicator Bᶜ (fun v => ang v * g v) v = 0 :=
      Set.indicator_apply_eq_zero.2 fun h => absurd hv h
    rw [e1, e2, mul_zero, add_zero]
    have h0 : g v ≤ F v + |g v - F v| := by linarith [le_abs_self (g v - F v)]
    have h1 : ang v * m ≤ ang v ^ (j + 1) := by
      rw [pow_succ' (ang v) j]
      exact mul_le_mul_of_nonneg_left hmx x0
    have h2 : ang v * m ^ 2 ≤ ang v ^ (2 * j + 1) := by
      calc ang v * m ^ 2 ≤ ang v * (ang v ^ j) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmx 2) x0
        _ = ang v ^ (2 * j + 1) := by ring
    have h3 : ang v * m ^ 2 ≤ w * ang v ^ (j + 1) := by
      calc ang v * m ^ 2 = m * (ang v * m) := by ring
        _ ≤ w * ang v ^ (j + 1) := mul_le_mul hmw h1 (mul_nonneg x0 hm) hw
    calc ang v * m ^ 2 * g v ≤ ang v * m ^ 2 * (F v + |g v - F v|) :=
          mul_le_mul_of_nonneg_left h0 (mul_nonneg x0 (sq_nonneg m))
      _ = ang v * m ^ 2 * F v + ang v * m ^ 2 * |g v - F v| := by ring
      _ ≤ ang v ^ (2 * j + 1) * F v + w * ang v ^ (j + 1) * |g v - F v| :=
          add_le_add (mul_le_mul_of_nonneg_right h2 hF) (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
      _ = ang v ^ (2 * j + 1) * F v + w * (ang v ^ (j + 1) * |g v - F v|) := by ring
  · have e1 : Set.indicator B (fun v => ang v ^ (j + 1) * |g v - F v|) v = 0 :=
      Set.indicator_apply_eq_zero.2 fun h => absurd h hv
    have e2 : Set.indicator Bᶜ (fun v => ang v * g v) v = ang v * g v :=
      Set.indicator_of_mem (show v ∈ Bᶜ from hv) _
    rw [e1, e2, mul_zero, add_zero]
    have h1 : ang v * m ^ 2 * g v ≤ w ^ 2 * (ang v * g v) := by
      calc ang v * m ^ 2 * g v = m ^ 2 * (ang v * g v) := by ring
        _ ≤ w ^ 2 * (ang v * g v) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hmw 2) (mul_nonneg x0 hg)
    exact h1.trans (le_add_of_nonneg_left (mul_nonneg (pow_nonneg x0 _) hF))

/-! ### The moments of `G` and of `g` -/

private lemma q1_both {Ct ε R t A₁ A₂ : ℝ} {q n : ℕ} {P : Loc} {g F : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g)
    (hFm : Measurable F) (hF0 : ∀ v, 0 ≤ F v) (i3 : Integrable (fun v => ang v ^ (n + 1) * F v))
    (b3 : (∫ v, ang v ^ (n + 1) * F v) ≤ A₁) (i4 : Integrable (fun v => ang v ^ (2 * (q + 3) + 1) * F v))
    (b4 : (∫ v, ang v ^ (2 * (q + 3) + 1) * F v) ≤ A₂) :
    Q1Bd (q1W Ct R q) (fun v => |g v - F v|) ((∫ v in ballB R g, ang v ^ (q + 3 + 1) * |g v - F v|) +
        (2 * (3 * Ct * R)) ^ (q + 3) * (Ct * t) + (2 * (3 * Ct * R)) ^ (q + 3) * ((2 * Ct ^ 2) ^ n * t) * A₁) ∧
      Q1Bd (fun v => q1W Ct R q v ^ 2) g (A₂ +
        (2 * (3 * Ct * R)) ^ (q + 3) * (∫ v in ballB R g, ang v ^ (q + 3 + 1) * |g v - F v|) +
        ((2 * (3 * Ct * R)) ^ (q + 3)) ^ 2 * (Ct * t)) := by
  obtain ⟨hgm, hg0, hgi⟩ := lb_velfin hc.fin
  have hCt := hc.two_le
  have hR := hc.one_le_R
  have ht := lb_t_nonneg hc
  have hB := lb_ball_meas R g
  have hρ0 : 0 ≤ 3 * Ct * R := zero_le_one.trans (q1_rho hCt hR)
  have hW1 := q1W_one Ct R q
  have hW0 : ∀ v, 0 ≤ q1W Ct R q v := fun v => zero_le_one.trans (hW1 v)
  have hWm := q1W_meas Ct R q
  have hWw := q1W_le hCt hR q
  have hWx := q1W_ang Ct R q
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (2 * (3 * Ct * R)) ^ (q + 3) := ⟨_, rfl⟩
  rw [← hw] at hWw ⊢
  have hw0 : 0 ≤ w := (hW0 0).trans (hWw 0)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (2 * Ct ^ 2) ^ n * t := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact mul_nonneg (pow_nonneg (mul_nonneg zero_le_two (sq_nonneg Ct)) n) ht
  have hdm : Measurable (fun v => |g v - F v|) := q1_abs_meas (hgm.sub hFm)
  have hFi : Integrable F := (q1_dom hFm hF0 i3 fun v =>
    le_mul_of_one_le_left (hF0 v) (one_le_pow₀ (lb_one_le_ang v))).1
  have hout : ∀ v, v ∉ ballB R g → 1 ≤ s * ang v ^ n := by
    intro v hv
    have hRn : 0 < R ^ n := pow_pos (by linarith) n
    have h1 : R ^ n * (R ^ n)⁻¹ ≤ R ^ n * t := mul_le_mul_of_nonneg_left hc.t_lo hRn.le
    rw [mul_inv_cancel₀ hRn.ne'] at h1
    calc 1 ≤ R ^ n * t := h1
      _ ≤ (2 * Ct ^ 2 * ang v) ^ n * t :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (q1_low hc hv) n) ht
      _ = (2 * Ct ^ 2) ^ n * ang v ^ n * t := by rw [mul_pow (2 * Ct ^ 2) (ang v) n]
      _ = s * ang v ^ n := by
          rw [hs]
          ring
  have i1' : Integrable (fun v => ang v ^ (q + 3 + 1) * |g v - F v|) (volume.restrict (ballB R g)) := by
    refine lb_int (μ := volume.restrict (ballB R g)) (c := (3 * Ct * R) ^ (q + 3 + 1)) hgi.integrableOn hFi.integrableOn
      ((lb_ang_meas.pow_const (q + 3 + 1)).mul hdm) ?_
    refine (ae_restrict_mem hB).mono fun v hv => ?_
    show abs (ang v ^ (q + 3 + 1) * |g v - F v|) ≤ (3 * Ct * R) ^ (q + 3 + 1) * (g v + F v)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (lb_ang_nonneg v) _) (abs_nonneg _))]
    exact mul_le_mul (pow_le_pow_left₀ (lb_ang_nonneg v) (lb_ang_ball hc hv) _) (q1_abs_le (hg0 v) (hF0 v))
      (abs_nonneg _) (pow_nonneg hρ0 _)
  have i1 : Integrable (Set.indicator (ballB R g) (fun v => ang v ^ (q + 3 + 1) * |g v - F v|)) :=
    (integrable_indicator_iff hB).2 i1'
  have b1 : (∫ v, Set.indicator (ballB R g) (fun v => ang v ^ (q + 3 + 1) * |g v - F v|) v) ≤
      ∫ v in ballB R g, ang v ^ (q + 3 + 1) * |g v - F v| := (integral_indicator hB).le
  obtain ⟨i2, b2⟩ := q1_tail hc
  constructor
  · refine q1_mk hW1 hdm (q1_comb (f := fun v => ang v * q1W Ct R q v * abs (|g v - F v|)) i1 i2 i3 b1 b2 b3 hw0
      (mul_nonneg hw0 hs0) ((lb_ang_meas.mul hWm).mul (q1_abs_meas hdm))
      (fun v => mul_nonneg (mul_nonneg (lb_ang_nonneg v) (hW0 v)) (abs_nonneg _)) fun v => ?_)
    show ang v * q1W Ct R q v * abs (|g v - F v|) ≤ _
    rw [abs_abs]
    exact q1_pt_G v (hg0 v) (hF0 v) hw0 hs0 (hWw v) (hWx v) (hout v)
  · refine q1_mk (fun v => one_le_pow₀ (hW1 v)) hgm (q1_comb (f := fun v => ang v * q1W Ct R q v ^ 2 * |g v|) i4 i1 i2
      b4 b1 b2 hw0 (sq_nonneg w) ((lb_ang_meas.mul (hWm.pow_const 2)).mul (q1_abs_meas hgm))
      (fun v => mul_nonneg (mul_nonneg (lb_ang_nonneg v) (sq_nonneg _)) (abs_nonneg _)) fun v => ?_)
    show ang v * q1W Ct R q v ^ 2 * |g v| ≤ _
    rw [abs_of_nonneg (hg0 v)]
    exact q1_pt_g v (hg0 v) (hF0 v) hw0 (hW0 v) (hWw v) (hWx v)

private lemma q1_num1 {y E r t Ct D A r' C : ℝ} (hy : 0 ≤ y) (hr : r * t ≤ r') (hr0 : 0 ≤ r') (hk : 0 ≤ E * (Ct + D * A))
    (hC : 1 + E * (Ct + D * A) ≤ C) : y + E * r * (Ct * t) + E * r * (D * t) * A ≤ C * (y + r') := by
  have h1 := mul_le_mul_of_nonneg_left hr hk
  have h2 := mul_le_mul_of_nonneg_right hC (add_nonneg hy hr0)
  have h3 := mul_nonneg hk hy
  have e : y + E * r * (Ct * t) + E * r * (D * t) * A = y + E * (Ct + D * A) * (r * t) := by ring
  rw [e]
  obtain ⟨k, hk'⟩ : ∃ k, k = E * (Ct + D * A) := ⟨_, rfl⟩
  rw [← hk'] at h1 h2 h3 ⊢
  have e2 : (1 + k) * (y + r') = y + r' + k * y + k * r' := by ring
  rw [e2] at h2
  linarith

private lemma q1_num2 {A E r y t Ct Cb : ℝ} (h1 : r * y ≤ Cb) (h2 : r ^ 2 * t ≤ Ct) (hE : 0 ≤ E) (hCt : 0 ≤ Ct) :
    A + E * r * y + (E * r) ^ 2 * (Ct * t) ≤ A + E * Cb + E ^ 2 * Ct ^ 2 := by
  have a := mul_le_mul_of_nonneg_left h1 hE
  have b := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg E) hCt)
  have e1 : E * r * y = E * (r * y) := by ring
  have e2 : (E * r) ^ 2 * (Ct * t) = E ^ 2 * Ct * (r ^ 2 * t) := by ring
  have e3 : E ^ 2 * Ct ^ 2 = E ^ 2 * Ct * Ct := by ring
  rw [e1, e2, e3]
  linarith

private lemma q1_FM {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {a ϑ : ℝ} {V : Vec3}
    (v : Vec3) (m : 0 < maxwellian a V ϑ v) :
    |P.locGas a V ϑ v - maxwellian a V ϑ v| ≤ 4 * Ct * 2 ^ q * (ε * R ^ q) * maxwellian a V ϑ v := by
  have hCt := hc.two_le
  have e : P.locGas a V ϑ v - maxwellian a V ϑ v = maxwellian a V ϑ v * (Real.exp (P.ψ v) - 1) := by
    show maxwellian a V ϑ v * Real.exp (P.ψ v) - maxwellian a V ϑ v = _
    ring
  rw [e, abs_mul, abs_of_pos m]
  have h1 := q1_e4 (hc.psi_one v)
  have h2 := hc.psi_ang v
  have h3 : Ct * ε * angCut R v ^ q ≤ Ct * ε * (2 * R) ^ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (angCut_nonneg R v) (angCut_le_R hc.one_le_R v) q)
      (mul_nonneg (by linarith) hc.eps_pos.le)
  have h4 : |Real.exp (P.ψ v) - 1| ≤ 4 * (Ct * ε * (2 * R) ^ q) := by linarith
  calc maxwellian a V ϑ v * |Real.exp (P.ψ v) - 1| ≤ maxwellian a V ϑ v * (4 * (Ct * ε * (2 * R) ^ q)) :=
        mul_le_mul_of_nonneg_left h4 m.le
    _ = maxwellian a V ϑ v * (4 * (Ct * ε * (2 ^ q * R ^ q))) := by rw [mul_pow 2 R q]
    _ = 4 * Ct * 2 ^ q * (ε * R ^ q) * maxwellian a V ϑ v := by ring

/-- All moments that the five integrals need. -/
private lemma q1_main {Cb : ℝ} (hCb : 1 ≤ Cb) {Ct : ℝ} (hCt : 2 ≤ Ct) (q n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → lbM q R P g a V ϑ ≤ Cb * (R ^ (2 * q + 8))⁻¹ →
        0 ≤ lbM q R P g a V ϑ + R ^ (q + 4) * t ∧ lbM q R P g a V ϑ + R ^ (q + 4) * t ≤ C ∧
        Q1Bd (q1W Ct R q) (fun v => |lbG P g a V ϑ v|) (C * (lbM q R P g a V ϑ + R ^ (q + 4) * t)) ∧
        Q1Bd (fun v => q1W Ct R q v ^ 2) g C ∧
        Q1Bd (q1W Ct R q) (P.locGas a V ϑ) C ∧
        Q1Bd (q1W Ct R q) (fun v => |P.locGas a V ϑ v - maxwellian a V ϑ v|) (C * (ε * R ^ q)) := by
  obtain ⟨A₁, hA₁, hF₁⟩ := q1_F hCb (n + 1)
  obtain ⟨A₂, hA₂, hF₂⟩ := q1_F hCb (2 * (q + 3) + 1)
  obtain ⟨A₃, hA₃, hF₃⟩ := q1_F hCb (q + 3 + 1)
  obtain ⟨A₄, hA₄, hM₄⟩ := q1_gauss hCb (q + 3 + 1)
  have hA₁' : (1 : ℝ) ≤ A₁ := hA₁
  have hA₂' : (1 : ℝ) ≤ A₂ := hA₂
  have hA₃' : (1 : ℝ) ≤ A₃ := hA₃
  have hA₄' : (1 : ℝ) ≤ A₄ := hA₄
  obtain ⟨L, -, hMb⟩ := lb_max hCb
  obtain ⟨L', -, hFb⟩ := lb_locGas hCb
  have hCt0 : 0 ≤ Ct := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (6 * Ct) ^ (q + 3) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact pow_nonneg (by linarith) _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (2 * Ct ^ 2) ^ n := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact pow_nonneg (mul_nonneg zero_le_two (sq_nonneg Ct)) n
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = E * (Ct + D * A₁) := ⟨_, rfl⟩
  have hc10 : 0 ≤ c1 := by
    rw [hc1]
    exact mul_nonneg hE0 (add_nonneg hCt0 (mul_nonneg hD0 (by linarith)))
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = E * Cb + E ^ 2 * Ct ^ 2 := ⟨_, rfl⟩
  have hc20 : 0 ≤ c2 := by
    rw [hc2]
    exact add_nonneg (mul_nonneg hE0 (by linarith)) (mul_nonneg (sq_nonneg E) (sq_nonneg Ct))
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = 4 * Ct * 2 ^ q * A₄ := ⟨_, rfl⟩
  have h2q : (0 : ℝ) ≤ 2 ^ q := pow_nonneg zero_le_two q
  have hc30 : 0 ≤ c3 := by
    rw [hc3]
    exact mul_nonneg (mul_nonneg (by linarith) h2q) (by linarith)
  refine ⟨1 + c1 + A₂ + c2 + A₃ + c3 + Cb + Ct, by linarith, fun ε R t P g a V ϑ hc hp hy => ?_⟩
  have hR := hc.one_le_R
  have ht := lb_t_nonneg hc
  have hR0 : 0 < R := by linarith
  obtain ⟨hFm, hFp⟩ := hFb P a V ϑ hc.psi_meas hc.psi_one hp
  obtain ⟨hMm, hMp⟩ := hMb a V ϑ hp
  obtain ⟨i3, b3⟩ := hF₁ P a V ϑ hc.psi_meas hc.psi_one hp
  obtain ⟨i4, b4⟩ := hF₂ P a V ϑ hc.psi_meas hc.psi_one hp
  obtain ⟨i5, b5⟩ := hF₃ P a V ϑ hc.psi_meas hc.psi_one hp
  obtain ⟨i6, b6⟩ := hM₄ a V ϑ hp
  have hboth := q1_both hc hFm (fun v => (hFp v).1.le) i3 b3 i4 b4
  have hw : (2 * (3 * Ct * R)) ^ (q + 3) = E * R ^ (q + 3) := by
    have e : 2 * (3 * Ct * R) = 6 * Ct * R := by ring
    rw [e, mul_pow (6 * Ct) R (q + 3), hE]
  have hyM : (∫ v in ballB R g, ang v ^ (q + 3 + 1) * |g v - P.locGas a V ϑ v|) = lbM q R P g a V ϑ := rfl
  rw [hw, hyM, ← hD] at hboth
  obtain ⟨hG, hg⟩ := hboth
  have hy0 : 0 ≤ lbM q R P g a V ϑ := by
    unfold lbM
    exact integral_nonneg fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) _) (abs_nonneg _)
  obtain ⟨y, hyy⟩ : ∃ y, y = lbM q R P g a V ϑ := ⟨_, rfl⟩
  rw [← hyy] at hy hy0 hG hg ⊢
  have hr0 : 0 ≤ R ^ (q + 4) * t := mul_nonneg (pow_nonneg hR0.le _) ht
  have hrt : R ^ (q + 3) * t ≤ R ^ (q + 4) * t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) ht
  have hrC : R ^ (q + 4) * t ≤ Ct := lb_pow_t hc (by omega)
  have hr2 : (R ^ (q + 3)) ^ 2 * t ≤ Ct := by
    rw [← pow_mul]
    exact lb_pow_t hc (by omega)
  have hK0 : 0 < R ^ (2 * q + 8) := pow_pos hR0 _
  have hK : R ^ (2 * q + 8) * (Cb * (R ^ (2 * q + 8))⁻¹) = Cb := by
    rw [mul_left_comm, mul_inv_cancel₀ hK0.ne', mul_one]
  have hry : R ^ (q + 3) * y ≤ Cb := by
    calc R ^ (q + 3) * y ≤ R ^ (2 * q + 8) * y :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) hy0
      _ ≤ R ^ (2 * q + 8) * (Cb * (R ^ (2 * q + 8))⁻¹) := mul_le_mul_of_nonneg_left hy hK0.le
      _ = Cb := hK
  have hyC : y ≤ Cb := (le_mul_of_one_le_left hy0 (one_le_pow₀ hR)).trans hry
  have hW1 := q1W_one Ct R q
  have hWm := q1W_meas Ct R q
  have hWx := q1W_ang Ct R q
  have heR : 0 ≤ ε * R ^ q := mul_nonneg hc.eps_pos.le (pow_nonneg hR0.le q)
  refine ⟨add_nonneg hy0 hr0, by linarith, ?_, ?_, ?_, ?_⟩
  · refine q1_mono hG (q1_num1 hy0 hrt hr0 ?_ ?_)
    · rw [← hc1]
      exact hc10
    · rw [← hc1]
      linarith
  · refine q1_mono hg ((q1_num2 hry hr2 hE0 hCt0).trans ?_)
    linarith
  · have h := q1_gen (M := P.locGas a V ϑ) (e := 1) hWm hW1 hWx hFm zero_le_one
      (fun v => le_of_eq (by rw [abs_of_pos (hFp v).1, one_mul])) i5 b5
    exact q1_mono h (by linarith)
  · have h := q1_gen (f := fun v => |P.locGas a V ϑ v - maxwellian a V ϑ v|) (M := maxwellian a V ϑ)
      (e := 4 * Ct * 2 ^ q * (ε * R ^ q)) hWm hW1 hWx (q1_abs_meas (hFm.sub hMm))
      (mul_nonneg (mul_nonneg (by linarith) h2q) heR)
      (fun v => by
        show abs (|P.locGas a V ϑ v - maxwellian a V ϑ v|) ≤ _
        rw [abs_abs]
        exact q1_FM hc v (hMp v).1) i6 b6
    refine q1_mono h ?_
    have e : 4 * Ct * 2 ^ q * (ε * R ^ q) * A₄ = c3 * (ε * R ^ q) := by
      rw [hc3]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) heR

/-! ### The difference over a collision -/

private lemma q1_diff (φ : Vec3 → ℝ) (v w : Vec3) (σ : Sphere2) :
    |collDiff φ v w σ.1| ≤ |φ (vPost v w σ.1)| + |φ (wPost v w σ.1)| + |φ v| + |φ w| := by
  have a1 := neg_abs_le (φ (vPost v w σ.1))
  have a2 := le_abs_self (φ (vPost v w σ.1))
  have b1 := neg_abs_le (φ (wPost v w σ.1))
  have b2 := le_abs_self (φ (wPost v w σ.1))
  have c1 := neg_abs_le (φ v)
  have c2 := le_abs_self (φ v)
  have d1 := neg_abs_le (φ w)
  have d2 := le_abs_self (φ w)
  unfold collDiff
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma q1_diff_cut {φ : Vec3 → ℝ} {Z ρ : ℝ} {j : ℕ} (hZ : 0 ≤ Z) (h : ∀ v, |φ v| ≤ Z * angCut ρ v ^ j) (v w : Vec3)
    (σ : Sphere2) : |collDiff φ v w σ.1| ≤ Z * (2 * 2 ^ j + 1) * (angCut ρ v ^ j + angCut ρ w ^ j) := by
  obtain ⟨p1, p2⟩ := angCut_post ρ j v w σ
  have a1 := (h (vPost v w σ.1)).trans (mul_le_mul_of_nonneg_left p1 hZ)
  have a2 := (h (wPost v w σ.1)).trans (mul_le_mul_of_nonneg_left p2 hZ)
  calc |collDiff φ v w σ.1| ≤ |φ (vPost v w σ.1)| + |φ (wPost v w σ.1)| + |φ v| + |φ w| := q1_diff φ v w σ
    _ ≤ Z * (2 ^ j * (angCut ρ v ^ j + angCut ρ w ^ j)) + Z * (2 ^ j * (angCut ρ v ^ j + angCut ρ w ^ j)) +
          Z * angCut ρ v ^ j + Z * angCut ρ w ^ j := add_le_add (add_le_add (add_le_add a1 a2) (h v)) (h w)
    _ = Z * (2 * 2 ^ j + 1) * (angCut ρ v ^ j + angCut ρ w ^ j) := by ring

private lemma q1_sq {d S x y : ℝ} (h : |d| ≤ S * (x + y)) : d ^ 2 ≤ 2 * S ^ 2 * (x ^ 2 + y ^ 2) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg d) h 2
  rw [sq_abs] at h1
  have h2 : 0 ≤ S ^ 2 * (x - y) ^ 2 := mul_nonneg (sq_nonneg S) (sq_nonneg _)
  have e : 2 * S ^ 2 * (x ^ 2 + y ^ 2) = (S * (x + y)) ^ 2 + S ^ 2 * (x - y) ^ 2 := by ring
  rw [e]
  linarith

private lemma q1_zeta {Ct ε R t Cz : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {ζ : Vec3 → ℝ}
    (h0 : ∀ v ∉ ballB R g, ζ v = 0) (hb : ∀ v, |ζ v| ≤ Cz * ang v ^ (q + 4 - 1)) (v : Vec3) :
    |ζ v| ≤ (|Cz| + 1) * angCut (3 * Ct * R) v ^ (q + 3) := by
  have hZ : 0 ≤ |Cz| + 1 := add_nonneg (abs_nonneg _) zero_le_one
  by_cases hv : v ∈ ballB R g
  · have ha := lb_ang_ball hc hv
    have h1 : 3 * Ct * R ≤ Real.sqrt (1 + (3 * Ct * R) ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
    have h2 : angCut (3 * Ct * R) v = ang v := min_eq_left (ha.trans h1)
    have e : q + 4 - 1 = q + 3 := by omega
    have h3 := hb v
    rw [e] at h3
    rw [h2]
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cz]) (pow_nonneg (lb_ang_nonneg v) _))
  · rw [h0 v hv, abs_zero]
    exact mul_nonneg hZ (pow_nonneg (angCut_nonneg _ v) _)

private lemma q1_up {X c C u : ℝ} (h : X ≤ c * u) (hc : c ≤ C) (hu : 0 ≤ u) : X ≤ C * u :=
  h.trans (mul_le_mul_of_nonneg_right hc hu)

/-- step (C): the five collision integrals in the first claim, from `ErrAux.bilin_bound`. -/
theorem lb_quant_one {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n : ℕ) (Cz : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ R₁ : ℝ, ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → R₁ ≤ R → lbM q R P g a V ϑ ≤ Cb * (R ^ (2 * q + 8))⁻¹ →
        ∀ ζ : Vec3 → ℝ, Measurable ζ → (∀ v ∉ ballB R g, ζ v = 0) → (∀ v, |ζ v| ≤ Cz * ang v ^ (q + 4 - 1)) →
          lbI g g (fun p => lbD ζ p ^ 2) ≤ C ∧
          lbI (P.locGas a V ϑ) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤
            C * (ε * R ^ q * (lbM q R P g a V ϑ + R ^ (q + 4) * t)) ∧
          lbI (fun v => |lbG P g a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤
            C * (ε * R ^ q * (lbM q R P g a V ϑ + R ^ (q + 4) * t)) ∧
          lbI (fun v => |lbG P g a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD ζ p|) ≤
            C * (lbM q R P g a V ϑ + R ^ (q + 4) * t) ^ 2 ∧
          lbI (fun v => |P.locGas a V ϑ v - maxwellian a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD ζ p|) ≤
            C * (ε * R ^ q * (lbM q R P g a V ϑ + R ^ (q + 4) * t)) := by
  by_cases hCt : 2 ≤ Ct
  swap
  · exact ⟨1, le_refl _, 0, fun ε R t P g a V ϑ hc => absurd hc.two_le hCt⟩
  obtain ⟨K, hK, hmain⟩ := q1_main hCb hCt q n
  have hK1 : (1 : ℝ) ≤ K := hK
  have hK0 : 0 ≤ K := by linarith
  have hCt0 : 0 ≤ Ct := by linarith
  obtain ⟨L, -, hMb⟩ := lb_max hCb
  obtain ⟨L', -, hFb⟩ := lb_locGas hCb
  have hZ : 0 ≤ |Cz| + 1 := add_nonneg (abs_nonneg _) zero_le_one
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (|Cz| + 1) * (2 * 2 ^ (q + 3) + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact mul_nonneg hZ (by positivity)
  obtain ⟨k1, hk1⟩ : ∃ k : ℝ, k = 8 * S ^ 2 * K ^ 2 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℝ, k = 4 * Ct * S * K ^ 2 := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ k : ℝ, k = 4 * S * K ^ 2 := ⟨_, rfl⟩
  have hk10 : 0 ≤ k1 := by
    rw [hk1]
    positivity
  have hk20 : 0 ≤ k2 := by
    rw [hk2]
    positivity
  have hk30 : 0 ≤ k3 := by
    rw [hk3]
    positivity
  have hk2K : 0 ≤ k2 * K := mul_nonneg hk20 hK0
  refine ⟨1 + k1 + k2 + k2 * K + k3, by linarith, 0, fun ε R t P g a V ϑ hc hp _ hy ζ hζm hζ0 hζb => ?_⟩
  obtain ⟨hz0, hzK, hG, hg, hF, hFM⟩ := hmain ε R t P g a V ϑ hc hp hy
  obtain ⟨z, hz⟩ : ∃ z, z = lbM q R P g a V ϑ + R ^ (q + 4) * t := ⟨_, rfl⟩
  rw [← hz] at hz0 hzK hG ⊢
  obtain ⟨hgm, -, -⟩ := lb_velfin hc.fin
  have hFm := (hFb P a V ϑ hc.psi_meas hc.psi_one hp).1
  have hMm := (hMb a V ϑ hp).1
  have hGm : Measurable (fun v => |lbG P g a V ϑ v|) := q1_abs_meas (hgm.sub hFm)
  have hFMm : Measurable (fun v => |P.locGas a V ϑ v - maxwellian a V ϑ v|) := q1_abs_meas (hFm.sub hMm)
  have hR0 : 0 ≤ R := zero_le_one.trans hc.one_le_R
  have hε0 : 0 ≤ ε := hc.eps_pos.le
  have heR : 0 ≤ ε * R ^ q := mul_nonneg hε0 (pow_nonneg hR0 q)
  have hW0 : ∀ v, 0 ≤ q1W Ct R q v := fun v => zero_le_one.trans (q1W_one Ct R q v)
  have hDζ : Measurable (lbD ζ) := ErrAux.measurable_collDiff hζm
  have hDψ : Measurable (lbD P.ψ) := ErrAux.measurable_collDiff hc.psi_meas
  have hDζa : Measurable (fun p => |lbD ζ p|) := continuous_abs.measurable.comp hDζ
  have hDψa : Measurable (fun p => |lbD P.ψ p|) := continuous_abs.measurable.comp hDψ
  have hd : ∀ p : (Vec3 × Vec3) × Sphere2, |lbD ζ p| ≤ S * (q1W Ct R q p.1.1 + q1W Ct R q p.1.2) := by
    intro p
    rw [hS]
    exact q1_diff_cut hZ (q1_zeta hc hζ0 hζb) p.1.1 p.1.2 p.2
  have hd1 : ∀ p : (Vec3 × Vec3) × Sphere2, abs (|lbD ζ p|) ≤ S * (q1W Ct R q p.1.1 + q1W Ct R q p.1.2) := by
    intro p
    rw [abs_abs]
    exact hd p
  have hT0 : 0 ≤ Ct * ε * R ^ q := mul_nonneg (mul_nonneg hCt0 hε0) (pow_nonneg hR0 q)
  have hd2 : ∀ p : (Vec3 × Vec3) × Sphere2,
      abs (|lbD P.ψ p| * |lbD ζ p|) ≤ Ct * ε * R ^ q * S * (q1W Ct R q p.1.1 + q1W Ct R q p.1.2) := by
    intro p
    rw [abs_mul, abs_abs, abs_abs, mul_assoc (Ct * ε * R ^ q) S]
    exact mul_le_mul (hc.diff_le p.1.1 p.1.2 p.2) (hd p) (abs_nonneg _) hT0
  have hd3 : ∀ p : (Vec3 × Vec3) × Sphere2,
      abs (lbD ζ p ^ 2) ≤ 2 * S ^ 2 * (q1W Ct R q p.1.1 ^ 2 + q1W Ct R q p.1.2 ^ 2) := by
    intro p
    rw [abs_of_nonneg (sq_nonneg _)]
    exact q1_sq (hd p)
  have hKz : 0 ≤ K * z := mul_nonneg hK0 hz0
  have hu : 0 ≤ ε * R ^ q * z := mul_nonneg heR hz0
  have hTS : 0 ≤ Ct * ε * R ^ q * S := mul_nonneg hT0 hS0
  have I1 := q1_bil (μ := fun v => q1W Ct R q v ^ 2) (Ψ := fun p => lbD ζ p ^ 2) (by positivity) hgm hgm
    (hDζ.pow_const 2) (fun v => sq_nonneg _) hd3 hK0 hg hg
  have I2 := q1_bil (Ψ := fun p => |lbD P.ψ p| * |lbD ζ p|) hTS hFm hGm (hDψa.mul hDζa) hW0 hd2 hK0 hF hG
  have I3 := q1_bil (Ψ := fun p => |lbD P.ψ p| * |lbD ζ p|) hTS hGm hGm (hDψa.mul hDζa) hW0 hd2 hKz hG hG
  have I4 := q1_bil (Ψ := fun p => |lbD ζ p|) hS0 hGm hGm hDζa hW0 hd1 hKz hG hG
  have I5 := q1_bil (Ψ := fun p => |lbD ζ p|) hS0 hFMm hGm hDζa hW0 hd1 (mul_nonneg hK0 heR) hFM hG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : 4 * (2 * S ^ 2) * (K * K) = k1 := by
      rw [hk1]
      ring
    rw [e] at I1
    exact I1.trans (by linarith)
  · have e : 4 * (Ct * ε * R ^ q * S) * (K * (K * z)) = k2 * (ε * R ^ q * z) := by
      rw [hk2]
      ring
    rw [e] at I2
    exact q1_up I2 (by linarith) hu
  · have e : 4 * (Ct * ε * R ^ q * S) * (K * z * (K * z)) = k2 * (ε * R ^ q * z) * z := by
      rw [hk2]
      ring
    rw [e] at I3
    have h1 : k2 * (ε * R ^ q * z) * z ≤ k2 * (ε * R ^ q * z) * K :=
      mul_le_mul_of_nonneg_left hzK (mul_nonneg hk20 hu)
    have e2 : k2 * (ε * R ^ q * z) * K = k2 * K * (ε * R ^ q * z) := by ring
    rw [e2] at h1
    exact q1_up (I3.trans h1) (by linarith) hu
  · have e : 4 * S * (K * z * (K * z)) = k3 * z ^ 2 := by
      rw [hk3]
      ring
    rw [e] at I4
    exact q1_up I4 (by linarith) (sq_nonneg z)
  · have e : 4 * S * (K * (ε * R ^ q) * (K * z)) = k3 * (ε * R ^ q * z) := by
      rw [hk3]
      ring
    rw [e] at I5
    exact q1_up I5 (by linarith) hu

end HilbertExpansion

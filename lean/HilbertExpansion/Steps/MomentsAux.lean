-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

public import GasFollowsEuler.Steps.ErrSmallAux

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the gas near a reference: powers of `ε`, Gaussian bounds and Young's inequality
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Powers of `ε` -/

theorem one_le_R {b ε : ℝ} (hb : 0 ≤ b) (hε : ε ∈ Ioc (0 : ℝ) 1) : 1 ≤ ε ^ (-b) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2 (by linarith)

/-- `R = ε^{-b}` is as large as one likes for small `ε`. -/
theorem R_large {b : ℝ} (hb : 0 < b) (X : ℝ) : ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, X ≤ ε ^ (-b) := by
  have hX : 0 < |X| + 1 := by positivity
  refine ⟨min (1 / 2) ((|X| + 1) ^ (-(1 / b))), ⟨lt_min (by norm_num) (Real.rpow_pos_of_pos hX _), (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro ε hε
  have h1 : ((|X| + 1) ^ (-(1 / b))) ^ (-b) = |X| + 1 := by
    rw [← Real.rpow_mul hX.le]
    have : -(1 / b) * -b = 1 := by field_simp
    rw [this, Real.rpow_one]
  calc X ≤ |X| + 1 := by linarith [le_abs_self X]
    _ = ((|X| + 1) ^ (-(1 / b))) ^ (-b) := h1.symm
    _ ≤ ε ^ (-b) := Real.rpow_le_rpow_of_nonpos hε.1 (hε.2.trans (min_le_right _ _)) (by linarith)

/-- `ε^a` is as small as one likes for small `ε`, if `a > 0`. -/
theorem eps_small {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) : ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ε ^ a ≤ η := by
  obtain ⟨ε₀, h0, h⟩ := R_large ha η⁻¹
  refine ⟨ε₀, h0, fun ε hε => ?_⟩
  have h1 := h ε hε
  have h2 := Real.rpow_pos_of_pos hε.1 a
  rw [Real.rpow_neg hε.1.le] at h1
  exact (inv_le_inv₀ hη h2).mp h1

/-- `ε^N R^n ≤ ε^{N - b n}`. -/
theorem eps_R_pow {b ε : ℝ} (hε : 0 < ε) (N n : ℕ) : ε ^ N * (ε ^ (-b)) ^ n = ε ^ ((N : ℝ) - b * n) := by
  rw [← Real.rpow_natCast ε N, ← Real.rpow_natCast (ε ^ (-b)) n, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
  congr 1
  ring

/-! ### The cut-off of the velocity -/

theorem angCut_nonneg (R : ℝ) (v : Vec3) : 0 ≤ angCut R v := le_min (ang_pos v).le (Real.sqrt_nonneg _)

theorem angCut_le_ang (R : ℝ) (v : Vec3) : angCut R v ≤ ang v := min_le_left _ _

theorem angCut_le_R {R : ℝ} (hR : 1 ≤ R) (v : Vec3) : angCut R v ≤ 2 * R := by
  refine (min_le_right _ _).trans (Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩)
  nlinarith

theorem one_le_angCut (R : ℝ) (v : Vec3) : 1 ≤ angCut R v :=
  le_min (one_le_ang v) (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg R]))

/-- `(a + b)^q ≤ 2^q (a^q + b^q)`. -/
theorem add_pow_le_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) : (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ q ≤ (2 * b) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
      _ = 2 ^ q * b ^ q := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · calc (a + b) ^ q ≤ (2 * a) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
      _ = 2 ^ q * a ^ q := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma min_add_le {x a b s : ℝ} (hx : x ≤ a + b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) : min x s ≤ min a s + min b s := by
  rcases le_total a s with h1 | h1 <;> rcases le_total b s with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left _ _).trans hx
  · rw [min_eq_left h1, min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)

/-- The powers of the velocities after a collision. -/
theorem angCut_post (R : ℝ) (q : ℕ) (v w : Vec3) (σ : Sphere2) :
    angCut R (vPost v w σ.1) ^ q ≤ 2 ^ q * (angCut R v ^ q + angCut R w ^ q) ∧
      angCut R (wPost v w σ.1) ^ q ≤ 2 ^ q * (angCut R v ^ q + angCut R w ^ q) := by
  have hs := Real.sqrt_nonneg (1 + R ^ 2)
  constructor
  · refine le_trans (pow_le_pow_left₀ (angCut_nonneg _ _) ?_ q) (add_pow_le_two (angCut_nonneg _ _) (angCut_nonneg _ _) q)
    exact min_add_le (ErrAux.ang_vPost_le v w σ) (ang_pos v).le (ang_pos w).le hs
  · refine le_trans (pow_le_pow_left₀ (angCut_nonneg _ _) ?_ q) (add_pow_le_two (angCut_nonneg _ _) (angCut_nonneg _ _) q)
    exact min_add_le (ErrAux.ang_wPost_le v w σ) (ang_pos v).le (ang_pos w).le hs

/-! ### Gaussian bounds -/

/-- For a state in a box a power of `⟨v⟩` and a small exponential of `⟨v⟩²` times the Maxwellian are bounded by a Gaussian. -/
theorem gauss_bound {m B : ℝ} (hm : 0 < m) (n : ℕ) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∃ θ₂ > (0 : ℝ), ∃ A > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v,
      ang v ^ n * Real.exp (s₀ * ang v ^ 2) * S.gas v ≤ A * maxwellian 1 0 θ₂ v := by
  obtain ⟨B', hB'⟩ : ∃ B', B' = max 1 B := ⟨_, rfl⟩
  have hB1 : 1 ≤ B' := by rw [hB']; exact le_max_left _ _
  have hB0 : 0 < B' := by linarith
  obtain ⟨_, _, Cg, hCg, hbd⟩ := SFlow.box_gas_between hm hB1
  obtain ⟨Kn, hKn, hKb⟩ := maxwellian_weighted_bound n 1 (8 * B') 0 (Nat.cast_nonneg n) one_pos (by positivity)
  let N : ℝ → ℝ := fun θ => (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hN : ∀ θ, 0 < θ → 0 < N θ := fun θ hθ => by unfold N; positivity
  have hN8 := hN (8 * B') (by positivity)
  have hN4 := hN (4 * B') (by positivity)
  have hN2 := hN (2 * B') (by positivity)
  refine ⟨1 / (16 * B'), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩, 4 * B', by positivity,
    Cg * N (2 * B') * Real.exp (1 / (16 * B')) * (Kn / N (8 * B')) / N (4 * B'), by positivity, ?_⟩
  intro S hS v
  have hS' : S.InBox m B' := by rw [hB']; exact inBox_max hS
  have h1 := (hbd S hS' v).2
  have h2 : ang v ^ n * Real.exp (-(‖v‖ ^ 2 / (16 * B'))) ≤ Kn / N (8 * B') := by
    rw [le_div_iff₀ hN8]
    have h3 := hKb v
    rw [Real.rpow_natCast] at h3
    refine le_trans (le_of_eq ?_) h3
    unfold maxwellian
    rw [sub_zero, one_mul]
    have h4 : -‖v‖ ^ 2 / (2 * (8 * B')) = -(‖v‖ ^ 2 / (16 * B')) := by ring
    rw [h4]
    ring
  have h5 : Real.exp (1 / (16 * B') * ang v ^ 2) * maxwellian 1 0 (2 * B') v =
      N (2 * B') * Real.exp (1 / (16 * B')) * Real.exp (-(‖v‖ ^ 2 / (16 * B'))) * (maxwellian 1 0 (4 * B') v / N (4 * B')) := by
    have h6 : maxwellian 1 0 (4 * B') v = N (4 * B') * Real.exp (-(‖v‖ ^ 2 / (8 * B'))) := by
      unfold maxwellian
      rw [sub_zero, one_mul]
      congr 2
      ring
    have h7 : maxwellian 1 0 (2 * B') v = N (2 * B') * Real.exp (-(‖v‖ ^ 2 / (4 * B'))) := by
      unfold maxwellian
      rw [sub_zero, one_mul]
      congr 2
      ring
    rw [h6, h7, mul_div_cancel_left₀ _ hN4.ne', ang_sq]
    have h8 : Real.exp (1 / (16 * B') * (1 + ‖v‖ ^ 2)) * Real.exp (-(‖v‖ ^ 2 / (4 * B'))) =
        Real.exp (1 / (16 * B')) * Real.exp (-(‖v‖ ^ 2 / (16 * B'))) * Real.exp (-(‖v‖ ^ 2 / (8 * B'))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc Real.exp (1 / (16 * B') * (1 + ‖v‖ ^ 2)) * (N (2 * B') * Real.exp (-(‖v‖ ^ 2 / (4 * B'))))
        = N (2 * B') * (Real.exp (1 / (16 * B') * (1 + ‖v‖ ^ 2)) * Real.exp (-(‖v‖ ^ 2 / (4 * B')))) := by ring
      _ = _ := by rw [h8]; ring
  have hM : 0 < maxwellian 1 0 (4 * B') v := maxwellian_pos one_pos (by positivity) _ _
  calc ang v ^ n * Real.exp (1 / (16 * B') * ang v ^ 2) * S.gas v
      ≤ ang v ^ n * Real.exp (1 / (16 * B') * ang v ^ 2) * (Cg * maxwellian 1 0 (2 * B') v) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg (ang_pos v).le _) (Real.exp_pos _).le)
    _ = Cg * ang v ^ n * (Real.exp (1 / (16 * B') * ang v ^ 2) * maxwellian 1 0 (2 * B') v) := by ring
    _ = Cg * N (2 * B') * Real.exp (1 / (16 * B')) * (ang v ^ n * Real.exp (-(‖v‖ ^ 2 / (16 * B')))) * (maxwellian 1 0 (4 * B') v / N (4 * B')) := by
        rw [h5]; ring
    _ ≤ Cg * N (2 * B') * Real.exp (1 / (16 * B')) * (Kn / N (8 * B')) * (maxwellian 1 0 (4 * B') v / N (4 * B')) := by gcongr
    _ = _ := by ring

theorem gauss_int {θ : ℝ} (hθ : 0 < θ) : Integrable (maxwellian 1 0 θ) := by
  have h := velFin_int (velFin_gas (S := ⟨1, 0, θ⟩) one_pos hθ) (φ := fun _ => 1) measurable_const zero_le_one one_ang
  refine h.congr (Eventually.of_forall fun v => ?_)
  change 1 * maxwellian 1 ((0 : ℝ) • e1) θ v = _
  rw [one_mul, zero_smul]

theorem gauss_mass {θ : ℝ} (hθ : 0 < θ) : ∫ v, maxwellian 1 0 θ v = 1 := integral_maxwellian hθ _

theorem gas_nonneg {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (SFlow.inBox_ρ_pos hm hS) (SFlow.inBox_θ_pos hm hS) _ _

/-- Polynomial moments of the Maxwellians in a box. -/
theorem gauss_moment {m B : ℝ} (hm : 0 < m) (n : ℕ) :
    ∃ A > (0 : ℝ), ∀ S : State, S.InBox m B → Integrable (fun v => ang v ^ n * S.gas v) ∧ (∫ v, ang v ^ n * S.gas v) ≤ A := by
  obtain ⟨s₀, hs₀, θ₂, hθ₂, A, hA, h⟩ := gauss_bound (B := B) hm n
  refine ⟨A, hA, fun S hS => ?_⟩
  have h1 : ∀ v, ang v ^ n * S.gas v ≤ A * maxwellian 1 0 θ₂ v := by
    intro v
    refine le_trans ?_ (h S hS v)
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg (ang_pos v).le _) ?_) (gas_nonneg hm hS v).le
    exact Real.one_le_exp (mul_nonneg hs₀.1.le (sq_nonneg _))
  have h2 : Integrable fun v => ang v ^ n * S.gas v := by
    refine ((gauss_int hθ₂).const_mul A).mono' ((ec_ang_meas.pow_const n).mul (SFlow.gas_meas S)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le _) (gas_nonneg hm hS v).le)]
    exact h1 v
  refine ⟨h2, ?_⟩
  calc (∫ v, ang v ^ n * S.gas v) ≤ ∫ v, A * maxwellian 1 0 θ₂ v := integral_mono h2 ((gauss_int hθ₂).const_mul A) h1
    _ = A := by rw [integral_const_mul, gauss_mass hθ₂, mul_one]

/-! ### Young's inequality -/

/-- `s |a - b| ≤ h[a|b] + b (e^s - 1 - s)`. -/
theorem young_rel {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 ≤ s) :
    s * |a - b| ≤ relDensity a b + b * (Real.exp s - 1 - s) := by
  have key : ∀ t : ℝ, t * a ≤ relDensity a b + b * (Real.exp t - 1) := by
    intro t
    have h1 := relEntropy_integrand_nonneg ha (mul_pos hb (Real.exp_pos t))
    unfold relDensity
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0]; simp only [mul_zero, zero_div, Real.log_zero, sub_zero, zero_add]
      nlinarith [Real.exp_pos t]
    · have h2 : Real.log (a / (b * Real.exp t)) = Real.log (a / b) - t := by
        rw [← div_div, Real.log_div (div_pos h0 hb).ne' (Real.exp_pos t).ne', Real.log_exp]
      rw [h2] at h1
      nlinarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (by linarith)]
    have := key s
    nlinarith
  · rw [abs_of_nonpos (by linarith)]
    have h1 := key (-s)
    have h2 : Real.exp (-s) - 1 + s ≤ Real.exp s - 1 - s := by
      have h3 := Real.quadratic_le_exp_of_nonneg hs
      have h4 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h5 : 0 < 1 - s + s ^ 2 / 2 := by nlinarith [sq_nonneg (s - 1)]
      have h6 : 1 ≤ (1 - s + s ^ 2 / 2) * Real.exp s := by
        have h7 := mul_le_mul_of_nonneg_left h3 h5.le
        have h8 : (1 - s + s ^ 2 / 2) * (1 + s + s ^ 2 / 2) = 1 + (s ^ 2) ^ 2 / 4 := by ring
        nlinarith [sq_nonneg (s ^ 2)]
      have h9 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-s)).le
      rw [one_mul, mul_assoc, h4, mul_one] at h9
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hb.le
    nlinarith

/-- `e^s - 1 - s ≤ s² e^s` for `s ≥ 0`. -/
theorem exp_rem_le {s : ℝ} (hs : 0 ≤ s) : Real.exp s - 1 - s ≤ s ^ 2 * Real.exp s := by
  have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
  have h4 : Real.exp s - 1 ≤ s * Real.exp s := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have h6 := Real.add_one_le_exp s
  nlinarith

/-- `|e^x - 1 - x| ≤ 3 x²` for `|x| ≤ 1`. -/
theorem exp_rem_abs {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1 - x| ≤ 3 * x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  linarith [sq_nonneg x]

/-- From a linear bound with a free number to the bound with the square root. -/
theorem young_opt {w e C : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e) (h : ∀ s ∈ Icc (0 : ℝ) C⁻¹, s * w ≤ e + C * s ^ 2) :
    w ≤ 2 * C * (e + Real.sqrt e) := by
  have hC0 : 0 < C := by linarith
  have hCi : 0 < C⁻¹ := inv_pos.mpr hC0
  have hq := Real.sqrt_nonneg e
  rcases le_total 1 e with h1 | h1
  · have h2 := h C⁻¹ ⟨hCi.le, le_rfl⟩
    have h3 : C * (C⁻¹ * w) = w := by field_simp
    have h4 : C * (e + C * C⁻¹ ^ 2) = C * e + 1 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h2 hC0.le
    rw [h3, h4] at h5
    nlinarith [mul_nonneg hC0.le hq]
  rcases eq_or_lt_of_le he with h2 | h2
  · have h3 : w ≤ 0 := by
      by_contra hneg
      push Not at hneg
      have hs0 : 0 < min C⁻¹ (w / (2 * C)) := lt_min hCi (by positivity)
      have h4 := h _ ⟨hs0.le, min_le_left _ _⟩
      have h5 : C * min C⁻¹ (w / (2 * C)) ≤ w / 2 := by
        calc C * min C⁻¹ (w / (2 * C)) ≤ C * (w / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
          _ = w / 2 := by field_simp
      rw [← h2, zero_add] at h4
      nlinarith
    rw [← h2, Real.sqrt_zero]; simpa using h3
  · have hq0 : 0 < Real.sqrt e := Real.sqrt_pos.mpr h2
    have hq1 : Real.sqrt e ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact h1⟩
    have hqq := Real.sq_sqrt he
    have h4 := h (C⁻¹ * Real.sqrt e) ⟨by positivity, mul_le_of_le_one_right hCi.le hq1⟩
    obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt e := ⟨_, rfl⟩
    rw [← hu] at h4 hqq hq0 hq1 ⊢
    have h5 : C * (C⁻¹ * u * w) = u * w := by field_simp
    have h6 : C * (e + C * (C⁻¹ * u) ^ 2) = u * ((C + 1) * u) := by rw [← hqq]; field_simp
    have h7 := mul_le_mul_of_nonneg_left h4 hC0.le
    rw [h5, h6] at h7
    have h8 := le_of_mul_le_mul_left h7 hq0
    nlinarith [mul_nonneg hC0.le he]

end HilbertExpansion

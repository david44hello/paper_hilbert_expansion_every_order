-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocalExists

public import HilbertExpansion.Steps.LogMean

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.2: numbers, the situation at a point of `𝒢`, and the integrals of the second claim
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Only numbers -/

theorem lb_amgm {C D X Q u : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X) (hQ : 0 < Q) (h : X ≤ Q * u) :
    C * (Real.sqrt D * Real.sqrt X) ≤ 2 * C ^ 2 * Q * D + u / 8 := by
  obtain ⟨p, hp⟩ : ∃ p, p = Real.sqrt D := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt X := ⟨_, rfl⟩
  have hp2 : p ^ 2 = D := by rw [hp]; exact Real.sq_sqrt hD
  have hs2 : s ^ 2 = X := by rw [hs]; exact Real.sq_sqrt hX
  rw [← hp, ← hs, ← hp2]
  rw [← hs2] at h
  have h8 : 8 * Q * (C * (p * s)) ≤ 8 * Q * (2 * C ^ 2 * Q * p ^ 2 + u / 8) := by
    nlinarith only [sq_nonneg (4 * C * Q * p - s), h]
  exact le_of_mul_le_mul_left h8 (by positivity)

/-- The absorption for the first claim. -/
theorem lb_absorb_one {C M E e s y : ℝ} (hC : 1 ≤ C) (hy : 0 ≤ y) (hs : C * (e + y) ≤ 1 / 2) (hE : E ≤ M * s)
    (h : y ≤ C * s + C * ((e + y) * y) + C * E) : y ≤ 2 * C * (1 + M) * s := by
  have a := mul_le_mul_of_nonneg_right hs hy
  have b := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ C)
  linarith only [a, b, h]

/-- The absorption for the second claim. -/
theorem lb_absorb_two {C T R e j y t D n₁ : ℝ} (hC : 1 ≤ C) (hT : 0 ≤ T) (hR : 1 ≤ R) (he : 0 ≤ e) (hj : 0 ≤ j)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hD : 0 ≤ D) (hDt : D ≤ t) (hn0 : 0 ≤ n₁) (hn : n₁ ≤ T * R ^ 3 * j)
    (hs : 8 * (C * (e * ((1 + T) * R ^ 3))) ≤ 1)
    (h1 : j ≤ C * (Real.sqrt D * Real.sqrt (n₁ + R ^ 7 * (j + t))) + C * (e * (j + t + Real.sqrt y * Real.sqrt n₁)) +
      C * (R ^ 4 * t))
    (h2 : y ≤ C * (Real.sqrt D * Real.sqrt (y + R ^ 7 * (j + t))) + C * (e * (j + t + Real.sqrt y * Real.sqrt y)) +
      C * (R ^ 4 * t)) :
    j + y ≤ 13 * C ^ 2 * (1 + T) * (R ^ 7 * t) := by
  have hC0 : 0 < C := by linarith
  have hR0 : 0 < R := by linarith
  have hu : 0 ≤ j + t := add_nonneg hj ht
  have hv : 0 ≤ j + t + y := add_nonneg hu hy
  have r3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have r7 : 1 ≤ R ^ 7 := one_le_pow₀ hR
  have r37 : R ^ 3 ≤ R ^ 7 := pow_le_pow_right₀ hR (by norm_num)
  have r47 : R ^ 4 ≤ R ^ 7 := pow_le_pow_right₀ hR (by norm_num)
  have r70 : 0 ≤ R ^ 7 := by linarith
  have r30 : 0 ≤ R ^ 3 := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + T) * R ^ 7 := ⟨_, rfl⟩
  have hQ1 : R ^ 7 ≤ Q := by
    have := mul_nonneg hT r70
    rw [hQ]
    linarith only [this]
  have hQ0 : 1 ≤ Q := r7.trans hQ1
  have hQp : 0 < Q := by linarith
  have x1 : n₁ + R ^ 7 * (j + t) ≤ Q * (j + t) := by
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r37 hT) hj
    have b := mul_nonneg (mul_nonneg hT r70) ht
    rw [hQ]
    linarith only [a, b, hn]
  have x2 : y + R ^ 7 * (j + t) ≤ Q * (y + (j + t)) := by
    have a := mul_le_mul_of_nonneg_right hQ1 hu
    have b := mul_le_mul_of_nonneg_right hQ0 hy
    linarith only [a, b]
  have a1 := lb_amgm (C := C) hD (add_nonneg hn0 (mul_nonneg r70 hu)) hQp x1
  have a2 := lb_amgm (C := C) hD (add_nonneg hy (mul_nonneg r70 hu)) hQp x2
  have key : ∀ X : ℝ, X ≤ (1 + T) * R ^ 3 * (j + t + y) → C * (e * X) ≤ (j + t + y) / 8 := by
    intro X hX
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX he) hC0.le
    have b := mul_le_mul_of_nonneg_right hs hv
    linarith only [a, b]
  have p0 := mul_le_mul_of_nonneg_right r3 hv
  have p1 := mul_nonneg (mul_nonneg hT r30) hj
  have p2 := mul_nonneg (mul_nonneg hT r30) (add_nonneg ht hy)
  have e1 : C * (e * (j + t + Real.sqrt y * Real.sqrt n₁)) ≤ (j + t + y) / 8 := by
    refine key _ ?_
    have h' : Real.sqrt y * Real.sqrt n₁ ≤ (y + n₁) / 2 := by
      nlinarith only [sq_nonneg (Real.sqrt y - Real.sqrt n₁), Real.sq_sqrt hy, Real.sq_sqrt hn0]
    linarith only [h', hn, p0, p1, p2, hy]
  have e2 : C * (e * (j + t + Real.sqrt y * Real.sqrt y)) ≤ (j + t + y) / 8 := by
    refine key _ ?_
    rw [Real.mul_self_sqrt hy]
    linarith only [p0, p1, p2]
  have hCQ : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have d1 : 2 * C ^ 2 * Q * D ≤ 2 * C ^ 2 * Q * t := mul_le_mul_of_nonneg_left hDt (by positivity)
  have d2 : C * R ^ 4 * t ≤ C ^ 2 * Q * t := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (r47.trans hQ1) (by positivity) (by positivity)) ht
    nlinarith only [hC]
  have d3 : 1 * t ≤ C ^ 2 * Q * t := by
    refine mul_le_mul_of_nonneg_right ?_ ht
    nlinarith only [hCQ, hQ0]
  have fin : j + y ≤ 13 * (C ^ 2 * Q * t) := by
    linarith only [a1, a2, e1, e2, d1, d2, d3, h1, h2, hj, hy]
  calc j + y ≤ 13 * (C ^ 2 * Q * t) := fin
    _ = 13 * C ^ 2 * (1 + T) * (R ^ 7 * t) := by rw [hQ]; ring

theorem lb_sqrt_le_self {C : ℝ} (hC : 1 ≤ C) : Real.sqrt C ≤ C :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith only [hC]⟩

/-- The sum of the errors for the first claim. -/
theorem lb_sum_one {y z e s p K Ca Cs Cq Ct I₀ I₁ I₂ I₃ I₄ I₅ : ℝ} (hCa : 1 ≤ Ca) (hCs : 1 ≤ Cs) (hCq : 1 ≤ Cq)
    (hCt : 0 ≤ Ct) (hy : 0 ≤ y) (hz : 0 ≤ z) (hzt : z ≤ Ct) (he : 0 ≤ e) (he1 : e ≤ 1) (hp : 0 ≤ p) (hps : p ≤ s)
    (hK : K = Ca + 4 * Cq + 2 * (Cs * Cq) + 2 * (Cq * Ct))
    (h : |y + I₀| ≤ Ca * z) (hI : |I₀| ≤ p * Real.sqrt I₁ + Cs * I₂ + Cs * I₃ + I₄ + I₅)
    (i1 : I₁ ≤ Cq) (i2 : I₂ ≤ Cq * (e * (y + z))) (i3 : I₃ ≤ Cq * (e * (y + z))) (i4 : I₄ ≤ Cq * (y + z) ^ 2)
    (i5 : I₅ ≤ Cq * (e * (y + z))) : y ≤ K * s + K * ((e + y) * y) + K * z := by
  have hs : 0 ≤ s := hp.trans hps
  have hCs0 : 0 ≤ Cs := by linarith
  have hCq0 : 0 ≤ Cq := by linarith
  have c1 := mul_nonneg hCs0 hCq0
  have c2 := mul_nonneg hCq0 hCt
  have a0 := (abs_le.1 h).2
  have a1 := neg_abs_le I₀
  have q1 : p * Real.sqrt I₁ ≤ s * Cq :=
    mul_le_mul hps ((Real.sqrt_le_sqrt i1).trans (lb_sqrt_le_self hCq)) (Real.sqrt_nonneg _) hs
  have q0 : e * (y + z) ≤ e * y + z := by
    have := mul_le_mul_of_nonneg_right he1 hz
    linarith only [this]
  have q2 := mul_le_mul_of_nonneg_left i2 hCs0
  have q3 := mul_le_mul_of_nonneg_left i3 hCs0
  have q4 := mul_le_mul_of_nonneg_left q0 c1
  have q5 := mul_le_mul_of_nonneg_left q0 hCq0
  have q6 : (y + z) ^ 2 ≤ 2 * (y * y) + 2 * (Ct * z) := by
    have := mul_le_mul_of_nonneg_right hzt hz
    nlinarith only [this, sq_nonneg (y - z)]
  have q7 := mul_le_mul_of_nonneg_left q6 hCq0
  have k1 := mul_le_mul_of_nonneg_right (by linarith : Cq ≤ K) hs
  have k2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (Cs * Cq) + Cq ≤ K) (mul_nonneg he hy)
  have k3 := mul_le_mul_of_nonneg_right (by linarith : 2 * Cq ≤ K) (mul_nonneg hy hy)
  have k4 := mul_le_mul_of_nonneg_right (by linarith : Ca + 2 * (Cs * Cq) + 2 * (Cq * Ct) + Cq ≤ K) hz
  linarith only [a0, a1, hI, q1, q2, q3, q4, q5, q7, i4, i5, k1, k2, k3, k4]

/-- The sum of the errors for the second claim. -/
theorem lb_sum_two {x r t p Z E K Ca Cs Cq I₀ I₁ I₂ I₃ I₄ I₅ : ℝ} (hCs : 1 ≤ Cs) (hCq : 1 ≤ Cq)
    (hCa : 1 ≤ Ca) (ht : 0 ≤ t) (htr : t ≤ r) (hp : 0 ≤ p) (hE : 0 ≤ E) (hK : K = Ca + Cq + Cs * Cq)
    (h : |x + I₀| ≤ Ca * r) (hI : |I₀| ≤ p * Real.sqrt I₁ + Cs * I₂ + Cs * I₃ + I₄ + I₅)
    (i1 : I₁ ≤ Cq * Z) (i2 : I₂ ≤ Cq * E) (i3 : I₃ ≤ Cq * t) (i4 : I₄ ≤ Cq * t) (i5 : I₅ ≤ Cq * E) :
    |x| ≤ K * (p * Real.sqrt Z) + K * E + K * r := by
  have hCs0 : 0 ≤ Cs := by linarith
  have hCq0 : 0 ≤ Cq := by linarith
  have c1 := mul_nonneg hCs0 hCq0
  have hx : |x| ≤ |x + I₀| + |I₀| := by
    have a := neg_abs_le (x + I₀)
    have b := le_abs_self (x + I₀)
    have c := neg_abs_le I₀
    have d := le_abs_self I₀
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have s1 : Real.sqrt I₁ ≤ Cq * Real.sqrt Z := by
    calc Real.sqrt I₁ ≤ Real.sqrt (Cq * Z) := Real.sqrt_le_sqrt i1
      _ = Real.sqrt Cq * Real.sqrt Z := Real.sqrt_mul hCq0 Z
      _ ≤ Cq * Real.sqrt Z := mul_le_mul_of_nonneg_right (lb_sqrt_le_self hCq) (Real.sqrt_nonneg _)
  have q1 := mul_le_mul_of_nonneg_left s1 hp
  have q2 := mul_le_mul_of_nonneg_left i2 hCs0
  have q3 := mul_le_mul_of_nonneg_left i3 hCs0
  have q4 := mul_le_mul_of_nonneg_left htr c1
  have q5 := mul_le_mul_of_nonneg_left htr hCq0
  have k1 := mul_le_mul_of_nonneg_right (by linarith : Cq ≤ K) (mul_nonneg hp (Real.sqrt_nonneg Z))
  have k2 := mul_le_mul_of_nonneg_right (by linarith : Cq + Cs * Cq ≤ K) hE
  rw [hK] at k1 k2 ⊢
  linarith only [hx, h, hI, q1, q2, q3, q4, q5, i4, i5, k1, k2, mul_nonneg hCq0 ht]

/-- The entropy density where `x ≥ 2 y`. -/
theorem lb_point {w x y lx ly L c k : ℝ} (hw : 1 ≤ w) (hy : 0 < y) (hV : 2 * y ≤ x) (hl : -ly ≤ L * w ^ 2) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hk : w * (x * lx) ≤ k + w * (x * c)) :
    w * (x * (lx - ly) - x + y) ≤ k + (2 * c + 2 * L) * (w ^ 4 * (x - y)) := by
  have hw0 : 0 ≤ w := by linarith
  have hx : 0 ≤ x := by linarith
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hx) hw0
  have w4 : 0 ≤ w ^ 4 := pow_nonneg hw0 4
  have a1 : w * x ≤ w ^ 4 * (2 * (x - y)) := mul_le_mul (le_self_pow₀ hw (by norm_num)) (by linarith) hx w4
  have a3 : w ^ 3 * x ≤ w ^ 4 * (2 * (x - y)) := mul_le_mul (pow_le_pow_right₀ hw (by norm_num)) (by linarith) hx w4
  have b1 := mul_le_mul_of_nonneg_left a1 hc
  have b3 := mul_le_mul_of_nonneg_left a3 hL
  have b4 := mul_nonneg hw0 (by linarith : 0 ≤ x - y)
  linarith only [h1, hk, b1, b3, b4]

theorem lb_near_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hV : ¬ 2 * y ≤ x) : (x - y) ^ 2 / y ≤ y := by
  have hV' := not_le.1 hV
  rw [div_le_iff₀ hy]
  nlinarith only [mul_nonneg hx (by linarith : 0 ≤ 2 * y - x)]

theorem lb_alg {x w F : ℝ} (hw : w ≠ 0) (hF : F ≠ 0) : F / w * (w * (x / F)) ^ 2 = w * (x ^ 2 / F) := by
  have h : F / w * (w * (x / F)) ^ 2 = (F * F⁻¹) * (w * w⁻¹) * (w * (x ^ 2 / F)) := by ring
  rw [h, mul_inv_cancel₀ hF, mul_inv_cancel₀ hw]
  ring

/-! ### The bracket and the entropy density -/

theorem lb_one_le_ang (v : Vec3) : 1 ≤ ang v := (one_le_angCut 1 v).trans (angCut_le_ang 1 v)

theorem lb_ang_nonneg (v : Vec3) : 0 ≤ ang v := zero_le_one.trans (lb_one_le_ang v)

theorem lb_ang_eq (v : Vec3) : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  first
    | rfl
    | simp [ang]

theorem lb_ang_meas : Measurable (ang : Vec3 → ℝ) := by
  have h : (ang : Vec3 → ℝ) = fun v => Real.sqrt (1 + ‖v‖ ^ 2) := funext lb_ang_eq
  rw [h]
  exact (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).measurable

theorem lb_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  rw [lb_ang_eq]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [norm_nonneg v]⟩

theorem lb_norm_le (v : Vec3) : ‖v‖ ≤ ang v := by
  rw [lb_ang_eq]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem lb_rel {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    relDensity x y = x * (Real.log x - Real.log y) - x + y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp [relDensity]
  · first
      | (unfold relDensity; rw [Real.log_div h.ne' hy.ne'] <;> ring)
      | (unfold relDensity; ring)
      | (simp [relDensity, h.ne', hy.ne', Real.log_div]; ring)

theorem lb_rel_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : relDensity x y ≤ (x - y) ^ 2 / y := by
  have key : x * (Real.log x - Real.log y) ≤ x * (x / y - 1) := by
    rcases hx.eq_or_lt with h | h
    · rw [← h]
      simp
    · refine mul_le_mul_of_nonneg_left ?_ hx
      rw [← Real.log_div h.ne' hy.ne']
      exact Real.log_le_sub_one_of_pos (div_pos h hy)
  have e : (x - y) ^ 2 / y = x * (x / y - 1) + x - 2 * x * (y / y) + y * (y / y) := by ring
  rw [div_self hy.ne'] at e
  rw [lb_rel hx hy, e]
  linarith only [key]

theorem lb_rel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ relDensity x y := by
  have h := young_rel (s := 0) hx hy le_rfl
  simpa using h

/-! ### The situation at one point -/

/-- A velocity distribution with a finite norm is measurable, not negative and integrable. -/
theorem lb_velfin {g : Vec3 → ℝ} (hg : VelFin g) : Measurable g ∧ (∀ v, 0 ≤ g v) ∧ Integrable g :=
  ⟨hg.meas, hg.nonneg, hg.integrable⟩

theorem lb_tt_nonneg {P : Loc} {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) (g : Vec3 → ℝ) : 0 ≤ P.tt ε N g := by
  unfold Loc.tt
  exact add_nonneg ENNReal.toReal_nonneg (pow_nonneg hε N)

/-- All that the proof uses of a point of `𝒢`, with one constant `Ct`. Here `t` is the number `𝗍`. -/
structure LbCtx (Ct : ℝ) (q n : ℕ) (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) : Prop where
  two_le : 2 ≤ Ct
  eps_pos : 0 < ε
  one_le_R : 1 ≤ R
  eps_R : ε * R ^ (q + 8) ≤ 1
  fin : VelFin g
  center : ‖bulkCenter g‖ ≤ Ct
  rad_lo : Ct⁻¹ ≤ bulkRadius g
  rad_hi : bulkRadius g ≤ Ct
  psi_meas : Measurable P.ψ
  psi_one : ∀ v, |P.ψ v| ≤ 1
  psi_ang : ∀ v, |P.ψ v| ≤ Ct * ε * angCut R v ^ q
  psi_far : ∀ v, 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖ → P.ψ v = 0
  diff_half : ∀ (v w : Vec3) (σ : Sphere2), |collDiff P.ψ v w σ.1| ≤ 1 / 2
  diff_le : ∀ (v w : Vec3) (σ : Sphere2), |collDiff P.ψ v w σ.1| ≤ Ct * ε * R ^ q
  prod_fin : prodψ P.ψ g ≠ ⊤
  prod_le : (prodψ P.ψ g).toReal ≤ t
  t_lo : (R ^ n)⁻¹ ≤ t
  t_hi : t ≤ Ct * (R ^ (4 * q + 40))⁻¹
  tail : (∫⁻ v in {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖}, ENNReal.ofReal (ang v * g v)) ≤
    ENNReal.ofReal (Ct * t)
  large : (∫⁻ v in {v : Vec3 | Ct ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal (Ct * t)

/-- The parameters of `M_b` lie in a box. -/
structure LbPar (Cb a : ℝ) (V : Vec3) (ϑ : ℝ) : Prop where
  a_lo : Cb⁻¹ ≤ a
  a_hi : a ≤ Cb
  V_le : ‖V‖ ≤ Cb
  t_lo : Cb⁻¹ ≤ ϑ
  t_hi : ϑ ≤ Cb

theorem lb_context (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ N ≥ 1,
      ∃ Ct : ℝ, ∃ n : ℕ, ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε →
        ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g → LbCtx Ct q n ε (ε ^ (-b)) (P.tt ε N g) P g := by
  obtain ⟨κ₁, hκ₁, δ₁, hδ₁, h1⟩ := tt_small (m := m) (B := B) hm K q
  obtain ⟨κ₂, hκ₂, δ₂, hδ₂, A₁, hA₁, A₂, b₂, hb₂, h2⟩ := lemma_3_1 (m := m) (B := B) H hm K q
  obtain ⟨κ₃, hκ₃, δ₃, hδ₃, Kn, hKn, h3⟩ := loc_near (m := m) (B := B) hm
  obtain ⟨C₃, hC₃, h5⟩ := collDiff_le K q
  refine ⟨min κ₁ (min κ₂ κ₃), ⟨lt_min hκ₁.1 (lt_min hκ₂.1 hκ₃.1), (min_le_left _ _).trans_lt hκ₁.2⟩,
    min δ₁ (min δ₂ δ₃), ⟨lt_min hδ₁.1 (lt_min hδ₂.1 hδ₃.1), (min_le_left _ _).trans_lt hδ₁.2⟩, max A₂ (4 * q + 40), fun A hA => ?_⟩
  obtain ⟨b₁, hb₁, h1⟩ := h1 A
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨min (min b₁ b₂) (1 / (2 * ((q : ℝ) + 8))), lt_min (lt_min hb₁ hb₂) (by positivity), fun b hb N hN => ?_⟩
  have hb0 : 0 < b := hb.1
  have hbq8 : b * ((q : ℝ) + 8) ≤ 1 / 2 := by
    have h := hb.2.trans (min_le_right _ _)
    have h' := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (q : ℝ) + 8)
    have e : 1 / (2 * ((q : ℝ) + 8)) * ((q : ℝ) + 8) = 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    linarith
  have hbq : b * q ≤ 1 / 2 := by linarith only [hbq8, hb0]
  have hKn0 : 0 < Kn := by linarith
  obtain ⟨C₁, hC₁, ε₁, hε₁, h1⟩ := h1 b ⟨hb0, hb.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨C₂, hC₂, ε₂, hε₂, h2⟩ := h2 b ⟨hb0, hb.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ N (1 / 2 * Kn⁻¹) (by positivity)
  obtain ⟨ε₃, hε₃, h3⟩ := h3 K q b hb0 hbq
  obtain ⟨ε₄, hε₄, h4⟩ := psi_small K q hb0 hbq (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨n, hn⟩ := exists_nat_ge ((N : ℝ) / b)
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ, Ct = 2 + A₁ + C₁ + C₂ + C₃ + Kn + |K| := ⟨_, rfl⟩
  have hK0 := abs_nonneg K
  have hK1 := le_abs_self K
  refine ⟨Ct, n, min (min ε₁ ε₂) (min ε₃ ε₄), ⟨lt_min (lt_min hε₁.1 hε₂.1) (lt_min hε₃.1 hε₄.1),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε δ hδ P hP g hg
  have hε0 : 0 < ε := hε.1
  have e1 : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hε0, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have e2 : ε ∈ Ioc (0 : ℝ) ε₂ := ⟨hε0, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have e3 : ε ∈ Ioc (0 : ℝ) ε₃ := ⟨hε0, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have e4 : ε ∈ Ioc (0 : ℝ) ε₄ := ⟨hε0, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have e0 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε0, e1.2.trans hε₁.2.le⟩
  have d1 : δ ∈ Ioc (0 : ℝ) δ₁ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have d2 : δ ∈ Ioc (0 : ℝ) δ₂ := ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have d3 : δ ∈ Ioc (0 : ℝ) δ₃ := ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hR : 1 ≤ ε ^ (-b) := one_le_R hb0.le e0
  have hR0 : 0 < ε ^ (-b) := by linarith
  have hA2 : A₂ ≤ A := (le_max_left _ _).trans hA
  have hA4 : 4 * q + 40 ≤ A := (le_max_right _ _).trans hA
  have n1 : P.Near κ₁ A (ε ^ (-b)) g := ⟨hg.fin, hg.near.trans_le (min_le_left _ _), hg.small⟩
  have n2 : P.Near κ₂ A₂ (ε ^ (-b)) g := ⟨hg.fin, hg.near.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hg.small.trans (ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hR0 _) (pow_le_pow_right₀ hR hA2)))⟩
  obtain ⟨f1, f2⟩ := h1 ε e1 δ d1 P hP g n1
  obtain ⟨g1, g2⟩ := h2 ε e2 δ d2 P hP g n2
  obtain ⟨-, ⟨r1, r2⟩, c1, far⟩ := h3 ε e3 δ d3 P hP g hg.fin (hg.near.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨p1, p2⟩ := h4 ε e4 m B δ P hP
  have hψ1 : ∀ v, |P.ψ v| ≤ 1 := fun v => (p1 v).trans (by norm_num)
  obtain ⟨-, gpos, -, -⟩ := loc_gas_facts hm hP.box hP.meas hψ1
  have gnn : ∀ v, 0 ≤ g v := (lb_velfin hg.fin).2.1
  have ht0 : 0 ≤ P.tt ε N g := lb_tt_nonneg hε0.le N g
  have hεR : ε * (ε ^ (-b)) ^ (q + 8) ≤ 1 := by
    have h := eps_R_pow (b := b) hε0 1 (q + 8)
    rw [pow_one] at h
    rw [h]
    refine Real.rpow_le_one hε0.le e0.2 ?_
    push_cast
    linarith
  have hlow : ((ε ^ (-b)) ^ n)⁻¹ ≤ ε ^ N := by
    have h := eps_R_pow (b := b) hε0 N n
    have h' : 1 ≤ ε ^ N * (ε ^ (-b)) ^ n := by
      rw [h]
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 e0.2 ?_
      have := (div_le_iff₀ hb0).1 hn
      linarith
    have hp : 0 < (ε ^ (-b)) ^ n := pow_pos hR0 n
    calc ((ε ^ (-b)) ^ n)⁻¹ = 1 * ((ε ^ (-b)) ^ n)⁻¹ := (one_mul _).symm
      _ ≤ ε ^ N * (ε ^ (-b)) ^ n * ((ε ^ (-b)) ^ n)⁻¹ := mul_le_mul_of_nonneg_right h' (inv_nonneg.2 hp.le)
      _ = ε ^ N := mul_inv_cancel_right₀ hp.ne' _
  have htlow : ε ^ N ≤ P.tt ε N g := by
    unfold Loc.tt
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hprod : (prodψ P.ψ g).toReal ≤ P.tt ε N g := by
    unfold Loc.tt
    exact le_add_of_nonneg_right (pow_nonneg hε0.le N)
  have hthi : P.tt ε N g ≤ Ct * ((ε ^ (-b)) ^ (4 * q + 40))⁻¹ :=
    (f2 N hN).trans (mul_le_mul (by linarith) (inv_anti₀ (pow_pos hR0 _) (pow_le_pow_right₀ hR hA4))
      (inv_nonneg.2 (pow_pos hR0 _).le) (by linarith))
  have hC2t : ENNReal.ofReal (C₂ * P.tt ε N g) ≤ ENNReal.ofReal (Ct * P.tt ε N g) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) ht0)
  have htail : (∫⁻ v in {v : Vec3 | 1 / 2 * ε ^ (-b) * bulkRadius g ≤ ‖v - bulkCenter g‖}, ENNReal.ofReal (ang v * g v)) ≤
      ENNReal.ofReal (Ct * P.tt ε N g) := by
    have s1 : {v : Vec3 | 1 / 2 * ε ^ (-b) * bulkRadius g ≤ ‖v - bulkCenter g‖} ⊆
        {v : Vec3 | 1 / 2 * Kn⁻¹ * ε ^ (-b) ≤ ‖v - bulkCenter g‖} := by
      intro v hv
      have hv' : 1 / 2 * ε ^ (-b) * bulkRadius g ≤ ‖v - bulkCenter g‖ := hv
      have h := mul_le_mul_of_nonneg_left r1 (by linarith : 0 ≤ 1 / 2 * ε ^ (-b))
      show 1 / 2 * Kn⁻¹ * ε ^ (-b) ≤ ‖v - bulkCenter g‖
      linarith only [h, hv']
    have s2 : ∀ v, ENNReal.ofReal (ang v * g v) ≤ ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v + P.gas v)) := by
      intro v
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (lb_ang_nonneg v))
      have h := mul_nonneg (abs_nonneg (Real.log (g v))) (gnn v)
      have h' := gpos v
      linarith only [h, h']
    exact (lintegral_mono_set s1).trans ((lintegral_mono s2).trans (g1.trans hC2t))
  have hlarge : (∫⁻ v in {v : Vec3 | Ct ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤
      ENNReal.ofReal (Ct * P.tt ε N g) := by
    have s1 : {v : Vec3 | Ct ≤ g v} ⊆ {v : Vec3 | A₁ ≤ g v} := by
      intro v hv
      have hv' : Ct ≤ g v := hv
      show A₁ ≤ g v
      linarith
    exact (lintegral_mono_set s1).trans (g2.trans hC2t)
  exact
    { two_le := by linarith
      eps_pos := hε0
      one_le_R := hR
      eps_R := hεR
      fin := hg.fin
      center := c1.trans (by linarith)
      rad_lo := (inv_anti₀ hKn0 (by linarith)).trans r1
      rad_hi := r2.trans (by linarith)
      psi_meas := hP.meas
      psi_one := hψ1
      psi_ang := fun v => (hP.bound v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε0.le)
        (pow_nonneg (angCut_nonneg _ _) _))
      psi_far := far
      diff_half := p2
      diff_le := fun v w σ => ((h5 ε e0 b hb0 m B δ P hP v w σ).2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε0.le) (pow_nonneg hR0.le _))
      prod_fin := f1
      prod_le := hprod
      t_lo := hlow.trans htlow
      t_hi := hthi
      tail := htail
      large := hlarge }

theorem lb_t_nonneg {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) : 0 ≤ t := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hc.one_le_R
  exact (inv_nonneg.2 (pow_nonneg hR0.le n)).trans hc.t_lo

theorem lb_pow_t {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {k : ℕ}
    (hk : k ≤ 4 * q + 40) : R ^ k * t ≤ Ct := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hc.one_le_R
  have hp : 0 < R ^ (4 * q + 40) := pow_pos hR0 _
  calc R ^ k * t ≤ R ^ (4 * q + 40) * (Ct * (R ^ (4 * q + 40))⁻¹) :=
        mul_le_mul (pow_le_pow_right₀ hc.one_le_R hk) hc.t_hi (lb_t_nonneg hc) hp.le
    _ = Ct := by rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]

theorem lb_eps_pow {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {k : ℕ}
    (hk : k ≤ q + 7) : ε * R ^ k * R ≤ 1 := by
  calc ε * R ^ k * R = ε * R ^ (k + 1) := by rw [pow_succ]; ring
    _ ≤ ε * R ^ (q + 8) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.one_le_R (by omega)) hc.eps_pos.le
    _ ≤ 1 := hc.eps_R

theorem lb_ball_meas (R : ℝ) (g : Vec3 → ℝ) : MeasurableSet (ballB R g) := by
  unfold ballB
  exact measurableSet_closedBall

theorem lb_ang_ball {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {v : Vec3}
    (hv : v ∈ ballB R g) : ang v ≤ 3 * Ct * R := by
  have h1 : ‖v - bulkCenter g‖ ≤ R * bulkRadius g := by
    unfold ballB at hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    exact hv
  have h2 := norm_sub_norm_le v (bulkCenter g)
  have hR := hc.one_le_R
  have hCt := hc.two_le
  have h3 := mul_le_mul_of_nonneg_left hc.rad_hi (by linarith : 0 ≤ R)
  have h4 := mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ Ct)
  linarith only [h1, h2, h3, h4, hCt, hc.center, lb_ang_le v]

/-! ### The Maxwellian -/

theorem lb_max_eq (a : ℝ) (U : Vec3) (θ : ℝ) (v : Vec3) :
    maxwellian a U θ v = a * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖v - U‖ ^ 2) / (2 * θ)) := by
  first
    | rfl
    | (unfold maxwellian; ring_nf)

theorem lb_max {Cb : ℝ} (hCb : 1 ≤ Cb) :
    ∃ L ≥ (1 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), LbPar Cb a V ϑ → Measurable (maxwellian a V ϑ) ∧
      ∀ v, 0 < maxwellian a V ϑ v ∧ maxwellian a V ϑ v ≤ L ∧ -Real.log (maxwellian a V ϑ v) ≤ L * ang v ^ 2 := by
  have hC0 : 0 < Cb := by linarith
  have hπ := Real.pi_pos
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℝ, k = (2 * Real.pi * Cb) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k : ℝ, k = (2 * Real.pi * Cb⁻¹) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have h0 : 0 < k₀ := by rw [hk₀]; exact Real.rpow_pos_of_pos (by positivity) _
  have h1 : 0 < k₁ := by rw [hk₁]; exact Real.rpow_pos_of_pos (by positivity) _
  have l0 := abs_nonneg (Real.log (Cb⁻¹ * k₀))
  have l1 := mul_pos hC0 h1
  have l2 := pow_pos hC0 3
  refine ⟨1 + Cb * k₁ + |Real.log (Cb⁻¹ * k₀)| + 2 * Cb ^ 3, by linarith, fun a V ϑ hp => ?_⟩
  have ha : 0 < a := lt_of_lt_of_le (inv_pos.2 hC0) hp.a_lo
  have hϑ : 0 < ϑ := lt_of_lt_of_le (inv_pos.2 hC0) hp.t_lo
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (2 * Real.pi * ϑ) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  have kpos : 0 < k := by rw [hk]; exact Real.rpow_pos_of_pos (by positivity) _
  have k0 : k₀ ≤ k := by
    rw [hk₀, hk]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left hp.t_hi (by positivity)) (by norm_num)
  have k1 : k ≤ k₁ := by
    rw [hk₁, hk]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left hp.t_lo (by positivity)) (by norm_num)
  have heq : ∀ v, maxwellian a V ϑ v = a * k * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) := fun v => by rw [lb_max_eq, hk]
  refine ⟨?_, fun v => ?_⟩
  · have hfun : maxwellian a V ϑ = fun v => a * k * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) := funext heq
    rw [hfun]
    exact Continuous.measurable (by fun_prop)
  rw [heq v]
  have hak : 0 < a * k := mul_pos ha kpos
  have E0 := Real.exp_pos (-(‖v - V‖ ^ 2) / (2 * ϑ))
  have a1 := lb_one_le_ang v
  have a2 : 1 ≤ ang v ^ 2 := one_le_pow₀ a1
  refine ⟨mul_pos hak E0, ?_, ?_⟩
  · have E1 : Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
    have u1 := mul_le_mul_of_nonneg_left E1 hak.le
    have u2 := mul_le_mul hp.a_hi k1 kpos.le hC0.le
    linarith
  · rw [Real.log_mul hak.ne' E0.ne', Real.log_exp, neg_div]
    have w1 : Real.log (Cb⁻¹ * k₀) ≤ Real.log (a * k) :=
      Real.log_le_log (mul_pos (inv_pos.2 hC0) h0) (mul_le_mul hp.a_lo k0 h0.le ha.le)
    have w2 := neg_abs_le (Real.log (Cb⁻¹ * k₀))
    have n1 : ‖v - V‖ ≤ 2 * Cb * ang v := by
      have b1 := norm_sub_le v V
      have b2 := lb_norm_le v
      have b3 := mul_le_mul_of_nonneg_left a1 hC0.le
      have b4 := mul_le_mul_of_nonneg_right hCb (lb_ang_nonneg v)
      linarith only [b1, b2, b3, b4, hp.V_le]
    have n2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    have c1 : 1 ≤ Cb * ϑ := by
      have h := mul_le_mul_of_nonneg_left hp.t_lo hC0.le
      rwa [mul_inv_cancel₀ hC0.ne'] at h
    have n3 : ‖v - V‖ ^ 2 / (2 * ϑ) ≤ 2 * Cb ^ 3 * ang v ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 4 * Cb ^ 2 * ang v ^ 2)
      linarith only [n2, h]
    have t1 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 1 + Cb * k₁ + |Real.log (Cb⁻¹ * k₀)|)
    linarith only [t1, n3, w1, w2, l1]

theorem lb_locGas {Cb : ℝ} (hCb : 1 ≤ Cb) :
    ∃ L ≥ (1 : ℝ), ∀ (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ), Measurable P.ψ → (∀ v, |P.ψ v| ≤ 1) → LbPar Cb a V ϑ →
      Measurable (P.locGas a V ϑ) ∧ ∀ v, 0 < P.locGas a V ϑ v ∧ P.locGas a V ϑ v ≤ L ∧
        -Real.log (P.locGas a V ϑ v) ≤ L * ang v ^ 2 := by
  obtain ⟨L, hL, h⟩ := lb_max hCb
  have hE := Real.exp_pos 1
  have hLE := mul_pos (by linarith : 0 < L) hE
  refine ⟨L * Real.exp 1 + L + 1, by linarith, fun P a V ϑ hψ hψ1 hp => ?_⟩
  obtain ⟨hM, hv⟩ := h a V ϑ hp
  have hfun : P.locGas a V ϑ = fun v => maxwellian a V ϑ v * Real.exp (P.ψ v) := rfl
  refine ⟨by rw [hfun]; exact hM.mul (Real.measurable_exp.comp hψ), fun v => ?_⟩
  obtain ⟨m1, m2, m3⟩ := hv v
  have e1 := Real.exp_pos (P.ψ v)
  have e2 : Real.exp (P.ψ v) ≤ Real.exp 1 := Real.exp_le_exp.2 (abs_le.1 (hψ1 v)).2
  have e3 := (abs_le.1 (hψ1 v)).1
  have a2 : 1 ≤ ang v ^ 2 := one_le_pow₀ (lb_one_le_ang v)
  have hval : P.locGas a V ϑ v = maxwellian a V ϑ v * Real.exp (P.ψ v) := rfl
  rw [hval]
  refine ⟨mul_pos m1 e1, ?_, ?_⟩
  · have u := mul_le_mul m2 e2 e1.le (by linarith : 0 ≤ L)
    linarith
  · rw [Real.log_mul m1.ne' e1.ne', Real.log_exp]
    have t1 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ L * Real.exp 1 + 1)
    linarith only [t1, m3, e3, hLE]

/-! ### The integrals of the second claim -/

noncomputable def lbJi (g F : Vec3 → ℝ) (v : Vec3) : ℝ := if 2 * F v ≤ g v then ang v ^ 4 * (g v - F v) else 0

noncomputable def lbYi (g F : Vec3 → ℝ) (v : Vec3) : ℝ := if 2 * F v ≤ g v then 0 else ang v * ((g v - F v) ^ 2 / F v)

/-- `𝗃`, the integral over the set `𝖵` with `g ≥ 2 F`. -/
noncomputable def lbJ (μ : Measure Vec3) (g F : Vec3 → ℝ) : ℝ := ∫ v, lbJi g F v ∂μ

/-- `𝗒`, the integral over the complement of `𝖵`. -/
noncomputable def lbY (μ : Measure Vec3) (g F : Vec3 → ℝ) : ℝ := ∫ v, lbYi g F v ∂μ

/-- `‖χ‖_*²`, with `⟨v⟩` in place of the collision frequency. -/
noncomputable def lbN (μ : Measure Vec3) (F χ : Vec3 → ℝ) : ℝ := ∫ v, F v / ang v * χ v ^ 2 ∂μ

noncomputable def lbX1 (g F : Vec3 → ℝ) (v : Vec3) : ℝ := if 2 * F v ≤ g v then ang v ^ 4 else 0

noncomputable def lbX2 (g F : Vec3 → ℝ) (v : Vec3) : ℝ := if 2 * F v ≤ g v then 0 else ang v * ((g v - F v) / F v)

noncomputable def lbKi (A : ℝ) (g : Vec3 → ℝ) (v : Vec3) : ℝ := if A ≤ g v then ang v * (g v * Real.log (g v)) else 0

theorem lb_set_meas {g F : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) : MeasurableSet {v | 2 * F v ≤ g v} :=
  measurableSet_le (hF.const_mul 2) hg

theorem lbJi_meas {g F : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) : Measurable (lbJi g F) := by
  have h : lbJi g F = fun v => if 2 * F v ≤ g v then ang v ^ 4 * (g v - F v) else 0 := rfl
  rw [h]
  exact Measurable.ite (lb_set_meas hg hF) ((lb_ang_meas.pow_const 4).mul (hg.sub hF)) measurable_const

theorem lbYi_meas {g F : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) : Measurable (lbYi g F) := by
  have h : lbYi g F = fun v => if 2 * F v ≤ g v then 0 else ang v * ((g v - F v) ^ 2 / F v) := rfl
  rw [h]
  exact Measurable.ite (lb_set_meas hg hF) measurable_const (lb_ang_meas.mul (((hg.sub hF).pow_const 2).div hF))

theorem lbX1_meas {g F : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) : Measurable (lbX1 g F) := by
  have h : lbX1 g F = fun v => if 2 * F v ≤ g v then ang v ^ 4 else 0 := rfl
  rw [h]
  exact Measurable.ite (lb_set_meas hg hF) (lb_ang_meas.pow_const 4) measurable_const

theorem lbX2_meas {g F : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) : Measurable (lbX2 g F) := by
  have h : lbX2 g F = fun v => if 2 * F v ≤ g v then 0 else ang v * ((g v - F v) / F v) := rfl
  rw [h]
  exact Measurable.ite (lb_set_meas hg hF) measurable_const (lb_ang_meas.mul ((hg.sub hF).div hF))

theorem lbKi_meas {g : Vec3 → ℝ} (hg : Measurable g) (A : ℝ) : Measurable (lbKi A g) := by
  have h : lbKi A g = fun v => if A ≤ g v then ang v * (g v * Real.log (g v)) else 0 := rfl
  rw [h]
  exact Measurable.ite (measurableSet_le measurable_const hg)
    (lb_ang_meas.mul (hg.mul (Real.measurable_log.comp hg))) measurable_const

theorem lbJi_nonneg {g F : Vec3 → ℝ} (hF : ∀ v, 0 < F v) (v : Vec3) : 0 ≤ lbJi g F v := by
  unfold lbJi
  split_ifs with h
  · have := hF v
    exact mul_nonneg (pow_nonneg (lb_ang_nonneg v) 4) (by linarith)
  · exact le_rfl

theorem lbYi_nonneg {g F : Vec3 → ℝ} (hF : ∀ v, 0 < F v) (v : Vec3) : 0 ≤ lbYi g F v := by
  unfold lbYi
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (lb_ang_nonneg v) (div_nonneg (sq_nonneg _) (hF v).le)

theorem lbKi_nonneg {A : ℝ} (hA : 2 ≤ A) (g : Vec3 → ℝ) (v : Vec3) : 0 ≤ lbKi A g v := by
  unfold lbKi
  split_ifs with h
  · exact mul_nonneg (lb_ang_nonneg v) (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  · exact le_rfl

theorem lbX1_le (g F : Vec3 → ℝ) (v : Vec3) : |lbX1 g F v| ≤ ang v ^ 4 := by
  have h4 : 0 ≤ ang v ^ 4 := pow_nonneg (lb_ang_nonneg v) 4
  unfold lbX1
  split_ifs with h
  · rw [abs_of_nonneg h4]
  · rw [abs_zero]
    exact h4

theorem lbX2_le {g F : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v) (hF : ∀ v, 0 < F v) (v : Vec3) : |lbX2 g F v| ≤ ang v ^ 4 := by
  have h4 : 0 ≤ ang v ^ 4 := pow_nonneg (lb_ang_nonneg v) 4
  unfold lbX2
  split_ifs with h
  · rw [abs_zero]
    exact h4
  · have h' := not_le.1 h
    have hq : |(g v - F v) / F v| ≤ 1 := by
      rw [abs_div, abs_of_pos (hF v), div_le_one (hF v)]
      exact abs_le.2 ⟨by linarith [hg v], by linarith⟩
    rw [abs_mul, abs_of_nonneg (lb_ang_nonneg v)]
    calc ang v * |(g v - F v) / F v| ≤ ang v * 1 := mul_le_mul_of_nonneg_left hq (lb_ang_nonneg v)
      _ = ang v := mul_one _
      _ ≤ ang v ^ 4 := le_self_pow₀ (lb_one_le_ang v) (by norm_num)

theorem lb_int {μ : Measure Vec3} {g F f : Vec3 → ℝ} (hg : Integrable g μ) (hF : Integrable F μ) (hf : Measurable f) {c : ℝ}
    (h : ∀ᵐ v ∂μ, |f v| ≤ c * (g v + F v)) : Integrable f μ := by
  refine ((hg.add hF).const_mul c).mono' hf.aestronglyMeasurable (h.mono fun v hv => ?_)
  rw [Real.norm_eq_abs]
  exact hv

theorem lbJi_int {μ : Measure Vec3} {g F : Vec3 → ℝ} {S : ℝ} (hgm : Measurable g) (hFm : Measurable F) (hg : ∀ v, 0 ≤ g v)
    (hF : ∀ v, 0 < F v) (hgi : Integrable g μ) (hFi : Integrable F μ) (hS : ∀ᵐ v ∂μ, ang v ≤ S) : Integrable (lbJi g F) μ := by
  refine lb_int hgi hFi (lbJi_meas hgm hFm) (c := S ^ 4) (hS.mono fun v hv => ?_)
  rw [abs_of_nonneg (lbJi_nonneg hF v)]
  have hS0 : 0 ≤ S ^ 4 := pow_nonneg ((lb_ang_nonneg v).trans hv) 4
  have h1 := hg v
  have h2 := hF v
  unfold lbJi
  split_ifs with h
  · exact mul_le_mul (pow_le_pow_left₀ (lb_ang_nonneg v) hv 4) (by linarith) (by linarith) hS0
  · exact mul_nonneg hS0 (by linarith)

theorem lbYi_int {μ : Measure Vec3} {g F : Vec3 → ℝ} {S : ℝ} (hgm : Measurable g) (hFm : Measurable F) (hg : ∀ v, 0 ≤ g v)
    (hF : ∀ v, 0 < F v) (hgi : Integrable g μ) (hFi : Integrable F μ) (hS : ∀ᵐ v ∂μ, ang v ≤ S) : Integrable (lbYi g F) μ := by
  refine lb_int hgi hFi (lbYi_meas hgm hFm) (c := S) (hS.mono fun v hv => ?_)
  rw [abs_of_nonneg (lbYi_nonneg hF v)]
  have hS0 : 0 ≤ S := (lb_ang_nonneg v).trans hv
  have h1 := hg v
  have h2 := hF v
  unfold lbYi
  split_ifs with h
  · exact mul_nonneg hS0 (by linarith)
  · have h3 := lb_near_sq h1 h2 h
    exact mul_le_mul hv (by linarith) (div_nonneg (sq_nonneg _) h2.le) hS0

theorem lb_test1 (μ : Measure Vec3) (g F : Vec3 → ℝ) : (∫ v, (g v - F v) * lbX1 g F v ∂μ) = lbJ μ g F := by
  unfold lbJ
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [lbX1, lbJi]
  split_ifs <;> ring

theorem lb_test2 (μ : Measure Vec3) (g F : Vec3 → ℝ) : (∫ v, (g v - F v) * lbX2 g F v ∂μ) = lbY μ g F := by
  unfold lbY
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [lbX2, lbYi]
  split_ifs <;> ring

theorem lb_norm2 (μ : Measure Vec3) {g F : Vec3 → ℝ} (hF : ∀ v, 0 < F v) : lbN μ F (lbX2 g F) = lbY μ g F := by
  unfold lbN lbY
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hw : ang v ≠ 0 := (lt_of_lt_of_le one_pos (lb_one_le_ang v)).ne'
  simp only [lbX2, lbYi]
  split_ifs
  · ring
  · exact lb_alg hw (hF v).ne'

theorem lb_norm_nonneg (μ : Measure Vec3) {F : Vec3 → ℝ} (hF : ∀ v, 0 < F v) (χ : Vec3 → ℝ) : 0 ≤ lbN μ F χ :=
  integral_nonneg fun v => mul_nonneg (div_nonneg (hF v).le (lb_ang_nonneg v)) (sq_nonneg _)

theorem lb_norm1 {μ : Measure Vec3} {g F : Vec3 → ℝ} {S : ℝ} (hF : ∀ v, 0 < F v) (hJ : Integrable (lbJi g F) μ)
    (hS : ∀ᵐ v ∂μ, ang v ≤ S) : lbN μ F (lbX1 g F) ≤ S ^ 3 * lbJ μ g F := by
  unfold lbN lbJ
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun v => mul_nonneg (div_nonneg (hF v).le (lb_ang_nonneg v)) (sq_nonneg _)) (hJ.const_mul _) (hS.mono fun v hv => ?_)
  have ha := lb_ang_nonneg v
  have hw : ang v ≠ 0 := (lt_of_lt_of_le one_pos (lb_one_le_ang v)).ne'
  have h2 := hF v
  simp only [lbX1, lbJi]
  split_ifs with h
  · have e : F v / ang v * (ang v ^ 4) ^ 2 = ang v ^ 3 * (ang v ^ 4 * F v) := by
      have e' : F v / ang v * (ang v ^ 4) ^ 2 = (ang v * (ang v)⁻¹) * (ang v ^ 3 * (ang v ^ 4 * F v)) := by ring
      rw [e', mul_inv_cancel₀ hw, one_mul]
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ ha hv 3) (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha 4))
      (mul_nonneg (pow_nonneg ha 4) h2.le) (pow_nonneg (ha.trans hv) 3)
  · simp

/-- From the duality estimate to the bound for `𝗃 + 𝗒`. -/
theorem lb_jy {μ : Measure Vec3} {g F : Vec3 → ℝ} {C c R e t D : ℝ} (hgm : Measurable g) (hFm : Measurable F)
    (hg : ∀ v, 0 ≤ g v) (hF : ∀ v, 0 < F v) (hgi : Integrable g μ) (hFi : Integrable F μ) (hS : ∀ᵐ v ∂μ, ang v ≤ c * R)
    (hC : 1 ≤ C) (hc : 0 ≤ c) (hR : 1 ≤ R) (he : 0 ≤ e) (ht : 0 ≤ t) (hD : 0 ≤ D) (hDt : D ≤ t)
    (hs : 8 * (C * (e * ((1 + c ^ 3) * R ^ 3))) ≤ 1)
    (hdual : ∀ χ : Vec3 → ℝ, Measurable χ → (∀ v, |χ v| ≤ ang v ^ 4) → |∫ v, (g v - F v) * χ v ∂μ| ≤
      C * (Real.sqrt D * Real.sqrt (lbN μ F χ + R ^ 7 * (lbJ μ g F + t))) +
        C * (e * (lbJ μ g F + t + Real.sqrt (lbY μ g F) * Real.sqrt (lbN μ F χ))) + C * (R ^ 4 * t)) :
    lbJ μ g F + lbY μ g F ≤ 13 * C ^ 2 * (1 + c ^ 3) * (R ^ 7 * t) := by
  have h1 := hdual (lbX1 g F) (lbX1_meas hgm hFm) (lbX1_le g F)
  have h2 := hdual (lbX2 g F) (lbX2_meas hgm hFm) (lbX2_le hg hF)
  rw [lb_test1] at h1
  rw [lb_test2, lb_norm2 μ hF] at h2
  have hJ := lbJi_int hgm hFm hg hF hgi hFi hS
  have hn := lb_norm1 hF hJ hS
  rw [mul_pow] at hn
  exact lb_absorb_two hC (pow_nonneg hc 3) hR he (integral_nonneg fun v => lbJi_nonneg hF v)
    (integral_nonneg fun v => lbYi_nonneg hF v) ht hD hDt (lb_norm_nonneg μ hF _) hn hs
    ((le_abs_self _).trans h1) ((le_abs_self _).trans h2)

/-- The entropy of the large values as an integral of a real function. -/
theorem lb_large {g : Vec3 → ℝ} {A X : ℝ} (B : Set Vec3) (hgm : Measurable g) (hA : 2 ≤ A) (hX : 0 ≤ X)
    (h : (∫⁻ v in {v : Vec3 | A ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤ ENNReal.ofReal X) :
    Integrable (lbKi A g) (volume.restrict B) ∧ (∫ v in B, lbKi A g v) ≤ X := by
  have hle : (∫⁻ v in B, ENNReal.ofReal (lbKi A g v)) ≤ ENNReal.ofReal X := by
    calc (∫⁻ v in B, ENNReal.ofReal (lbKi A g v)) ≤ ∫⁻ v, ENNReal.ofReal (lbKi A g v) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ v, {v : Vec3 | A ≤ g v}.indicator (fun v => ENNReal.ofReal (ang v * (g v * Real.log (g v)))) v := by
          refine lintegral_congr fun v => ?_
          by_cases hv : A ≤ g v
          · rw [Set.indicator_of_mem (show v ∈ {v : Vec3 | A ≤ g v} from hv)]
            simp only [lbKi, if_pos hv]
          · rw [Set.indicator_of_notMem (show v ∉ {v : Vec3 | A ≤ g v} from hv)]
            simp only [lbKi, if_neg hv, ENNReal.ofReal_zero]
      _ = ∫⁻ v in {v : Vec3 | A ≤ g v}, ENNReal.ofReal (ang v * (g v * Real.log (g v))) :=
          lintegral_indicator (measurableSet_le measurable_const hgm) _
      _ ≤ ENNReal.ofReal X := h
  have h0 : 0 ≤ᵐ[volume.restrict B] lbKi A g := ae_of_all _ fun v => lbKi_nonneg hA g v
  have hm := (lbKi_meas hgm A).aestronglyMeasurable (μ := volume.restrict B)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal hX hle

/-- The entropy relative to `F` is bounded by `𝗒`, `𝗃` and the entropy of the large values. -/
theorem lb_entropy {μ : Measure Vec3} {g F : Vec3 → ℝ} {A L : ℝ} (hA : 2 ≤ A) (hL : 0 ≤ L) (hg : ∀ v, 0 ≤ g v)
    (hF : ∀ v, 0 < F v) (hl : ∀ v, -Real.log (F v) ≤ L * ang v ^ 2) (hJ : Integrable (lbJi g F) μ) (hY : Integrable (lbYi g F) μ)
    (hK : Integrable (lbKi A g) μ) : (∫ v, ang v * relDensity (g v) (F v) ∂μ) ≤
      lbY μ g F + (2 * Real.log A + 2 * L) * lbJ μ g F + ∫ v, lbKi A g v ∂μ := by
  have hlA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hs : Integrable (fun v => lbYi g F v + (2 * Real.log A + 2 * L) * lbJi g F v) μ := hY.add (hJ.const_mul _)
  have hsum : (∫ v, (lbYi g F v + (2 * Real.log A + 2 * L) * lbJi g F v + lbKi A g v) ∂μ) =
      lbY μ g F + (2 * Real.log A + 2 * L) * lbJ μ g F + ∫ v, lbKi A g v ∂μ := by
    unfold lbY lbJ
    rw [← integral_const_mul, ← integral_add hY (hJ.const_mul _)]
    exact integral_add hs hK
  rw [← hsum]
  refine integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg (lb_ang_nonneg v) (lb_rel_nonneg (hg v) (hF v))) (hs.add hK)
    (ae_of_all _ fun v => ?_)
  show ang v * relDensity (g v) (F v) ≤ lbYi g F v + (2 * Real.log A + 2 * L) * lbJi g F v + lbKi A g v
  have hk0 := lbKi_nonneg hA g v
  by_cases h : 2 * F v ≤ g v
  · have hgp : 0 < g v := by linarith [hF v]
    have hk : ang v * (g v * Real.log (g v)) ≤ lbKi A g v + ang v * (g v * Real.log A) := by
      by_cases hv : A ≤ g v
      · have e : lbKi A g v = ang v * (g v * Real.log (g v)) := by simp only [lbKi, if_pos hv]
        rw [e]
        exact le_add_of_nonneg_right (mul_nonneg (lb_ang_nonneg v) (mul_nonneg hgp.le hlA))
      · have h1 : Real.log (g v) ≤ Real.log A := Real.log_le_log hgp (not_le.1 hv).le
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hgp.le) (lb_ang_nonneg v)
        linarith only [h2, hk0]
    have e1 : lbYi g F v = 0 := by simp only [lbYi, if_pos h]
    have e2 : lbJi g F v = ang v ^ 4 * (g v - F v) := by simp only [lbJi, if_pos h]
    have hp := lb_point (lb_one_le_ang v) (hF v) h (hl v) hL hlA hk
    rw [e1, e2, lb_rel (hg v) (hF v)]
    linarith only [hp]
  · have e1 : lbYi g F v = ang v * ((g v - F v) ^ 2 / F v) := by simp only [lbYi, if_neg h]
    have e2 : lbJi g F v = 0 := by simp only [lbJi, if_neg h]
    have hp := mul_le_mul_of_nonneg_left (lb_rel_sq (hg v) (hF v)) (lb_ang_nonneg v)
    rw [e1, e2, mul_zero, add_zero]
    linarith only [hp, hk0]

/-! ### The four open steps: the dual function, the split of the collisions, and the bounds of the collision integrals -/

/-- `G = g - F_b`. -/
noncomputable def lbG (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ) (v : Vec3) : ℝ := g v - P.locGas a V ϑ v

/-- `𝗒_l` with `l = q + 4`. -/
noncomputable def lbM (q : ℕ) (R : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ) : ℝ :=
  ∫ v in ballB R g, ang v ^ (q + 4) * |lbG P g a V ϑ v|

/-- `∫ |v - w| u(v) h(w) Ψ`. -/
noncomputable def lbI (u h : Vec3 → ℝ) (Ψ : (Vec3 × Vec3) × Sphere2 → ℝ) : ℝ :=
  ∫ p : (Vec3 × Vec3) × Sphere2, ‖p.1.1 - p.1.2‖ * (u p.1.1 * h p.1.2) * Ψ p ∂collMeasure

/-- `Δφ` as a function of the collision. -/
noncomputable def lbD (φ : Vec3 → ℝ) (p : (Vec3 × Vec3) × Sphere2) : ℝ := collDiff φ p.1.1 p.1.2 p.2.1

/-! ### The first claim -/

end HilbertExpansion

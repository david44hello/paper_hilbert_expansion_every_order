-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocalAux

public import HilbertExpansion.Steps.CancelAux

import HilbertExpansion.Steps.MomentsAux

import GasFollowsEuler.Steps.ErrSmallAux

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.2: the collision integrals of the second claim
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Only numbers -/

private lemma q2_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra h2
  have h3 : b < a := not_le.mp h2
  nlinarith only [h, h3, hb]

private lemma q2_four (a b c d : ℝ) : (a + b - c - d) ^ 2 ≤ 4 * ((a ^ 2 + b ^ 2) + (c ^ 2 + d ^ 2)) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (b + c),
    sq_nonneg (b + d)]

private lemma q2_exp_half {x : ℝ} (h : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : (1 : ℝ) / 2 ≤ Real.exp (-x) := by linarith only [h1, h]
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos x).le
  linarith only [h2, h4]

private lemma q2_exp_cmp {m x : ℝ} (hm : 0 < m) (hx : |x| ≤ 1) :
    m * Real.exp x ≤ Real.exp 1 * m ∧ m ≤ Real.exp 1 * (m * Real.exp x) ∧ |m * Real.exp x - m| ≤ 4 * |x| * m := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hm.le
    linarith only [h]
  · have h1 : 1 ≤ Real.exp (1 + x) := Real.one_le_exp (by linarith only [hl])
    have h2 := mul_le_mul_of_nonneg_left h1 hm.le
    rw [Real.exp_add] at h2
    linarith only [h2]
  · have h := exp_rem_abs hx
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have h3 : x ^ 2 ≤ |x| := by
      have e : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      nlinarith only [e, hx, abs_nonneg x]
    have h4 := le_abs_self x
    have h5 := neg_abs_le x
    have h6 : |Real.exp x - 1| ≤ 4 * |x| := abs_le.mpr ⟨by linarith only [h1, h3, h5], by linarith only [h2, h3, h4]⟩
    have e : m * Real.exp x - m = m * (Real.exp x - 1) := by ring
    rw [e, abs_mul, abs_of_pos hm]
    have h7 := mul_le_mul_of_nonneg_left h6 hm.le
    linarith only [h7]

private lemma q2_young {f e d lam : ℝ} (hf : 0 < f) (hl : 0 < lam) (he : 0 ≤ e) (hd : 0 ≤ d) :
    e * d ≤ lam * (e ^ 2 / f) + lam⁻¹ * (f * d ^ 2) := by
  have h1 : lam * (e ^ 2 / f) + lam⁻¹ * (f * d ^ 2) - 2 * (e * d) = (lam * e - f * d) ^ 2 / (lam * f) := by
    have hf1 : f ≠ 0 := hf.ne'
    have hl1 : lam ≠ 0 := hl.ne'
    field_simp <;> ring
  have h2 : 0 ≤ (lam * e - f * d) ^ 2 / (lam * f) := by positivity
  have h3 : 0 ≤ e * d := mul_nonneg he hd
  linarith only [h1, h2, h3]

/-- From the bound with a free number to the product of the square roots. -/
private lemma q2_opt {I a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ lam : ℝ, 0 < lam → I ≤ lam * a + lam⁻¹ * b) :
    I ≤ 2 * (Real.sqrt a * Real.sqrt b) := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨s, hs⟩ : ∃ x, x = Real.sqrt a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ x, x = Real.sqrt b := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hsa : s ^ 2 = a := by rw [hs]; exact Real.sq_sqrt ha
  have hrb : r ^ 2 = b := by rw [hr]; exact Real.sq_sqrt hb
  have hp : 0 < s + r + 1 := by linarith only [hs0, hr0]
  obtain ⟨d, hd⟩ : ∃ x, x = e / (s + r + 1) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact div_pos he hp
  have hde : d * (s + r + 1) = e := by
    rw [hd]
    have hp1 : s + r + 1 ≠ 0 := hp.ne'
    first | exact div_mul_cancel₀ e hp1 | field_simp
  have hsd : 0 < s + d := by linarith only [hs0, hd0]
  have hrd : 0 < r + d := by linarith only [hr0, hd0]
  have h0 := h ((r + d) / (s + d)) (div_pos hrd hsd)
  have h1 : (r + d) / (s + d) * a ≤ (r + d) * s := by
    rw [← hsa, div_mul_eq_mul_div, div_le_iff₀ hsd]
    have h3 := mul_nonneg (mul_nonneg hrd.le hs0) hd0.le
    nlinarith only [h3]
  have h2 : ((r + d) / (s + d))⁻¹ * b ≤ (s + d) * r := by
    rw [← hrb, inv_div, div_mul_eq_mul_div, div_le_iff₀ hrd]
    have h3 := mul_nonneg (mul_nonneg hsd.le hr0) hd0.le
    nlinarith only [h3]
  rw [← hs, ← hr]
  nlinarith only [h0, h1, h2, hde, hd0]

private lemma q2_num1 {I W D K Kd k X h A s R C : ℝ} (hI : I ≤ 4 * W + 4 * D ^ 2 * (4 * (A * h) + h ^ 2)) (hW : W ≤ k * X)
    (hA0 : 0 ≤ A) (hA : A ≤ K) (h0 : 0 ≤ h) (h1 : h ≤ K) (h2 : h ≤ K * s) (hD : D = Kd * R ^ 3) (hR : 1 ≤ R) (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hk : 0 ≤ k) (hC : 4 * k + 20 * Kd ^ 2 * K ^ 2 ≤ C) : I ≤ C * (X + R ^ 7 * s) := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have a1 : A * h ≤ K * (K * s) := mul_le_mul hA h2 h0 hK
  have a2 : h ^ 2 ≤ K * (K * s) := by
    rw [sq]
    exact mul_le_mul h1 h2 h0 hK
  have a3 : D ^ 2 ≤ Kd ^ 2 * R ^ 7 := by
    have h3 : R ^ 6 ≤ R ^ 7 := pow_le_pow_right₀ hR (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg Kd)
    have e : D ^ 2 = Kd ^ 2 * R ^ 6 := by rw [hD]; ring
    linarith only [h4, e]
  have a4 : D ^ 2 * (4 * (A * h) + h ^ 2) ≤ (Kd ^ 2 * R ^ 7) * (5 * (K * (K * s))) :=
    mul_le_mul a3 (by linarith only [a1, a2]) (by positivity) (by positivity)
  have p1 : 0 ≤ 20 * Kd ^ 2 * K ^ 2 := by positivity
  have p2 : 0 ≤ R ^ 7 * s := by positivity
  have b1 : 4 * k * X ≤ C * X := mul_le_mul_of_nonneg_right (by linarith only [hC, p1]) hX
  have b2 : 20 * Kd ^ 2 * K ^ 2 * (R ^ 7 * s) ≤ C * (R ^ 7 * s) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC, hk]) p2
  have e4 : 4 * D ^ 2 * (4 * (A * h) + h ^ 2) = 4 * (D ^ 2 * (4 * (A * h) + h ^ 2)) := by ring
  have e5 : 4 * ((Kd ^ 2 * R ^ 7) * (5 * (K * (K * s)))) = 20 * Kd ^ 2 * K ^ 2 * (R ^ 7 * s) := by ring
  have e6 : C * (X + R ^ 7 * s) = C * X + C * (R ^ 7 * s) := by ring
  rw [e6]
  linarith only [hI, hW, a4, b1, b2, e4, e5]

private lemma q2_num2 {I c k ε D K Kd k₂ h A s r R C u₁ u₂ : ℝ} {q : ℕ} (hI : I ≤ c * (u₁ + u₂)) (hc : c = k * (ε * R ^ q))
    (hu1 : u₁ ≤ 4 * D * (A * h)) (hu2 : u₂ ≤ 2 * (k₂ * r)) (hA : A ≤ K) (h0 : 0 ≤ h) (h2 : h ≤ K * s)
    (hD : D = Kd * R ^ 3) (hKd : 0 ≤ Kd) (hR : 1 ≤ R) (hs : 0 ≤ s) (hr : 0 ≤ r) (hε : 0 ≤ ε) (hk : 0 ≤ k) (hk2 : 0 ≤ k₂)
    (hA0 : 0 ≤ A) (hK : 0 ≤ K) (hC : k * (4 * Kd * K ^ 2 + 2 * k₂) ≤ C) : I ≤ C * (ε * R ^ (q + 4) * (s + r)) := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR
  have a1 : A * h ≤ K * (K * s) := mul_le_mul hA h2 h0 hK
  have a3 : D ≤ Kd * R ^ 4 := by
    rw [hD]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by norm_num)) hKd
  have a4 : D * (A * h) ≤ (Kd * R ^ 4) * (K * (K * s)) :=
    mul_le_mul a3 a1 (mul_nonneg hA0 h0) (by positivity)
  have a5 : k₂ * r ≤ k₂ * (R ^ 4 * r) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr hR4) hk2
  have p1 : 0 ≤ 2 * k₂ * (R ^ 4 * s) := by positivity
  have p2 : 0 ≤ 4 * Kd * K ^ 2 * (R ^ 4 * r) := by positivity
  have a6 : u₁ + u₂ ≤ (4 * Kd * K ^ 2 + 2 * k₂) * (R ^ 4 * (s + r)) := by
    have e : (4 * Kd * K ^ 2 + 2 * k₂) * (R ^ 4 * (s + r)) = 4 * ((Kd * R ^ 4) * (K * (K * s))) + 2 * (k₂ * (R ^ 4 * r)) +
      2 * k₂ * (R ^ 4 * s) + 4 * Kd * K ^ 2 * (R ^ 4 * r) := by ring
    have e2 : 4 * D * (A * h) = 4 * (D * (A * h)) := by ring
    rw [e]
    linarith only [hu1, hu2, a4, a5, p1, p2, e2]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have a7 := mul_le_mul_of_nonneg_left a6 hc0
  have p3 : 0 ≤ ε * R ^ (q + 4) * (s + r) := by positivity
  have a8 := mul_le_mul_of_nonneg_right hC p3
  have e3 : c * ((4 * Kd * K ^ 2 + 2 * k₂) * (R ^ 4 * (s + r))) =
      k * (4 * Kd * K ^ 2 + 2 * k₂) * (ε * R ^ (q + 4) * (s + r)) := by
    rw [hc, pow_add]
    ring
  linarith only [hI, a7, a8, e3]

/-! ### Facts on one collision -/

private lemma q2_diff (φ : Vec3 → ℝ) (v w : Vec3) (σ : Sphere2) :
    collDiff φ v w σ.1 = φ (vPost v w σ.1) + φ (wPost v w σ.1) - φ v - φ w := by
  first
  | (unfold collDiff; ring1)
  | rfl

/-- OPEN if the proof from the definition of `vPost` does not fit: the conservation of momentum and energy. -/
private lemma q2_energy (V v w : Vec3) (σ : Sphere2) :
    ‖vPost v w σ.1 - V‖ ^ 2 + ‖wPost v w σ.1 - V‖ ^ 2 = ‖v - V‖ ^ 2 + ‖w - V‖ ^ 2 := by
  first
  | (have h1 : vPost v w σ.1 - V = (1 / 2 : ℝ) • ((v - V + (w - V)) + ‖v - w‖ • σ.1) := by
       unfold vPost
       module
     have h2 : wPost v w σ.1 - V = (1 / 2 : ℝ) • ((v - V + (w - V)) - ‖v - w‖ • σ.1) := by
       unfold wPost
       module
     have h3 : ‖σ.1‖ = 1 := mem_sphere_zero_iff_norm.mp σ.2
     have h4 : v - w = (v - V) - (w - V) := by abel
     have p1 := parallelogram_law_with_norm ℝ (v - V + (w - V)) (‖v - w‖ • σ.1)
     have p2 := parallelogram_law_with_norm ℝ (v - V) (w - V)
     have h5 : ‖‖v - w‖ • σ.1‖ = ‖v - w‖ := by rw [norm_smul, h3, mul_one, norm_norm]
     have h6 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
     rw [h5] at p1
     rw [← h4] at p2
     rw [h1, h2, norm_smul, norm_smul, h6]
     linarith only [p1, p2])

private lemma q2_max_coll (a : ℝ) (V : Vec3) (ϑ : ℝ) (v w : Vec3) (σ : Sphere2) :
    maxwellian a V ϑ (vPost v w σ.1) * maxwellian a V ϑ (wPost v w σ.1) = maxwellian a V ϑ v * maxwellian a V ϑ w := by
  have key : ∀ (c x y x' y' : ℝ), x' + y' = x + y →
      c * Real.exp (-x' / (2 * ϑ)) * (c * Real.exp (-y' / (2 * ϑ))) = c * Real.exp (-x / (2 * ϑ)) * (c * Real.exp (-y / (2 * ϑ))) := by
    intro c x y x' y' h
    have e : -x' / (2 * ϑ) + -y' / (2 * ϑ) = -x / (2 * ϑ) + -y / (2 * ϑ) := by
      rw [← add_div, ← add_div]
      congr 1
      linarith only [h]
    calc c * Real.exp (-x' / (2 * ϑ)) * (c * Real.exp (-y' / (2 * ϑ)))
        = c * c * (Real.exp (-x' / (2 * ϑ)) * Real.exp (-y' / (2 * ϑ))) := by ring
      _ = c * c * (Real.exp (-x / (2 * ϑ)) * Real.exp (-y / (2 * ϑ))) := by rw [← Real.exp_add, ← Real.exp_add, e]
      _ = _ := by ring
  rw [lb_max_eq a V ϑ (vPost v w σ.1), lb_max_eq a V ϑ (wPost v w σ.1), lb_max_eq a V ϑ v, lb_max_eq a V ϑ w]
  exact key _ _ _ _ _ (q2_energy V v w σ)

private lemma q2_gas_coll {P : Loc} {a ϑ : ℝ} {V : Vec3} (hM : ∀ v, 0 < maxwellian a V ϑ v) {v w : Vec3} {σ : Sphere2}
    (h : |collDiff P.ψ v w σ.1| ≤ 1 / 2) :
    P.locGas a V ϑ (vPost v w σ.1) * P.locGas a V ϑ (wPost v w σ.1) ≤ 2 * (P.locGas a V ϑ v * P.locGas a V ϑ w) := by
  have h1 := q2_exp_half ((le_abs_self _).trans h)
  have h2 := q2_max_coll a V ϑ v w σ
  have h3 : 0 ≤ maxwellian a V ϑ v * maxwellian a V ϑ w * (Real.exp (P.ψ v) * Real.exp (P.ψ w)) :=
    mul_nonneg (mul_nonneg (hM v).le (hM w).le) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have h4 : Real.exp (P.ψ (vPost v w σ.1)) * Real.exp (P.ψ (wPost v w σ.1)) =
      Real.exp (P.ψ v) * Real.exp (P.ψ w) * Real.exp (collDiff P.ψ v w σ.1) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, q2_diff]
    congr 1
    ring
  have h5 := mul_le_mul_of_nonneg_left h1 h3
  unfold Loc.locGas
  calc maxwellian a V ϑ (vPost v w σ.1) * Real.exp (P.ψ (vPost v w σ.1)) *
        (maxwellian a V ϑ (wPost v w σ.1) * Real.exp (P.ψ (wPost v w σ.1)))
      = (maxwellian a V ϑ (vPost v w σ.1) * maxwellian a V ϑ (wPost v w σ.1)) *
        (Real.exp (P.ψ (vPost v w σ.1)) * Real.exp (P.ψ (wPost v w σ.1))) := by ring
    _ = maxwellian a V ϑ v * maxwellian a V ϑ w * (Real.exp (P.ψ v) * Real.exp (P.ψ w)) *
        Real.exp (collDiff P.ψ v w σ.1) := by rw [h2, h4]; ring
    _ ≤ maxwellian a V ϑ v * maxwellian a V ϑ w * (Real.exp (P.ψ v) * Real.exp (P.ψ w)) * 2 := h5
    _ = _ := by ring

/-! ### Bilinear integrals -/

private lemma q2_lin {α : Type*} [MeasurableSpace α] {μ : Measure α} {f a₁ a₂ a₃ a₄ : α → ℝ} {c₁ c₂ c₃ c₄ : ℝ}
    (hf : ∀ p, 0 ≤ f p) (h1 : Integrable a₁ μ) (h2 : Integrable a₂ μ) (h3 : Integrable a₃ μ) (h4 : Integrable a₄ μ)
    (h : ∀ p, f p ≤ (c₁ * a₁ p + c₂ * a₂ p) + (c₃ * a₃ p + c₄ * a₄ p)) :
    (∫ p, f p ∂μ) ≤ (c₁ * (∫ p, a₁ p ∂μ) + c₂ * (∫ p, a₂ p ∂μ)) + (c₃ * (∫ p, a₃ p ∂μ) + c₄ * (∫ p, a₄ p ∂μ)) := by
  have i1 : Integrable (fun p => c₁ * a₁ p + c₂ * a₂ p) μ := (h1.const_mul c₁).add (h2.const_mul c₂)
  have i2 : Integrable (fun p => c₃ * a₃ p + c₄ * a₄ p) μ := (h3.const_mul c₃).add (h4.const_mul c₄)
  have i3 : Integrable (fun p => (c₁ * a₁ p + c₂ * a₂ p) + (c₃ * a₃ p + c₄ * a₄ p)) μ := i1.add i2
  have e : (∫ p, ((c₁ * a₁ p + c₂ * a₂ p) + (c₃ * a₃ p + c₄ * a₄ p)) ∂μ) =
      (c₁ * (∫ p, a₁ p ∂μ) + c₂ * (∫ p, a₂ p ∂μ)) + (c₃ * (∫ p, a₃ p ∂μ) + c₄ * (∫ p, a₄ p ∂μ)) := by
    rw [integral_add i1 i2, integral_add (h1.const_mul c₁) (h2.const_mul c₂),
      integral_add (h3.const_mul c₃) (h4.const_mul c₄)]
    simp only [integral_const_mul]
  rw [← e]
  exact integral_mono_of_nonneg (Eventually.of_forall hf) i3 (Eventually.of_forall h)

private lemma q2_lin2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f a₁ a₂ : α → ℝ} {c₁ c₂ : ℝ}
    (hf : ∀ p, 0 ≤ f p) (h1 : Integrable a₁ μ) (h2 : Integrable a₂ μ) (h : ∀ p, f p ≤ c₁ * a₁ p + c₂ * a₂ p) :
    (∫ p, f p ∂μ) ≤ c₁ * (∫ p, a₁ p ∂μ) + c₂ * (∫ p, a₂ p ∂μ) := by
  have h3 := q2_lin (c₁ := c₁) (c₂ := c₂) (c₃ := 0) (c₄ := 0) hf h1 h2 h1 h1 (fun p => by linarith only [h p])
  linarith only [h3]

private noncomputable def q2Pre (φ : Vec3 → ℝ) (p : (Vec3 × Vec3) × Sphere2) : ℝ := φ p.1.1 + φ p.1.2

private noncomputable def q2Post (φ : Vec3 → ℝ) (p : (Vec3 × Vec3) × Sphere2) : ℝ :=
  φ (vPost p.1.1 p.1.2 p.2.1) + φ (wPost p.1.1 p.1.2 p.2.1)

/-- The exchange of the velocities before and after the collision. -/
private lemma q2_exchange {F φ : Vec3 → ℝ} (hF : Measurable F) (hφ : Measurable φ) :
    lbI F F (q2Post φ) = ∫ p : (Vec3 × Vec3) × Sphere2, ‖p.1.1 - p.1.2‖ *
      (F (vPost p.1.1 p.1.2 p.2.1) * F (wPost p.1.1 p.1.2 p.2.1)) * q2Pre φ p ∂collMeasure := by
  have m1 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.2 := measurable_snd.comp measurable_fst
  have m3 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.2.1 := measurable_fst.comp measurable_snd
  have m4 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.2.2 := measurable_snd.comp measurable_snd
  have hH : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => F z.1.1 * F z.1.2 * (φ z.2.1 + φ z.2.2) :=
    ((hF.comp m1).mul (hF.comp m2)).mul ((hφ.comp m3).add (hφ.comp m4))
  have hH' : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => F z.2.1 * F z.2.2 * (φ z.1.1 + φ z.1.2) :=
    ((hF.comp m3).mul (hF.comp m4)).mul ((hφ.comp m1).add (hφ.comp m2))
  have eL : lbI F F (q2Post φ) = ∫ q : (Vec3 × Vec3) × Sphere2, cnR q * (F q.1.1 * F q.1.2 *
      (φ (vPost q.1.1 q.1.2 q.2.1) + φ (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall fun q => mul_assoc _ _ _)
  have eR : (∫ p : (Vec3 × Vec3) × Sphere2, ‖p.1.1 - p.1.2‖ * (F (vPost p.1.1 p.1.2 p.2.1) * F (wPost p.1.1 p.1.2 p.2.1)) * q2Pre φ p ∂collMeasure) =
      ∫ q : (Vec3 × Vec3) × Sphere2, cnR q * (F (vPost q.1.1 q.1.2 q.2.1) * F (wPost q.1.1 q.1.2 q.2.1) * (φ q.1.1 + φ q.1.2)) ∂collMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall fun q => mul_assoc _ _ _)
  rw [eL, eR]
  by_cases hi : Integrable (fun q : (Vec3 × Vec3) × Sphere2 => cnR q * (F q.1.1 * F q.1.2 *
      (φ (vPost q.1.1 q.1.2 q.2.1) + φ (wPost q.1.1 q.1.2 q.2.1)))) collMeasure
  · exact (cn_exchange (fun v w v' w' => F v * F w * (φ v' + φ w')) hH hi).2.symm
  · rw [integral_undef hi, integral_undef]
    intro hi'
    exact hi (cn_exchange (fun v w v' w' => F v' * F w' * (φ v + φ w)) hH' hi').1

private lemma q2_bilin {a b μ : Vec3 → ℝ} {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {S : ℝ} (hS : 0 ≤ S) (ha : Measurable a)
    (hb : Measurable b) (hΨ : Measurable Ψ) (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (hμ : ∀ v, 0 ≤ μ v)
    (hΨb : ∀ p : (Vec3 × Vec3) × Sphere2, |Ψ p| ≤ S * (μ p.1.1 + μ p.1.2))
    (ia : Integrable fun v => ang v * a v) (iaμ : Integrable fun v => ang v * μ v * a v)
    (ib : Integrable fun v => ang v * b v) (ibμ : Integrable fun v => ang v * μ v * b v) :
    Integrable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖ * (a p.1.1 * b p.1.2) * Ψ p) collMeasure ∧
      lbI a b Ψ ≤ 2 * S * ((∫ v, ang v * μ v * a v) * (∫ v, ang v * b v) + (∫ v, ang v * a v) * ∫ v, ang v * μ v * b v) := by
  have ea : ∀ v, |a v| = a v := fun v => abs_of_nonneg (ha0 v)
  have eb : ∀ v, |b v| = b v := fun v => abs_of_nonneg (hb0 v)
  have h := ErrAux.bilin_bound (a := a) (b := b) (μ := μ) (Ψ := Ψ) (S := S) hS ha hb hΨ hμ hΨb
    (by simpa only [ea] using ia) (by simpa only [ea] using iaμ) (by simpa only [eb] using ib) (by simpa only [eb] using ibμ)
  simp only [ea, eb] at h
  exact ⟨h.1, le_trans (le_abs_self (lbI a b Ψ)) h.2⟩

private lemma q2_bd {a b : Vec3 → ℝ} {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {S : ℝ} (hS : 0 ≤ S) (ha : Measurable a)
    (hb : Measurable b) (hΨ : Measurable Ψ) (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (hΨb : ∀ p, |Ψ p| ≤ S)
    (ia : Integrable fun v => ang v * a v) (ib : Integrable fun v => ang v * b v) :
    Integrable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖ * (a p.1.1 * b p.1.2) * Ψ p) collMeasure ∧
      lbI a b Ψ ≤ 4 * S * ((∫ v, ang v * a v) * ∫ v, ang v * b v) := by
  have h := q2_bilin (a := a) (b := b) (μ := fun _ => (1 : ℝ)) (Ψ := Ψ) (S := S) hS ha hb hΨ ha0 hb0
    (fun _ => zero_le_one)
    (fun p => by
      have h1 := hΨb p
      show |Ψ p| ≤ S * (1 + 1)
      linarith only [h1, hS])
    ia (by simpa only [mul_one] using ia) ib (by simpa only [mul_one] using ib)
  simp only [mul_one] at h
  exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩

private lemma q2_ker {a b : Vec3 → ℝ} (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) (p : (Vec3 × Vec3) × Sphere2) :
    0 ≤ ‖p.1.1 - p.1.2‖ * (a p.1.1 * b p.1.2) := mul_nonneg (norm_nonneg _) (mul_nonneg (ha0 _) (hb0 _))

private lemma q2_pre_meas {φ : Vec3 → ℝ} (hφ : Measurable φ) : Measurable (q2Pre φ) := by
  have h : Measurable fun p : (Vec3 × Vec3) × Sphere2 => φ p.1.1 + φ p.1.2 :=
    (hφ.comp (measurable_fst.comp measurable_fst)).add (hφ.comp (measurable_snd.comp measurable_fst))
  exact h

private lemma q2_post_meas {φ : Vec3 → ℝ} (hφ : Measurable φ) : Measurable (q2Post φ) := by
  have h : Measurable fun p : (Vec3 × Vec3) × Sphere2 => collDiff φ p.1.1 p.1.2 p.2.1 + q2Pre φ p :=
    (ErrAux.measurable_collDiff hφ).add (q2_pre_meas hφ)
  have e : q2Post φ = fun p : (Vec3 × Vec3) × Sphere2 => collDiff φ p.1.1 p.1.2 p.2.1 + q2Pre φ p := by
    funext p
    rw [q2_diff φ p.1.1 p.1.2 p.2]
    unfold q2Post q2Pre
    ring
  rw [e]
  exact h

private lemma q2_half {F φ : Vec3 → ℝ} {T : ℝ} (hF : Measurable F) (hφ : Measurable φ) (hF0 : ∀ v, 0 ≤ F v)
    (hφ0 : ∀ v, 0 ≤ φ v) (hT : ∀ v, φ v ≤ T)
    (hFF : ∀ (v w : Vec3) (σ : Sphere2), F (vPost v w σ.1) * F (wPost v w σ.1) ≤ 2 * (F v * F w))
    (iF : Integrable fun v => ang v * F v) :
    Integrable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖ * (F p.1.1 * F p.1.2) * q2Post φ p) collMeasure ∧
    Integrable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖ * (F p.1.1 * F p.1.2) * q2Pre φ p) collMeasure ∧
      lbI F F (q2Post φ) + lbI F F (q2Pre φ) ≤ 12 * ((∫ v, ang v * φ v * F v) * ∫ v, ang v * F v) := by
  have hT0 : 0 ≤ T := (hφ0 0).trans (hT 0)
  have iφ : Integrable fun v => ang v * φ v * F v := by
    refine (iF.const_mul T).mono' ((lb_ang_meas.mul hφ).mul hF).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have h1 : 0 ≤ ang v * F v := mul_nonneg (lb_ang_nonneg v) (hF0 v)
    have h2 := mul_le_mul_of_nonneg_right (hT v) h1
    have h3 : 0 ≤ ang v * φ v * F v := mul_nonneg (mul_nonneg (lb_ang_nonneg v) (hφ0 v)) (hF0 v)
    simp only [Real.norm_eq_abs, abs_of_nonneg h3]
    linarith only [h2]
  have pre0 : ∀ p, 0 ≤ q2Pre φ p := fun p => add_nonneg (hφ0 _) (hφ0 _)
  have post0 : ∀ p, 0 ≤ q2Post φ p := fun p => add_nonneg (hφ0 _) (hφ0 _)
  have h1 := q2_bilin (a := F) (b := F) (μ := φ) (Ψ := q2Pre φ) (S := 1) zero_le_one hF hF (q2_pre_meas hφ) hF0 hF0 hφ0
    (fun p => by
      rw [abs_of_nonneg (pre0 p), one_mul]
      exact le_refl _) iF iφ iF iφ
  have h2 := q2_bd (a := F) (b := F) (Ψ := q2Post φ) (S := 2 * T) (by linarith only [hT0]) hF hF (q2_post_meas hφ) hF0 hF0
    (fun p => by
      rw [abs_of_nonneg (post0 p)]
      have h3 := hT (vPost p.1.1 p.1.2 p.2.1)
      have h4 := hT (wPost p.1.1 p.1.2 p.2.1)
      unfold q2Post
      linarith only [h3, h4]) iF iF
  have h3 : lbI F F (q2Post φ) ≤ 2 * lbI F F (q2Pre φ) := by
    rw [q2_exchange hF hφ]
    unfold lbI
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) (h1.1.const_mul 2) (Eventually.of_forall fun p => ?_)
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hF0 _) (hF0 _))) (pre0 p)
    · have h4 := mul_le_mul_of_nonneg_left (hFF p.1.1 p.1.2 p.2) (norm_nonneg (p.1.1 - p.1.2))
      have h5 := mul_le_mul_of_nonneg_right h4 (pre0 p)
      refine le_trans h5 (le_of_eq ?_)
      first | ring1 | (beta_reduce; ring1)
  refine ⟨h2.1, h1.1, ?_⟩
  linarith only [h1.2, h3]

/-- The integral with `F F_*` and `(Δζ)²`. -/
private lemma q2_ff {F ζ : Vec3 → ℝ} {S : ℝ} (hF : Measurable F) (hζ : Measurable ζ) (hF0 : ∀ v, 0 ≤ F v)
    (hS : ∀ v, |ζ v| ≤ S)
    (hFF : ∀ (v w : Vec3) (σ : Sphere2), F (vPost v w σ.1) * F (wPost v w σ.1) ≤ 2 * (F v * F w))
    (iF : Integrable fun v => ang v * F v) :
    lbI F F (fun p => lbD ζ p ^ 2) ≤ 48 * ((∫ v, ang v * F v * ζ v ^ 2) * ∫ v, ang v * F v) := by
  have hz : ∀ v, ζ v ^ 2 ≤ S ^ 2 := fun v => sq_le_sq' (abs_le.mp (hS v)).1 (abs_le.mp (hS v)).2
  obtain ⟨φ, hφ⟩ : ∃ f : Vec3 → ℝ, f = fun v => ζ v ^ 2 := ⟨_, rfl⟩
  have eφ : ∀ v, φ v = ζ v ^ 2 := fun v => by rw [hφ]
  have hφm : Measurable φ := by rw [hφ]; exact hζ.pow_const 2
  obtain ⟨h1, h2, h3⟩ := q2_half (T := S ^ 2) hF hφm hF0 (fun v => by rw [eφ v]; exact sq_nonneg _)
    (fun v => by rw [eφ v]; exact hz v) hFF iF
  have e : (∫ v, ang v * φ v * F v) = ∫ v, ang v * F v * ζ v ^ 2 := by
    have e1 : (fun v => ang v * φ v * F v) = fun v => ang v * F v * ζ v ^ 2 := by
      funext v
      rw [eφ v]
      ring
    rw [e1]
  rw [e] at h3
  have h4 : lbI F F (fun p => lbD ζ p ^ 2) ≤ 4 * lbI F F (q2Post φ) + 4 * lbI F F (q2Pre φ) := by
    unfold lbI
    refine q2_lin2 (fun p => mul_nonneg (q2_ker hF0 hF0 p) (sq_nonneg _)) h1 h2 (fun p => ?_)
    have h5 : lbD ζ p ^ 2 ≤ 4 * (q2Post φ p + q2Pre φ p) := by
      have h6 := q2_four (ζ (vPost p.1.1 p.1.2 p.2.1)) (ζ (wPost p.1.1 p.1.2 p.2.1)) (ζ p.1.1) (ζ p.1.2)
      unfold lbD q2Post q2Pre
      rw [q2_diff ζ p.1.1 p.1.2 p.2]
      simp only [eφ]
      exact h6
    refine le_trans (mul_le_mul_of_nonneg_left h5 (q2_ker hF0 hF0 p)) (le_of_eq ?_)
    first | ring1 | (beta_reduce; ring1)
  linarith only [h3, h4]

private lemma q2_first {g F H ζ : Vec3 → ℝ} {D : ℝ} (hg : Measurable g) (hF : Measurable F) (hH : Measurable H)
    (hζ : Measurable ζ) (hg0 : ∀ v, 0 ≤ g v) (hF0 : ∀ v, 0 ≤ F v) (hH0 : ∀ v, 0 ≤ H v) (hle : ∀ v, g v ≤ 2 * F v + H v)
    (hD : ∀ p, |lbD ζ p| ≤ D) (iF : Integrable fun v => ang v * F v) (iH : Integrable fun v => ang v * H v) :
    lbI g g (fun p => lbD ζ p ^ 2) ≤ 4 * lbI F F (fun p => lbD ζ p ^ 2) +
      4 * D ^ 2 * (4 * ((∫ v, ang v * F v) * ∫ v, ang v * H v) + (∫ v, ang v * H v) ^ 2) := by
  have hm : Measurable fun p : (Vec3 × Vec3) × Sphere2 => lbD ζ p ^ 2 := by
    have h : Measurable (lbD ζ) := ErrAux.measurable_collDiff hζ
    exact h.pow_const 2
  have hb : ∀ p, |lbD ζ p ^ 2| ≤ D ^ 2 := fun p => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hD p)).1 (abs_le.mp (hD p)).2
  have h1 := q2_bd (sq_nonneg D) hF hF hm hF0 hF0 hb iF iF
  have h2 := q2_bd (sq_nonneg D) hF hH hm hF0 hH0 hb iF iH
  have h3 := q2_bd (sq_nonneg D) hH hF hm hH0 hF0 hb iH iF
  have h4 := q2_bd (sq_nonneg D) hH hH hm hH0 hH0 hb iH iH
  have h5 : lbI g g (fun p => lbD ζ p ^ 2) ≤ 4 * lbI F F (fun p => lbD ζ p ^ 2) + 2 * lbI F H (fun p => lbD ζ p ^ 2) +
      (2 * lbI H F (fun p => lbD ζ p ^ 2) + 1 * lbI H H (fun p => lbD ζ p ^ 2)) := by
    unfold lbI
    refine q2_lin (fun p => mul_nonneg (q2_ker hg0 hg0 p) (sq_nonneg _)) h1.1 h2.1 h3.1 h4.1 (fun p => ?_)
    have h6 : g p.1.1 * g p.1.2 ≤ (2 * F p.1.1 + H p.1.1) * (2 * F p.1.2 + H p.1.2) :=
      mul_le_mul (hle _) (hle _) (hg0 _) (le_trans (hg0 _) (hle _))
    have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (norm_nonneg (p.1.1 - p.1.2))) (sq_nonneg (lbD ζ p))
    refine le_trans h7 (le_of_eq ?_)
    first | ring1 | (beta_reduce; ring1)
  linarith only [h5, h2.2, h3.2, h4.2]

private lemma q2_abs_meas {ζ : Vec3 → ℝ} (hζ : Measurable ζ) :
    Measurable fun p : (Vec3 × Vec3) × Sphere2 => |lbD ζ p| := by
  have h : Measurable (lbD ζ) := ErrAux.measurable_collDiff hζ
  exact continuous_abs.measurable.comp h

/-- The Cauchy-Schwarz inequality with a free number. -/
private lemma q2_cs {F E ζ : Vec3 → ℝ} {D lam : ℝ} (hF : Measurable F) (hE : Measurable E) (hζ : Measurable ζ)
    (hF0 : ∀ v, 0 < F v) (hE0 : ∀ v, 0 ≤ E v) (hD : ∀ p, |lbD ζ p| ≤ D) (iF : Integrable fun v => ang v * F v)
    (iY : Integrable fun v => ang v * (E v ^ 2 / F v)) (hl : 0 < lam) :
    lbI F E (fun p => |lbD ζ p|) ≤ lam * (4 * ((∫ v, ang v * F v) * ∫ v, ang v * (E v ^ 2 / F v))) +
      lam⁻¹ * lbI F F (fun p => lbD ζ p ^ 2) := by
  have hF1 : ∀ v, 0 ≤ F v := fun v => (hF0 v).le
  have hm : Measurable fun p : (Vec3 × Vec3) × Sphere2 => lbD ζ p ^ 2 := by
    have h : Measurable (lbD ζ) := ErrAux.measurable_collDiff hζ
    exact h.pow_const 2
  have hb : ∀ p, |lbD ζ p ^ 2| ≤ D ^ 2 := fun p => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hD p)).1 (abs_le.mp (hD p)).2
  have h1 := q2_bd (a := F) (b := fun v => E v ^ 2 / F v) (Ψ := fun _ => (1 : ℝ)) (S := 1) zero_le_one hF
    ((hE.pow_const 2).div hF) measurable_const hF1 (fun v => div_nonneg (sq_nonneg _) (hF1 v))
    (fun _ => le_of_eq abs_one) iF iY
  have h2 := q2_bd (sq_nonneg D) hF hF hm hF1 hF1 hb iF iF
  have h3 : lbI F E (fun p => |lbD ζ p|) ≤ lam * lbI F (fun v => E v ^ 2 / F v) (fun _ => (1 : ℝ)) +
      lam⁻¹ * lbI F F (fun p => lbD ζ p ^ 2) := by
    unfold lbI
    refine q2_lin2 (fun p => mul_nonneg (q2_ker hF1 hE0 p) (abs_nonneg _)) h1.1 h2.1 (fun p => ?_)
    have h4 := q2_young (hF0 p.1.2) hl (hE0 p.1.2) (abs_nonneg (lbD ζ p))
    rw [sq_abs] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (norm_nonneg (p.1.1 - p.1.2)) (hF1 p.1.1))
    have h6 : ‖p.1.1 - p.1.2‖ * (F p.1.1 * E p.1.2) * |lbD ζ p| =
      ‖p.1.1 - p.1.2‖ * F p.1.1 * (E p.1.2 * |lbD ζ p|) := by ring
    refine le_trans (le_of_eq h6) (le_trans h5 (le_of_eq ?_))
    first | ring1 | (beta_reduce; ring1)
  have h7 := mul_le_mul_of_nonneg_left h1.2 hl.le
  linarith only [h3, h7]

/-- The product `F E` with `|Δζ|`, where `E² / F` is integrable. -/
private lemma q2_mix {F E ζ : Vec3 → ℝ} {D y X K k k₂ : ℝ} (hF : Measurable F) (hE : Measurable E) (hζ : Measurable ζ)
    (hF0 : ∀ v, 0 < F v) (hE0 : ∀ v, 0 ≤ E v) (hD : ∀ p, |lbD ζ p| ≤ D) (iF : Integrable fun v => ang v * F v)
    (iY : Integrable fun v => ang v * (E v ^ 2 / F v)) (hy : (∫ v, ang v * (E v ^ 2 / F v)) ≤ y) (hy0 : 0 ≤ y) (hX : 0 ≤ X)
    (hA : (∫ v, ang v * F v) ≤ K) (hK : 0 ≤ K) (hW : lbI F F (fun p => lbD ζ p ^ 2) ≤ k * X) (hk : 0 ≤ k)
    (hk2 : k₂ = 4 * K + k) : lbI F E (fun p => |lbD ζ p|) ≤ 2 * (k₂ * (Real.sqrt y * Real.sqrt X)) := by
  have hY0 : 0 ≤ ∫ v, ang v * (E v ^ 2 / F v) :=
    integral_nonneg fun v => mul_nonneg (lb_ang_nonneg v) (div_nonneg (sq_nonneg _) (hF0 v).le)
  have hk0 : 0 ≤ k₂ := by linarith only [hk2, hK, hk]
  have h1 := q2_opt (I := lbI F E (fun p => |lbD ζ p|)) (mul_nonneg hk0 hy0) (mul_nonneg hk0 hX) (fun lam hl => by
    have h2 := q2_cs hF hE hζ hF0 hE0 hD iF iY hl
    have h3 : (∫ v, ang v * F v) * (∫ v, ang v * (E v ^ 2 / F v)) ≤ K * y := mul_le_mul hA hy hY0 hK
    have h4 : 4 * ((∫ v, ang v * F v) * ∫ v, ang v * (E v ^ 2 / F v)) ≤ k₂ * y := by
      have h5 := mul_nonneg hk hy0
      rw [hk2]
      linarith only [h3, h5]
    have h6 : lbI F F (fun p => lbD ζ p ^ 2) ≤ k₂ * X := by
      have h5 := mul_nonneg hK hX
      rw [hk2]
      linarith only [hW, h5]
    have h7 := mul_le_mul_of_nonneg_left h4 hl.le
    have h8 := mul_le_mul_of_nonneg_left h6 (inv_pos.mpr hl).le
    linarith only [h2, h7, h8])
  have e : Real.sqrt (k₂ * y) * Real.sqrt (k₂ * X) = k₂ * (Real.sqrt y * Real.sqrt X) := by
    rw [Real.sqrt_mul hk0, Real.sqrt_mul hk0]
    have h9 := Real.mul_self_sqrt hk0
    calc Real.sqrt k₂ * Real.sqrt y * (Real.sqrt k₂ * Real.sqrt X)
        = Real.sqrt k₂ * Real.sqrt k₂ * (Real.sqrt y * Real.sqrt X) := by ring
      _ = _ := by rw [h9]
  rw [e] at h1
  exact h1

/-- The split `|G| ≤ H + E`, and a factor `c` that is taken out. -/
private lemma q2_split {N Q F H E ζ : Vec3 → ℝ} {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {c D : ℝ} (hF : Measurable F)
    (hH : Measurable H) (hE : Measurable E) (hζ : Measurable ζ) (hN0 : ∀ v, 0 ≤ N v) (hQ0 : ∀ v, 0 ≤ Q v)
    (hQ : ∀ v, Q v ≤ H v + E v) (hF0 : ∀ v, 0 ≤ F v) (hH0 : ∀ v, 0 ≤ H v) (hE0 : ∀ v, 0 ≤ E v) (hΨ0 : ∀ p, 0 ≤ Ψ p)
    (hc : 0 ≤ c) (hdom : ∀ p : (Vec3 × Vec3) × Sphere2, N p.1.1 * Ψ p ≤ c * (F p.1.1 * |lbD ζ p|))
    (hD0 : 0 ≤ D) (hD : ∀ p, |lbD ζ p| ≤ D) (iF : Integrable fun v => ang v * F v) (iH : Integrable fun v => ang v * H v)
    (iE : Integrable fun v => ang v * E v) :
    lbI N Q Ψ ≤ c * (lbI F H (fun p => |lbD ζ p|) + lbI F E (fun p => |lbD ζ p|)) := by
  have hb : ∀ p, |(|lbD ζ p|)| ≤ D := fun p => by
    rw [abs_abs]
    exact hD p
  have h1 := q2_bd hD0 hF hH (q2_abs_meas hζ) hF0 hH0 hb iF iH
  have h2 := q2_bd hD0 hF hE (q2_abs_meas hζ) hF0 hE0 hb iF iE
  rw [mul_add]
  unfold lbI
  refine q2_lin2 (fun p => mul_nonneg (q2_ker hN0 hQ0 p) (hΨ0 p)) h1.1 h2.1 (fun p => ?_)
  have hf : 0 ≤ c * (F p.1.1 * |lbD ζ p|) := mul_nonneg hc (mul_nonneg (hF0 _) (abs_nonneg _))
  have h3 : N p.1.1 * Ψ p * Q p.1.2 ≤ c * (F p.1.1 * |lbD ζ p|) * (H p.1.2 + E p.1.2) :=
    mul_le_mul (hdom p) (hQ _) (hQ0 _) hf
  have h4 := mul_le_mul_of_nonneg_left h3 (norm_nonneg (p.1.1 - p.1.2))
  have h5 : ‖p.1.1 - p.1.2‖ * (N p.1.1 * Q p.1.2) * Ψ p = ‖p.1.1 - p.1.2‖ * (N p.1.1 * Ψ p * Q p.1.2) := by ring
  refine le_trans (le_of_eq h5) (le_trans h4 (le_of_eq ?_))
  first | ring1 | (beta_reduce; ring1)

/-! ### Moments of the Maxwellians in the box -/

private lemma q2_max_center (a : ℝ) (V : Vec3) (ϑ : ℝ) (v : Vec3) :
    maxwellian a V ϑ v = maxwellian a V ϑ V * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) := by
  have e0 : Real.exp (-(‖V - V‖ ^ 2) / (2 * ϑ)) = 1 := by simp
  rw [lb_max_eq a V ϑ v, lb_max_eq a V ϑ V, e0, mul_one]

private lemma q2_poly_exp {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) (v : Vec3) :
    ang v ^ k ≤ (k.factorial : ℝ) * (8 * Cb) ^ k * Real.exp ((1 + ‖v‖ ^ 2) / (8 * Cb)) := by
  have hc : (0 : ℝ) < 8 * Cb := by linarith only [hCb]
  have h1 := lb_one_le_ang v
  have hp : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by positivity
  have h2 : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by rw [lb_ang_eq v, Real.sq_sqrt hp]
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + ‖v‖ ^ 2) / (8 * Cb) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg hp hc.le
  have hxe : 8 * Cb * x = 1 + ‖v‖ ^ 2 := by
    rw [hx, mul_comm]
    first | exact div_mul_cancel₀ _ hc.ne' | (have hC1 : Cb ≠ 0 := (by linarith only [hCb] : 0 < Cb).ne'; field_simp)
  have h3 := Real.pow_div_factorial_le_exp x hx0 k
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hk] at h3
  have h4 : ang v ^ k ≤ (ang v ^ 2) ^ k :=
    pow_le_pow_left₀ (by linarith only [h1]) (by nlinarith only [h1]) k
  rw [h2, ← hxe, mul_pow] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (pow_pos hc k).le
  rw [← hx]
  linarith only [h4, h5]

private lemma q2_gauss_point {Cb L a ϑ : ℝ} {V : Vec3} (hCb : 1 ≤ Cb) (h : LbPar Cb a V ϑ) (hM0 : 0 ≤ maxwellian a V ϑ V)
    (hM : maxwellian a V ϑ V ≤ L) (k : ℕ) (v : Vec3) :
    ang v ^ k * maxwellian a V ϑ v ≤ L * ((k.factorial : ℝ) * (8 * Cb) ^ k * Real.exp (1 + Cb)) *
      Real.exp (-(‖v - 0‖ ^ 2) / (2 * (4 * Cb))) := by
  have hC0 : 0 < Cb := by linarith only [hCb]
  have hL : 0 ≤ L := hM0.trans hM
  have hϑ : 0 < ϑ := lt_of_lt_of_le (inv_pos.mpr hC0) h.t_lo
  have hϑ1 : ϑ ≤ Cb := h.t_hi
  have key : (1 + ‖v‖ ^ 2) / (8 * Cb) + -(‖v - V‖ ^ 2) / (2 * ϑ) ≤ (1 + Cb) + -(‖v - 0‖ ^ 2) / (2 * (4 * Cb)) := by
    rw [sub_zero]
    have hn : ‖v‖ ≤ ‖v - V‖ + Cb := by
      have h1 := norm_add_le (v - V) V
      rw [sub_add_cancel] at h1
      linarith only [h1, h.V_le]
    have hn2 := pow_le_pow_left₀ (norm_nonneg v) hn 2
    obtain ⟨m, hm⟩ : ∃ x, x = ‖v‖ := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ x, x = ‖v - V‖ := ⟨_, rfl⟩
    rw [← hm, ← hd] at hn2
    rw [← hm, ← hd]
    have h3 : m ^ 2 ≤ 2 * d ^ 2 + 2 * Cb ^ 2 := by nlinarith only [hn2, sq_nonneg (d - Cb)]
    have h4 : d ^ 2 / (2 * Cb) ≤ d ^ 2 / (2 * ϑ) :=
      div_le_div_of_nonneg_left (sq_nonneg d) (by linarith only [hϑ]) (by linarith only [hϑ1])
    obtain ⟨c, hc⟩ : ∃ x, x = Cb⁻¹ := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by rw [hc]; exact (inv_pos.mpr hC0).le
    have hcC : Cb * c = 1 := by rw [hc]; exact mul_inv_cancel₀ hC0.ne'
    have hc1 : c ≤ 1 := by nlinarith only [hcC, hCb, hc0]
    have e1 : (1 + m ^ 2) / (8 * Cb) = (c + m ^ 2 * c) / 8 := by rw [hc]; ring
    have e2 : d ^ 2 / (2 * Cb) = d ^ 2 * c / 2 := by rw [hc]; ring
    have e3 : -(m ^ 2) / (2 * (4 * Cb)) = -(m ^ 2 * c / 8) := by rw [hc]; ring
    have e4 : -(d ^ 2) / (2 * ϑ) = -(d ^ 2 / (2 * ϑ)) := by ring
    have h5 := mul_le_mul_of_nonneg_right h3 hc0
    have e5 : (2 * d ^ 2 + 2 * Cb ^ 2) * c = 2 * (d ^ 2 * c) + 2 * Cb := by
      have e6 : (2 * d ^ 2 + 2 * Cb ^ 2) * c = 2 * (d ^ 2 * c) + 2 * Cb * (Cb * c) := by ring
      rw [e6, hcC, mul_one]
    rw [e5] at h5
    rw [e2] at h4
    rw [e1, e3, e4]
    linarith only [h4, h5, hc1, hC0]
  have p1 := q2_poly_exp hCb k v
  have p2 := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-(‖v - V‖ ^ 2) / (2 * ϑ))).le
  have p3 : 0 ≤ maxwellian a V ϑ V * Real.exp (-(‖v - V‖ ^ 2) / (2 * ϑ)) := mul_nonneg hM0 (Real.exp_pos _).le
  have p4 := Real.exp_le_exp.mpr key
  rw [Real.exp_add ((1 + ‖v‖ ^ 2) / (8 * Cb)) (-(‖v - V‖ ^ 2) / (2 * ϑ)),
    Real.exp_add (1 + Cb) (-(‖v - 0‖ ^ 2) / (2 * (4 * Cb)))] at p4
  have p5 : 0 ≤ L * ((k.factorial : ℝ) * (8 * Cb) ^ k) := by positivity
  have p6 := mul_le_mul p1 p2 p3 (by positivity)
  have p7 := mul_le_mul_of_nonneg_left p4 p5
  rw [q2_max_center a V ϑ v]
  linarith only [p6, p7]

private lemma q2_dom {μ : Measure Vec3} {f h : Vec3 → ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v) (hh : Integrable h μ)
    (hle : ∀ v, f v ≤ h v) : Integrable f μ ∧ (∫ v, f v ∂μ) ≤ ∫ v, h v ∂μ := by
  have i : Integrable f μ := hh.mono' hf.aestronglyMeasurable (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]
    exact hle v)
  exact ⟨i, integral_mono i hh fun v => hle v⟩

private lemma q2_dom_on {B : Set Vec3} (hB : MeasurableSet B) {f h : Vec3 → ℝ} (hf : Measurable f) (h0 : ∀ v, 0 ≤ f v)
    (hh : Integrable h (volume.restrict B)) (hle : ∀ v ∈ B, f v ≤ h v) :
    Integrable f (volume.restrict B) ∧ (∫ v in B, f v) ≤ ∫ v in B, h v := by
  have ae : ∀ᵐ v ∂volume.restrict B, f v ≤ h v := ae_restrict_of_forall_mem hB hle
  have i : Integrable f (volume.restrict B) := hh.mono' hf.aestronglyMeasurable (ae.mono fun v hv => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]
    exact hv)
  exact ⟨i, integral_mono_ae i hh ae⟩

private lemma q2_moments {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), LbPar Cb a V ϑ →
      Integrable (fun v => ang v ^ k * maxwellian a V ϑ v) ∧ (∫ v, ang v ^ k * maxwellian a V ϑ v) ≤ K := by
  obtain ⟨L, hL1, hL⟩ := lb_max hCb
  have hC0 : 0 < Cb := by linarith only [hCb]
  have hint : Integrable (fun v : Vec3 => Real.exp (-(‖v - 0‖ ^ 2) / (2 * (4 * Cb)))) := by
    obtain ⟨m₀, hm₀⟩ : ∃ x, x = maxwellian 1 (0 : Vec3) (4 * Cb) 0 := ⟨_, rfl⟩
    have hm0 : 0 < m₀ := by
      rw [hm₀, lb_max_eq]
      positivity
    have h := (gauss_int (θ := 4 * Cb) (by linarith only [hC0])).const_mul m₀⁻¹
    refine h.congr (Eventually.of_forall fun v => ?_)
    show m₀⁻¹ * maxwellian 1 0 (4 * Cb) v = Real.exp (-(‖v - 0‖ ^ 2) / (2 * (4 * Cb)))
    rw [q2_max_center 1 0 (4 * Cb) v, ← hm₀, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
  obtain ⟨D, hD⟩ : ∃ x, x = L * ((k.factorial : ℝ) * (8 * Cb) ^ k * Real.exp (1 + Cb)) := ⟨_, rfl⟩
  refine ⟨max 1 (∫ v : Vec3, D * Real.exp (-(‖v - 0‖ ^ 2) / (2 * (4 * Cb)))), le_max_left _ _, fun a V ϑ h => ?_⟩
  have hM := hL a V ϑ h
  have h1 := q2_dom (μ := volume) (f := fun v => ang v ^ k * maxwellian a V ϑ v) ((lb_ang_meas.pow_const k).mul hM.1)
    (fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) k) (hM.2 v).1.le) (hint.const_mul D) (fun v => by
      rw [hD]
      exact q2_gauss_point hCb h (hM.2 V).1.le (hM.2 V).2.1 k v)
  exact ⟨h1.1, h1.2.trans (le_max_right _ _)⟩

private lemma q2_gas_moment {P : Loc} {a ϑ K : ℝ} {V : Vec3} (k : ℕ) (hP : Measurable P.ψ) (h1 : ∀ v, |P.ψ v| ≤ 1)
    (hMm : Measurable (maxwellian a V ϑ)) (hM : ∀ v, 0 < maxwellian a V ϑ v)
    (hi : Integrable fun v => ang v ^ k * maxwellian a V ϑ v) (hK : (∫ v, ang v ^ k * maxwellian a V ϑ v) ≤ K) :
    Integrable (fun v => ang v ^ k * P.locGas a V ϑ v) ∧ (∫ v, ang v ^ k * P.locGas a V ϑ v) ≤ Real.exp 1 * K := by
  have hm : Measurable (P.locGas a V ϑ) := hMm.mul (Real.measurable_exp.comp hP)
  have h := q2_dom (μ := volume) (f := fun v => ang v ^ k * P.locGas a V ϑ v) ((lb_ang_meas.pow_const k).mul hm)
    (fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) k) (mul_pos (hM v) (Real.exp_pos _)).le) (hi.const_mul (Real.exp 1))
    (fun v => by
      have h2 := mul_le_mul_of_nonneg_left (q2_exp_cmp (hM v) (h1 v)).1 (pow_nonneg (lb_ang_nonneg v) k)
      have h3 : ang v ^ k * P.locGas a V ϑ v = ang v ^ k * (maxwellian a V ϑ v * Real.exp (P.ψ v)) := rfl
      rw [h3]
      linarith only [h2])
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hK (Real.exp_pos 1).le

/-! ### The split of `g - F` -/

private noncomputable def q2H (B : Set Vec3) (g F : Vec3 → ℝ) (v : Vec3) : ℝ :=
  B.indicator (fun v => if 2 * F v ≤ g v then g v - F v else 0) v + Bᶜ.indicator (fun v => |g v - F v|) v

private noncomputable def q2E (B : Set Vec3) (g F : Vec3 → ℝ) (v : Vec3) : ℝ :=
  B.indicator (fun v => if 2 * F v ≤ g v then 0 else |g v - F v|) v

private lemma q2_cases (B : Set Vec3) (g F : Vec3 → ℝ) (v : Vec3) :
    (v ∈ B ∧ 2 * F v ≤ g v ∧ q2H B g F v = g v - F v ∧ q2E B g F v = 0) ∨
    (v ∈ B ∧ ¬ 2 * F v ≤ g v ∧ q2H B g F v = 0 ∧ q2E B g F v = |g v - F v|) ∨
    (v ∉ B ∧ q2H B g F v = |g v - F v| ∧ q2E B g F v = 0) := by
  by_cases hv : v ∈ B
  · by_cases h : 2 * F v ≤ g v
    · exact Or.inl ⟨hv, h, by simp [q2H, Set.indicator, hv, h], by simp [q2E, Set.indicator, hv, h]⟩
    · exact Or.inr (Or.inl ⟨hv, h, by simp [q2H, Set.indicator, hv, h], by simp [q2E, Set.indicator, hv, h]⟩)
  · exact Or.inr (Or.inr ⟨hv, by simp [q2H, Set.indicator, hv], by simp [q2E, Set.indicator, hv]⟩)

private lemma q2_point {B : Set Vec3} {g F : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v) (hF : ∀ v, 0 < F v) (v : Vec3) :
    0 ≤ q2H B g F v ∧ 0 ≤ q2E B g F v ∧ g v ≤ 2 * F v + q2H B g F v ∧ |g v - F v| ≤ q2H B g F v + q2E B g F v ∧
      q2H B g F v ≤ |g v - F v| ∧ q2E B g F v ≤ F v ∧ |g v - F v| ≤ g v + F v := by
  have h1 := hg v
  have h2 := hF v
  have h3 : |g v - F v| ≤ g v + F v := abs_le.mpr ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
  have h4 := abs_nonneg (g v - F v)
  have h5 := le_abs_self (g v - F v)
  rcases q2_cases B g F v with ⟨_, h, e1, e2⟩ | ⟨_, h, e1, e2⟩ | ⟨_, e1, e2⟩
  · have h6 : |g v - F v| = g v - F v := abs_of_nonneg (by linarith only [h, h2])
    rw [e1, e2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h3⟩ <;> linarith only [h, h1, h2, h3, h4, h5, h6]
  · have h6 : g v < 2 * F v := not_le.mp h
    have h7 : |g v - F v| ≤ F v := abs_le.mpr ⟨by linarith only [h1], by linarith only [h6]⟩
    rw [e1, e2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h3⟩ <;> linarith only [h1, h2, h3, h4, h5, h6, h7]
  · rw [e1, e2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h3⟩ <;> linarith only [h1, h2, h3, h4, h5]

private lemma q2_G_meas {g F : Vec3 → ℝ} (hg : Measurable g) (hF : Measurable F) : Measurable fun v => |g v - F v| := by
  have h : Measurable fun v => g v - F v := hg.sub hF
  exact continuous_abs.measurable.comp h

private lemma q2_H_meas {B : Set Vec3} {g F : Vec3 → ℝ} (hB : MeasurableSet B) (hg : Measurable g) (hF : Measurable F) :
    Measurable (q2H B g F) := by
  have h1 : Measurable fun v => if 2 * F v ≤ g v then g v - F v else 0 :=
    Measurable.ite (lb_set_meas hg hF) (hg.sub hF) measurable_const
  exact (h1.indicator hB).add ((q2_G_meas hg hF).indicator hB.compl)

private lemma q2_E_meas {B : Set Vec3} {g F : Vec3 → ℝ} (hB : MeasurableSet B) (hg : Measurable g) (hF : Measurable F) :
    Measurable (q2E B g F) := by
  have h1 : Measurable fun v => if 2 * F v ≤ g v then 0 else |g v - F v| :=
    Measurable.ite (lb_set_meas hg hF) measurable_const (q2_G_meas hg hF)
  exact h1.indicator hB

private lemma q2_E_int {B : Set Vec3} {g F : Vec3 → ℝ} (hB : MeasurableSet B)
    (hY : Integrable (lbYi g F) (volume.restrict B)) :
    Integrable (fun v => ang v * (q2E B g F v ^ 2 / F v)) ∧
      (∫ v, ang v * (q2E B g F v ^ 2 / F v)) = lbY (volume.restrict B) g F := by
  have e : (fun v => ang v * (q2E B g F v ^ 2 / F v)) = B.indicator (lbYi g F) := by
    funext v
    rcases q2_cases B g F v with ⟨hv, h, _, e2⟩ | ⟨hv, h, _, e2⟩ | ⟨hv, _, e2⟩
    · rw [e2]
      simp [Set.indicator, hv, lbYi, h]
    · rw [e2, sq_abs]
      simp [Set.indicator, hv, lbYi, h]
    · rw [e2]
      simp [Set.indicator, hv]
  rw [e]
  exact ⟨(integrable_indicator_iff hB).mpr hY, integral_indicator hB⟩

private lemma q2_glue {B : Set Vec3} {f : Vec3 → ℝ} (h1 : Integrable f (volume.restrict B))
    (h2 : Integrable f (volume.restrict Bᶜ)) : Integrable f := by
  have h3 : IntegrableOn f B := h1
  have h4 : IntegrableOn f Bᶜ := h2
  have h5 := h3.union h4
  rw [Set.union_compl_self] at h5
  exact integrableOn_univ.mp h5

/-! ### Outside of the ball -/

private lemma q2_out {R : ℝ} {g : Vec3 → ℝ} {v : Vec3} (hv : v ∉ ballB R g) : R * bulkRadius g < ‖v - bulkCenter g‖ := by
  by_contra h
  apply hv
  show v ∈ Metric.closedBall (bulkCenter g) (R * bulkRadius g)
  rw [mem_closedBall_iff_norm]
  exact not_lt.mp h

private lemma q2_far {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) (hR : 2 * Ct ^ 2 ≤ R)
    {v : Vec3} (hv : v ∉ ballB R g) : R ≤ 2 * Ct * ang v := by
  have hC : 0 < Ct := by linarith only [hc.two_le]
  have h1 := (q2_out hv).le
  have h2 : 1 ≤ Ct * bulkRadius g := by
    have h3 := mul_le_mul_of_nonneg_left hc.rad_lo hC.le
    rw [mul_inv_cancel₀ hC.ne'] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left h1 hC.le
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith only [hc.one_le_R] : 0 ≤ R)
  have h6 : ‖v - bulkCenter g‖ ≤ ang v + Ct := by
    have h7 := norm_sub_le v (bulkCenter g)
    linarith only [h7, hc.center, lb_norm_le v]
  have h8 := mul_le_mul_of_nonneg_left h6 hC.le
  nlinarith only [h4, h5, h8, hR]

private lemma q2_tail_g {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) :
    Integrable (fun v => ang v * g v) (volume.restrict (ballB R g)ᶜ) ∧ (∫ v in (ballB R g)ᶜ, ang v * g v) ≤ Ct * t := by
  obtain ⟨hgm, hg0, _⟩ := lb_velfin hc.fin
  have hC : 0 < Ct := by linarith only [hc.two_le]
  have hr : 0 < bulkRadius g := lt_of_lt_of_le (inv_pos.mpr hC) hc.rad_lo
  have hR := hc.one_le_R
  have hf : Measurable fun v => ang v * g v := lb_ang_meas.mul hgm
  have hf0 : ∀ v, 0 ≤ ang v * g v := fun v => mul_nonneg (lb_ang_nonneg v) (hg0 v)
  have hsub : (ballB R g)ᶜ ⊆ {v : Vec3 | 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖} := by
    intro v hv
    have h1 := q2_out (R := R) (g := g) (v := v) hv
    have h2 : 0 ≤ R * bulkRadius g := mul_nonneg (by linarith only [hR]) hr.le
    show 1 / 2 * R * bulkRadius g ≤ ‖v - bulkCenter g‖
    nlinarith only [h1, h2]
  have h := (lintegral_mono_set hsub).trans hc.tail
  have hX : 0 ≤ Ct * t := mul_nonneg hC.le (lb_t_nonneg hc)
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hX h

private lemma q2_tail_F {Ct ε R t K : ℝ} {q n : ℕ} {P : Loc} {g F : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g)
    (hR : 2 * Ct ^ 2 ≤ R) (hF : Measurable F) (hF0 : ∀ v, 0 < F v) (hi : Integrable fun v => ang v ^ (n + 1) * F v)
    (hK : (∫ v, ang v ^ (n + 1) * F v) ≤ K) (hK0 : 0 ≤ K) :
    (∫ v in (ballB R g)ᶜ, ang v * F v) ≤ (2 * Ct) ^ n * K * t := by
  have hC : 0 < Ct := by linarith only [hc.two_le]
  have hR0 : 0 < R := by linarith only [hc.one_le_R]
  have hRn : 0 < R ^ n := pow_pos hR0 n
  have hCn : 0 ≤ (2 * Ct) ^ n := by positivity
  have h0 : ∀ v, 0 ≤ ang v ^ (n + 1) * F v := fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) _) (hF0 v).le
  have h1 := (q2_dom_on (h := fun v => (2 * Ct) ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * F v)) (lb_ball_meas R g).compl
    (lb_ang_meas.mul hF) (fun v => mul_nonneg (lb_ang_nonneg v) (hF0 v).le)
    ((hi.const_mul ((2 * Ct) ^ n * (R ^ n)⁻¹)).mono_measure Measure.restrict_le_self) (fun v hv => by
      have p : R ^ n ≤ (2 * Ct) ^ n * ang v ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hR0.le (q2_far hc hR hv) n
      have p2 := mul_le_mul_of_nonneg_right p (inv_pos.mpr hRn).le
      rw [mul_inv_cancel₀ hRn.ne'] at p2
      have p3 := mul_le_mul_of_nonneg_left p2 (mul_nonneg (lb_ang_nonneg v) (hF0 v).le)
      have e : ang v * F v * ((2 * Ct) ^ n * ang v ^ n * (R ^ n)⁻¹) =
        (2 * Ct) ^ n * (R ^ n)⁻¹ * (ang v ^ (n + 1) * F v) := by ring
      rw [e, mul_one] at p3
      exact p3)).2
  rw [integral_const_mul] at h1
  have h2 : (∫ v in (ballB R g)ᶜ, ang v ^ (n + 1) * F v) ≤ K :=
    (setIntegral_le_integral hi (Eventually.of_forall h0)).trans hK
  have h3 : (2 * Ct) ^ n * (R ^ n)⁻¹ ≤ (2 * Ct) ^ n * t := mul_le_mul_of_nonneg_left hc.t_lo hCn
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCn (inv_pos.mpr hRn).le)
  have h5 := mul_le_mul_of_nonneg_right h3 hK0
  change (∫ v in (ballB R g)ᶜ, ang v * F v) ≤ _ at h1
  linarith only [h1, h4, h5]

/-! ### The numbers at the point -/

private lemma q2_ang_pow (v : Vec3) {k : ℕ} (hk : 1 ≤ k) : ang v ≤ ang v ^ k := by
  have h := pow_le_pow_right₀ (lb_one_le_ang v) hk
  rw [pow_one] at h
  exact h

/-- The integrals of the parts of `g - F`. -/
private lemma q2_parts {Ct ε R t T : ℝ} {q n : ℕ} {P : Loc} {g F : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g)
    (hF : Measurable F) (hF0 : ∀ v, 0 < F v) (hFi : Integrable F) (iF : Integrable fun v => ang v * F v)
    (hT : (∫ v in (ballB R g)ᶜ, ang v * F v) ≤ T * t) :
    Integrable (fun v => ang v * q2H (ballB R g) g F v) ∧ Integrable (fun v => ang v * q2E (ballB R g) g F v) ∧
    Integrable (fun v => ang v * |g v - F v|) ∧
    Integrable (fun v => ang v * min (ang v) (3 * Ct * R) ^ 3 * |g v - F v|) ∧
    Integrable (lbYi g F) (volume.restrict (ballB R g)) ∧
    (∫ v, ang v * q2H (ballB R g) g F v) ≤ lbJ (volume.restrict (ballB R g)) g F + (Ct + T) * t ∧
    (∫ v, ang v * min (ang v) (3 * Ct * R) ^ 3 * |g v - F v|) ≤
      (∫ v in ballB R g, ang v ^ (q + 4) * |g v - F v|) + (3 * Ct * R) ^ 3 * ((Ct + T) * t) := by
  obtain ⟨hgm, hg0, hgi⟩ := lb_velfin hc.fin
  have hB := lb_ball_meas R g
  obtain ⟨S, hS⟩ : ∃ x, x = 3 * Ct * R := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact mul_nonneg (by linarith only [hc.two_le]) (by linarith only [hc.one_le_R])
  have hSB : ∀ v ∈ ballB R g, ang v ≤ S := fun v hv => by
    rw [hS]
    exact lb_ang_ball hc hv
  have hSa : ∀ᵐ v ∂volume.restrict (ballB R g), ang v ≤ S := ae_restrict_of_forall_mem hB hSB
  have hpt := fun v => q2_point (B := ballB R g) hg0 hF0 v
  have hGm := q2_G_meas hgm hF
  have a0 : ∀ v, 0 ≤ ang v := lb_ang_nonneg
  have a1 : ∀ v, 1 ≤ ang v := lb_one_le_ang
  have hgr : Integrable g (volume.restrict (ballB R g)) := hgi.mono_measure Measure.restrict_le_self
  have hFr : Integrable F (volume.restrict (ballB R g)) := hFi.mono_measure Measure.restrict_le_self
  have hJ := lbJi_int hgm hF hg0 hF0 hgr hFr hSa
  have hY := lbYi_int hgm hF hg0 hF0 hgr hFr hSa
  obtain ⟨tg1, tg2⟩ := q2_tail_g hc
  have ig : Integrable fun v => ang v * g v := by
    refine q2_glue (B := ballB R g) ?_ tg1
    exact (q2_dom_on hB (lb_ang_meas.mul hgm) (fun v => mul_nonneg (a0 v) (hg0 v)) (hgr.const_mul S)
      (fun v hv => mul_le_mul_of_nonneg_right (hSB v hv) (hg0 v))).1
  have iFc : Integrable (fun v => ang v * F v) (volume.restrict (ballB R g)ᶜ) := iF.mono_measure Measure.restrict_le_self
  have iW : Integrable fun v => ang v * g v + ang v * F v := ig.add iF
  have iWc : Integrable (fun v => ang v * g v + ang v * F v) (volume.restrict (ballB R g)ᶜ) :=
    iW.mono_measure Measure.restrict_le_self
  have eW : (∫ v in (ballB R g)ᶜ, (ang v * g v + ang v * F v)) ≤ (Ct + T) * t := by
    rw [integral_add tg1 iFc]
    linarith only [tg2, hT]
  have hGW : ∀ v, ang v * |g v - F v| ≤ ang v * g v + ang v * F v := fun v => by
    have h := mul_le_mul_of_nonneg_left (hpt v).2.2.2.2.2.2 (a0 v)
    linarith only [h]
  have iG := (q2_dom (lb_ang_meas.mul hGm) (fun v => mul_nonneg (a0 v) (abs_nonneg _)) iW hGW).1
  have hHm := q2_H_meas hB hgm hF
  have hEm := q2_E_meas hB hgm hF
  have iH := (q2_dom (lb_ang_meas.mul hHm) (fun v => mul_nonneg (a0 v) (hpt v).1) iG
    (fun v => mul_le_mul_of_nonneg_left (hpt v).2.2.2.2.1 (a0 v))).1
  have iE := (q2_dom (lb_ang_meas.mul hEm) (fun v => mul_nonneg (a0 v) (hpt v).2.1) iF
    (fun v => mul_le_mul_of_nonneg_left (hpt v).2.2.2.2.2.1 (a0 v))).1
  have m0 : ∀ v, 0 ≤ min (ang v) S := fun v => le_min (a0 v) hS0
  have mS : ∀ v, ang v * min (ang v) S ^ 3 * |g v - F v| ≤ S ^ 3 * (ang v * g v + ang v * F v) := fun v => by
    have h1 : min (ang v) S ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (m0 v) (min_le_right _ _) 3
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (a0 v) (abs_nonneg (g v - F v)))
    have h3 := mul_le_mul_of_nonneg_left (hGW v) (pow_nonneg hS0 3)
    linarith only [h2, h3]
  have hMm : Measurable fun v => ang v * min (ang v) S ^ 3 * |g v - F v| :=
    (lb_ang_meas.mul ((lb_ang_meas.min measurable_const).pow_const 3)).mul hGm
  have hM0 : ∀ v, 0 ≤ ang v * min (ang v) S ^ 3 * |g v - F v| := fun v =>
    mul_nonneg (mul_nonneg (a0 v) (pow_nonneg (m0 v) 3)) (abs_nonneg _)
  have iM := (q2_dom hMm hM0 (iW.const_mul (S ^ 3)) mS).1
  refine ⟨iH, iE, iG, iM, hY, ?_, ?_⟩
  · rw [show (∫ v, ang v * q2H (ballB R g) g F v) = _ from (integral_add_compl hB iH).symm]
    have h1 := (q2_dom_on hB (lb_ang_meas.mul hHm) (fun v => mul_nonneg (a0 v) (hpt v).1) hJ (fun v _ => by
      show ang v * q2H (ballB R g) g F v ≤ lbJi g F v
      rcases q2_cases (ballB R g) g F v with ⟨_, h, e1, _⟩ | ⟨_, h, e1, _⟩ | ⟨hv, _, _⟩
      · rw [e1]
        simp only [lbJi, if_pos h]
        exact mul_le_mul_of_nonneg_right (q2_ang_pow v (by norm_num)) (by linarith only [h, hF0 v])
      · rw [e1, mul_zero]
        exact lbJi_nonneg hF0 v
      · contradiction)).2
    have h2 := (q2_dom_on hB.compl (lb_ang_meas.mul hHm) (fun v => mul_nonneg (a0 v) (hpt v).1) iWc (fun v _ =>
      (mul_le_mul_of_nonneg_left (hpt v).2.2.2.2.1 (a0 v)).trans (hGW v))).2
    unfold lbJ
    linarith only [h1, h2, eW]
  · rw [← integral_add_compl hB iM]
    have iQ := (q2_dom_on hB ((lb_ang_meas.pow_const (q + 4)).mul hGm)
      (fun v => mul_nonneg (pow_nonneg (a0 v) _) (abs_nonneg _)) ((hgr.add hFr).const_mul (S ^ (q + 4))) (fun v hv =>
        mul_le_mul (pow_le_pow_left₀ (a0 v) (hSB v hv) _) (hpt v).2.2.2.2.2.2 (abs_nonneg _) (pow_nonneg hS0 _))).1
    have h1 := (q2_dom_on hB hMm hM0 iQ (fun v _ => by
      have h3 : min (ang v) S ^ 3 ≤ ang v ^ 3 := pow_le_pow_left₀ (m0 v) (min_le_left _ _) 3
      have h4 := mul_le_mul_of_nonneg_left h3 (a0 v)
      have h5 : ang v ^ 4 ≤ ang v ^ (q + 4) := pow_le_pow_right₀ (a1 v) (by omega)
      have h6 : ang v * ang v ^ 3 = ang v ^ 4 := by ring
      exact mul_le_mul_of_nonneg_right (by linarith only [h4, h5, h6]) (abs_nonneg _))).2
    change _ ≤ ∫ v in ballB R g, ang v ^ (q + 4) * |g v - F v| at h1
    have h2 := (q2_dom_on hB.compl hMm hM0 (iWc.const_mul (S ^ 3)) (fun v _ => mS v)).2
    rw [integral_const_mul] at h2
    have h7 := mul_le_mul_of_nonneg_left eW (pow_nonneg hS0 3)
    linarith only [h1, h2, h7]

private lemma q2_root {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) :
    Real.sqrt t ≤ Ct ∧ R ^ 3 * t ≤ Ct * Real.sqrt t ∧ Real.sqrt t * Real.sqrt t = t := by
  have ht := lb_t_nonneg hc
  have hC := hc.two_le
  have e := Real.mul_self_sqrt ht
  have h0 : t ≤ Ct := by
    have h := lb_pow_t hc (k := 0) (by omega)
    rw [pow_zero, one_mul] at h
    exact h
  have h6 := lb_pow_t hc (k := 6) (by omega)
  have hCC : Ct ≤ Ct ^ 2 := by nlinarith only [hC]
  refine ⟨q2_sq_le (by linarith only [hC]) ?_, ?_, e⟩
  · rw [Real.sq_sqrt ht]
    linarith only [h0, hCC]
  · have h1 : R ^ 3 * Real.sqrt t ≤ Ct := by
      refine q2_sq_le (by linarith only [hC]) ?_
      have e2 : (R ^ 3 * Real.sqrt t) ^ 2 = R ^ 6 * (Real.sqrt t * Real.sqrt t) := by ring
      rw [e2, e]
      linarith only [h6, hCC]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg t)
    have e3 : R ^ 3 * Real.sqrt t * Real.sqrt t = R ^ 3 * t := by rw [mul_assoc, e]
    rw [e3] at h2
    exact h2

/-- The difference of the test function. -/
private lemma q2_zeta {ζ : Vec3 → ℝ} {L S : ℝ} (hL : 0 ≤ L) (hS : 1 ≤ S) (hz : ∀ v, |ζ v| ≤ L * min (ang v) S ^ 3)
    (p : (Vec3 × Vec3) × Sphere2) :
    |lbD ζ p| ≤ 129 * L * (min (ang p.1.1) S ^ 3 + min (ang p.1.2) S ^ 3) := by
  have e : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x => by exact_mod_cast Real.rpow_natCast x 3
  have h := ErrAux.collDiff_abs_le (φ := ζ) (L := L) (Rc := S) (m := 3) hL hS (by norm_num) (by norm_num)
    (fun v => by rw [e]; exact hz v) p.1.1 p.1.2 p.2
  simp only [e] at h
  exact h

/-- `|F - M| ≤ C ε R^q F`. -/
private lemma q2_FM {Ct ε R t : ℝ} {q n : ℕ} {P : Loc} {g : Vec3 → ℝ} (hc : LbCtx Ct q n ε R t P g) {a ϑ : ℝ} {V : Vec3}
    (hM : ∀ v, 0 < maxwellian a V ϑ v) (v : Vec3) :
    |P.locGas a V ϑ v - maxwellian a V ϑ v| ≤ 4 * Ct * 2 ^ q * Real.exp 1 * (ε * R ^ q) * P.locGas a V ϑ v := by
  have hC : 0 ≤ Ct := by linarith only [hc.two_le]
  have hε := hc.eps_pos.le
  have hR : 0 ≤ R := by linarith only [hc.one_le_R]
  obtain ⟨_, h2, h3⟩ := q2_exp_cmp (hM v) (hc.psi_one v)
  have h4 : |P.ψ v| ≤ Ct * ε * (2 * R) ^ q := (hc.psi_ang v).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (angCut_nonneg R v) (angCut_le_R hc.one_le_R v) q) (mul_nonneg hC hε))
  have h5 : 4 * |P.ψ v| * maxwellian a V ϑ v ≤ 4 * (Ct * ε * (2 * R) ^ q) * maxwellian a V ϑ v :=
    mul_le_mul_of_nonneg_right (by linarith only [h4]) (hM v).le
  have h6 : 0 ≤ 4 * (Ct * ε * (2 * R) ^ q) := by positivity
  have h7 := mul_le_mul_of_nonneg_left h2 h6
  have e : 4 * (Ct * ε * (2 * R) ^ q) * (Real.exp 1 * (maxwellian a V ϑ v * Real.exp (P.ψ v))) =
      4 * Ct * 2 ^ q * Real.exp 1 * (ε * R ^ q) * (maxwellian a V ϑ v * Real.exp (P.ψ v)) := by
    rw [mul_pow]
    ring
  rw [e] at h7
  exact h3.trans (h5.trans h7)

/-- All five integrals from the numbers. The constant depends on `K`, `L` and `Ct`. -/
private lemma q2_five {K L Ct ε R t X j y : ℝ} {q : ℕ} {P : Loc} {g F M H E ζ : Vec3 → ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hCt : 1 ≤ Ct) (hε : 0 ≤ ε) (hR : 1 ≤ R) (ht : 0 ≤ t) (hX : 0 ≤ X) (hj : 0 ≤ j) (hy0 : 0 ≤ y)
    (hψ : Measurable P.ψ) (hψ1 : ∀ (v w : Vec3) (σ : Sphere2), |collDiff P.ψ v w σ.1| ≤ 1 / 2)
    (hψ2 : ∀ (v w : Vec3) (σ : Sphere2), |collDiff P.ψ v w σ.1| ≤ Ct * ε * R ^ q)
    (hg : Measurable g) (hF : Measurable F) (hH : Measurable H) (hE : Measurable E) (hζ : Measurable ζ)
    (hg0 : ∀ v, 0 ≤ g v) (hF0 : ∀ v, 0 < F v) (hH0 : ∀ v, 0 ≤ H v) (hE0 : ∀ v, 0 ≤ E v)
    (hgle : ∀ v, g v ≤ 2 * F v + H v) (hQ : ∀ v, |g v - F v| ≤ H v + E v)
    (hFM : ∀ v, |F v - M v| ≤ K * (ε * R ^ q) * F v)
    (hFF : ∀ (v w : Vec3) (σ : Sphere2), F (vPost v w σ.1) * F (wPost v w σ.1) ≤ 2 * (F v * F w))
    (iF : Integrable fun v => ang v * F v) (iH : Integrable fun v => ang v * H v) (iE : Integrable fun v => ang v * E v)
    (iY : Integrable fun v => ang v * (E v ^ 2 / F v)) (iG : Integrable fun v => ang v * |g v - F v|)
    (iM : Integrable fun v => ang v * min (ang v) (3 * Ct * R) ^ 3 * |g v - F v|)
    (bF : (∫ v, ang v * F v) ≤ K) (bH : (∫ v, ang v * H v) ≤ K) (bH2 : (∫ v, ang v * H v) ≤ K * (j + t))
    (bY : (∫ v, ang v * (E v ^ 2 / F v)) ≤ y) (bG : (∫ v, ang v * |g v - F v|) ≤ K * Real.sqrt t)
    (bM : (∫ v, ang v * min (ang v) (3 * Ct * R) ^ 3 * |g v - F v|) ≤ K * Real.sqrt t)
    (hz : ∀ v, |ζ v| ≤ L * min (ang v) (3 * Ct * R) ^ 3) (hζX : (∫ v, ang v * F v * ζ v ^ 2) ≤ L * X)
    {C : ℝ} (hC1 : 4 * (48 * (L * K)) + 20 * (258 * L * (3 * Ct) ^ 3) ^ 2 * K ^ 2 ≤ C)
    (hC2 : (Ct + K) * (4 * (258 * L * (3 * Ct) ^ 3) * K ^ 2 + 2 * (4 * K + 48 * (L * K))) ≤ C)
    (hC3 : 516 * L * K ^ 2 ≤ C) :
    lbI g g (fun p => lbD ζ p ^ 2) ≤ C * (X + R ^ 7 * (j + t)) ∧
    lbI F (fun v => |g v - F v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤
      C * (ε * R ^ (q + 4) * (j + t + Real.sqrt y * Real.sqrt X)) ∧
    lbI (fun v => |g v - F v|) (fun v => |g v - F v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤ C * t ∧
    lbI (fun v => |g v - F v|) (fun v => |g v - F v|) (fun p => |lbD ζ p|) ≤ C * t ∧
    lbI (fun v => |F v - M v|) (fun v => |g v - F v|) (fun p => |lbD ζ p|) ≤
      C * (ε * R ^ (q + 4) * (j + t + Real.sqrt y * Real.sqrt X)) := by
  have hF1 : ∀ v, 0 ≤ F v := fun v => (hF0 v).le
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hCt0 : 0 ≤ Ct := by linarith only [hCt]
  have hCR : 1 ≤ Ct * R := one_le_mul_of_one_le_of_one_le hCt hR
  have hS : 1 ≤ 3 * Ct * R := by linarith only [hCR]
  have hS0 : 0 ≤ 3 * Ct * R := by linarith only [hS]
  obtain ⟨D, hD⟩ : ∃ x, x = 258 * L * (3 * Ct) ^ 3 * R ^ 3 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have m0 : ∀ v, 0 ≤ min (ang v) (3 * Ct * R) := fun v => le_min (lb_ang_nonneg v) hS0
  have mS : ∀ v, min (ang v) (3 * Ct * R) ^ 3 ≤ (3 * Ct * R) ^ 3 := fun v =>
    pow_le_pow_left₀ (m0 v) (min_le_right _ _) 3
  have hDz := q2_zeta hL hS hz
  have hDb : ∀ p, |lbD ζ p| ≤ D := fun p => by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (mS p.1.1) (mS p.1.2)) (by positivity : 0 ≤ 129 * L)
    have e : 129 * L * ((3 * Ct * R) ^ 3 + (3 * Ct * R) ^ 3) = D := by rw [hD]; ring
    rw [e] at h1
    exact (hDz p).trans h1
  have hA0 : 0 ≤ ∫ v, ang v * F v := integral_nonneg fun v => mul_nonneg (lb_ang_nonneg v) (hF1 v)
  have hh0 : 0 ≤ ∫ v, ang v * H v := integral_nonneg fun v => mul_nonneg (lb_ang_nonneg v) (hH0 v)
  have hG0 : 0 ≤ ∫ v, ang v * |g v - F v| := integral_nonneg fun v => mul_nonneg (lb_ang_nonneg v) (abs_nonneg _)
  have hs : 0 ≤ j + t := add_nonneg hj ht
  have hr : 0 ≤ Real.sqrt y * Real.sqrt X := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hLK : 0 ≤ 48 * (L * K) := by positivity
  -- the integral with `F F_*`
  have hW : lbI F F (fun p => lbD ζ p ^ 2) ≤ 48 * (L * K) * X := by
    have h1 := q2_ff (S := L * (3 * Ct * R) ^ 3) hF hζ hF1
      (fun v => (hz v).trans (mul_le_mul_of_nonneg_left (mS v) hL)) hFF iF
    have h2 := mul_le_mul hζX bF hA0 (mul_nonneg hL hX)
    linarith only [h1, h2]
  have r1 := q2_num1 (q2_first hg hF hH hζ hg0 hF1 hH0 hgle hDb iF iH) hW hA0 bF hh0 bH bH2 hD hR hs hK hX hLK hC1
  -- the integrals with `F |G|`
  have hFH := (q2_bd hD0 hF hH (q2_abs_meas hζ) hF1 hH0 (fun p => by
    rw [abs_abs]
    exact hDb p) iF iH).2
  have hFE := q2_mix hF hE hζ hF0 hE0 hDb iF iY bY hy0 hX bF hK hW hLK rfl
  have hKd : 0 ≤ 258 * L * (3 * Ct) ^ 3 := by positivity
  have hk2 : 0 ≤ 4 * K + 48 * (L * K) := by linarith only [hK, hLK]
  have hN : 0 ≤ 4 * (258 * L * (3 * Ct) ^ 3) * K ^ 2 + 2 * (4 * K + 48 * (L * K)) := by positivity
  have hεR : 0 ≤ ε * R ^ q := by positivity
  have two : ∀ (k I : ℝ), 0 ≤ k → k ≤ Ct + K →
      I ≤ k * (ε * R ^ q) * (lbI F H (fun p => |lbD ζ p|) + lbI F E (fun p => |lbD ζ p|)) →
      I ≤ C * (ε * R ^ (q + 4) * (j + t + Real.sqrt y * Real.sqrt X)) := fun k I hk hkC hI =>
    q2_num2 hI rfl hFH hFE bF hh0 bH2 hD hKd hR hs hr hε hk hk2 hA0 hK ((mul_le_mul_of_nonneg_right hkC hN).trans hC2)
  have r2 : lbI F (fun v => |g v - F v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤
      C * (ε * R ^ (q + 4) * (j + t + Real.sqrt y * Real.sqrt X)) := by
    refine two Ct _ hCt0 (by linarith only [hK]) ?_
    refine q2_split hF hH hE hζ hF1 (fun v => abs_nonneg _) hQ hF1 hH0 hE0
      (fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hCt0 hεR) (fun p => ?_) hD0 hDb iF iH iE
    have h1 : |lbD P.ψ p| ≤ Ct * (ε * R ^ q) := by
      have h2 : |lbD P.ψ p| ≤ Ct * ε * R ^ q := hψ2 p.1.1 p.1.2 p.2
      linarith only [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hF1 p.1.1) (abs_nonneg (lbD ζ p)))
    linarith only [h3]
  have r5 : lbI (fun v => |F v - M v|) (fun v => |g v - F v|) (fun p => |lbD ζ p|) ≤
      C * (ε * R ^ (q + 4) * (j + t + Real.sqrt y * Real.sqrt X)) := by
    refine two K _ hK (by linarith only [hCt0]) ?_
    refine q2_split hF hH hE hζ (fun v => abs_nonneg _) (fun v => abs_nonneg _) hQ hF1 hH0 hE0
      (fun p => abs_nonneg _) (mul_nonneg hK hεR) (fun p => ?_) hD0 hDb iF iH iE
    have h3 := mul_le_mul_of_nonneg_right (hFM p.1.1) (abs_nonneg (lbD ζ p))
    linarith only [h3]
  -- the integrals with `|G| |G_*|`
  have quad : ∀ Ψ : (Vec3 × Vec3) × Sphere2 → ℝ, Measurable Ψ → (∀ p, |Ψ p| ≤ |lbD ζ p|) →
      lbI (fun v => |g v - F v|) (fun v => |g v - F v|) Ψ ≤ C * t := by
    intro Ψ hΨ hΨb
    have hGm := q2_G_meas hg hF
    have h1 := (q2_bilin (μ := fun v => min (ang v) (3 * Ct * R) ^ 3) (S := 129 * L) (by positivity) hGm hGm hΨ
      (fun v => abs_nonneg _) (fun v => abs_nonneg _) (fun v => pow_nonneg (m0 v) 3)
      (fun p => (hΨb p).trans (hDz p)) iG iM iG iM).2
    have h2 := mul_le_mul bM bG hG0 (mul_nonneg hK (Real.sqrt_nonneg t))
    have e : K * Real.sqrt t * (K * Real.sqrt t) = K ^ 2 * t := by
      have h3 := Real.mul_self_sqrt ht
      calc K * Real.sqrt t * (K * Real.sqrt t) = K ^ 2 * (Real.sqrt t * Real.sqrt t) := by ring
        _ = K ^ 2 * t := by rw [h3]
    rw [e] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 516 * L)
    have h5 := mul_le_mul_of_nonneg_right hC3 ht
    refine h1.trans ?_
    linarith only [h4, h5]
  have hψm := q2_abs_meas hψ
  have r3 := quad (fun p => |lbD P.ψ p| * |lbD ζ p|) (hψm.mul (q2_abs_meas hζ)) (fun p => by
    have h1 : |lbD P.ψ p| ≤ 1 / 2 := hψ1 p.1.1 p.1.2 p.2
    rw [abs_mul, abs_abs, abs_abs]
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (lbD ζ p))
    linarith only [h2, abs_nonneg (lbD ζ p)])
  have r4 := quad (fun p => |lbD ζ p|) (q2_abs_meas hζ) (fun p => le_of_eq (abs_abs _))
  exact ⟨r1, r2, r3, r4, r5⟩

/-- step (D): the five collision integrals in the second claim, with `𝗃`, `𝗒` and `X` in place of `‖χ‖_*²`. -/
theorem lb_quant_two {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n : ℕ) (C₁ Cz : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ R₁ : ℝ, ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → R₁ ≤ R → lbM q R P g a V ϑ ≤ C₁ * Real.sqrt t →
        ∀ ζ : Vec3 → ℝ, Measurable ζ → (∀ v ∉ ballB R g, ζ v = 0) → (∀ v, |ζ v| ≤ Cz * ang v ^ (4 - 1)) →
        ∀ X ≥ (0 : ℝ), (∫ v, ang v * P.locGas a V ϑ v * ζ v ^ 2) ≤ Cz * X →
          lbI g g (fun p => lbD ζ p ^ 2) ≤ C * (X + R ^ 7 * (lbJ (volume.restrict (ballB R g)) g (P.locGas a V ϑ) + t)) ∧
          lbI (P.locGas a V ϑ) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤
            C * (ε * R ^ (q + 4) * (lbJ (volume.restrict (ballB R g)) g (P.locGas a V ϑ) + t +
              Real.sqrt (lbY (volume.restrict (ballB R g)) g (P.locGas a V ϑ)) * Real.sqrt X)) ∧
          lbI (fun v => |lbG P g a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤ C * t ∧
          lbI (fun v => |lbG P g a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD ζ p|) ≤ C * t ∧
          lbI (fun v => |P.locGas a V ϑ v - maxwellian a V ϑ v|) (fun v => |lbG P g a V ϑ v|) (fun p => |lbD ζ p|) ≤
            C * (ε * R ^ (q + 4) * (lbJ (volume.restrict (ballB R g)) g (P.locGas a V ϑ) + t +
              Real.sqrt (lbY (volume.restrict (ballB R g)) g (P.locGas a V ϑ)) * Real.sqrt X)) := by
  obtain ⟨Lm, _, hLm⟩ := lb_max hCb
  obtain ⟨K₁, hK₁, h1⟩ := q2_moments hCb 1
  obtain ⟨Kn, hKn, hn⟩ := q2_moments hCb (n + 1)
  obtain ⟨T, hT⟩ : ∃ x, x = (2 * |Ct|) ^ n * (Real.exp 1 * Kn) := ⟨_, rfl⟩
  obtain ⟨Kq, hKq⟩ : ∃ x, x = |C₁| + 27 * |Ct| ^ 3 * (|Ct| + T) * |Ct| := ⟨_, rfl⟩
  obtain ⟨Kf, hKf⟩ : ∃ x, x = 4 * |Ct| * 2 ^ q * Real.exp 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x, x = Real.exp 1 * K₁ + (1 + |Ct| + T) + Kq + Kq * |Ct| + Kf := ⟨_, rfl⟩
  have e0 := Real.exp_pos 1
  have hK₁0 : 0 ≤ K₁ := by linarith only [hK₁]
  have hKn0 : 0 ≤ Kn := by linarith only [hKn]
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hKq0 : 0 ≤ Kq := by rw [hKq]; positivity
  have hKf0 : 0 ≤ Kf := by rw [hKf]; positivity
  have hK10 : 0 ≤ Real.exp 1 * K₁ := by positivity
  have hKqC : 0 ≤ Kq * |Ct| := by positivity
  have hCa := abs_nonneg Ct
  have hK0 : 0 ≤ K := by linarith only [hK, hT0, hKq0, hKf0, hK10, hKqC, hCa]
  obtain ⟨c1, hc1⟩ : ∃ x, x = 4 * (48 * (|Cz| * K)) + 20 * (258 * |Cz| * (3 * |Ct|) ^ 3) ^ 2 * K ^ 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x, x = (|Ct| + K) * (4 * (258 * |Cz| * (3 * |Ct|) ^ 3) * K ^ 2 + 2 * (4 * K + 48 * (|Cz| * K))) :=
    ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ x, x = 516 * |Cz| * K ^ 2 := ⟨_, rfl⟩
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  have c20 : 0 ≤ c2 := by rw [hc2]; positivity
  have c30 : 0 ≤ c3 := by rw [hc3]; positivity
  refine ⟨1 + c1 + c2 + c3, by linarith only [c10, c20, c30], 2 * Ct ^ 2, ?_⟩
  intro ε R t P g a V ϑ hc hp hR hM ζ hζm hζ0 hζ X hX hζX
  have hCt : 2 ≤ Ct := hc.two_le
  have hCt0 : 0 ≤ Ct := by linarith only [hCt]
  rw [abs_of_nonneg hCt0] at hT hKq hKf hK hKqC hc1 hc2
  obtain ⟨hMm, hMb⟩ := hLm a V ϑ hp
  have hM0 : ∀ v, 0 < maxwellian a V ϑ v := fun v => (hMb v).1
  obtain ⟨hgm, hg0, _⟩ := lb_velfin hc.fin
  have ht := lb_t_nonneg hc
  obtain ⟨F, hF⟩ : ∃ f : Vec3 → ℝ, f = P.locGas a V ϑ := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact hMm.mul (Real.measurable_exp.comp hc.psi_meas)
  have hF0 : ∀ v, 0 < F v := fun v => by
    rw [hF]
    exact mul_pos (hM0 v) (Real.exp_pos _)
  obtain ⟨i1, b1⟩ := q2_gas_moment 1 hc.psi_meas hc.psi_one hMm hM0 (h1 a V ϑ hp).1 (h1 a V ϑ hp).2
  obtain ⟨i2, b2⟩ := q2_gas_moment (n + 1) hc.psi_meas hc.psi_one hMm hM0 (hn a V ϑ hp).1 (hn a V ϑ hp).2
  have hFM := q2_FM hc hM0
  have hFF := fun (v w : Vec3) (σ : Sphere2) => q2_gas_coll hM0 (hc.diff_half v w σ)
  have hMG : (∫ v in ballB R g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ C₁ * Real.sqrt t := hM
  show lbI g g (fun p => lbD ζ p ^ 2) ≤ _ ∧
    lbI (P.locGas a V ϑ) (fun v => |g v - P.locGas a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤ _ ∧
    lbI (fun v => |g v - P.locGas a V ϑ v|) (fun v => |g v - P.locGas a V ϑ v|) (fun p => |lbD P.ψ p| * |lbD ζ p|) ≤ _ ∧
    lbI (fun v => |g v - P.locGas a V ϑ v|) (fun v => |g v - P.locGas a V ϑ v|) (fun p => |lbD ζ p|) ≤ _ ∧
    lbI (fun v => |P.locGas a V ϑ v - maxwellian a V ϑ v|) (fun v => |g v - P.locGas a V ϑ v|) (fun p => |lbD ζ p|) ≤ _
  rw [← hKf] at hFM
  rw [← hF] at i1 b1 i2 b2 hFM hFF hMG hζX ⊢
  simp only [pow_one] at i1 b1
  have hFi : Integrable F := (q2_dom hFm (fun v => (hF0 v).le) i1 (fun v =>
    le_mul_of_one_le_left (hF0 v).le (lb_one_le_ang v))).1
  have hTF := q2_tail_F hc hR hFm hF0 i2 b2 (by positivity)
  rw [← hT] at hTF
  obtain ⟨iH, iE, iG, iM, iY, bH, bM⟩ := q2_parts hc hFm hF0 hFi i1 hTF
  obtain ⟨iY1, eY⟩ := q2_E_int (lb_ball_meas R g) iY
  have hpt := fun v => q2_point (B := ballB R g) hg0 hF0 v
  obtain ⟨s1, s2, _⟩ := q2_root hc
  have hj : 0 ≤ lbJ (volume.restrict (ballB R g)) g F := integral_nonneg fun v => lbJi_nonneg hF0 v
  have hy : 0 ≤ lbY (volume.restrict (ballB R g)) g F := integral_nonneg fun v => lbYi_nonneg hF0 v
  have hst := Real.sqrt_nonneg t
  have bM1 : (∫ v, ang v * min (ang v) (3 * Ct * R) ^ 3 * |g v - F v|) ≤ Kq * Real.sqrt t := by
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self C₁) hst
    have h3 : 0 ≤ 27 * Ct ^ 3 * (Ct + T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left s2 h3
    have e1 : (3 * Ct * R) ^ 3 * ((Ct + T) * t) = 27 * Ct ^ 3 * (Ct + T) * (R ^ 3 * t) := by ring
    have e2 : Kq * Real.sqrt t = |C₁| * Real.sqrt t + 27 * Ct ^ 3 * (Ct + T) * (Ct * Real.sqrt t) := by
      rw [hKq]
      ring
    rw [e1] at bM
    rw [e2]
    linarith only [bM, hMG, h2, h4]
  have hS1 : 1 ≤ 3 * Ct * R := by nlinarith only [hCt, hc.one_le_R]
  have bG1 : (∫ v, ang v * |g v - F v|) ≤ Kq * Real.sqrt t := by
    refine le_trans (integral_mono iG iM fun v => ?_) bM1
    have h2 : 1 ≤ min (ang v) (3 * Ct * R) ^ 3 := one_le_pow₀ (le_min (lb_one_le_ang v) hS1)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (lb_ang_nonneg v) h2) (abs_nonneg _)
  have bH1 : (∫ v, ang v * q2H (ballB R g) g F v) ≤ Kq * Ct := by
    refine le_trans (integral_mono iH iG fun v => ?_) (bG1.trans (mul_le_mul_of_nonneg_left s1 hKq0))
    exact mul_le_mul_of_nonneg_left (hpt v).2.2.2.2.1 (lb_ang_nonneg v)
  have k1 : Kq * Real.sqrt t ≤ K * Real.sqrt t :=
    mul_le_mul_of_nonneg_right (by linarith only [hK, hT0, hKq0, hKf0, hK10, hKqC, hCt0]) hst
  have hFM1 : ∀ v, |F v - maxwellian a V ϑ v| ≤ K * (ε * R ^ q) * F v := fun v => by
    have h2 : 0 ≤ ε * R ^ q := mul_nonneg hc.eps_pos.le (pow_nonneg (by linarith only [hc.one_le_R]) q)
    have h3 : Kf ≤ K := by linarith only [hK, hT0, hKq0, hKf0, hK10, hKqC, hCt0]
    exact (hFM v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h2) (hF0 v).le)
  have bH2 : (∫ v, ang v * q2H (ballB R g) g F v) ≤ K * (lbJ (volume.restrict (ballB R g)) g F + t) := by
    have h2 : 1 + Ct + T ≤ K := by linarith only [hK, hT0, hKq0, hKf0, hK10, hKqC, hCt0]
    have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg hj ht)
    have h4 : 0 ≤ (Ct + T) * lbJ (volume.restrict (ballB R g)) g F := mul_nonneg (add_nonneg hCt0 hT0) hj
    linarith only [bH, h3, h4, ht]
  have hz : ∀ v, |ζ v| ≤ |Cz| * min (ang v) (3 * Ct * R) ^ 3 := fun v => by
    by_cases hv : v ∈ ballB R g
    · have h2 : |ζ v| ≤ Cz * ang v ^ 3 := hζ v
      rw [min_eq_left (lb_ang_ball hc hv)]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cz) (pow_nonneg (lb_ang_nonneg v) 3))
    · rw [hζ0 v hv, abs_zero]
      exact mul_nonneg (abs_nonneg _) (pow_nonneg (le_min (lb_ang_nonneg v) (by linarith only [hS1])) 3)
  exact q2_five hK0 (abs_nonneg Cz) (by linarith only [hCt]) hc.eps_pos.le hc.one_le_R ht hX hj hy hc.psi_meas hc.diff_half
    hc.diff_le hgm hFm (q2_H_meas (lb_ball_meas R g) hgm hFm) (q2_E_meas (lb_ball_meas R g) hgm hFm) hζm hg0 hF0
    (fun v => (hpt v).1) (fun v => (hpt v).2.1) (fun v => (hpt v).2.2.1) (fun v => (hpt v).2.2.2.1) hFM1 hFF i1 iH iE iY1
    iG iM (b1.trans (by linarith only [hK, hT0, hKq0, hKf0, hK10, hKqC, hCt0]))
    (bH1.trans (by linarith only [hK, hT0, hKq0, hKf0, hK10, hKqC, hCt0])) bH2 (le_of_eq eY) (bG1.trans k1) (bM1.trans k1)
    hz (hζX.trans (mul_le_mul_of_nonneg_right (le_abs_self Cz) hX)) (by rw [← hc1]; linarith only [c10, c20, c30])
    (by rw [← hc2]; linarith only [c10, c20, c30]) (by rw [← hc3]; linarith only [c10, c20, c30])

end HilbertExpansion

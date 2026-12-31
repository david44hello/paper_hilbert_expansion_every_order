-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.NormCoeff

import Mathlib.Tactic

@[expose] public section

/-!
# The exponent of the normalized function
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The Maxwellian on the unit ball -/

private lemma np_maxw (ρ θ : ℝ) (c : Vec3) :
    maxwellian ρ 0 θ c = ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖c‖ ^ 2 / (2 * θ))) := by
  have h : -‖c‖ ^ 2 / (2 * θ) = -(‖c‖ ^ 2 / (2 * θ)) := neg_div _ _
  unfold maxwellian
  rw [sub_zero, h]

private lemma np_maxw_low {K : ℝ} (hK : 1 ≤ K) : ∃ m > (0 : ℝ), ∀ ρ θ : ℝ, (2 * K)⁻¹ ≤ ρ → (2 * K)⁻¹ ≤ θ → θ ≤ 2 * K →
    ∀ c : Vec3, ‖c‖ ≤ 1 → m ≤ maxwellian ρ 0 θ c := by
  have hK0 : 0 < K := by linarith
  have hi : 0 < (2 * K)⁻¹ := inv_pos.2 (by linarith)
  have hπ := Real.pi_pos
  have hb : 0 < 2 * Real.pi * (2 * K) := by positivity
  refine ⟨(2 * K)⁻¹ * (2 * Real.pi * (2 * K)) ^ (-(3 : ℝ) / 2) * Real.exp (-K),
    mul_pos (mul_pos hi (Real.rpow_pos_of_pos hb _)) (Real.exp_pos _), ?_⟩
  intro ρ θ h1 h2 h3 c hc
  have hθ : 0 < θ := lt_of_lt_of_le hi h2
  have h2π : 0 < 2 * Real.pi := by positivity
  have hp : (2 * Real.pi * (2 * K)) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos h2π hθ) (mul_le_mul_of_nonneg_left h3 h2π.le) (by norm_num)
  have he : ‖c‖ ^ 2 / (2 * θ) ≤ K := by
    rw [div_le_iff₀ (by linarith)]
    have h4 : K * (2 * (2 * K)⁻¹) = 1 := by
      have h7 : 2 * K * (2 * K)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      linear_combination h7
    have h5 : K * (2 * (2 * K)⁻¹) ≤ K * (2 * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0.le
    have h6 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg c) hc
    linarith
  rw [np_maxw]
  have hq : 0 ≤ (2 * Real.pi * (2 * K)) ^ (-(3 : ℝ) / 2) := (Real.rpow_pos_of_pos hb _).le
  exact mul_le_mul (mul_le_mul h1 hp hq (hi.le.trans h1)) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    (mul_nonneg (hi.le.trans h1) (Real.rpow_pos_of_pos (mul_pos h2π hθ) _).le)

/-- Near a point of the strip the parameters stay in a box that is twice as large. -/
private lemma np_near_box {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε))
    (y : ℝ) : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), (2 * k.K)⁻¹ ≤ F.ρ p.1 p.2 ∧ (2 * k.K)⁻¹ ≤ F.θ p.1 p.2 ∧ F.θ p.1 p.2 ≤ 2 * k.K := by
  have hK : 1 ≤ k.K := hF.good.one_le_K
  have hK0 : 0 < k.K := by linarith
  have hlt : (2 * k.K)⁻¹ < k.K⁻¹ := (inv_lt_inv₀ (by linarith) hK0).2 (by linarith)
  have hτ : ContinuousAt (Function.uncurry F.τ) (t, y) := (hF.smooth_τ t ht y).continuousAt
  have hθ : ContinuousAt (Function.uncurry F.θ) (t, y) := (hF.smooth_θ t ht y).continuousAt
  have a1 : Function.uncurry F.τ (t, y) < 2 * k.K := lt_of_le_of_lt (hF.box_τ t ht y).2 (by linarith)
  have a2 : 0 < Function.uncurry F.τ (t, y) := lt_of_lt_of_le (inv_pos.2 hK0) (hF.box_τ t ht y).1
  have a3 : (2 * k.K)⁻¹ < Function.uncurry F.θ (t, y) := lt_of_lt_of_le hlt (hF.box_θ t ht y).1
  have a4 : Function.uncurry F.θ (t, y) < 2 * k.K := lt_of_le_of_lt (hF.box_θ t ht y).2 (by linarith)
  filter_upwards [hτ.eventually_lt continuousAt_const a1, continuousAt_const.eventually_lt hτ a2,
    continuousAt_const.eventually_lt hθ a3, hθ.eventually_lt continuousAt_const a4] with p h1 h2 h3 h4
  have h1' : F.τ p.1 p.2 ≤ 2 * k.K := le_of_lt h1
  have h2' : 0 < F.τ p.1 p.2 := h2
  have h5 : (2 * k.K)⁻¹ ≤ (F.τ p.1 p.2)⁻¹ := inv_anti₀ h2' h1'
  exact ⟨h5, le_of_lt h3, le_of_lt h4⟩

/-! ### The correction near a point -/

private lemma np_wt (j : Option (Fin 3)) {c : Vec3} (hc : ‖c‖ ≤ 1) : |wt j c| ≤ 1 := by
  cases j with
  | none =>
    show |(1 : ℝ)| ≤ 1
    rw [abs_one]
  | some i =>
    have h : ‖c i‖ ≤ ‖c‖ := PiLp.norm_apply_le c i
    rw [Real.norm_eq_abs] at h
    show |c i| ≤ 1
    exact h.trans hc

private lemma np_fix_zero (F : Approx) (t y : ℝ) {c : Vec3} (hc : 1 ≤ ‖c‖) : F.fix t y c = 0 := by
  unfold Approx.fix
  rw [bump_facts.2.2.1 c hc, mul_zero]

private lemma np_fix_near (K : ℝ) (hK : 1 ≤ K) (N : ℕ) : ∃ D ≥ (0 : ℝ), ∀ (k : Consts) (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx), k.K = K →
    IsRaw k N T ε U F → ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c, |F.fix p.1 p.2 c| ≤ D * ε ^ N := by
  have hmom : ∀ j, 0 < bumpMom j := bump_facts.2.2.2.1
  have hD : 0 ≤ ∑ j, 2 * K / bumpMom j :=
    Finset.sum_nonneg fun j _ => div_nonneg (by linarith) (hmom j).le
  refine ⟨∑ j, 2 * K / bumpMom j, hD, ?_⟩
  intro k T ε U F hkK hF t ht y
  have hε : 0 < ε ^ N := pow_pos hF.ε_pos N
  have h1 : ∀ j, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), |F.defect j p.1 p.2| < 2 * K * ε ^ N := by
    intro j
    have hc : ContinuousAt (Function.uncurry (F.defect j)) (t, y) := (pre_defect hF.toIsPre ht y j).2.1.continuousAt
    have h2 : |F.defect j t y| ≤ k.K * ε ^ N := (hF.defect_le t ht y j).1
    rw [hkK] at h2
    have h3 : |Function.uncurry (F.defect j) (t, y)| < 2 * K * ε ^ N := by
      refine lt_of_le_of_lt h2 ?_
      nlinarith only [mul_pos (lt_of_lt_of_le one_pos hK) hε]
    have h4 : ContinuousAt (fun p => |Function.uncurry (F.defect j) p|) (t, y) := continuous_abs.continuousAt.comp hc
    exact h4.eventually_lt continuousAt_const h3
  filter_upwards [eventually_all.2 h1] with p hp c
  rcases le_total 1 ‖c‖ with hc | hc
  · rw [np_fix_zero F _ _ hc, abs_zero]
    exact mul_nonneg hD hε.le
  · have hb := bump_facts.2.1 c
    have hb1 : |bump c| ≤ 1 := by
      rw [abs_of_nonneg hb.1]
      exact hb.2
    unfold Approx.fix
    rw [abs_mul, abs_neg]
    refine (mul_le_of_le_one_right (abs_nonneg _) hb1).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_div, abs_of_pos (hmom j)]
    refine (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (hmom j).le) (np_wt j hc)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hp j).le (hmom j).le

/-! ### The logarithm -/

private lemma np_log {h : ℝ} (hh : |h| ≤ 1 / 2) : |Real.log (1 + h)| ≤ 2 * |h| := by
  have h1 := abs_le.1 hh
  have h2 : 0 < 1 + h := by linarith only [h1.1]
  have h3 : Real.log (1 + h) ≤ h := by
    have := Real.log_le_sub_one_of_pos h2
    linarith only [this]
  have h4 := Real.one_sub_inv_le_log_of_pos h2
  have h5 : 1 - (1 + h)⁻¹ = h * (1 + h)⁻¹ := by
    have : (1 + h) * (1 + h)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
    linear_combination (-1 : ℝ) * this
  have h6 : (1 + h)⁻¹ ≤ 2 := by
    have := inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) (show 1 / 2 ≤ 1 + h by linarith only [h1.1])
    have e : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [e] at this
    exact this
  have h7 : |h * (1 + h)⁻¹| ≤ |h| * 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 h2)]
    exact mul_le_mul_of_nonneg_left h6 (abs_nonneg h)
  rw [abs_le]
  constructor
  · have := (abs_le.1 h7).1
    linarith only [this, h4, h5]
  · linarith only [h3, le_abs_self h, abs_nonneg h]

private lemma np_dlog {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hgx : 0 < g x) (hs : |f x / g x| ≤ 1 / 2) {B : ℝ} (hB : |f x| * ‖fderiv ℝ g x‖ ≤ |f x| * (B * g x)) :
    DifferentiableAt ℝ (fun z => Real.log (1 + f z / g z)) x ∧
      ‖fderiv ℝ (fun z => Real.log (1 + f z / g z)) x‖ ≤ 2 * ((‖fderiv ℝ f x‖ + B * |f x|) / g x) := by
  have hs1 := abs_le.1 hs
  have h2 : 0 < 1 + f x / g x := by linarith only [hs1.1]
  have h6 : (1 + f x / g x)⁻¹ ≤ 2 := by
    have := inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) (show 1 / 2 ≤ 1 + f x / g x by linarith only [hs1.1])
    have e : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [e] at this
    exact this
  have hi : HasFDerivAt (fun z => (g z)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
    have h := (hasDerivAt_inv hgx.ne').comp_hasFDerivAt x hg.hasFDerivAt
    exact h
  have hm : HasFDerivAt (fun z => f z * (g z)⁻¹) (f x • ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x) x := by
    have h := hf.hasFDerivAt.mul hi
    exact h
  have ha : HasFDerivAt (fun z => 1 + f z / g z) (f x • ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x) x := by
    simp only [div_eq_mul_inv]
    exact hm.const_add 1
  have hl : HasFDerivAt (fun z => Real.log (1 + f z / g z))
      ((1 + f x / g x)⁻¹ • (f x • ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x)) x := ha.log h2.ne'
  refine ⟨hl.differentiableAt, ?_⟩
  rw [hl.fderiv, norm_smul, Real.norm_of_nonneg (inv_pos.2 h2).le]
  have hn : ‖f x • ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) + (g x)⁻¹ • fderiv ℝ f x‖ ≤ (‖fderiv ℝ f x‖ + B * |f x|) / g x := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (inv_pos.2 hgx).le,
      Real.norm_of_nonneg (inv_pos.2 (pow_pos hgx 2)).le, Real.norm_eq_abs]
    have h7 : |f x| * ((g x ^ 2)⁻¹ * ‖fderiv ℝ g x‖) ≤ B * |f x| / g x := by
      have h8 := mul_le_mul_of_nonneg_left hB (inv_pos.2 (pow_pos hgx 2)).le
      have h9 : (g x ^ 2)⁻¹ * (|f x| * (B * g x)) = B * |f x| / g x := by
        have h11 : (g x)⁻¹ * g x = 1 := inv_mul_cancel₀ hgx.ne'
        have h12 : (g x ^ 2)⁻¹ = (g x)⁻¹ * (g x)⁻¹ := by rw [pow_two, mul_inv]
        rw [h12, div_eq_mul_inv]
        linear_combination (B * |f x| * (g x)⁻¹) * h11
      rw [h9] at h8
      linarith only [h8]
    have h10 : (‖fderiv ℝ f x‖ + B * |f x|) / g x = (g x)⁻¹ * ‖fderiv ℝ f x‖ + B * |f x| / g x := by
      ring
    rw [h10]
    linarith only [h7]
  exact mul_le_mul h6 hn (norm_nonneg _) (by norm_num)

/-- The logarithm and its derivative, where `f` and its derivative are at most `η`. -/
private lemma np_quot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hgx : 0 < g x) {η m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hη : η ≤ m / 2) (h1 : |f x| ≤ η)
    (h2 : ‖fderiv ℝ f x‖ ≤ η) (h : (f x = 0 ∧ fderiv ℝ f x = 0) ∨ (m ≤ g x ∧ ‖fderiv ℝ g x‖ ≤ B * g x)) :
    |f x / g x| ≤ 1 / 2 ∧ |Real.log (1 + f x / g x)| ≤ 2 * (1 + B) / m * η ∧
      DifferentiableAt ℝ (fun z => Real.log (1 + f z / g z)) x ∧
      ‖fderiv ℝ (fun z => Real.log (1 + f z / g z)) x‖ ≤ 2 * (1 + B) / m * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h1
  have hA : 0 ≤ 2 * (1 + B) / m * η := by positivity
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hs : |f x / g x| ≤ 1 / 2 := by
      rw [h3, zero_div, abs_zero]
      norm_num
    have hd := np_dlog (B := B) hf hg hgx hs (by rw [h3, abs_zero, zero_mul, zero_mul])
    refine ⟨hs, ?_, hd.1, hd.2.trans ?_⟩
    · rw [h3, zero_div, add_zero, Real.log_one, abs_zero]
      exact hA
    · rw [h3, h4, norm_zero, abs_zero, mul_zero, add_zero, zero_div, mul_zero]
      exact hA
  · have hq : |f x / g x| ≤ η / m := by
      rw [abs_div, abs_of_pos hgx]
      exact div_le_div₀ hη0 h1 hm h3
    have hs : |f x / g x| ≤ 1 / 2 := by
      refine hq.trans ?_
      rw [div_le_iff₀ hm]
      linarith only [hη]
    have hd := np_dlog (B := B) hf hg hgx hs (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
    refine ⟨hs, ?_, hd.1, hd.2.trans ?_⟩
    · refine (np_log hs).trans ?_
      have h5 : 2 * (1 + B) / m * η = 2 * (η / m) + 2 * (B * (η / m)) := by ring
      have h6 : 0 ≤ B * (η / m) := mul_nonneg hB (div_nonneg hη0 hm.le)
      linarith only [hq, h5, h6]
    · have h5 : (‖fderiv ℝ f x‖ + B * |f x|) / g x ≤ (η + B * η) / m :=
        div_le_div₀ (add_nonneg hη0 (mul_nonneg hB hη0)) (add_le_add h2 (mul_le_mul_of_nonneg_left h1 hB)) hm h3
      have h6 : 2 * (1 + B) / m * η = 2 * ((η + B * η) / m) := by ring
      rw [h6]
      linarith only [h5]

private lemma np_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a l : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x)
    (hl : DifferentiableAt ℝ l x) : ‖fderiv ℝ (fun z => a z + l z) x‖ ≤ ‖fderiv ℝ a x‖ + ‖fderiv ℝ l x‖ := by
  have h : HasFDerivAt (fun z => a z + l z) (fderiv ℝ a x + fderiv ℝ l x) x := by
    have h' := ha.hasFDerivAt.add hl.hasFDerivAt
    exact h'
  rw [h.fderiv]
  exact norm_add_le _ _

/-- The same for functions of one real variable. -/
private lemma np_quot_real {a f g : ℝ → ℝ} {x : ℝ} (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hgx : 0 < g x) {η m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hη : η ≤ m / 2) (h1 : |f x| ≤ η)
    (h2 : |deriv f x| ≤ η) (h : (f x = 0 ∧ deriv f x = 0) ∨ (m ≤ g x ∧ |deriv g x| ≤ B * g x)) :
    |deriv (fun z => a z + Real.log (1 + f z / g z)) x| ≤ |deriv a x| + 2 * (1 + B) / m * η := by
  have e : ∀ w : ℝ → ℝ, |deriv w x| = ‖fderiv ℝ w x‖ := fun w => by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_eq_norm_fderiv
  rw [e] at h2
  rw [e, e]
  have h' : (f x = 0 ∧ fderiv ℝ f x = 0) ∨ (m ≤ g x ∧ ‖fderiv ℝ g x‖ ≤ B * g x) := by
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine Or.inl ⟨h3, norm_eq_zero.1 ?_⟩
      rw [← e, h4, abs_zero]
    · refine Or.inr ⟨h3, ?_⟩
      rw [← e]
      exact h4
  obtain ⟨-, -, h5, h6⟩ := np_quot hf hg hgx hm hB hη h1 h2 h'
  exact (np_add ha h5).trans (by linarith only [h6])

/-! ### The gradient of the gas in the unit ball -/

private lemma np_cut {R : ℝ} (hR : 1 ≤ R) {c : Vec3} (hc : ‖c‖ ≤ 1) : Real.smoothTransition (2 - ‖c‖ / R) = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : ‖c‖ / R ≤ 1 := (div_le_one (by linarith)).2 (hc.trans hR)
  linarith

private lemma np_gas_in (F : Approx) (hR : 1 ≤ F.Rs) (t y : ℝ) {c : Vec3} (hc : ‖c‖ ≤ 1) :
    F.gas t y c = F.maxw t y c * Real.exp (F.ψ₀ t y c) := by
  show F.maxw t y c * Real.exp (Real.smoothTransition (2 - ‖c‖ / F.Rs) * F.ψ₀ t y c) = _
  rw [np_cut hR hc, one_mul]

private lemma np_grad {F : Approx} (hR : 1 ≤ F.Rs) {t y K P : ℝ} (hK : 0 < K) (hθ : K⁻¹ ≤ F.θ t y) {c : Vec3} (hc : ‖c‖ < 1)
    (hψ : DifferentiableAt ℝ (F.ψ₀ t y) c) (hP : ‖fderiv ℝ (F.ψ₀ t y) c‖ ≤ P) (hg : 0 < F.gas t y c) :
    ‖fderiv ℝ (F.gas t y) c‖ ≤ (K + P) * F.gas t y c := by
  have hθ0 : 0 < F.θ t y := lt_of_lt_of_le (inv_pos.2 hK) hθ
  obtain ⟨A, hA⟩ : ∃ A, A = F.ρ t y * (2 * Real.pi * F.θ t y) ^ (-(3 : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (2 * F.θ t y)⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact (inv_pos.2 (by linarith)).le
  have hs1 : s * 2 ≤ K := by
    have h1 : s * 2 = (F.θ t y)⁻¹ := by
      rw [hs, mul_inv]
      ring
    rw [h1]
    exact inv_le_of_inv_le₀ hK hθ
  have hform : ∀ z : Vec3, ‖z‖ ≤ 1 → F.gas t y z = A * Real.exp (-(s * ‖z‖ ^ 2) + F.ψ₀ t y z) := by
    intro z hz
    rw [np_gas_in F hR t y hz]
    show maxwellian (F.ρ t y) 0 (F.θ t y) z * _ = _
    rw [np_maxw, ← hA, mul_assoc, ← Real.exp_add, hs, div_eq_inv_mul]
  have hev : F.gas t y =ᶠ[𝓝 c] fun z => A * Real.exp (-(s * ‖z‖ ^ 2) + F.ψ₀ t y z) := by
    have h1 : ∀ᶠ z in 𝓝 c, ‖z‖ < 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const hc
    filter_upwards [h1] with z hz
    exact hform z hz.le
  obtain ⟨G, hG, hG2⟩ : ∃ G : Vec3 →L[ℝ] ℝ, HasFDerivAt (fun z : Vec3 => ‖z‖ ^ 2) G c ∧ ‖G‖ ≤ 2 := by
    refine ⟨_, (hasStrictFDerivAt_norm_sq c).hasFDerivAt, ?_⟩
    rw [two_nsmul]
    refine (norm_add_le _ _).trans ?_
    rw [innerSL_apply_norm]
    linarith only [hc]
  have he : HasFDerivAt (fun z : Vec3 => -(s * ‖z‖ ^ 2) + F.ψ₀ t y z) (-(s • G) + fderiv ℝ (F.ψ₀ t y) c) c := by
    have h1 := (hG.const_mul s).neg.add hψ.hasFDerivAt
    exact h1
  have hd : HasFDerivAt (F.gas t y)
      ((A * Real.exp (-(s * ‖c‖ ^ 2) + F.ψ₀ t y c)) • (-(s • G) + fderiv ℝ (F.ψ₀ t y) c)) c := by
    have h1 := (he.exp.const_mul A).congr_of_eventuallyEq hev
    rw [smul_smul] at h1
    exact h1
  have hb : ‖-(s • G) + fderiv ℝ (F.ψ₀ t y) c‖ ≤ K + P := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hP)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hG2 hs0).trans hs1
  rw [hd.fderiv, ← hform c hc.le, norm_smul, Real.norm_of_nonneg hg.le]
  exact (mul_le_mul_of_nonneg_left hb hg.le).trans (le_of_eq (mul_comm _ _))

/-! ### The normalized function -/

private lemma np_gas_eq {F : Approx} (hR : 1 ≤ F.Rs) {t y : ℝ} {c : Vec3} (hg : 0 < F.gas t y c)
    (hs : ‖c‖ ≤ 1 → |F.fix t y c| < F.gas t y c) : F.norm.gas t y c = F.gas t y c + F.fix t y c := by
  have h0 : F.norm.gas t y c = F.maxw t y c * Real.exp (Real.smoothTransition (2 - ‖c‖ / F.Rs) *
      (F.ψ₀ t y c + Real.log (1 + F.fix t y c / F.gas t y c))) := rfl
  rw [h0]
  rcases le_total 1 ‖c‖ with hc | hc
  · have e : F.ψ₀ t y c + Real.log (1 + F.fix t y c / F.gas t y c) = F.ψ₀ t y c := by
      rw [np_fix_zero F t y hc, zero_div, add_zero, Real.log_one, add_zero]
    rw [e, np_fix_zero F t y hc, add_zero]
    rfl
  · have h1 := np_gas_in F hR t y hc
    have h2 := (abs_lt.1 (hs hc)).1
    have h3 : 0 < 1 + F.fix t y c / F.gas t y c := by
      have h4 : -1 < F.fix t y c / F.gas t y c := by
        rw [lt_div_iff₀ hg]
        linarith only [h2]
      linarith only [h4]
    have h5 : F.gas t y c * (F.gas t y c)⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
    rw [np_cut hR hc, one_mul, Real.exp_add, Real.exp_log h3, ← mul_assoc, ← h1, div_eq_mul_inv]
    linear_combination F.fix t y c * h5

/-- The sections of a function that is smooth at a point. -/
private lemma np_sec {G : (ℝ × ℝ) × Vec3 → ℝ} {t y : ℝ} {c : Vec3} (h : ContDiffAt ℝ 1 G ((t, y), c)) :
    DifferentiableAt ℝ (fun z => G ((t, y), z)) c ∧ DifferentiableAt ℝ (fun s => G ((s, y), c)) t ∧
      DifferentiableAt ℝ (fun z => G ((t, z), c)) y := by
  have d : DifferentiableAt ℝ G ((t, y), c) := by
    first
    | exact h.differentiableAt one_ne_zero
    | exact h.differentiableAt le_rfl
  refine ⟨?_, ?_, ?_⟩
  · exact DifferentiableAt.comp (f := fun z : Vec3 => ((t, y), z)) c d ((differentiableAt_const _).prodMk differentiableAt_id)
  · exact DifferentiableAt.comp (f := fun s : ℝ => ((s, y), c)) t d
      ((differentiableAt_id.prodMk (differentiableAt_const _)).prodMk (differentiableAt_const _))
  · exact DifferentiableAt.comp (f := fun z : ℝ => ((t, z), c)) y d
      (((differentiableAt_const _).prodMk differentiableAt_id).prodMk (differentiableAt_const _))

/-- The exponent of the normalized function at one point. -/
private lemma np_exponent {F : Approx} {t y : ℝ} {c : Vec3} {η m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hη : η ≤ m / 2)
    (hψ : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) ((t, y), c))
    (hf : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.fix z.1.1 z.1.2 z.2) ((t, y), c))
    (hg : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) ((t, y), c)) (hg0 : 0 < F.gas t y c)
    (hb : |F.fix t y c| + ‖fderiv ℝ (F.fix t y) c‖ + |deriv (fun s => F.fix s y c) t| + |deriv (fun z => F.fix t z c) y| ≤ η)
    (h : (F.fix t y c = 0 ∧ fderiv ℝ (F.fix t y) c = 0 ∧ deriv (fun s => F.fix s y c) t = 0 ∧ deriv (fun z => F.fix t z c) y = 0) ∨
      (m ≤ F.gas t y c ∧ ‖fderiv ℝ (F.gas t y) c‖ ≤ B * F.gas t y c ∧ |deriv (fun s => F.gas s y c) t| ≤ B * F.gas t y c ∧
        |deriv (fun z => F.gas t z c) y| ≤ B * F.gas t y c)) :
    ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.norm.ψ₀ z.1.1 z.1.2 z.2) ((t, y), c) ∧
      |F.norm.ψ₀ t y c - F.ψ₀ t y c| ≤ 2 * (1 + B) / m * η ∧
      ‖fderiv ℝ (F.norm.ψ₀ t y) c‖ ≤ ‖fderiv ℝ (F.ψ₀ t y) c‖ + 2 * (1 + B) / m * η ∧
      |deriv (fun s => F.norm.ψ₀ s y c) t| ≤ |deriv (fun s => F.ψ₀ s y c) t| + 2 * (1 + B) / m * η ∧
      |deriv (fun z => F.norm.ψ₀ t z c) y| ≤ |deriv (fun z => F.ψ₀ t z c) y| + 2 * (1 + B) / m * η := by
  have n1 := abs_nonneg (F.fix t y c)
  have n2 := norm_nonneg (fderiv ℝ (F.fix t y) c)
  have n3 := abs_nonneg (deriv (fun s => F.fix s y c) t)
  have n4 := abs_nonneg (deriv (fun z => F.fix t z c) y)
  have b1 : |F.fix t y c| ≤ η := by linarith only [hb, n2, n3, n4]
  have b2 : ‖fderiv ℝ (F.fix t y) c‖ ≤ η := by linarith only [hb, n1, n3, n4]
  have b3 : |deriv (fun s => F.fix s y c) t| ≤ η := by linarith only [hb, n1, n2, n4]
  have b4 : |deriv (fun z => F.fix t z c) y| ≤ η := by linarith only [hb, n1, n2, n3]
  obtain ⟨p1, p2, p3⟩ := np_sec hψ
  obtain ⟨f1, f2, f3⟩ := np_sec hf
  obtain ⟨g1, g2, g3⟩ := np_sec hg
  have hc1 := np_quot (f := F.fix t y) (g := F.gas t y) (x := c) f1 g1 hg0 hm hB hη b1 b2
    (h.imp (fun w => ⟨w.1, w.2.1⟩) fun w => ⟨w.1, w.2.1⟩)
  obtain ⟨c1, c2, c3, c4⟩ := hc1
  have hpos : 0 < 1 + F.fix t y c / F.gas t y c := by
    have := (abs_le.1 c1).1
    linarith only [this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hq := hf.div hg hg0.ne'
    have hl := (contDiffAt_const (c := (1 : ℝ))).add hq
    have hr := hψ.add (hl.log hpos.ne')
    exact hr
  · have e : F.norm.ψ₀ t y c - F.ψ₀ t y c = Real.log (1 + F.fix t y c / F.gas t y c) := by
      show F.ψ₀ t y c + Real.log (1 + F.fix t y c / F.gas t y c) - F.ψ₀ t y c = _
      ring
    rw [e]
    exact c2
  · exact (np_add (a := F.ψ₀ t y) (l := fun z => Real.log (1 + F.fix t y z / F.gas t y z)) p1 c3).trans (by linarith only [c4])
  · exact np_quot_real (a := fun s => F.ψ₀ s y c) (f := fun s => F.fix s y c) (g := fun s => F.gas s y c) p2 f2 g2 hg0 hm hB hη b1 b3
      (h.imp (fun w => ⟨w.1, w.2.2.1⟩) fun w => ⟨w.1, w.2.2.1⟩)
  · exact np_quot_real (a := fun z => F.ψ₀ t z c) (f := fun z => F.fix t z c) (g := fun z => F.gas t z c) p3 f3 g3 hg0 hm hB hη b1 b4
      (h.imp (fun w => ⟨w.1, w.2.2.2⟩) fun w => ⟨w.1, w.2.2.2⟩)

/-! ### Numbers -/

private lemma np_one_le_ang (c : Vec3) : 1 ≤ ang c := by
  show 1 ≤ Real.sqrt (1 + ‖c‖ ^ 2)
  rw [Real.le_sqrt' one_pos]
  nlinarith only [sq_nonneg ‖c‖]

private lemma np_ang_le {c : Vec3} (hc : ‖c‖ ≤ 1) : ang c ≤ 2 := by
  show Real.sqrt (1 + ‖c‖ ^ 2) ≤ 2
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  nlinarith only [hc, norm_nonneg c]

private lemma np_num {K X ε a : ℝ} {N : ℕ} (hN : 2 ≤ N) (hX : 0 ≤ X) (h0 : 0 < ε) (h1 : ε ≤ 1) (ha : 1 ≤ a) :
    K * ε * a + 2 * (X * ε ^ N) ≤ (K + 2 * X) * ε * a ∧ K * ε ^ 2 * a + X * ε ^ N ≤ (K + 2 * X) * ε ^ 2 * a := by
  have h2 : ε ^ N ≤ ε ^ 2 := pow_le_pow_of_le_one h0.le h1 hN
  have h3 : ε ^ 2 ≤ ε := by nlinarith only [h0, h1]
  have h4 : ε ^ 2 ≤ ε ^ 2 * a := le_mul_of_one_le_right (sq_nonneg ε) ha
  have h5 : ε ≤ ε * a := le_mul_of_one_le_right h0.le ha
  have h6 : X * ε ^ N ≤ X * (ε * a) := mul_le_mul_of_nonneg_left (h2.trans (h3.trans h5)) hX
  have h7 : X * ε ^ N ≤ X * (ε ^ 2 * a) := mul_le_mul_of_nonneg_left (h2.trans h4) hX
  have h8 : 0 ≤ X * (ε ^ 2 * a) := mul_nonneg hX ((sq_nonneg ε).trans h4)
  constructor
  · linarith only [h6]
  · linarith only [h7, h8]

private lemma np_radius {δ R : ℝ} (hδ : 0 < δ) (h : δ⁻¹ ≤ R) : 1 ≤ δ * R := by
  have h1 := mul_le_mul_of_nonneg_left h hδ.le
  rwa [mul_inv_cancel₀ hδ.ne'] at h1

/-- The choice of `ε₀`. -/
private lemma np_eps {k : Consts} (hk : k.Good) {m Cf D : ℝ} (hm : 0 < m) (hCf : 0 ≤ Cf) (hD : 0 ≤ D) {N : ℕ} (hN : 2 ≤ N) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε, 0 < ε → ε ≤ ε₀ → 1 ≤ k.δ * k.R ε ∧ Cf * ε ^ N ≤ m / 2 ∧ D * ε ^ N < m := by
  obtain ⟨e, he, hR⟩ := R_large hk.b_pos k.δ⁻¹
  have hX : 0 < 2 * (Cf + D + 1) := by linarith
  have hY : 0 < m / (2 * (Cf + D + 1)) := div_pos hm hX
  refine ⟨min e (m / (2 * (Cf + D + 1))), ⟨lt_min he.1 hY, (min_le_left _ _).trans_lt he.2⟩, ?_⟩
  intro ε h0 h1
  have h2 : ε ≤ e := h1.trans (min_le_left _ _)
  have h3 : ε ≤ m / (2 * (Cf + D + 1)) := h1.trans (min_le_right _ _)
  have h4 : ε ^ N ≤ ε := pow_le_of_le_one h0.le (h2.trans he.2.le) (by omega)
  have h5 : 0 < ε ^ N := pow_pos h0 N
  rw [le_div_iff₀ hX] at h3
  have h6 : ε ^ N * (2 * (Cf + D + 1)) ≤ m := (mul_le_mul_of_nonneg_right h4 hX.le).trans h3
  have h7 := mul_nonneg hCf h5.le
  have h8 := mul_nonneg hD h5.le
  refine ⟨np_radius hk.δ_pos (hR ε ⟨h0, h2⟩), ?_, ?_⟩
  · linarith only [h6, h7, h8, h5]
  · linarith only [h6, h7, h8, h5]

/-- For small `ε` the normalized function is `F` plus the correction, near each point of the strip, and its exponent satisfies (A2). -/
theorem norm_point (K C₀ : ℝ) (q : ℕ) {N : ℕ} (hN : 2 ≤ N) : ∃ C ≥ (1 : ℝ), ∀ k : Consts, k.Same K C₀ q → ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx),
    ε ≤ ε₀ → IsRaw k N T ε U F → ∀ t ∈ Icc 0 (T / ε), ∀ y,
      (∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c, F.norm.gas p.1 p.2 c = F.gas p.1 p.2 c + F.fix p.1 p.2 c) ∧
        ExpBound C ε k.q F.norm (t, y) ∧ (∀ c, |F.norm.ψ₀ t y c - F.ψ₀ t y c| ≤ C * ε ^ N) ∧ (k.C₀ / ε ≤ |y| → ∀ c, F.norm.ψ₀ t y c = 0) := by
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases hK : 1 ≤ K
  swap
  · refine ⟨1, le_rfl, fun k hs => ⟨1 / 2, half, fun T ε U F _ hF => ?_⟩⟩
    have h := hF.good.one_le_K
    have hs' : k.K = K ∧ k.C₀ = C₀ ∧ k.q = q := hs
    rw [hs'.1] at h
    exact absurd h hK
  obtain ⟨Cg, hCg, β, hβ, hgas⟩ := pre_gas K C₀ q
  obtain ⟨Cf, hCf, hfix⟩ := fix_bounds K C₀ q N
  obtain ⟨m₀, hm₀, hmax⟩ := np_maxw_low hK
  obtain ⟨D, hD, hnear⟩ := np_fix_near K hK N
  have hK0 : 0 < K := by linarith only [hK]
  have hCg0 : 0 < Cg := by linarith only [hCg]
  have hCf0 : 0 ≤ Cf := by linarith only [hCf]
  obtain ⟨m, hmdef⟩ : ∃ m, m = Cg⁻¹ * m₀ := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmdef]
    exact mul_pos (inv_pos.2 hCg0) hm₀
  obtain ⟨B, hBdef⟩ : ∃ B, B = Cg * 2 ^ (q + 2) + (K + K * 2 ^ q) := ⟨_, rfl⟩
  have hB1 : 0 ≤ Cg * 2 ^ (q + 2) := by positivity
  have hB2 : 0 ≤ K + K * 2 ^ q := by positivity
  have hB : 0 ≤ B := by linarith only [hBdef, hB1, hB2]
  obtain ⟨X, hXdef⟩ : ∃ X, X = 2 * (1 + B) / m * Cf := ⟨_, rfl⟩
  have hX : 0 ≤ X := by
    rw [hXdef]
    positivity
  refine ⟨K + 2 * X, by linarith only [hK, hX], fun k hs => ?_⟩
  by_cases hk : k.Good
  swap
  · exact ⟨1 / 2, half, fun T ε U F _ hF => absurd hF.good hk⟩
  obtain ⟨ε₀, hε₀, heps⟩ := np_eps hk hm hCf0 hD hN
  refine ⟨ε₀, hε₀, fun T ε U F hle hF t ht y => ?_⟩
  have hs' : k.K = K ∧ k.C₀ = C₀ ∧ k.q = q := hs
  have hkK : k.K = K := hs'.1
  have hkq : k.q = q := hs'.2.2
  have h0 : 0 < ε := hF.ε_pos
  have h1 : ε ≤ 1 := hF.ε_le
  obtain ⟨hR', hη, hDm⟩ := heps ε h0 hle
  have hR : 1 ≤ F.Rs := by
    rw [hF.radius]
    exact hR'
  have hG := hgas k hs T ε U F hF.toIsPre t ht y
  have hbox := np_near_box hF.toIsPre ht y
  rw [hkK] at hbox
  -- the lower bound of the gas in the unit ball
  have hlow : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c : Vec3, ‖c‖ ≤ 1 → m ≤ F.gas p.1 p.2 c := by
    filter_upwards [hG, hbox] with p hp hq c hc
    have h2 : m₀ ≤ F.maxw p.1 p.2 c := hmax _ _ hq.1 hq.2.1 hq.2.2 c hc
    rw [hmdef]
    exact (mul_le_mul_of_nonneg_left h2 (inv_pos.2 hCg0).le).trans (hp c).2.2.2.2.1
  -- the exponent at the point `(t, y)`
  have hψ := (hF.ψ_near t ht y).self_of_nhds
  have hG0 := hG.self_of_nhds
  have hlow0 := hlow.self_of_nhds
  have hθ := (hF.box_θ t ht y).1
  rw [hkK] at hθ
  have hE : ∀ c : Vec3, _ := fun c =>
    np_exponent (F := F) (t := t) (y := y) (c := c) (η := Cf * ε ^ N) (m := m) (B := B) hm hB hη (hψ c).1
      (hfix k hs T ε U F hF t ht y c).1 (hG0 c).1 (hG0 c).2.1 (hfix k hs T ε U F hF t ht y c).2.1 (by
        rcases le_or_gt 1 ‖c‖ with hc | hc
        · exact Or.inl ((hfix k hs T ε U F hF t ht y c).2.2.1 hc)
        · right
          have g0 : 0 < F.gas t y c := (hG0 c).2.1
          have a0 : 0 ≤ ang c := zero_le_one.trans (np_one_le_ang c)
          have a2 : ang c ≤ 2 := np_ang_le hc.le
          have a3 : Cg * ε * ang c ^ (k.q + 2) ≤ B := by
            rw [hkq]
            have a4 : ang c ^ (q + 2) ≤ 2 ^ (q + 2) := pow_le_pow_left₀ a0 a2 _
            have a5 : Cg * ε ≤ Cg := mul_le_of_le_one_right hCg0.le h1
            have a6 : Cg * ε * ang c ^ (q + 2) ≤ Cg * 2 ^ (q + 2) := mul_le_mul a5 a4 (pow_nonneg a0 _) hCg0.le
            linarith only [a6, hBdef, hB2]
          have a7 : ‖fderiv ℝ (F.ψ₀ t y) c‖ ≤ K * 2 ^ q := by
            have b1 : |F.ψ₀ t y c| + ‖fderiv ℝ (F.ψ₀ t y) c‖ ≤ k.K * ε * ang c ^ k.q := (hψ c).2.1
            rw [hkK, hkq] at b1
            have b2 : ang c ^ q ≤ 2 ^ q := pow_le_pow_left₀ a0 a2 _
            have b3 : K * ε * ang c ^ q ≤ K * 2 ^ q :=
              mul_le_mul (mul_le_of_le_one_right hK0.le h1) b2 (pow_nonneg a0 _) hK0.le
            linarith only [b1, b3, abs_nonneg (F.ψ₀ t y c)]
          have a8 := np_grad hR hK0 hθ hc (np_sec (hψ c).1).1 a7 g0
          have a9 := mul_le_mul_of_nonneg_right a3 g0.le
          have a10 : K + K * 2 ^ q ≤ B := by linarith only [hBdef, hB1]
          exact ⟨hlow0 c hc.le, a8.trans (mul_le_mul_of_nonneg_right a10 g0.le), (hG0 c).2.2.2.2.2.2.1.trans a9,
            (hG0 c).2.2.2.2.2.2.2.trans a9⟩)
  have hXe : 2 * (1 + B) / m * (Cf * ε ^ N) = X * ε ^ N := by
    rw [hXdef, mul_assoc]
  rw [hXe] at hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hG, hlow, hnear k T ε U F hkK hF t ht y] with p hp hq hr c
    exact np_gas_eq hR (hp c).2.1 fun hc => (hr c).trans_lt (hDm.trans_le (hq c hc))
  · intro c
    obtain ⟨e1, e2, e3, e4, e5⟩ := hE c
    obtain ⟨s1, s2, s3, s4⟩ := hψ c
    rw [hkK] at s2 s3 s4
    have ha : 1 ≤ ang c ^ k.q := one_le_pow₀ (np_one_le_ang c)
    obtain ⟨n1, n2⟩ := np_num (K := K) hN hX h0 h1 ha
    have e6 : |F.norm.ψ₀ t y c| ≤ |F.ψ₀ t y c| + X * ε ^ N := by
      have := abs_add_le (F.ψ₀ t y c) (F.norm.ψ₀ t y c - F.ψ₀ t y c)
      have e7 : F.ψ₀ t y c + (F.norm.ψ₀ t y c - F.ψ₀ t y c) = F.norm.ψ₀ t y c := by ring
      rw [e7] at this
      linarith only [this, e2]
    refine ⟨e1, ?_, ?_, ?_⟩
    · show |F.norm.ψ₀ t y c| + ‖fderiv ℝ (F.norm.ψ₀ t y) c‖ ≤ _
      have s2' : |F.ψ₀ t y c| + ‖fderiv ℝ (F.ψ₀ t y) c‖ ≤ K * ε * ang c ^ k.q := s2
      linarith only [e3, e6, s2', n1]
    · exact (e4.trans (add_le_add s3 le_rfl)).trans n2
    · exact (e5.trans (add_le_add s4 le_rfl)).trans n2
  · intro c
    refine (hE c).2.1.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos h0 N).le)
    linarith only [hK0, hX]
  · intro hy c
    have h2 : F.fix t y c = 0 := (hfix k hs T ε U F hF t ht y c).2.2.2 hy
    show F.ψ₀ t y c + Real.log (1 + F.fix t y c / F.gas t y c) = 0
    rw [h2, hF.ψ_far t ht y hy c, zero_div, add_zero, Real.log_one, add_zero]

end HilbertExpansion

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalanceAuxA

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the errors, integrated over space and time
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

lemma lint_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {g₁ g₂ g₃ : α → ℝ≥0∞} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) : (∫⁻ x, (g₁ x + g₂ x + g₃ x) ∂μ) = (∫⁻ x, g₁ x ∂μ) + (∫⁻ x, g₂ x ∂μ) + ∫⁻ x, g₃ x ∂μ := by
  have h : Measurable fun x => g₁ x + g₂ x := h₁.add h₂
  rw [lintegral_add_left h, lintegral_add_left h₁]

lemma lint_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {g₁ g₂ g₃ g₄ : α → ℝ≥0∞} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) (h₃ : Measurable g₃) : (∫⁻ x, (g₁ x + g₂ x + g₃ x + g₄ x) ∂μ) =
      (∫⁻ x, g₁ x ∂μ) + (∫⁻ x, g₂ x ∂μ) + (∫⁻ x, g₃ x ∂μ) + ∫⁻ x, g₄ x ∂μ := by
  have h : Measurable fun x => g₁ x + g₂ x + g₃ x := (h₁.add h₂).add h₃
  rw [lintegral_add_left h, lint_add3 h₁ h₂]

lemma rpow_le_one_add_self {e α : ℝ} (he : 0 ≤ e) (hα : 0 ≤ α) (hα1 : α ≤ 1) : e ^ α ≤ 1 + e := by
  rcases le_total e 1 with h | h
  · linarith [Real.rpow_le_one he h hα]
  · calc e ^ α ≤ e ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hα1
      _ = e := Real.rpow_one e
      _ ≤ 1 + e := by linarith

/-- The bound for the errors at a point in a form that can be integrated. -/
lemma errBound_le {α β γ t₀ t a ρ e C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (ht₀ : 0 < t₀) (ht : 1 ≤ t) (hC : 1 ≤ C)
    (ha : 0 ≤ a) (haC : a ≤ C / t) (_hρ : 0 ≤ ρ) (he : 0 ≤ e) :
    errBound α β γ t₀ t a ρ e ≤ t₀ ^ (8 * β) * (ρ * e ^ α)
      + 3 * C ^ 2 * t₀ ^ (8 * β) * t ^ (-(3 / 2) : ℝ) * (a + e)
      + Real.exp (-(α * γ * (t - t₀))) * (a * e ^ α)
      + cutRadius β t₀ t ^ (-α) * (2 * a + C * e + ρ) := by
  have ht0 : 0 < t := by linarith
  have hC0 : 0 < C := by linarith
  have hq : 0 < t ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hb : 0 < t₀ ^ (8 * β) := Real.rpow_pos_of_pos ht₀ _
  have hRc : 0 < cutRadius β t₀ t := mul_pos (Real.rpow_pos_of_pos ht₀ _) (Real.exp_pos _)
  have hR : 0 < cutRadius β t₀ t ^ (-α) := Real.rpow_pos_of_pos hRc _
  have ha32 : a ^ (3 / 2 : ℝ) ≤ C ^ 2 * t ^ (-(3 / 2) : ℝ) := by
    calc a ^ (3 / 2 : ℝ) ≤ (C / t) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow ha haC (by norm_num)
      _ = C ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ) := by
          rw [Real.div_rpow hC0.le ht0.le, Real.rpow_neg ht0.le, div_eq_mul_inv]
      _ ≤ C ^ (2 : ℝ) * t ^ (-(3 / 2) : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hC (show (3 / 2 : ℝ) ≤ 2 by norm_num)
          gcongr
      _ = _ := by rw [Real.rpow_two]
  have ha2 : a ^ 2 ≤ C ^ 2 * t ^ (-(3 / 2) : ℝ) := by
    calc a ^ 2 ≤ (C / t) ^ 2 := pow_le_pow_left₀ ha haC 2
      _ = C ^ 2 * t ^ (-2 : ℝ) := by
          rw [div_pow, Real.rpow_neg ht0.le, Real.rpow_two, div_eq_mul_inv]
      _ ≤ _ := by
          have := Real.rpow_le_rpow_of_exponent_le ht (show (-2 : ℝ) ≤ -(3 / 2) by norm_num)
          gcongr
  have hsplit52 : a ^ (5 / 2 : ℝ) = a ^ (3 / 2 : ℝ) * a := by
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by norm_num)]
    · nth_rewrite 3 [← Real.rpow_one a]
      rw [← Real.rpow_add h0]; norm_num
  have hsplit2 : a ^ 2 * e ^ (1 / 2 : ℝ) ≤ a ^ (3 / 2 : ℝ) * (a + e) := by
    rcases eq_or_lt_of_le ha with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]; simp
    · have h1 : a ^ 2 = a ^ (3 / 2 : ℝ) * a ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add h0, ← Real.rpow_two]; norm_num
      rw [h1, mul_assoc]
      gcongr
      have h2 : a ^ (1 / 2 : ℝ) = Real.sqrt a := (Real.sqrt_eq_rpow a).symm
      have h3 : e ^ (1 / 2 : ℝ) = Real.sqrt e := (Real.sqrt_eq_rpow e).symm
      rw [h2, h3]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt he, sq_nonneg (Real.sqrt a - Real.sqrt e), Real.sqrt_nonneg a,
        Real.sqrt_nonneg e]
  have hmid : a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ) ≤ 3 * C ^ 2 * t ^ (-(3 / 2) : ℝ) * (a + e) := by
    have h1 : a ^ 2 * e ≤ C ^ 2 * t ^ (-(3 / 2) : ℝ) * (a + e) :=
      mul_le_mul ha2 (by linarith) he (by positivity)
    have h2 : a ^ 2 * e ^ (1 / 2 : ℝ) ≤ C ^ 2 * t ^ (-(3 / 2) : ℝ) * (a + e) :=
      hsplit2.trans (by gcongr)
    have h3 : a ^ (5 / 2 : ℝ) ≤ C ^ 2 * t ^ (-(3 / 2) : ℝ) * (a + e) := by
      rw [hsplit52]; exact mul_le_mul ha32 (by linarith) ha (by positivity)
    linarith
  have hea := rpow_le_one_add_self he hα.le hα1
  have haC' : a ≤ C := haC.trans (div_le_self hC0.le ht)
  have h6 : a * e ^ α ≤ a + C * e := by
    calc a * e ^ α ≤ a * (1 + e) := by gcongr
      _ = a + a * e := by ring
      _ ≤ _ := by gcongr
  unfold errBound
  have e1 : t₀ ^ (8 * β) * (ρ * e ^ α + a ^ 2 * e + a ^ 2 * e ^ (1 / 2 : ℝ) + a ^ (5 / 2 : ℝ)) ≤
      t₀ ^ (8 * β) * (ρ * e ^ α) + 3 * C ^ 2 * t₀ ^ (8 * β) * t ^ (-(3 / 2) : ℝ) * (a + e) := by
    have := mul_le_mul_of_nonneg_left hmid hb.le
    nlinarith
  have e2 := mul_le_mul_of_nonneg_left h6 hR.le
  nlinarith

/-- The bound for the errors, integrated over space, as a function of the time. -/
noncomputable def errG (c : RefConst) (α β γ t₀ : ℝ) (gr : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t₀ ^ (8 * β) * kc c ^ 2) *
      ((∫⁻ y', ENNReal.ofReal (r t y' ^ (1 / (1 - α)))) ^ (1 - α) + ENNReal.ofReal (gr t))
    + ENNReal.ofReal (3 * c.C ^ 2 * t₀ ^ (8 * β) * t ^ (-(3 / 2) : ℝ) * (kc c * (c.Cl 1 + c.C) + kc c))
    + ENNReal.ofReal (Real.exp (-(α * γ * (t - t₀))) *
        (kc c ^ 2 * (c.Cl (1 / (1 - α)) ^ (1 - α) + c.C) * t ^ (-α)))
    + ENNReal.ofReal (cutRadius β t₀ t ^ (-α) *
        (2 * (kc c * (c.Cl 1 + c.C)) + c.C * kc c + kc c * c.C))

lemma ex_eq (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ∀ᵐ x : ℝ, 0 ≤ velEnt (fun v => f t (x, v)) (F.gas t (y t x)) ∧
      ex F y f t x = ENNReal.ofReal (velEnt (fun v => f t (x, v)) (F.gas t (y t x))) := by
  obtain ⟨K, -, hK⟩ := rel_integrable (lo_pos h.good) (one_le_hi h.good) h.hp h.hW
  filter_upwards [slice_adm h ht] with x hx
  obtain ⟨-, h1, -, h2⟩ := hK _ (state_inBox h.ref h.good ht (y t x)) _ hx
  exact ⟨h1, h2⟩

lemma r_nonneg (hF : IsRef c t₀ T F A r) {t : ℝ} (ht : t ∈ Icc t₀ T) (y' : ℝ) : 0 ≤ r t y' := by
  refine le_trans ?_ (hF.r_lower t ht y')
  unfold Ref.second
  positivity

lemma err_space (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {α β γ : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {gr : ℝ → ℝ} (hgr : ∀ y', r t y' ≤ gr t) :
    (∫⁻ x, ENNReal.ofReal (errBound α β γ t₀ t (A t (y t x)) (r t (y t x))
      (velEnt (fun v => f t (x, v)) (F.gas t (y t x))))) ≤
      errG c α β γ t₀ gr r t * (1 + weightedEnt F y f t) := by
  have ht1 : 1 ≤ t := h.ht₀.trans ht.1
  have ht0 : 0 < t := by linarith
  have ht₀0 : 0 < t₀ := by linarith [h.ht₀]
  have hC := h.good.one_le_C
  have hC0 : 0 ≤ c.C := by linarith
  have hCl := h.good.Cl_nonneg 1
  have hCl2 := h.good.Cl_nonneg (1 / (1 - α))
  have hkc : 0 ≤ kc c := by linarith [(kc_bounds h.good).1]
  have hym : Measurable (y t) := (y_mono h ht).measurable
  set E := weightedEnt F y f t with hE
  have hb : 0 ≤ t₀ ^ (8 * β) := Real.rpow_nonneg ht₀0.le _
  have hq : 0 ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg ht0.le _
  have hRc : 0 < cutRadius β t₀ t := mul_pos (Real.rpow_pos_of_pos ht₀0 _) (Real.exp_pos _)
  have hR : 0 ≤ cutRadius β t₀ t ^ (-α) := Real.rpow_nonneg hRc.le _
  set cq : ℝ := 3 * c.C ^ 2 * t₀ ^ (8 * β) * t ^ (-(3 / 2) : ℝ) with hcq
  have hcq0 : 0 ≤ cq := by positivity
  set ce : ℝ := Real.exp (-(α * γ * (t - t₀))) with hce
  have hce0 : 0 ≤ ce := (Real.exp_pos _).le
  set cR : ℝ := cutRadius β t₀ t ^ (-α) with hcR
  have hmA : Measurable fun x => ENNReal.ofReal (A t (y t x)) :=
    ENNReal.measurable_ofReal.comp ((h.ref.A_meas.comp (measurable_const.prodMk measurable_id)).comp hym)
  have hmr : Measurable fun x => ENNReal.ofReal (r t (y t x)) :=
    ENNReal.measurable_ofReal.comp ((h.ref.r_meas.comp (measurable_const.prodMk measurable_id)).comp hym)
  have hme := ex_meas h ht
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal (errBound α β γ t₀ t (A t (y t x)) (r t (y t x))
      (velEnt (fun v => f t (x, v)) (F.gas t (y t x)))) ≤
      ENNReal.ofReal (t₀ ^ (8 * β)) * (ENNReal.ofReal (r t (y t x)) * ex F y f t x ^ α)
        + ENNReal.ofReal cq * (ENNReal.ofReal (A t (y t x)) + ex F y f t x)
        + ENNReal.ofReal ce * (ENNReal.ofReal (A t (y t x)) * ex F y f t x ^ α)
        + ENNReal.ofReal cR * (ENNReal.ofReal 2 * ENNReal.ofReal (A t (y t x)) + ENNReal.ofReal c.C * ex F y f t x
            + ENNReal.ofReal (r t (y t x))) := by
    filter_upwards [ex_eq h ht] with x hx
    obtain ⟨he0, hex⟩ := hx
    have hA0 := h.ref.A_nonneg t ht (y t x)
    have hr0 := r_nonneg h.ref ht (y t x)
    set e := velEnt (fun v => f t (x, v)) (F.gas t (y t x)) with he
    have heα : 0 ≤ e ^ α := Real.rpow_nonneg he0 _
    have e1 : ENNReal.ofReal (t₀ ^ (8 * β)) * (ENNReal.ofReal (r t (y t x)) * ENNReal.ofReal (e ^ α)) =
        ENNReal.ofReal (t₀ ^ (8 * β) * (r t (y t x) * e ^ α)) := by
      rw [← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul hb]
    have e2 : ENNReal.ofReal cq * (ENNReal.ofReal (A t (y t x)) + ENNReal.ofReal e) =
        ENNReal.ofReal (cq * (A t (y t x) + e)) := by
      rw [← ENNReal.ofReal_add hA0 he0, ← ENNReal.ofReal_mul hcq0]
    have e3 : ENNReal.ofReal ce * (ENNReal.ofReal (A t (y t x)) * ENNReal.ofReal (e ^ α)) =
        ENNReal.ofReal (ce * (A t (y t x) * e ^ α)) := by
      rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hce0]
    have e4 : ENNReal.ofReal cR * (ENNReal.ofReal 2 * ENNReal.ofReal (A t (y t x)) + ENNReal.ofReal c.C * ENNReal.ofReal e
        + ENNReal.ofReal (r t (y t x))) = ENNReal.ofReal (cR * (2 * A t (y t x) + c.C * e + r t (y t x))) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul hC0,
        ← ENNReal.ofReal_add (p := 2 * A t (y t x)) (q := c.C * e) (by positivity) (by positivity),
        ← ENNReal.ofReal_add (p := 2 * A t (y t x) + c.C * e) (by positivity) hr0, ← ENNReal.ofReal_mul hR]
    rw [hex, ENNReal.ofReal_rpow_of_nonneg he0 hα.le, e1, e2, e3, e4,
      ← ENNReal.ofReal_add (p := t₀ ^ (8 * β) * (r t (y t x) * e ^ α)) (by positivity) (by positivity),
      ← ENNReal.ofReal_add (q := ce * (A t (y t x) * e ^ α)) (by positivity) (by positivity),
      ← ENNReal.ofReal_add (q := cR * (2 * A t (y t x) + c.C * e + r t (y t x))) (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (errBound_le hα hα1.le ht₀0 ht1 hC hA0 (h.ref.A_le t ht _) hr0 he0)
  refine (lintegral_mono_ae hpt).trans ?_
  have m1 : Measurable fun x => ENNReal.ofReal (t₀ ^ (8 * β)) * (ENNReal.ofReal (r t (y t x)) * ex F y f t x ^ α) :=
    (hmr.mul (hme.pow_const _)).const_mul _
  have m2 : Measurable fun x => ENNReal.ofReal cq * (ENNReal.ofReal (A t (y t x)) + ex F y f t x) :=
    (hmA.add hme).const_mul _
  have m3 : Measurable fun x => ENNReal.ofReal ce * (ENNReal.ofReal (A t (y t x)) * ex F y f t x ^ α) :=
    (hmA.mul (hme.pow_const _)).const_mul _
  have m4 : Measurable fun x => ENNReal.ofReal 2 * ENNReal.ofReal (A t (y t x)) := hmA.const_mul _
  have m5 : Measurable fun x => ENNReal.ofReal c.C * ex F y f t x := hme.const_mul _
  have i1 := r_holder h ht hα hα1 hgr
  have i2 := A_int1 h ht
  have i3 : (∫⁻ x, ex F y f t x) ≤ ENNReal.ofReal (kc c) * (1 + E) :=
    (ex_int h ht).trans (by gcongr; exact le_add_self)
  have i4 := A_holder h ht hα hα1
  have i5 := r_int1 h ht
  rw [lint_add4 m1 m2 m3,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hmA, lint_add3 m4 m5,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold errG
  rw [add_mul, add_mul, add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · calc _ ≤ ENNReal.ofReal (t₀ ^ (8 * β)) * (ENNReal.ofReal (kc c ^ 2) *
          ((∫⁻ y', ENNReal.ofReal (r t y' ^ (1 / (1 - α)))) ^ (1 - α) + ENNReal.ofReal (gr t)) * (1 + E)) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (p := t₀ ^ (8 * β)) hb]; ring
  · calc _ ≤ ENNReal.ofReal cq * (ENNReal.ofReal (kc c * (c.Cl 1 + c.C)) * (1 + E) + ENNReal.ofReal (kc c) * (1 + E)) := by
          gcongr
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hkc, ← mul_assoc, ← ENNReal.ofReal_mul hcq0]
  · calc _ ≤ ENNReal.ofReal ce * (ENNReal.ofReal (kc c ^ 2 * (c.Cl (1 / (1 - α)) ^ (1 - α) + c.C) * t ^ (-α)) *
          (1 + E)) := by gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hce0]
  · calc _ ≤ ENNReal.ofReal cR * (ENNReal.ofReal 2 * (ENNReal.ofReal (kc c * (c.Cl 1 + c.C)) * (1 + E)) +
          ENNReal.ofReal c.C * (ENNReal.ofReal (kc c) * (1 + E)) + ENNReal.ofReal (kc c * c.C) * (1 + E)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul hC0,
            ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hR]

/-! ### The integral over the time -/

lemma exp_int {a t₀ T : ℝ} (ha : 0 < a) (hT : t₀ ≤ T) :
    (∫⁻ t in Icc t₀ T, ENNReal.ofReal (Real.exp (-(a * (t - t₀))))) ≤ ENNReal.ofReal (1 / a) := by
  have hcont : Continuous fun t : ℝ => Real.exp (-(a * (t - t₀))) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (Eventually.of_forall fun t => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hder : ∀ q ∈ uIcc t₀ T, HasDerivAt (fun q => -(1 / a) * Real.exp (-(a * (q - t₀))))
      (Real.exp (-(a * (q - t₀)))) q := by
    intro q _
    have h1 : HasDerivAt (fun q => -(a * (q - t₀))) (-a) q := by
      have h0 : HasDerivAt (fun q => a * (q - t₀)) a q := by
        simpa using ((hasDerivAt_id q).sub_const t₀).const_mul a
      exact h0.neg
    have h2 := h1.exp.const_mul (-(1 / a))
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)]
  have h3 : 0 < Real.exp (-(a * (T - t₀))) := Real.exp_pos _
  have h4 : 0 < 1 / a := by positivity
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  nlinarith

lemma pow_int {t₀ T : ℝ} (ht₀ : 1 ≤ t₀) (hT : t₀ ≤ T) :
    (∫⁻ t in Icc t₀ T, ENNReal.ofReal (t ^ (-(3 / 2) : ℝ))) ≤ ENNReal.ofReal (2 * t₀ ^ (-(1 / 2) : ℝ)) := by
  have ht₀0 : 0 < t₀ := by linarith
  have hnot : (0 : ℝ) ∉ uIcc t₀ T := by
    rw [uIcc_of_le hT]; intro h; linarith [h.1]
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) volume t₀ T :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hnot)
  have hint2 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) (Icc t₀ T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Real.rpow_nonneg (by linarith [ht.1]) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
    integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]
  have h1 : 0 < T ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have e : (-(3 / 2) : ℝ) + 1 = -(1 / 2) := by norm_num
  rw [e]
  linarith [h1, show (T ^ (-(1 / 2) : ℝ) - t₀ ^ (-(1 / 2) : ℝ)) / (-(1 / 2)) =
    2 * t₀ ^ (-(1 / 2) : ℝ) - 2 * T ^ (-(1 / 2) : ℝ) by ring]

lemma cutRadius_rpow {β t₀ t α : ℝ} (ht₀ : 0 < t₀) :
    cutRadius β t₀ t ^ (-α) = t₀ ^ (-(α * β)) * Real.exp (-(α * β * (t - t₀))) := by
  unfold cutRadius
  rw [Real.mul_rpow (Real.rpow_nonneg ht₀.le _) (Real.exp_pos _).le, ← Real.rpow_mul ht₀.le, ← Real.exp_mul]
  congr 2 <;> ring

lemma errG_meas (hr : Measurable (Function.uncurry r)) {gr : ℝ → ℝ} (hgr : Measurable gr) (α β γ t₀ : ℝ) :
    Measurable (errG c α β γ t₀ gr r) := by
  have h1 : Measurable fun t => ∫⁻ y', ENNReal.ofReal (r t y' ^ (1 / (1 - α))) :=
    (ENNReal.measurable_ofReal.comp (hr.pow_const _)).lintegral_prod_right'
  have h2 : Measurable fun t : ℝ => cutRadius β t₀ t := by unfold cutRadius; fun_prop
  unfold errG
  refine (((measurable_const.mul ((h1.pow_const _).add (ENNReal.measurable_ofReal.comp hgr))).add ?_).add ?_).add ?_
  · exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_id.pow_const _)).mul measurable_const)
  · exact ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun t : ℝ => Real.exp (-(α * γ * (t - t₀)))).mul
      (measurable_const.mul (measurable_id.pow_const _)))
  · exact ENNReal.measurable_ofReal.comp ((h2.pow_const _).mul measurable_const)

/-- The bound for all errors, integrated over the time, is a negative power of `t₀`. -/
lemma errG_int (hc : c.Good) {α β γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β ≤ 1 / 32)
    (hβα : 16 * β ≤ c.α) (hγ : 0 < γ) (hl : c.l₀ ≤ 1 / (1 - α)) {α' : ℝ} (hα' : α' ≤ α * β) :
    ∃ K ≥ (1 : ℝ), ∀ {t₀ T : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ}, 1 ≤ t₀ → t₀ ≤ T → IsRef c t₀ T F A r →
      ∀ {gr : ℝ → ℝ}, Measurable gr → (∫⁻ t in Icc t₀ T, ENNReal.ofReal (gr t)) ≤ ENNReal.ofReal (c.C * t₀ ^ (-c.α)) →
        (∫⁻ t in Icc t₀ T, errG c α β γ t₀ gr r t) ≤ ENNReal.ofReal (K * t₀ ^ (-α')) := by
  have hC := hc.one_le_C
  have hkc := (kc_bounds hc).1
  have hCl1 := hc.Cl_nonneg 1
  have h1α : 0 < 1 - α := by linarith
  set l : ℝ := 1 / (1 - α) with hldef
  have hCl2 := hc.Cl_nonneg l
  have hCl3 : 0 ≤ c.Cl l ^ (1 - α) := Real.rpow_nonneg hCl2 _
  set K₁ : ℝ := kc c ^ 2 * (c.Cl l + c.C) with hK₁
  set K₂ : ℝ := 3 * c.C ^ 2 * (kc c * (c.Cl 1 + c.C) + kc c) * 2 with hK₂
  set K₃ : ℝ := kc c ^ 2 * (c.Cl l ^ (1 - α) + c.C) * (1 / (α * γ)) with hK₃
  set K₄ : ℝ := (2 * (kc c * (c.Cl 1 + c.C)) + c.C * kc c + kc c * c.C) * (1 / (α * β)) with hK₄
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hK₄0 : 0 ≤ K₄ := by positivity
  refine ⟨K₁ + K₂ + K₃ + K₄ + 1, by linarith, ?_⟩
  intro t₀ T F A r ht₀ hT hF gr hgrm hgri
  have ht₀0 : 0 < t₀ := by linarith
  have hαβ : α * β ≤ α := by nlinarith
  have hαβ2 : α * β ≤ β := by nlinarith
  have hpw : ∀ {a : ℝ}, a ≤ -(α * β) → t₀ ^ a ≤ t₀ ^ (-α') := fun {a} ha =>
    Real.rpow_le_rpow_of_exponent_le ht₀ (by linarith)
  have hP : 0 < t₀ ^ (-α') := Real.rpow_pos_of_pos ht₀0 _
  have hb : 0 ≤ t₀ ^ (8 * β) := Real.rpow_nonneg ht₀0.le _
  have hN : Measurable fun t => ∫⁻ y', ENNReal.ofReal (r t y' ^ l) :=
    (ENNReal.measurable_ofReal.comp (hF.r_meas.pow_const _)).lintegral_prod_right'
  have m1 : Measurable fun t => ENNReal.ofReal (t₀ ^ (8 * β) * kc c ^ 2) *
      ((∫⁻ y', ENNReal.ofReal (r t y' ^ l)) ^ (1 - α) + ENNReal.ofReal (gr t)) :=
    measurable_const.mul ((hN.pow_const _).add (ENNReal.measurable_ofReal.comp hgrm))
  have m2 : Measurable fun t : ℝ => ENNReal.ofReal (3 * c.C ^ 2 * t₀ ^ (8 * β) * t ^ (-(3 / 2) : ℝ) *
      (kc c * (c.Cl 1 + c.C) + kc c)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_id.pow_const _)).mul measurable_const)
  have m3 : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(α * γ * (t - t₀))) *
      (kc c ^ 2 * (c.Cl l ^ (1 - α) + c.C) * t ^ (-α))) :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun t : ℝ => Real.exp (-(α * γ * (t - t₀)))).mul
      (measurable_const.mul (measurable_id.pow_const _)))
  have i1 : (∫⁻ t in Icc t₀ T, ENNReal.ofReal (t₀ ^ (8 * β) * kc c ^ 2) *
      ((∫⁻ y', ENNReal.ofReal (r t y' ^ l)) ^ (1 - α) + ENNReal.ofReal (gr t))) ≤ ENNReal.ofReal (K₁ * t₀ ^ (-α')) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hN.pow_const _)]
    have h1 := hF.r_int l hl
    have h2 : (1 : ℝ) / l = 1 - α := by rw [hldef]; field_simp
    rw [h2] at h1
    have h3 : 0 ≤ t₀ ^ (-c.α) := Real.rpow_nonneg ht₀0.le _
    calc _ ≤ ENNReal.ofReal (t₀ ^ (8 * β) * kc c ^ 2) *
          (ENNReal.ofReal (c.Cl l * t₀ ^ (-c.α)) + ENNReal.ofReal (c.C * t₀ ^ (-c.α))) := by gcongr
      _ = ENNReal.ofReal (K₁ * (t₀ ^ (8 * β) * t₀ ^ (-c.α))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [hK₁]; ring
      _ ≤ _ := by
          rw [← Real.rpow_add ht₀0]
          have := hpw (a := 8 * β + -c.α) (by linarith)
          gcongr
  have i2 : (∫⁻ t in Icc t₀ T, ENNReal.ofReal (3 * c.C ^ 2 * t₀ ^ (8 * β) * t ^ (-(3 / 2) : ℝ) *
      (kc c * (c.Cl 1 + c.C) + kc c))) ≤ ENNReal.ofReal (K₂ * t₀ ^ (-α')) := by
    have h1 : ∀ t : ℝ, ENNReal.ofReal (3 * c.C ^ 2 * t₀ ^ (8 * β) * t ^ (-(3 / 2) : ℝ) * (kc c * (c.Cl 1 + c.C) + kc c)) =
        ENNReal.ofReal (3 * c.C ^ 2 * t₀ ^ (8 * β) * (kc c * (c.Cl 1 + c.C) + kc c)) * ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)) := by
      intro t
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (3 * c.C ^ 2 * t₀ ^ (8 * β) * (kc c * (c.Cl 1 + c.C) + kc c)) *
          ENNReal.ofReal (2 * t₀ ^ (-(1 / 2) : ℝ)) := by gcongr; exact pow_int ht₀ hT
      _ = ENNReal.ofReal (K₂ * (t₀ ^ (8 * β) * t₀ ^ (-(1 / 2) : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [hK₂]; ring
      _ ≤ _ := by
          rw [← Real.rpow_add ht₀0]
          have := hpw (a := 8 * β + -(1 / 2)) (by linarith)
          gcongr
  have i3 : (∫⁻ t in Icc t₀ T, ENNReal.ofReal (Real.exp (-(α * γ * (t - t₀))) *
      (kc c ^ 2 * (c.Cl l ^ (1 - α) + c.C) * t ^ (-α)))) ≤ ENNReal.ofReal (K₃ * t₀ ^ (-α')) := by
    have hq : 0 ≤ kc c ^ 2 * (c.Cl l ^ (1 - α) + c.C) * t₀ ^ (-α') := by positivity
    calc _ ≤ ∫⁻ t in Icc t₀ T, ENNReal.ofReal (kc c ^ 2 * (c.Cl l ^ (1 - α) + c.C) * t₀ ^ (-α')) *
          ENNReal.ofReal (Real.exp (-(α * γ * (t - t₀)))) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← ENNReal.ofReal_mul hq, mul_comm]
          apply ENNReal.ofReal_le_ofReal
          have h2 : t ^ (-α) ≤ t₀ ^ (-α) := Real.rpow_le_rpow_of_nonpos ht₀0 ht.1 (by linarith)
          have h3 := h2.trans (hpw (a := -α) (by linarith))
          have h4 := (Real.exp_pos (-(α * γ * (t - t₀)))).le
          gcongr
      _ ≤ ENNReal.ofReal (kc c ^ 2 * (c.Cl l ^ (1 - α) + c.C) * t₀ ^ (-α')) * ENNReal.ofReal (1 / (α * γ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact exp_int (by positivity) hT
      _ = _ := by rw [← ENNReal.ofReal_mul hq]; congr 1; rw [hK₃]; ring
  have i4 : (∫⁻ t in Icc t₀ T, ENNReal.ofReal (cutRadius β t₀ t ^ (-α) *
      (2 * (kc c * (c.Cl 1 + c.C)) + c.C * kc c + kc c * c.C))) ≤ ENNReal.ofReal (K₄ * t₀ ^ (-α')) := by
    set Q : ℝ := 2 * (kc c * (c.Cl 1 + c.C)) + c.C * kc c + kc c * c.C with hQ
    have hQ0 : 0 ≤ Q := by positivity
    calc _ ≤ ∫⁻ t in Icc t₀ T, ENNReal.ofReal (Q * t₀ ^ (-α')) *
          ENNReal.ofReal (Real.exp (-(α * β * (t - t₀)))) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          rw [← ENNReal.ofReal_mul (by positivity), cutRadius_rpow ht₀0]
          apply ENNReal.ofReal_le_ofReal
          have h3 := hpw (a := -(α * β)) le_rfl
          have h4 := (Real.exp_pos (-(α * β * (t - t₀)))).le
          calc _ = Q * t₀ ^ (-(α * β)) * Real.exp (-(α * β * (t - t₀))) := by ring
            _ ≤ _ := by gcongr
      _ ≤ ENNReal.ofReal (Q * t₀ ^ (-α')) * ENNReal.ofReal (1 / (α * β)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact exp_int (by positivity) hT
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [hK₄]; ring
  unfold errG
  rw [lint_add4 m1 m2 m3]
  calc _ ≤ ENNReal.ofReal (K₁ * t₀ ^ (-α')) + ENNReal.ofReal (K₂ * t₀ ^ (-α')) + ENNReal.ofReal (K₃ * t₀ ^ (-α')) +
        ENNReal.ofReal (K₄ * t₀ ^ (-α')) := add_le_add (add_le_add (add_le_add i1 i2) i3) i4
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith

end EntAux

end GasFollowsEuler

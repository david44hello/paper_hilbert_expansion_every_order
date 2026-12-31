-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCrudeAuxE

public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the errors, integrated over space
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The entropy at `(t, x)`. -/
noncomputable def ex (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ≥0∞ :=
  ent0 (fun v => f t (x, v)) (F.gas t (y t x))

lemma ex_meas (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) : Measurable (ex F y f t) := by
  have h1 : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal (relDensity (f t z) (refGas F y t z)) :=
    ENNReal.measurable_ofReal.comp (relDensity_meas (f_meas h.sol.meas t) (refGas_meas h ht))
  exact h1.lintegral_prod_right'

/-- The constant for the change of variables. -/
noncomputable def kc (c : RefConst) : ℝ := 4 / lo c * (lo c)⁻¹

lemma lo_le_one (hc : c.Good) : lo c ≤ 1 := lo_le_m.trans hc.m_le

lemma kc_bounds (hc : c.Good) : 1 ≤ kc c ∧ 4 / lo c ≤ kc c ∧ (lo c)⁻¹ ≤ kc c := by
  have h1 := lo_pos hc
  have h2 : 1 ≤ (lo c)⁻¹ := (one_le_inv₀ h1).mpr (lo_le_one hc)
  have h3 : 4 / lo c = 4 * (lo c)⁻¹ := by ring
  unfold kc
  rw [h3]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma ex_int (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    (∫⁻ x, ex F y f t x) ≤ ENNReal.ofReal (kc c) * weightedEnt F y f t := by
  have h1 := ent0_int_le h ht (w := fun _ => 1) measurable_const
  simp only [one_mul] at h1
  refine h1.trans ?_
  gcongr
  · exact (kc_bounds h.good).2.2
  · exact entW_le _ (fun _ => le_rfl) t

/-- A function of `(t, y(t, x))`, integrated over space. -/
lemma space_plain (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {k : ℝ → ℝ≥0∞}
    (hk : Measurable k) {K : ℝ≥0∞} (hK : K ≠ ⊤) (hkK : ∀ y', k y' ≤ K) :
    (∫⁻ x, k (y t x)) ≤ ENNReal.ofReal (kc c) * ((∫⁻ y', k y') + K * weightedEnt F y f t) := by
  have h1 := slope_int h ht hk hK hkK (w := fun _ => 1) measurable_const (fun _ => le_rfl)
  simp only [one_mul] at h1
  refine h1.trans ?_
  calc _ ≤ ENNReal.ofReal (kc c) * (∫⁻ y', k y') + K * (ENNReal.ofReal (kc c) * weightedEnt F y f t) := by
        gcongr
        · exact (kc_bounds h.good).2.1
        · exact le_rfl
        · exact entW_le _ (fun _ => le_rfl) t
    _ = _ := by ring

/-- Hölder's inequality for the product of a function of `(t, y(t, x))` with a power of the entropy. -/
lemma space_holder (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {k : ℝ → ℝ}
    (hk : Measurable k) (hk0 : ∀ y', 0 ≤ k y') {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ y', k y' ≤ S) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∫⁻ x, ENNReal.ofReal (k (y t x)) * ex F y f t x ^ α) ≤
      ENNReal.ofReal (kc c ^ 2) * ((∫⁻ y', ENNReal.ofReal (k y' ^ (1 / (1 - α)))) ^ (1 - α) + ENNReal.ofReal S) *
        (1 + weightedEnt F y f t) := by
  set l : ℝ := 1 / (1 - α) with hl
  have h1α : 0 < 1 - α := by linarith
  have hl0 : 0 < l := by positivity
  have hl1 : 1 / l = 1 - α := by rw [hl]; field_simp
  have hkc := kc_bounds h.good
  have hkc0 : 0 ≤ kc c := by linarith
  have hym : Measurable (y t) := (y_mono h ht).measurable
  have hpq : l.HolderConjugate (1 / α) := by
    rw [hl, one_div, one_div]
    exact Real.HolderConjugate.inv_inv h1α hα (by ring)
  have hm1 : Measurable fun x => ENNReal.ofReal (k (y t x)) := ENNReal.measurable_ofReal.comp (hk.comp hym)
  have hm2 : Measurable fun x => ex F y f t x ^ α := (ex_meas h ht).pow_const α
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hm1.aemeasurable hm2.aemeasurable
  simp only [Pi.mul_apply] at hH
  refine hH.trans ?_
  set E := weightedEnt F y f t with hE
  set N : ℝ≥0∞ := ∫⁻ y', ENNReal.ofReal (k y' ^ l) with hN
  set Z : ℝ≥0∞ := ENNReal.ofReal (kc c) * (1 + E) with hZ
  have hKZ : 1 ≤ ENNReal.ofReal (kc c) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hkc.1
  have hZ1 : 1 ≤ Z := by
    calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul' hKZ le_self_add
  have e1 : (∫⁻ x, ENNReal.ofReal (k (y t x)) ^ l) ^ (1 / l) ≤
      (ENNReal.ofReal (kc c) * (N ^ (1 - α) + ENNReal.ofReal S)) * Z ^ (1 - α) := by
    have h2 : (∫⁻ x, ENNReal.ofReal (k (y t x)) ^ l) = ∫⁻ x, ENNReal.ofReal (k (y t x) ^ l) :=
      lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hk0 _) hl0.le
    have hm3 : Measurable fun y' => ENNReal.ofReal (k y' ^ l) := ENNReal.measurable_ofReal.comp (hk.pow_const l)
    have h3 := space_plain h ht hm3 (K := ENNReal.ofReal (S ^ l)) ENNReal.ofReal_ne_top
      (fun y' => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hk0 _) (hS _) hl0.le))
    rw [h2, hl1]
    calc _ ≤ (ENNReal.ofReal (kc c) * (N + ENNReal.ofReal (S ^ l) * E)) ^ (1 - α) :=
          ENNReal.rpow_le_rpow h3 h1α.le
      _ ≤ (Z * (N + ENNReal.ofReal (S ^ l))) ^ (1 - α) := by
          refine ENNReal.rpow_le_rpow ?_ h1α.le
          rw [hZ, mul_assoc]
          gcongr
          calc N + ENNReal.ofReal (S ^ l) * E ≤ 1 * N + ENNReal.ofReal (S ^ l) * E + (E * N + 1 * ENNReal.ofReal (S ^ l)) := by
                rw [one_mul N]; exact le_self_add
            _ = _ := by ring
      _ = Z ^ (1 - α) * (N + ENNReal.ofReal (S ^ l)) ^ (1 - α) := ENNReal.mul_rpow_of_nonneg _ _ h1α.le
      _ ≤ Z ^ (1 - α) * (N ^ (1 - α) + ENNReal.ofReal S) := by
          gcongr
          refine (ENNReal.rpow_add_le_add_rpow _ _ h1α.le (by linarith)).trans ?_
          gcongr
          rw [← ENNReal.ofReal_rpow_of_nonneg hS0 hl0.le, ← ENNReal.rpow_mul]
          have : l * (1 - α) = 1 := by rw [hl]; field_simp
          rw [this, ENNReal.rpow_one]
      _ ≤ _ := by
          rw [mul_comm]
          gcongr
          calc N ^ (1 - α) + ENNReal.ofReal S = 1 * (N ^ (1 - α) + ENNReal.ofReal S) := (one_mul _).symm
            _ ≤ _ := by gcongr
  have e2 : (∫⁻ x, (ex F y f t x ^ α) ^ (1 / α)) ^ (1 / (1 / α)) ≤ Z ^ α := by
    have h2 : (∫⁻ x, (ex F y f t x ^ α) ^ (1 / α)) = ∫⁻ x, ex F y f t x := by
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hα.ne', ENNReal.rpow_one]
    rw [h2, one_div_one_div]
    refine ENNReal.rpow_le_rpow ((ex_int h ht).trans ?_) hα.le
    rw [hZ]
    gcongr
    exact le_add_self
  calc _ ≤ ((ENNReal.ofReal (kc c) * (N ^ (1 - α) + ENNReal.ofReal S)) * Z ^ (1 - α)) * Z ^ α := mul_le_mul' e1 e2
    _ = (ENNReal.ofReal (kc c) * (N ^ (1 - α) + ENNReal.ofReal S)) * Z := by
        rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1α.le hα.le]
        rw [show 1 - α + α = 1 by ring, ENNReal.rpow_one]
    _ = _ := by rw [hZ, ENNReal.ofReal_pow hkc0]; ring

/-- The slope, integrated over space. -/
lemma A_int1 (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    (∫⁻ x, ENNReal.ofReal (A t (y t x))) ≤
      ENNReal.ofReal (kc c * (c.Cl 1 + c.C)) * (1 + weightedEnt F y f t) := by
  have h1 := A_space h ht (w := fun _ => 1) measurable_const (fun _ => le_rfl)
  simp only [one_mul] at h1
  have hkc := kc_bounds h.good
  have hCl := h.good.Cl_nonneg 1
  have hC := h.good.one_le_C
  refine h1.trans ?_
  have e : entW F y f (fun _ => 1) t ≤ weightedEnt F y f t := entW_le _ (fun _ => le_rfl) t
  calc _ ≤ ENNReal.ofReal (kc c * (c.Cl 1 + c.C)) * 1 + ENNReal.ofReal (kc c * (c.Cl 1 + c.C)) * weightedEnt F y f t := by
        rw [mul_one]
        have e1 : 4 / lo c * c.Cl 1 ≤ kc c * (c.Cl 1 + c.C) := by
          have := mul_le_mul_of_nonneg_right hkc.2.1 hCl
          nlinarith [hkc.1]
        have e2 : c.C * (4 / lo c * (lo c)⁻¹) ≤ kc c * (c.Cl 1 + c.C) := by
          change c.C * kc c ≤ _
          nlinarith [hkc.1]
        exact add_le_add (ENNReal.ofReal_le_ofReal e1) (mul_le_mul' (ENNReal.ofReal_le_ofReal e2) e)
    _ = _ := by ring

/-- The number `𝗋`, integrated over space. -/
lemma r_int1 (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    (∫⁻ x, ENNReal.ofReal (r t (y t x))) ≤ ENNReal.ofReal (kc c * c.C) * (1 + weightedEnt F y f t) := by
  have hkc := kc_bounds h.good
  have hm : Measurable fun y' => ENNReal.ofReal (r t y') :=
    ENNReal.measurable_ofReal.comp (h.ref.r_meas.comp (measurable_const.prodMk measurable_id))
  refine (space_plain h ht hm ENNReal.ofReal_ne_top (fun y' => ENNReal.ofReal_le_ofReal (h.ref.r_le t ht y'))).trans ?_
  rw [ENNReal.ofReal_mul (by linarith), mul_assoc]
  gcongr
  rw [mul_add, mul_one]
  gcongr
  exact h.ref.r_int₁ t ht

/-- The slope with a power of the entropy. -/
lemma A_holder (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∫⁻ x, ENNReal.ofReal (A t (y t x)) * ex F y f t x ^ α) ≤
      ENNReal.ofReal (kc c ^ 2 * (c.Cl (1 / (1 - α)) ^ (1 - α) + c.C) * t ^ (-α)) * (1 + weightedEnt F y f t) := by
  have ht1 : 1 ≤ t := h.ht₀.trans ht.1
  have ht0 : 0 < t := by linarith
  have hC := h.good.one_le_C
  have h1α : 0 < 1 - α := by linarith
  have hCl := h.good.Cl_nonneg (1 / (1 - α))
  have hm : Measurable (A t) := h.ref.A_meas.comp (measurable_const.prodMk measurable_id)
  refine (space_holder h ht hm (h.ref.A_nonneg t ht) (S := c.C / t) (by positivity) (h.ref.A_le t ht) hα hα1).trans ?_
  gcongr
  have hl : 1 ≤ 1 / (1 - α) := by rw [le_div_iff₀ h1α]; linarith
  have h1 := h.ref.A_int t ht (1 / (1 - α)) hl
  have h2 : (∫⁻ y', ENNReal.ofReal (A t y' ^ (1 / (1 - α)))) ^ (1 - α) ≤
      ENNReal.ofReal (c.Cl (1 / (1 - α)) ^ (1 - α) * t ^ (-α)) := by
    refine (ENNReal.rpow_le_rpow h1 h1α.le).trans ?_
    have h3 : 0 ≤ t ^ (1 - 1 / (1 - α)) := Real.rpow_nonneg ht0.le _
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCl h3) h1α.le, Real.mul_rpow hCl h3, ← Real.rpow_mul ht0.le]
    apply le_of_eq
    congr 3
    field_simp
    ring
  have h4 : c.C / t ≤ c.C * t ^ (-α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    have h7 : t ^ (-1 : ℝ) ≤ t ^ (-α) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    gcongr
  have h5 : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht0.le _
  have h6 : 0 ≤ c.Cl (1 / (1 - α)) ^ (1 - α) := Real.rpow_nonneg hCl _
  calc _ ≤ ENNReal.ofReal (kc c ^ 2) * (ENNReal.ofReal (c.Cl (1 / (1 - α)) ^ (1 - α) * t ^ (-α)) + ENNReal.ofReal (c.C * t ^ (-α))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The number `𝗋` with a power of the entropy. -/
lemma r_holder (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {G : ℝ} (hG : ∀ y', r t y' ≤ G) :
    (∫⁻ x, ENNReal.ofReal (r t (y t x)) * ex F y f t x ^ α) ≤
      ENNReal.ofReal (kc c ^ 2) * ((∫⁻ y', ENNReal.ofReal (r t y' ^ (1 / (1 - α)))) ^ (1 - α) + ENNReal.ofReal G) *
        (1 + weightedEnt F y f t) := by
  have hm : Measurable (r t) := h.ref.r_meas.comp (measurable_const.prodMk measurable_id)
  have hr0 : ∀ y', 0 ≤ r t y' := fun y' => by
    refine le_trans ?_ (h.ref.r_lower t ht y')
    unfold Ref.second
    positivity
  exact space_holder h ht hm hr0 ((hr0 0).trans (hG 0)) hG hα hα1

end EntAux

end GasFollowsEuler

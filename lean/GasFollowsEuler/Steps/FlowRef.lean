-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.FlowRefAux

public import Mathlib.Analysis.Calculus.Deriv.Shift

public import Mathlib.Analysis.Calculus.Deriv.CompMul

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Scaling of derivatives -/

private theorem deriv_scale_time (t₀ : ℝ) (k : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => k (s / t₀ - 1)) t = t₀⁻¹ * deriv k (t / t₀ - 1) := by
  have h1 : (fun s => k (s / t₀ - 1)) = fun s => (fun r => k (r - 1)) (t₀⁻¹ * s) := by
    funext s; simp only [div_eq_inv_mul]
  rw [h1, deriv_comp_mul_left t₀⁻¹ (fun r => k (r - 1)) t, deriv_comp_sub_const, smul_eq_mul, div_eq_inv_mul]

private theorem deriv_scale_space (t₀ : ℝ) (k : ℝ → ℝ) (y : ℝ) :
    deriv (fun z => k (z / t₀)) y = t₀⁻¹ * deriv k (y / t₀) := by
  have h1 : (fun z => k (z / t₀)) = fun z => k (t₀⁻¹ * z) := by
    funext z; rw [div_eq_inv_mul]
  rw [h1, deriv_comp_mul_left t₀⁻¹ k y, smul_eq_mul, div_eq_inv_mul]

/-- The flow in the units of the mean free path. -/
private noncomputable def scaleRef (t₀ : ℝ) (G : Ref) : Ref :=
  ⟨fun t y => G.τ (t / t₀ - 1) (y / t₀), fun t y => G.u (t / t₀ - 1) (y / t₀), fun t y => G.θ (t / t₀ - 1) (y / t₀)⟩

private theorem second_scale (t₀ : ℝ) (k : ℝ → ℝ → ℝ) (t y : ℝ) :
    Ref.second (fun t y => k (t / t₀ - 1) (y / t₀)) t y = (t₀⁻¹) ^ 2 * Ref.second k (t / t₀ - 1) (y / t₀) := by
  have h1 : (fun s => deriv (fun s' => k (s' / t₀ - 1) (y / t₀)) s) =
      fun s => t₀⁻¹ * (fun r => deriv (fun s' => k s' (y / t₀)) r) (s / t₀ - 1) :=
    funext fun s => deriv_scale_time t₀ (fun r => k r (y / t₀)) s
  have h2 : (fun s => deriv (fun z => k (s / t₀ - 1) (z / t₀)) y) =
      fun s => t₀⁻¹ * (fun r => deriv (k r) (y / t₀)) (s / t₀ - 1) :=
    funext fun s => deriv_scale_space t₀ (k (s / t₀ - 1)) y
  have h3 : deriv (fun z => k (t / t₀ - 1) (z / t₀)) = fun z => t₀⁻¹ * deriv (k (t / t₀ - 1)) (z / t₀) :=
    funext fun z => deriv_scale_space t₀ (k (t / t₀ - 1)) z
  have h4 := deriv_scale_time t₀ (fun r => deriv (fun s' => k s' (y / t₀)) r) t
  have h5 := deriv_scale_time t₀ (fun r => deriv (k r) (y / t₀)) t
  have h6 := deriv_scale_space t₀ (deriv (k (t / t₀ - 1))) y
  unfold Ref.second
  simp only
  rw [h1, h2, h3, deriv_const_mul_field, deriv_const_mul_field, deriv_const_mul_field, h4, h5, h6]
  simp only [abs_mul]
  rw [← sq_abs t₀⁻¹]
  ring

/-! ### Integrals of the bounds -/

/-- `c` for `|y| ≤ R` and `0` for `|y| > R`. -/
private noncomputable def box (R c y : ℝ) : ℝ := if |y| ≤ R then c else 0

private theorem box_measurable (R c : ℝ) : Measurable (Function.uncurry fun (_ : ℝ) (y : ℝ) => box R c y) := by
  have h : Measurable (box R c) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const
  exact h.comp measurable_snd

private theorem box_nonneg {R c : ℝ} (hc : 0 ≤ c) (y : ℝ) : 0 ≤ box R c y := by
  unfold box; split_ifs <;> [exact hc; exact le_rfl]

private theorem box_le {R c : ℝ} (hc : 0 ≤ c) (y : ℝ) : box R c y ≤ c := by
  unfold box; split_ifs <;> [exact le_rfl; exact hc]

private theorem lintegral_box {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) :
    ∫⁻ y, ENNReal.ofReal (box R c y) = ENNReal.ofReal (c * (2 * R)) := by
  have h : (fun y => ENNReal.ofReal (box R c y)) = (Icc (-R) R).indicator fun _ => ENNReal.ofReal c := by
    funext y
    unfold box
    by_cases hy : |y| ≤ R
    · rw [indicator_of_mem (show y ∈ Icc (-R) R from abs_le.1 hy)]; simp [hy]
    · rw [indicator_of_notMem (show y ∉ Icc (-R) R from fun h => hy (abs_le.2 h))]; simp [hy]
  rw [h, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul hc]
  congr 1; ring

private theorem lintegral_box_rpow {R c l : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (hl : 1 ≤ l) :
    ∫⁻ y, ENNReal.ofReal (box R c y ^ l) = ENNReal.ofReal (c ^ l * (2 * R)) := by
  have h : ∀ y, box R c y ^ l = box R (c ^ l) y := by
    intro y
    unfold box
    split_ifs
    · rfl
    · exact Real.zero_rpow (by linarith)
  simp only [h]
  exact lintegral_box hR (Real.rpow_nonneg hc l)

/-! ### Powers of the time -/

private theorem pow_time {T t₀ t₁ α : ℝ} (hT : 0 < T) (ht₀ : 1 ≤ t₀) (h₁ : t₀ ≤ t₁) (h₂ : t₁ ≤ (1 + T) * t₀) (hα : 0 < α)
    (hα1 : α ≤ 1) : t₀ ^ (-α) ≤ (1 + T) * t₁ ^ (-α) := by
  have h0 : 0 < t₀ := by linarith
  have h1 : 0 < t₁ := by linarith
  have hT1 : 0 < 1 + T := by linarith
  have h3 : t₁ ^ α ≤ (1 + T) * t₀ ^ α := by
    calc t₁ ^ α ≤ ((1 + T) * t₀) ^ α := Real.rpow_le_rpow h1.le h₂ hα.le
      _ = (1 + T) ^ α * t₀ ^ α := Real.mul_rpow hT1.le h0.le
      _ ≤ (1 + T) * t₀ ^ α := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h0.le _)
        calc (1 + T) ^ α ≤ (1 + T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα1
          _ = 1 + T := Real.rpow_one _
  have h4 : 0 < t₀ ^ α := Real.rpow_pos_of_pos h0 _
  have h5 : 0 < t₁ ^ α := Real.rpow_pos_of_pos h1 _
  rw [Real.rpow_neg h0.le, Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ h5, inv_mul_le_iff₀ h4]
  linarith

private theorem inv_le_pow_time {t₀ α : ℝ} (ht₀ : 1 ≤ t₀) (hα1 : α ≤ 1) : t₀⁻¹ ≤ t₀ ^ (-α) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le ht₀ (by linarith)

/-- `∫ A^l dy` for `A = (K / t₀) 1_{|y| ≤ K t₀}`. -/
private theorem A_int_aux {T K t₀ t l : ℝ} (hK : 1 ≤ K) (hT : 0 < T) (ht₀ : 1 ≤ t₀) (h₁ : t₀ ≤ t)
    (h₂ : t ≤ (1 + T) * t₀) (hl : 1 ≤ l) :
    (K / t₀) ^ l * (2 * (K * t₀)) ≤ 2 * K ^ (l + 1) * (1 + T) ^ (l - 1) * t ^ (1 - l) := by
  have h0 : 0 < t₀ := by linarith
  have h1 : 0 < t := by linarith
  have hK0 : 0 < K := by linarith
  have hT1 : 0 < 1 + T := by linarith
  have e1 : (K / t₀) ^ l * (2 * (K * t₀)) = 2 * K ^ (l + 1) * t₀ ^ (1 - l) := by
    rw [Real.div_rpow hK0.le h0.le, Real.rpow_add hK0, Real.rpow_one, Real.rpow_sub h0, Real.rpow_one]
    ring
  have h3 : t₀ ^ (1 - l) ≤ (1 + T) ^ (l - 1) * t ^ (1 - l) := by
    have h4 : (t / (1 + T)) ≤ t₀ := by rw [div_le_iff₀ hT1]; linarith
    have h5 : t₀ ^ (1 - l) ≤ (t / (1 + T)) ^ (1 - l) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)
    refine h5.trans (le_of_eq ?_)
    rw [Real.div_rpow h1.le hT1.le, div_eq_inv_mul, ← Real.rpow_neg hT1.le]
    congr 2; ring
  rw [e1, mul_assoc (2 * K ^ (l + 1))]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `∫ (∫ r^l dy)^{1/l} dt` for `r = (K₂ / t₀²) 1_{|y| ≤ K t₀}`. -/
private theorem r_int_aux {T K K₂ t₀ t₁ l l₀ : ℝ} (hK : 1 ≤ K) (hK₂ : 0 ≤ K₂) (hT : 0 < T) (ht₀ : 1 ≤ t₀) (h₁ : t₀ ≤ t₁)
    (h₂ : t₁ ≤ (1 + T) * t₀) (hl₀ : 1 < l₀) (hl : l₀ ≤ l) :
    ((K₂ / t₀ ^ 2) ^ l * (2 * (K * t₀))) ^ (1 / l) * ((1 + T) * t₀ - t₁) ≤
      2 * K * K₂ * T * (1 + T) * t₁ ^ (-(1 - 1 / l₀)) := by
  have h0 : 0 < t₀ := by linarith
  have hK0 : 0 < K := by linarith
  have hT1 : 0 < 1 + T := by linarith
  have hl0 : 0 < l := by linarith
  have hl00 : 0 < l₀ := by linarith
  have hc : 0 ≤ K₂ / t₀ ^ 2 := by positivity
  have hinv : 1 / l ≤ 1 / l₀ := one_div_le_one_div_of_le hl00 hl
  have hinv1 : 1 / l₀ < 1 := by rw [div_lt_one hl00]; exact hl₀
  have hinv0 : 0 < 1 / l₀ := by positivity
  have e1 : ((K₂ / t₀ ^ 2) ^ l * (2 * (K * t₀))) ^ (1 / l) = K₂ / t₀ ^ 2 * ((2 * K) ^ (1 / l) * t₀ ^ (1 / l)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hc l) (by positivity), ← Real.rpow_mul hc, mul_one_div_cancel hl0.ne',
      Real.rpow_one, ← mul_assoc 2 K t₀, Real.mul_rpow (by positivity) h0.le]
  have h3 : (2 * K) ^ (1 / l) ≤ 2 * K := by
    calc (2 * K) ^ (1 / l) ≤ (2 * K) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 2 * K := Real.rpow_one _
  have h4 : t₀ ^ (1 / l) ≤ t₀ ^ (1 / l₀) := Real.rpow_le_rpow_of_exponent_le ht₀ hinv
  have h5 : (1 + T) * t₀ - t₁ ≤ T * t₀ := by linarith
  have h6 : 0 ≤ (1 + T) * t₀ - t₁ := by linarith
  have h7 : t₀ ^ (1 / l₀) = t₀ * t₀ ^ (-(1 - 1 / l₀)) := by
    conv_rhs => rw [← Real.rpow_one_add' h0.le (by linarith)]
    congr 1; ring
  have h8 := pow_time hT ht₀ h₁ h₂ (α := 1 - 1 / l₀) (by linarith) (by linarith)
  rw [e1]
  calc K₂ / t₀ ^ 2 * ((2 * K) ^ (1 / l) * t₀ ^ (1 / l)) * ((1 + T) * t₀ - t₁)
      ≤ K₂ / t₀ ^ 2 * ((2 * K) * t₀ ^ (1 / l₀)) * (T * t₀) := by gcongr
    _ = 2 * K * K₂ * T * t₀ ^ (-(1 - 1 / l₀)) := by rw [h7]; field_simp
    _ ≤ 2 * K * K₂ * T * ((1 + T) * t₁ ^ (-(1 - 1 / l₀))) := by gcongr
    _ = _ := by ring

/-! ### The reference -/

/-- The constants of the reference. -/
private noncomputable def flowConst (T m B K l₀ : ℝ) : RefConst where
  m := m
  B := B
  C := K * (1 + T) + (K ^ 2 + K) * (1 + 2 * K + T * (1 + T))
  α := 1 - 1 / l₀
  l₀ := l₀
  Cl := fun l => 2 * K ^ (l + 1) * (1 + T) ^ (l - 1) + 2 * K * (K ^ 2 + K) * T * (1 + T)

private theorem flowConst_good {T m B K l₀ : ℝ} (hT : 0 < T) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hl₀ : 1 < l₀) : (flowConst T m B K l₀).Good where
  m_pos := hm
  m_le := hm1
  one_le_B := hB
  one_le_C := by
    have h1 : 0 ≤ (K ^ 2 + K) * (1 + 2 * K + T * (1 + T)) := by positivity
    have h2 : 1 ≤ K * (1 + T) := by nlinarith
    simp only [flowConst]; linarith
  α_pos := by
    have : 1 / l₀ < 1 := by rw [div_lt_one (by linarith)]; exact hl₀
    simp only [flowConst]; linarith
  one_lt_l₀ := hl₀
  Cl_nonneg := by
    intro l
    simp only [flowConst]
    positivity

private theorem flowUnit_isRef {T m B K l₀ : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (h : FlowUnit T m B K U G X) (hl₀ : 1 < l₀) {t₀ t₁ : ℝ} (ht₀ : 1 ≤ t₀) (ht₁ : t₁ ∈ Icc t₀ ((1 + T / 2) * t₀)) :
    IsRef (flowConst T m B K l₀) t₁ ((1 + T) * t₀) (scaleRef t₀ G) (fun _ y => box (K * t₀) (K / t₀) y)
      (fun _ y => box (K * t₀) ((K ^ 2 + K) / t₀ ^ 2) y) := by
  have hT := h.T_pos
  have hK := h.one_le_K
  have hK0 : 0 < K := by linarith
  have h0 : 0 < t₀ := by linarith
  have h0' : t₀ ≠ 0 := h0.ne'
  have h01 : 0 < t₁ := by linarith [ht₁.1]
  have ht₁' : t₁ ≤ (1 + T) * t₀ := by nlinarith [ht₁.2]
  have hK2 : 0 ≤ K ^ 2 + K := by positivity
  have hR : 0 ≤ K * t₀ := by positivity
  have hA0 : 0 ≤ K / t₀ := by positivity
  have hr0 : 0 ≤ (K ^ 2 + K) / t₀ ^ 2 := by positivity
  have hα : 0 < 1 - 1 / l₀ := by
    have : 1 / l₀ < 1 := by rw [div_lt_one (by linarith)]; exact hl₀
    linarith
  have hα1 : 1 - 1 / l₀ ≤ 1 := by
    have : 0 < 1 / l₀ := by positivity
    linarith
  -- the time in the units of the flow
  have hmem : ∀ t ∈ Icc t₁ ((1 + T) * t₀), t / t₀ - 1 ∈ Icc 0 T := by
    intro t ht
    have h1 : t₀ ≤ t := ht₁.1.trans ht.1
    constructor
    · rw [sub_nonneg, one_le_div h0]; exact h1
    · rw [sub_le_iff_le_add, div_le_iff₀ h0]; linarith [ht.2]
  -- the far part
  have hfar : ∀ y, ¬ |y| ≤ K * t₀ → K < |y / t₀| := by
    intro y hy
    push Not at hy
    rw [abs_div, abs_of_pos h0, lt_div_iff₀ h0]; exact hy
  have hsm : ∀ {k : ℝ → ℝ → ℝ}, (∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) →
      ∀ t ∈ Icc t₁ ((1 + T) * t₀), ∀ y,
        ContDiffAt ℝ 2 (Function.uncurry fun t y => k (t / t₀ - 1) (y / t₀)) (t, y) := by
    intro k hk t ht y
    have h1 : ContDiff ℝ 2 (fun q : ℝ × ℝ => (q.1 / t₀ - 1, q.2 / t₀)) := by fun_prop
    exact ContDiffAt.comp (t, y) (g := Function.uncurry k) (hk _ (hmem t ht) (y / t₀)) h1.contDiffAt
  -- the first derivatives
  have ea : ∀ t y, (scaleRef t₀ G).a t y = t₀⁻¹ * G.a (t / t₀ - 1) (y / t₀) := fun t y =>
    deriv_scale_space t₀ (G.u (t / t₀ - 1)) y
  have eb : ∀ t y, (scaleRef t₀ G).b t y = t₀⁻¹ * G.b (t / t₀ - 1) (y / t₀) := fun t y =>
    deriv_scale_space t₀ (G.θ (t / t₀ - 1)) y
  have eτ : ∀ t y, deriv ((scaleRef t₀ G).τ t) y = t₀⁻¹ * deriv (G.τ (t / t₀ - 1)) (y / t₀) := fun t y =>
    deriv_scale_space t₀ (G.τ (t / t₀ - 1)) y
  have er : ∀ t ∈ Icc t₁ ((1 + T) * t₀), ∀ y, (scaleRef t₀ G).r₀ t y = 0 := by
    intro t ht y
    have h1 : deriv (fun s => (scaleRef t₀ G).u s y) t = t₀⁻¹ * deriv (fun s => G.u s (y / t₀)) (t / t₀ - 1) :=
      deriv_scale_time t₀ (fun s => G.u s (y / t₀)) t
    have h2 : deriv ((scaleRef t₀ G).pres t) y = t₀⁻¹ * deriv (G.pres (t / t₀ - 1)) (y / t₀) :=
      deriv_scale_space t₀ (G.pres (t / t₀ - 1)) y
    have h3 := h.momentum _ (hmem t ht) (y / t₀)
    unfold Ref.r₀ at h3 ⊢
    rw [h1, h2, ← mul_add, h3, mul_zero]
  have hslope : ∀ t ∈ Icc t₁ ((1 + T) * t₀), ∀ y,
      |(scaleRef t₀ G).a t y| + |deriv ((scaleRef t₀ G).τ t) y| + |(scaleRef t₀ G).b t y| ≤ box (K * t₀) (K / t₀) y := by
    intro t ht y
    rw [ea, eb, eτ, abs_mul, abs_mul, abs_mul, ← mul_add, ← mul_add, abs_of_pos (inv_pos.2 h0)]
    unfold box
    split_ifs with hy
    · rw [show K / t₀ = t₀⁻¹ * K from div_eq_inv_mul _ _]
      exact mul_le_mul_of_nonneg_left (h.slopes _ (hmem t ht) _) (inv_pos.2 h0).le
    · rw [h.far₁ _ (hmem t ht) _ (hfar y hy), mul_zero]
  have hC1 : 1 ≤ (flowConst T m B K l₀).C := (flowConst_good hT h.m_pos h.m_le h.one_le_B hK hl₀).one_le_C
  have hC2 : K * (1 + T) ≤ (flowConst T m B K l₀).C := by
    have h1 : 0 ≤ (K ^ 2 + K) * (1 + 2 * K + T * (1 + T)) := by positivity
    simp only [flowConst]; linarith
  have hC3 : (K ^ 2 + K) * (1 + 2 * K + T * (1 + T)) ≤ (flowConst T m B K l₀).C := by
    have h1 : 0 ≤ K * (1 + T) := by positivity
    simp only [flowConst]; linarith
  have hsq : (K ^ 2 + K) / t₀ ^ 2 ≤ K ^ 2 + K := div_le_self hK2 (one_le_pow₀ ht₀)
  constructor
  · exact hsm h.smooth_τ
  · exact hsm h.smooth_u
  · exact hsm h.smooth_θ
  · exact fun t ht y => h.box_τ _ (hmem t ht) _
  · exact fun t ht y => h.box_u _ (hmem t ht) _
  · exact fun t ht y => h.box_θ _ (hmem t ht) _
  · intro t ht y
    rw [ea, ← h.mass _ (hmem t ht) (y / t₀)]
    exact deriv_scale_time t₀ (fun s => G.τ s (y / t₀)) t
  · intro t ht y
    have h1 : deriv (fun s => (scaleRef t₀ G).θ s y) t = t₀⁻¹ * deriv (fun s => G.θ s (y / t₀)) (t / t₀ - 1) :=
      deriv_scale_time t₀ (fun s => G.θ s (y / t₀)) t
    have h2 : (scaleRef t₀ G).pres t y = G.pres (t / t₀ - 1) (y / t₀) := rfl
    rw [h1, h2, ea, h.energy _ (hmem t ht) (y / t₀)]
    ring
  · exact box_measurable _ _
  · exact fun t _ y => box_nonneg hA0 y
  · intro t ht y
    exact (hslope t ht y).trans (le_mul_of_one_le_left (box_nonneg hA0 y) hC1)
  · intro t ht y
    have h1 : 0 < t := h01.trans_le ht.1
    refine (box_le hA0 y).trans ?_
    rw [div_le_div_iff₀ h0 h1]
    calc K * t ≤ K * ((1 + T) * t₀) := mul_le_mul_of_nonneg_left ht.2 hK0.le
      _ = K * (1 + T) * t₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 h0.le
  · intro t ht l hl
    rw [lintegral_box_rpow hR hA0 hl]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (A_int_aux hK hT ht₀ (ht₁.1.trans ht.1) ht.2 hl).trans ?_
    have h1 : 0 < t := h01.trans_le ht.1
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1.le _)
    simp only [flowConst]
    have : 0 ≤ 2 * K * (K ^ 2 + K) * T * (1 + T) := by positivity
    linarith
  · exact box_measurable _ _
  · intro t ht y
    have e1 : Ref.second (scaleRef t₀ G).τ t y = (t₀⁻¹) ^ 2 * Ref.second G.τ (t / t₀ - 1) (y / t₀) :=
      second_scale t₀ G.τ t y
    have e2 : Ref.second (scaleRef t₀ G).u t y = (t₀⁻¹) ^ 2 * Ref.second G.u (t / t₀ - 1) (y / t₀) :=
      second_scale t₀ G.u t y
    have e3 : Ref.second (scaleRef t₀ G).θ t y = (t₀⁻¹) ^ 2 * Ref.second G.θ (t / t₀ - 1) (y / t₀) :=
      second_scale t₀ G.θ t y
    rw [er t ht y, e1, e2, e3, abs_zero, add_zero, add_assoc, add_assoc, ← mul_add, ← mul_add, ← add_assoc]
    unfold box
    split_ifs with hy
    · have h1 := mul_le_mul_of_nonneg_left (h.second _ (hmem t ht) (y / t₀)) (sq_nonneg t₀⁻¹)
      have h2 : (K ^ 2 + K) / t₀ ^ 2 = (K / t₀) ^ 2 + (t₀⁻¹) ^ 2 * K := by field_simp
      rw [h2]
      linarith
    · rw [h.far₂ _ (hmem t ht) _ (hfar y hy)]; simp
  · intro t ht y
    rw [er t ht y, abs_zero]
    exact mul_nonneg (by linarith) (box_nonneg hA0 y)
  · intro t ht y
    refine (box_le hr0 y).trans (hsq.trans (le_trans ?_ hC3))
    have : 0 ≤ 2 * K + T * (1 + T) := by positivity
    nlinarith
  · intro t ht
    rw [lintegral_box hR hr0]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hC3)
    have e1 : (K ^ 2 + K) / t₀ ^ 2 * (2 * (K * t₀)) = (K ^ 2 + K) * (2 * K) / t₀ := by field_simp
    rw [e1]
    refine (div_le_self (by positivity) ht₀).trans (mul_le_mul_of_nonneg_left ?_ hK2)
    have : 0 ≤ T * (1 + T) := by positivity
    linarith
  · refine ⟨fun _ => (K ^ 2 + K) / t₀ ^ 2, measurable_const, fun t _ y => box_le hr0 y, ?_⟩
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hr0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (inv_le_pow_time ht₀ hα1).trans (pow_time hT ht₀ ht₁.1 ht₁' hα hα1)
    have h2 : 0 ≤ t₁ ^ (-(1 - 1 / l₀)) := Real.rpow_nonneg h01.le _
    calc (K ^ 2 + K) / t₀ ^ 2 * ((1 + T) * t₀ - t₁) ≤ (K ^ 2 + K) / t₀ ^ 2 * (T * t₀) :=
          mul_le_mul_of_nonneg_left (by linarith [ht₁.1]) hr0
      _ = (K ^ 2 + K) * T * t₀⁻¹ := by field_simp
      _ ≤ (K ^ 2 + K) * T * ((1 + T) * t₁ ^ (-(1 - 1 / l₀))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K ^ 2 + K) * (T * (1 + T)) * t₁ ^ (-(1 - 1 / l₀)) := by ring
      _ ≤ (flowConst T m B K l₀).C * t₁ ^ (-(1 - 1 / l₀)) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hC3) h2
          refine mul_le_mul_of_nonneg_left ?_ hK2
          linarith
  · intro l hl
    have hl' : l₀ ≤ l := hl
    have hl1 : 1 ≤ l := by linarith
    have hl0 : 0 < l := by linarith
    simp only [lintegral_box_rpow hR hr0 hl1]
    have hn : 0 ≤ ((K ^ 2 + K) / t₀ ^ 2) ^ l * (2 * (K * t₀)) := by positivity
    rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_rpow_of_nonneg hn (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hn _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (r_int_aux hK hK2 hT ht₀ ht₁.1 ht₁' hl₀ hl').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h01.le _)
    simp only [flowConst]
    have : 0 ≤ 2 * K ^ (l + 1) * (1 + T) ^ (l - 1) := by positivity
    linarith

/-- **Section 5.1:** a smooth flow, written in its mass coordinate and in the units of the mean free path with `t₀ = 1/ε`, is a
reference with constants that do not depend on `t₀`, also if one starts at a later time `t₁` in the first half. Here `X(t, y)` is the point with the mass coordinate `y`. -/
theorem flow_reference {T L₀ l₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (hl₀ : 1 < l₀) :
    ∃ c : RefConst, c.Good ∧ c.l₀ ≤ l₀ ∧ ∃ K ≥ (1 : ℝ), ∀ t₀ ≥ (1 : ℝ),
      ∃ (F : Ref) (A r X : ℝ → ℝ → ℝ), (∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀), IsRef c t₁ ((1 + T) * t₀) F A r) ∧
        (∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, A t y ≤ K / t₀) ∧ X t₀ 0 = 0 ∧
        ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, HasDerivAt (X t) (F.τ t y) y ∧
          HasDerivWithinAt (fun s => X s y) (F.u t y) (Icc t₀ ((1 + T) * t₀)) t ∧
          F.state t y = U (t / t₀ - 1) (X t y / t₀) := by
  obtain ⟨m, B, K, G, X, h⟩ := flowUnit_exists hU
  have hT := h.T_pos
  refine ⟨flowConst T m B K l₀, flowConst_good hT h.m_pos h.m_le h.one_le_B h.one_le_K hl₀, le_rfl, K, h.one_le_K,
    fun t₀ ht₀ => ⟨scaleRef t₀ G, fun _ y => box (K * t₀) (K / t₀) y, fun _ y => box (K * t₀) ((K ^ 2 + K) / t₀ ^ 2) y,
      fun t y => t₀ * X (t / t₀ - 1) (y / t₀), fun t₁ ht₁ => flowUnit_isRef h hl₀ ht₀ ht₁, ?_, ?_, ?_⟩⟩
  · have hK := h.one_le_K
    exact fun t _ y => box_le (by positivity) y
  · have h0 : t₀ ≠ 0 := by positivity
    simp only [div_self h0, sub_self, zero_div, h.base, mul_zero]
  · intro t ht y
    have h0 : 0 < t₀ := by linarith
    have hmem : ∀ s ∈ Icc t₀ ((1 + T) * t₀), s / t₀ - 1 ∈ Icc 0 T := by
      intro s hs
      constructor
      · rw [sub_nonneg, one_le_div h0]; exact hs.1
      · rw [sub_le_iff_le_add, div_le_iff₀ h0]; linarith [hs.2]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := h.space _ (hmem t ht) (y / t₀)
      have h2 : HasDerivAt (fun z : ℝ => z / t₀) (1 / t₀) y := (hasDerivAt_id' y).div_const t₀
      have h3 : HasDerivAt (fun z => t₀ * X (t / t₀ - 1) (z / t₀)) _ y := (h1.comp y h2).const_mul t₀
      refine h3.congr_deriv ?_
      show _ = G.τ (t / t₀ - 1) (y / t₀)
      field_simp
    · have h1 := h.time _ (hmem t ht) (y / t₀)
      have h2 : HasDerivWithinAt (fun s : ℝ => s / t₀ - 1) (1 / t₀) (Icc t₀ ((1 + T) * t₀)) t :=
        (((hasDerivAt_id' t).div_const t₀).sub_const 1).hasDerivWithinAt
      have h3 : HasDerivWithinAt (fun s => t₀ * X (s / t₀ - 1) (y / t₀)) _ (Icc t₀ ((1 + T) * t₀)) t :=
        (HasDerivWithinAt.comp (h₂ := fun s => X s (y / t₀)) t h1 h2 (fun s hs => hmem s hs)).const_mul t₀
      refine h3.congr_deriv ?_
      show _ = G.u (t / t₀ - 1) (y / t₀)
      field_simp
    · have h1 := h.state _ (hmem t ht) (y / t₀)
      have h2 : t₀ * X (t / t₀ - 1) (y / t₀) / t₀ = X (t / t₀ - 1) (y / t₀) := by field_simp
      simp only [h2]
      exact h1

end GasFollowsEuler

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAux

public import GasFollowsEuler.Steps.BurgersXAux

@[expose] public section

/-!
# Diagonal systems with a bounded speed: uniqueness, the bound of Lax, solutions for all times
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

theorem flat_right {f : ℝ → ℝ} (hf : Differentiable ℝ f) {L : ℝ} (h : ∀ y ≥ L, deriv f y = 0) : ∀ y ≥ L, f y = f L := by
  intro y hy
  have := (convex_Ici L).norm_image_sub_le_of_norm_deriv_le (f := f) (C := 0) (fun x _ => hf x)
    (fun x hx => by rw [h x hx, norm_zero]) (mem_Ici.2 le_rfl) (mem_Ici.2 hy)
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem flat_left {f : ℝ → ℝ} (hf : Differentiable ℝ f) {L : ℝ} (h : ∀ y ≤ L, deriv f y = 0) : ∀ y ≤ L, f y = f L := by
  intro y hy
  have := (convex_Iic L).norm_image_sub_le_of_norm_deriv_le (f := f) (C := 0) (fun x _ => hf x)
    (fun x hx => by rw [h x hx, norm_zero]) (mem_Iic.2 le_rfl) (mem_Iic.2 hy)
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- A smooth function with a slope of compact support and its slope are bounded. -/
theorem flat_bounded {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {L : ℝ} (h : ∀ y, L ≤ |y| → deriv f y = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y, |f y| ≤ A ∧ |deriv f y| ≤ A := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hL : L ≤ |L| := le_abs_self L
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := -|L|) (b := |L|)).exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := -|L|) (b := |L|)).exists_bound_of_continuousOn
    (((contDiff_infty_iff_deriv).1 hf).2.continuous.continuousOn)
  have h0 : (0 : ℝ) ∈ Icc (-|L|) |L| := ⟨by simp, abs_nonneg L⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 h0)
  refine ⟨A + P, by positivity, fun y => ?_⟩
  by_cases hy : y ∈ Icc (-|L|) |L|
  · exact ⟨(hA y hy).trans (by linarith), (hP y hy).trans (by linarith)⟩
  · have hy' : |L| ≤ |y| := by
      by_contra hcon
      exact hy (abs_le.1 (not_le.1 hcon).le)
    refine ⟨?_, by rw [h y (hL.trans hy'), abs_zero]; positivity⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    · rw [flat_left hd (L := -|L|) (fun x hx => h x (hL.trans (by rw [le_abs]; right; linarith))) y hy.le]
      exact (hA _ ⟨le_rfl, by linarith [abs_nonneg L]⟩).trans (by linarith)
    · rw [flat_right hd (L := |L|) (fun x hx => h x (hL.trans (by rw [le_abs]; left; exact hx))) y hy.le]
      exact (hA _ ⟨by linarith [abs_nonneg L], le_rfl⟩).trans (by linarith)

section

variable {F : ℝ → ℝ} {c₀ V T : ℝ} {r s : ℝ → ℝ → ℝ}

/-- The values and the sign of the slope at `(t, y)` come from a point at the time zero. -/
theorem RSol.foot_r (hF : Speed F c₀ V) (h : RSol F T r s) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    ∃ x, y - V * t ≤ x ∧ x ≤ y - c₀ * t ∧ r t y = r 0 x ∧ ∃ e > (0 : ℝ), deriv (r t) y = e * deriv (r 0) x := by
  obtain ⟨η, h1, -, h3, h4, h5⟩ := h.char_r hF le_rfl ht.1 le_rfl ht.2 y
  have m0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have mt : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
  have h6 := h4 0 m0 t mt ht.1
  rw [h1, sub_zero] at h6
  refine ⟨η 0, by linarith, by linarith, (h3 0 m0).symm, ?_⟩
  have := h5 t mt
  rwa [h1] at this

theorem RSol.foot_s (hF : Speed F c₀ V) (h : RSol F T r s) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    ∃ x, y + c₀ * t ≤ x ∧ x ≤ y + V * t ∧ s t y = s 0 x ∧ ∃ e > (0 : ℝ), deriv (s t) y = e * deriv (s 0) x := by
  obtain ⟨x, h1, h2, h3, e, he, h4⟩ := h.mirror.foot_r hF ht (-y)
  rw [neg_neg] at h3
  rw [deriv_neg_reflect, deriv_neg_reflect, neg_neg] at h4
  exact ⟨-x, by linarith, by linarith, neg_injective h3, e, he, h4⟩

theorem RSol.flat_r (hF : Speed F c₀ V) (h : RSol F T r s) {L : ℝ} (hL : ∀ y, L ≤ |y| → deriv (r 0) y = 0) {t : ℝ}
    (ht : t ∈ Ico 0 T) {y : ℝ} (hy : L + V * t ≤ |y|) : deriv (r t) y = 0 := by
  obtain ⟨x, h1, h2, -, e, -, h4⟩ := h.foot_r hF ht y
  have h5 : |y| - |x| ≤ V * t := (abs_sub_abs_le_abs_sub y x).trans (abs_le.2
    ⟨by nlinarith [mul_nonneg hF.V_pos.le ht.1, mul_nonneg hF.pos.le ht.1], by linarith⟩)
  rw [h4, hL x (by linarith), mul_zero]

theorem RSol.slope_bounded (hF : Speed F c₀ V) (h : RSol F T r s) {L : ℝ} (hL : ∀ y, L ≤ |y| → deriv (r 0) y = 0) {t₁ : ℝ}
    (ht₁ : t₁ < T) : ∃ P : ℝ, 0 ≤ P ∧ ∀ t ∈ Icc 0 t₁, ∀ y, |deriv (r t) y| ≤ P := by
  obtain ⟨P, hP⟩ := ((isCompact_Icc (a := 0) (b := t₁)).prod (isCompact_Icc (a := -(L + V * t₁))
    (b := L + V * t₁))).exists_bound_of_continuousOn
    ((ContDiffOn.continuousOn h.smooth_r.dy).mono (prod_mono (Icc_subset_Ico_right ht₁) (subset_univ _)))
  refine ⟨|P|, abs_nonneg P, fun t ht y => ?_⟩
  by_cases hy : y ∈ Icc (-(L + V * t₁)) (L + V * t₁)
  · exact (hP (t, y) ⟨ht, hy⟩).trans (le_abs_self P)
  · have hy' : L + V * t₁ ≤ |y| := by
      by_contra hcon
      exact hy (abs_le.1 (not_le.1 hcon).le)
    rw [h.flat_r hF hL ⟨ht.1, ht.2.trans_lt ht₁⟩ (by nlinarith [mul_le_mul_of_nonneg_left ht.2 hF.V_pos.le]), abs_zero]
    exact abs_nonneg P

/-- One step of the iteration for the uniqueness. -/
theorem RSol.unique_step (hF : Speed F c₀ V) (h : RSol F T r s) {r' s' : ℝ → ℝ → ℝ} (h' : RSol F T r' s')
    (h0 : r 0 = r' 0) {t₁ P K l M : ℝ} (ht₁ : t₁ < T) (hP0 : 0 ≤ P) (hK0 : 0 ≤ K) (hM0 : 0 ≤ M) (hl : K * P ≤ l)
    (hP : ∀ t ∈ Icc 0 t₁, ∀ y, |deriv (r' t) y| ≤ P)
    (hK : ∀ t ∈ Icc 0 t₁, ∀ y, |F ((r t y - s t y) / 6) - F ((r' t y - s' t y) / 6)| ≤
      K * |(r t y - s t y) / 6 - (r' t y - s' t y) / 6|)
    (hM : ∀ t ∈ Icc 0 t₁, ∀ y, |r t y - r' t y| ≤ M * Real.exp (l * t) ∧ |s t y - s' t y| ≤ M * Real.exp (l * t)) :
    ∀ t ∈ Icc 0 t₁, ∀ y, |r t y - r' t y| ≤ M / 2 * Real.exp (l * t) := by
  intro t ht y
  have htT : t < T := ht.2.trans_lt ht₁
  obtain ⟨η, h1, h2, h3, -, -⟩ := h.char_r hF le_rfl ht.1 le_rfl htT y
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right htT
  have hsub' : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
  have hηc : ContinuousOn η (Icc 0 t) := fun τ hτ => (h2 τ hτ).continuousWithinAt
  set f' : ℝ → ℝ := fun τ => -((F ((r τ (η τ) - s τ (η τ)) / 6) - F ((r' τ (η τ) - s' τ (η τ)) / 6)) *
    deriv (r' τ) (η τ)) with hf'
  have hd : ∀ τ ∈ Icc 0 t, HasDerivWithinAt (fun τ => r τ (η τ) - r' τ (η τ)) (f' τ) (Icc 0 t) τ := by
    intro τ hτ
    have e1 := h.smooth_r.chain le_rfl htT hτ (h2 τ hτ) (h.eq_r τ (hsub hτ) (η τ))
    have e2 := h'.smooth_r.chain le_rfl htT hτ (h2 τ hτ) (h'.eq_r τ (hsub hτ) (η τ))
    refine (e1.fun_sub e2).congr_deriv ?_
    simp only [hf']; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun τ => r τ (η τ) - r' τ (η τ)) (f' := f')
    (a := 0) (b := t) (B := fun τ => M / 2 * Real.exp (l * τ)) (B' := fun τ => M / 2 * (Real.exp (l * τ) * l))
    (fun τ hτ => (hd τ hτ).continuousWithinAt)
    (fun τ hτ => (hd τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ))
    (by rw [h0]; simp; positivity)
    (fun τ => by
      have := (((hasDerivAt_id τ).const_mul l).exp).const_mul (M / 2)
      simpa using this)
    (fun τ hτ => by
      have hτ' : τ ∈ Icc 0 t₁ := hsub' (Ico_subset_Icc_self hτ)
      have b1 := hK τ hτ' (η τ)
      have b2 := hM τ hτ' (η τ)
      have b3 := hP τ hτ' (η τ)
      have b4 : |(r τ (η τ) - s τ (η τ)) / 6 - (r' τ (η τ) - s' τ (η τ)) / 6| ≤ M * Real.exp (l * τ) / 3 := by
        have : (r τ (η τ) - s τ (η τ)) / 6 - (r' τ (η τ) - s' τ (η τ)) / 6 =
            ((r τ (η τ) - r' τ (η τ)) - (s τ (η τ) - s' τ (η τ))) / 6 := by ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have := abs_sub (r τ (η τ) - r' τ (η τ)) (s τ (η τ) - s' τ (η τ))
        linarith [b2.1, b2.2]
      have hE : 0 < Real.exp (l * τ) := Real.exp_pos _
      simp only [hf', norm_neg, norm_mul, Real.norm_eq_abs]
      calc _ ≤ (K * (M * Real.exp (l * τ) / 3)) * P :=
            mul_le_mul (b1.trans (by gcongr)) b3 (abs_nonneg _) (by positivity)
        _ = (K * P) * (M * Real.exp (l * τ) / 3) := by ring
        _ ≤ l * (M * Real.exp (l * τ) / 3) := by gcongr
        _ ≤ M / 2 * (Real.exp (l * τ) * l) := by
          have : 0 ≤ l * (M * Real.exp (l * τ)) := by
            have : 0 ≤ l := (mul_nonneg hK0 hP0).trans hl
            positivity
          nlinarith) (right_mem_Icc.2 ht.1)
  simpa only [h1, Real.norm_eq_abs] using key

/-- A speed is Lipschitz continuous on bounded intervals. -/
theorem Speed.lipschitz (hF : Speed F c₀ V) (A : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c c', |c| ≤ A → |c'| ≤ A →
    |F c - F c'| ≤ K * |c - c'| := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn
    (((contDiff_infty_iff_deriv).1 hF.smooth).2.continuous.continuousOn)
  refine ⟨|K|, abs_nonneg K, fun c c' hc hc' => ?_⟩
  exact (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le (f := F) (fun x _ => (hF.smooth.differentiable (by simp)) x)
    (fun x hx => (hK x hx).trans (le_abs_self K)) (_root_.abs_le.1 hc') (_root_.abs_le.1 hc)

/-- **Uniqueness.** -/
theorem RSol.unique (hF : Speed F c₀ V) (h : RSol F T r s) {r' s' : ℝ → ℝ → ℝ} (h' : RSol F T r' s')
    (h0r : r 0 = r' 0) (h0s : s 0 = s' 0) {L A : ℝ} (hL : ∀ y, L ≤ |y| → deriv (r 0) y = 0 ∧ deriv (s 0) y = 0)
    (hA : ∀ y, |r 0 y| ≤ A ∧ |s 0 y| ≤ A) : ∀ t ∈ Ico 0 T, r t = r' t ∧ s t = s' t := by
  intro t₁ ht₁
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0).1
  have br : ∀ t ∈ Ico 0 T, ∀ y, |r t y| ≤ A ∧ |s t y| ≤ A ∧ |r' t y| ≤ A ∧ |s' t y| ≤ A := by
    intro t ht y
    obtain ⟨x₁, -, -, e₁, -⟩ := h.foot_r hF ht y
    obtain ⟨x₂, -, -, e₂, -⟩ := h.foot_s hF ht y
    obtain ⟨x₃, -, -, e₃, -⟩ := h'.foot_r hF ht y
    obtain ⟨x₄, -, -, e₄, -⟩ := h'.foot_s hF ht y
    rw [e₁, e₂, e₃, e₄, ← h0r, ← h0s]
    exact ⟨(hA _).1, (hA _).2, (hA _).1, (hA _).2⟩
  obtain ⟨P₁, hP₁0, hP₁⟩ := h'.slope_bounded hF (L := L) (fun y hy => by rw [← h0r]; exact (hL y hy).1) ht₁.2
  obtain ⟨P₂, hP₂0, hP₂⟩ := h'.mirror.slope_bounded hF (L := L)
    (fun y hy => by rw [deriv_neg_reflect, ← h0s]; exact (hL _ (by rwa [abs_neg])).2) ht₁.2
  obtain ⟨K, hK0, hK⟩ := hF.lipschitz A
  have hsub : Icc 0 t₁ ⊆ Ico 0 T := Icc_subset_Ico_right ht₁.2
  have hc : ∀ t ∈ Ico 0 T, ∀ y, |(r t y - s t y) / 6| ≤ A ∧ |(r' t y - s' t y) / 6| ≤ A := by
    intro t ht y
    obtain ⟨b1, b2, b3, b4⟩ := br t ht y
    rw [abs_le] at b1 b2 b3 b4
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  set l : ℝ := K * P₁ + K * P₂ with hl
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 t₁, ∀ y, |r t y - r' t y| ≤ (2 * A) / 2 ^ n * Real.exp (l * t) ∧
      |s t y - s' t y| ≤ (2 * A) / 2 ^ n * Real.exp (l * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht y
      obtain ⟨b1, b2, b3, b4⟩ := br t (hsub ht) y
      have hE : 1 ≤ Real.exp (l * t) := Real.one_le_exp (mul_nonneg (by positivity) ht.1)
      rw [pow_zero, div_one]
      have b5 : 2 * A ≤ 2 * A * Real.exp (l * t) := le_mul_of_one_le_right (by positivity) hE
      exact ⟨((abs_sub _ _).trans (by linarith)).trans b5, ((abs_sub _ _).trans (by linarith)).trans b5⟩
    | succ n ih =>
      have e : (2 * A) / 2 ^ (n + 1) = (2 * A) / 2 ^ n / 2 := by rw [pow_succ]; field_simp
      rw [e]
      have i1 := h.unique_step hF h' h0r ht₁.2 hP₁0 hK0 (M := (2 * A) / 2 ^ n) (l := l) (by positivity)
        (by rw [hl]; linarith [mul_nonneg hK0 hP₂0]) hP₁
        (fun t ht y => hK _ _ (hc t (hsub ht) y).1 (hc t (hsub ht) y).2) ih
      have i2 := h.mirror.unique_step hF h'.mirror (by rw [h0s]) ht₁.2 hP₂0 hK0 (M := (2 * A) / 2 ^ n) (l := l)
        (by positivity) (by rw [hl]; linarith [mul_nonneg hK0 hP₁0]) hP₂
        (fun t ht y => by
          have := hK _ _ (hc t (hsub ht) (-y)).1 (hc t (hsub ht) (-y)).2
          convert this using 3 <;> ring_nf)
        (fun t ht y => by
          have := ih t ht (-y)
          constructor
          · rw [show -s t (-y) - -s' t (-y) = -(s t (-y) - s' t (-y)) by ring, abs_neg]; exact this.2
          · rw [show -r t (-y) - -r' t (-y) = -(r t (-y) - r' t (-y)) by ring, abs_neg]; exact this.1)
      intro t ht y
      refine ⟨i1 t ht y, ?_⟩
      have := i2 t ht (-y)
      simp only [neg_neg] at this
      rwa [show -s t y - -s' t y = -(s t y - s' t y) by ring, abs_neg] at this
  have hm : t₁ ∈ Icc 0 t₁ := ⟨ht₁.1, le_rfl⟩
  have hlim : Tendsto (fun n : ℕ => (2 * A) / 2 ^ n * Real.exp (l * t₁)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 * A) * (1 / 2 : ℝ) ^ n * Real.exp (l * t₁)) atTop
        (𝓝 ((2 * A) * 0 * Real.exp (l * t₁))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at h1
    refine h1.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  constructor
  · funext y
    have := ge_of_tendsto' hlim fun n => (key n t₁ hm y).1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · funext y
    have := ge_of_tendsto' hlim fun n => (key n t₁ hm y).2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end

end GasFollowsEuler.XFlow

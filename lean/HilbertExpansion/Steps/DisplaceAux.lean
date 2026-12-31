-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocChange

public import HilbertExpansion.Steps.GronwallAuxA

public import GasFollowsEuler.Steps.TwoDispSet

import Mathlib.Tactic

@[expose] public section

/-!
# The two references `F̂` and `F^A` at one time

`F̂` is taken at the mass coordinate `y` of the gas and `F^A` at the mass coordinate `Y` of the approximate solution. Both are `F.hat Y t x y₁` with
`y₁ = y(t, x)` or `y₁ = Y(t, x)`.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

section

variable {k : Consts} {T ε p T' : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The constant for the bounds of `ψ` and of the slopes. -/
noncomputable def Consts.L (k : Consts) : ℝ := 5 * k.K + k.K ^ 3 + 2 * (k.K * 3 ^ k.q)

theorem Consts.L_pos {k : Consts} (hk : 1 ≤ k.K) : 0 < k.L := by unfold Consts.L; positivity

/-! ### Slopes and bounds of the fields -/

theorem approx_τ_pos (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z : ℝ) : 0 < F.τ t z :=
  (inv_pos.mpr (by linarith [hF.good.one_le_K])).trans_le (hF.box_τ t ht z).1

theorem approx_ρ_box (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z : ℝ) : k.K⁻¹ ≤ F.ρ t z ∧ F.ρ t z ≤ k.K := by
  have hK : 0 < k.K := by linarith [hF.good.one_le_K]
  obtain ⟨h1, h2⟩ := hF.box_τ t ht z
  exact ⟨inv_anti₀ (approx_τ_pos hF ht z) h2, (inv_anti₀ (inv_pos.mpr hK) h1).trans (le_of_eq (inv_inv _))⟩

theorem approx_lip (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z z' : ℝ) :
    |F.ρ t z - F.ρ t z'| ≤ k.K ^ 3 * ε * |z - z'| ∧ |F.θ t z - F.θ t z'| ≤ k.K * ε * |z - z'| := by
  have hK : 0 < k.K := by linarith [hF.good.one_le_K]
  have hslice : ∀ {g : ℝ → ℝ → ℝ}, (∀ z, ContDiffAt ℝ 2 (Function.uncurry g) (t, z)) → ∀ z, DifferentiableAt ℝ (g t) z := fun {g} hg z =>
    (mix_sections ((hg z).differentiableAt two_ne_zero)).2
  have hτ : |F.τ t z - F.τ t z'| ≤ k.K * ε * |z - z'| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ => hslice (hF.smooth_τ t ht) w) (fun w _ => (hF.first_τ t ht w).2) convex_univ (mem_univ z') (mem_univ z)
  refine ⟨?_, Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ => hslice (hF.smooth_θ t ht) w) (fun w _ => (hF.first_θ t ht w).2)
    convex_univ (mem_univ z') (mem_univ z)⟩
  have h1 := approx_τ_pos hF ht z
  have h2 := approx_τ_pos hF ht z'
  obtain ⟨a1, a2⟩ := approx_ρ_box hF ht z
  obtain ⟨b1, b2⟩ := approx_ρ_box hF ht z'
  have e : F.ρ t z - F.ρ t z' = -(F.ρ t z * F.ρ t z' * (F.τ t z - F.τ t z')) := by
    unfold Approx.ρ; field_simp; ring
  have ha : 0 < F.ρ t z := inv_pos.mpr h1
  have hb : 0 < F.ρ t z' := inv_pos.mpr h2
  rw [e, abs_neg, abs_mul, abs_of_pos (mul_pos ha hb)]
  calc F.ρ t z * F.ρ t z' * |F.τ t z - F.τ t z'| ≤ k.K * k.K * (k.K * ε * |z - z'|) :=
        mul_le_mul (mul_le_mul a2 b2 hb.le hK.le) hτ (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- `ψ` is bounded, and Lipschitz continuous in the mass coordinate with a constant of the order `ε`. -/
theorem approx_ψ (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z z' : ℝ) (c : Vec3) :
    |F.ψ t z c| ≤ k.K * 3 ^ k.q ∧ |F.ψ t z c - F.ψ t z' c| ≤ k.K * 3 ^ k.q * (ε * |z - z'|) := by
  have hK : 0 < k.K := by linarith [hF.good.one_le_K]
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨hF.ε_pos, hF.ε_le⟩
  have hε0 := hF.ε_pos
  have hR1 : 1 ≤ ε ^ (-k.b) := one_le_R hF.good.b_pos.le hε
  have hRs : 0 < F.Rs := by rw [hF.radius]; exact mul_pos hF.good.δ_pos (by unfold Consts.R; linarith)
  have hRs' : F.Rs ≤ ε ^ (-k.b) := by
    rw [hF.radius]; unfold Consts.R
    exact mul_le_of_le_one_left (by linarith) hF.good.δ_le
  unfold Approx.ψ
  by_cases hc : 2 * F.Rs ≤ ‖c‖
  · have h1 : Real.smoothTransition (2 - ‖c‖ / F.Rs) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, le_div_iff₀ hRs]
      exact hc
    rw [h1, zero_mul, zero_mul, sub_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  push Not at hc
  have h1 : ang c ≤ 3 * ε ^ (-k.b) := by
    have h2 : ang c ≤ 1 + ‖c‖ := by
      have := ang_sq c
      nlinarith [norm_nonneg c, one_le_ang c]
    linarith
  have h2 : ε * ang c ^ k.q ≤ 3 ^ k.q := by
    calc ε * ang c ^ k.q ≤ ε * (3 * ε ^ (-k.b)) ^ k.q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ang_pos c).le h1 _) hε0.le
      _ = 3 ^ k.q * (ε ^ 1 * (ε ^ (-k.b)) ^ k.q) := by ring
      _ ≤ 3 ^ k.q * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [eps_R_pow hε0]
          exact Real.rpow_le_one hε0.le hε.2 (by push_cast; linarith)
      _ = _ := mul_one _
  have s0 := Real.smoothTransition.nonneg (2 - ‖c‖ / F.Rs)
  have s1 := Real.smoothTransition.le_one (2 - ‖c‖ / F.Rs)
  constructor
  · rw [abs_mul, abs_of_nonneg s0]
    have h3 : |F.ψ₀ t z c| ≤ k.K * ε * ang c ^ k.q := (le_add_of_nonneg_right (norm_nonneg _)).trans (hF.ψ_le t ht z c)
    calc _ ≤ 1 * (k.K * ε * ang c ^ k.q) := mul_le_mul s1 h3 (abs_nonneg _) zero_le_one
      _ = k.K * (ε * ang c ^ k.q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK.le
  · rw [← mul_sub, abs_mul, abs_of_nonneg s0]
    have h3 : |F.ψ₀ t z c - F.ψ₀ t z' c| ≤ k.K * ε ^ 2 * ang c ^ k.q * |z - z'| := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => F.ψ₀ t w c) (fun w _ => ?_) (fun w _ => hF.ψ_y t ht w c) convex_univ (mem_univ z') (mem_univ z)
      exact ((hF.smooth_ψ t ht w c).differentiableAt one_ne_zero).comp (f := fun w : ℝ => (((t, w), c) : (ℝ × ℝ) × Vec3)) w (by fun_prop)
    calc _ ≤ 1 * (k.K * ε ^ 2 * ang c ^ k.q * |z - z'|) := mul_le_mul s1 h3 (abs_nonneg _) zero_le_one
      _ = k.K * (ε * ang c ^ k.q) * (ε * |z - z'|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK.le) (by positivity)

/-! ### The references as functions of the velocity -/

theorem hat_bdd (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x z : ℝ) :
    (F.hat Y t x z).Bdd k.K⁻¹ k.K k.L where
  box := ⟨(approx_ρ_box hF ht z).1, (approx_ρ_box hF ht z).2, hF.box_u t ht _, (hF.box_θ t ht z).1, (hF.box_θ t ht z).2⟩
  meas := by
    have h1 : Continuous (F.ψ₀ t z) := continuous_iff_continuousAt.2 fun c =>
      ContinuousAt.comp (f := fun c : Vec3 => (((t, z), c) : (ℝ × ℝ) × Vec3)) (g := fun q : (ℝ × ℝ) × Vec3 => F.ψ₀ q.1.1 q.1.2 q.2)
        (hF.smooth_ψ t ht z c).continuousAt (by fun_prop)
    have h2 : Continuous (F.ψ t z) :=
      (Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_norm.div_const _))).mul h1
    exact (h2.comp (continuous_id.sub continuous_const)).measurable
  bound := fun v => by
    refine ((approx_ψ hF hbq ht z z _).1).trans ?_
    have hK : 0 < k.K := by linarith [hF.good.one_le_K]
    have : 0 ≤ k.K * 3 ^ k.q := by positivity
    unfold Consts.L
    have : 0 ≤ k.K ^ 3 := by positivity
    linarith

/-- The distance between two references at the same point, with `𝗓 = min {1, ε |z - z'|}`. -/
theorem hat_dist (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x z z' : ℝ) :
    stateDist (F.hat Y t x z).S (F.hat Y t x z').S ≤ k.L * min 1 (ε * |z - z'|) ∧
      ∀ v, |(F.hat Y t x z).ψ v - (F.hat Y t x z').ψ v| ≤ k.L * min 1 (ε * |z - z'|) * ang v ^ 2 := by
  have hK : 0 < k.K := by linarith [hF.good.one_le_K]
  have hε0 := hF.ε_pos
  obtain ⟨a1, a2⟩ := approx_lip hF ht z z'
  obtain ⟨b1, b2⟩ := approx_ρ_box hF ht z
  obtain ⟨c1, c2⟩ := approx_ρ_box hF ht z'
  obtain ⟨d1, d2⟩ := hF.box_θ t ht z
  obtain ⟨g1, g2⟩ := hF.box_θ t ht z'
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr hK
  have h3 : 0 < k.K * 3 ^ k.q := by positivity
  have hK3 : 0 < k.K ^ 3 := by positivity
  constructor
  · have hd : stateDist (F.hat Y t x z).S (F.hat Y t x z').S = |F.ρ t z - F.ρ t z'| + |F.θ t z - F.θ t z'| := by
      unfold stateDist Approx.hat; simp
    rw [hd]
    unfold Consts.L
    rcases le_total 1 (ε * |z - z'|) with h1 | h1
    · rw [min_eq_left h1, mul_one]
      have f1 : |F.ρ t z - F.ρ t z'| ≤ 2 * k.K := by rw [abs_le]; constructor <;> linarith
      have f2 : |F.θ t z - F.θ t z'| ≤ 2 * k.K := by rw [abs_le]; constructor <;> linarith
      linarith
    · rw [min_eq_right h1]
      have h4 : 0 ≤ ε * |z - z'| := by positivity
      have h5 : 0 ≤ (4 * k.K + 2 * (k.K * 3 ^ k.q)) * (ε * |z - z'|) := by positivity
      linarith
  · intro v
    have hw := one_le_ang_sq v
    have h6 : |(F.hat Y t x z).ψ v - (F.hat Y t x z').ψ v| ≤ k.L * min 1 (ε * |z - z'|) := by
      obtain ⟨g1, g2⟩ := approx_ψ hF hbq ht z z' (v - F.u t (Y t x) • e1)
      have g3 := (approx_ψ hF hbq ht z' z (v - F.u t (Y t x) • e1)).1
      change |F.ψ t z (v - F.u t (Y t x) • e1) - F.ψ t z' (v - F.u t (Y t x) • e1)| ≤ _
      unfold Consts.L
      rcases le_total 1 (ε * |z - z'|) with h1 | h1
      · rw [min_eq_left h1, mul_one]
        have := abs_sub (F.ψ t z (v - F.u t (Y t x) • e1)) (F.ψ t z' (v - F.u t (Y t x) • e1))
        linarith
      · rw [min_eq_right h1]
        have h5 : 0 ≤ (5 * k.K + k.K ^ 3 + k.K * 3 ^ k.q) * (ε * |z - z'|) := by positivity
        linarith
    refine h6.trans (le_mul_of_one_le_right ?_ hw)
    exact mul_nonneg (Consts.L_pos hF.good.one_le_K).le (le_min zero_le_one (by positivity))

/-- Outside of the set `S` the two references are equal. -/
theorem hat_far (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x z : ℝ}
    (hS : ¬ MixNear (k.C₁ T) ε x z) : F.hat Y t x z = F.hat Y t x (Y t x) := by
  have hK1 := hF.good.one_le_K
  have hK : 0 < k.K := by linarith
  have hε0 := hF.ε_pos
  have hC₀ := hF.good.C₀_pos
  have hT := hF.T_pos
  have hC1 : k.C₀ ≤ k.C₁ T := by
    unfold Consts.C₁
    have : 0 ≤ k.K * (k.C₀ + k.K ^ 2 * |T|) := by positivity
    linarith
  have hgrow : ∀ a b, a ≤ b → k.K⁻¹ * (b - a) ≤ Y t b - Y t a := fun a b hab =>
    mul_sub_le_image_sub_of_le_deriv (fun x => (hY.space t ht x).differentiableAt)
      (fun x => by rw [(hY.space t ht x).deriv]; exact (approx_ρ_box hF ht _).1) hab
  have hzero : |Y t 0| ≤ k.K ^ 2 * |T| / ε := by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Y s 0) (f' := fun s => -(F.ρ s (Y s 0) * F.u s (Y s 0))) (C := k.K * k.K)
      (s := Icc 0 (T / ε)) (fun s hs => hY.time s hs 0) (fun s hs => by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        obtain ⟨a1, a2⟩ := approx_ρ_box hF hs (Y s 0)
        rw [abs_of_pos ((inv_pos.mpr hK).trans_le a1)]
        exact mul_le_mul a2 (hF.box_u s hs _) (abs_nonneg _) hK.le) (convex_Icc _ _) ⟨le_rfl, ht.1.trans ht.2⟩ ht
    rw [hY.zero, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    calc |Y t 0| ≤ k.K * k.K * t := h1
      _ ≤ k.K * k.K * (T / ε) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = _ := by rw [abs_of_pos hT]; ring
  have hY0 := abs_le.mp hzero
  have hfar : ∀ l, k.C₁ T / ε < l → k.C₀ / ε + k.K ^ 2 * |T| / ε ≤ k.K⁻¹ * l := by
    intro l hl
    have h1 : k.K⁻¹ * (k.C₁ T / ε) ≤ k.K⁻¹ * l := mul_le_mul_of_nonneg_left hl.le (inv_pos.mpr hK).le
    have h2 : k.K⁻¹ * (k.C₁ T / ε) = k.K⁻¹ * (k.C₀ / ε) + (k.C₀ / ε + k.K ^ 2 * |T| / ε) := by unfold Consts.C₁; field_simp
    have h3 : 0 ≤ k.K⁻¹ * (k.C₀ / ε) := by positivity
    linarith
  have hC1ε : k.C₀ / ε ≤ k.C₁ T / ε := by gcongr
  unfold MixNear at hS
  push Not at hS
  obtain ⟨h1, h2, h3⟩ := hS
  have hc : 0 < k.C₀ / ε := by positivity
  have hψ : ∀ w, k.C₀ / ε ≤ |w| → ∀ c, F.ψ t w c = 0 := fun w hw c => by unfold Approx.ψ; rw [hF.ψ_far t ht w hw c, mul_zero]
  have key : ∀ w w' S, F.state t w = S → F.state t w' = S → k.C₀ / ε ≤ |w| → k.C₀ / ε ≤ |w'| → F.hat Y t x w = F.hat Y t x w' := by
    intro w w' S e1 e2 g1 g2
    have e3 : F.state t w = F.state t w' := by rw [e1, e2]
    have e4 : F.ρ t w = F.ρ t w' := congrArg State.ρ e3
    have e5 : F.θ t w = F.θ t w' := congrArg State.θ e3
    unfold Approx.hat
    simp only [hψ w g1, hψ w' g2, e4, e5]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · obtain ⟨S, hSt⟩ := hF.left
    rw [abs_of_neg hx] at h1
    have g1 := h3 hx
    have g2 := hgrow x 0 hx.le
    have g3 := hfar (-x) h1
    rw [zero_sub] at g2
    have g4 : Y t x ≤ -(k.C₀ / ε) := by linarith [hY0.2]
    have g5 : z ≤ -(k.C₀ / ε) := by linarith
    exact key _ _ S ((hSt t ht).2 z g5) ((hSt t ht).2 _ g4) (le_abs.mpr (Or.inr (by linarith))) (le_abs.mpr (Or.inr (by linarith)))
  · rw [hx, abs_zero] at h1; linarith
  · obtain ⟨S, hSt⟩ := hF.right
    rw [abs_of_pos hx] at h1
    have g1 := h2 hx
    have g2 := hgrow 0 x hx.le
    have g3 := hfar x h1
    rw [sub_zero] at g2
    have g4 : k.C₀ / ε ≤ Y t x := by linarith [hY0.1]
    have g5 : k.C₀ / ε ≤ z := by linarith
    exact key _ _ S ((hSt t ht).2 z g5) ((hSt t ht).2 _ g4) (g5.trans (le_abs_self _)) (g4.trans (le_abs_self _))

/-- `F^A` is the reference at the mass coordinate `Y`. -/
theorem field_eq (t : ℝ) : F.field Y t = fun z : Phase => (F.hat Y t z.1 (Y t z.1)).gas z.2 := by
  funext z
  unfold Approx.field Approx.gas Approx.maxw Approx.hat Loc.gas State.gas maxwellian
  simp only [sub_zero]

/-- The density and the flux of the reference, by (A3). -/
theorem hat_moments (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x z : ℝ) :
    Integrable (F.hat Y t x z).gas ∧ Integrable (fun v : Vec3 => v 0 * (F.hat Y t x z).gas v) ∧ ∫ v, (F.hat Y t x z).gas v = F.ρ t z ∧
      ∫ v : Vec3, v 0 * (F.hat Y t x z).gas v = F.ρ t z * F.u t (Y t x) := by
  have hK : 0 < k.K := by linarith [hF.good.one_le_K]
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr hK
  have hP := hat_bdd (Y := Y) hF hbq ht x z
  obtain ⟨A, hA, hmo⟩ := gauss_moment (B := k.K) hKi 1
  have i0 := (hmo _ hP.box).1
  have hle : ∀ v, ang v * (F.hat Y t x z).gas v ≤ Real.exp k.L * (ang v ^ 1 * (F.hat Y t x z).S.gas v) := fun v => by
    calc _ ≤ ang v * (Real.exp k.L * (F.hat Y t x z).S.gas v) := mul_le_mul_of_nonneg_left (hP.gas_le hKi v) (ang_pos v).le
      _ = _ := by ring
  have i1 : Integrable fun v => ang v * (F.hat Y t x z).gas v := by
    refine (i0.const_mul (Real.exp k.L)).mono' (tb_ang_meas.mul hP.gas_meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (ang_pos v).le (hP.gas_pos hKi v).le)]
    exact hle v
  have i2 : Integrable (F.hat Y t x z).gas := by
    refine i1.mono' hP.gas_meas.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (hP.gas_pos hKi v).le]
    exact le_mul_of_one_le_left (hP.gas_pos hKi v).le (one_le_ang v)
  have hc0 : ∀ v : Vec3, |v 0| ≤ ang v := fun v => (PiLp.norm_apply_le v 0).trans (norm_le_ang v)
  have i3 : Integrable fun v : Vec3 => v 0 * (F.hat Y t x z).gas v := by
    refine i1.mono' ((by fun_prop : Measurable fun v : Vec3 => v 0).mul hP.gas_meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hP.gas_pos hKi v)]
    exact mul_le_mul_of_nonneg_right (hc0 v) (hP.gas_pos hKi v).le
  obtain ⟨u, hu⟩ : ∃ u, u = F.u t (Y t x) := ⟨_, rfl⟩
  have e0 : ∀ c : Vec3, (F.hat Y t x z).gas (c + u • e1) = F.gas t z c := fun c => by
    rw [hu]
    unfold Approx.gas Approx.maxw Approx.hat Loc.gas State.gas maxwellian
    simp only [sub_zero, add_sub_cancel_right]
  have m0 : ∫ v, (F.hat Y t x z).gas v = F.ρ t z := by
    rw [← integral_add_right_eq_self (fun v => (F.hat Y t x z).gas v) (u • e1)]
    simp only [e0]
    exact hF.dens_eq t ht z
  refine ⟨i2, i3, m0, ?_⟩
  have i4 : Integrable (F.gas t z) := by
    have := i2.comp_add_right (u • e1)
    simpa only [e0] using this
  have i5 : Integrable fun c : Vec3 => (c + u • e1) 0 * F.gas t z c := by
    have := i3.comp_add_right (u • e1)
    simpa only [e0] using this
  have e1' : ∀ c : Vec3, (c + u • e1) 0 = c 0 + u := fun c => by simp [e1, stdBasis_apply]
  rw [← integral_add_right_eq_self (fun v : Vec3 => v 0 * (F.hat Y t x z).gas v) (u • e1)]
  simp only [e0, e1'] at i5 ⊢
  have i6 : Integrable fun c : Vec3 => c 0 * F.gas t z c := by
    refine (i5.sub (i4.const_mul u)).congr (Eventually.of_forall fun c => ?_)
    simp only [Pi.sub_apply]; ring
  calc ∫ c : Vec3, (c 0 + u) * F.gas t z c = ∫ c : Vec3, (c 0 * F.gas t z c + u * F.gas t z c) := by congr 1; ext c; ring
    _ = _ := by rw [integral_add i6 (i4.const_mul u), integral_const_mul, hF.mom_eq t ht z 0, hF.dens_eq t ht z, zero_add, ← hu, mul_comm]

/-- The reference as a function of `x` and `v` is measurable. -/
theorem hat_meas (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (hYc : Continuous (Y t)) {w : ℝ → ℝ} (hw : Continuous w) :
    Measurable fun z : Phase => (F.hat Y t z.1 (w z.1)).gas z.2 := by
  have hsl : ∀ {g : ℝ → ℝ → ℝ}, (∀ z, ContinuousAt (Function.uncurry g) (t, z)) → Continuous (g t) := fun {g} hg =>
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (f := fun z : ℝ => (t, z)) (g := Function.uncurry g) (hg z) (by fun_prop)
  have c1 : Continuous fun z : Phase => F.ρ t (w z.1) := (hsl fun z => (approx_contAt hF ht z).1).comp (hw.comp continuous_fst)
  have c2 : Continuous fun z : Phase => F.u t (Y t z.1) := (hsl fun z => (approx_contAt hF ht z).2.1).comp (hYc.comp continuous_fst)
  have c3 : Continuous fun z : Phase => F.θ t (w z.1) := (hsl fun z => (approx_contAt hF ht z).2.2).comp (hw.comp continuous_fst)
  have c4 : Continuous fun z : Phase => z.2 - F.u t (Y t z.1) • e1 := continuous_snd.sub (c2.smul continuous_const)
  have c5 : Continuous fun z : Phase => F.ψ₀ t (w z.1) (z.2 - F.u t (Y t z.1) • e1) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (f := fun z : Phase => (((t, w z.1), z.2 - F.u t (Y t z.1) • e1) : (ℝ × ℝ) × Vec3))
      (g := fun q : (ℝ × ℝ) × Vec3 => F.ψ₀ q.1.1 q.1.2 q.2) (hF.smooth_ψ t ht _ _).continuousAt
      (((continuous_const.prodMk (hw.comp continuous_fst)).prodMk c4).continuousAt)
  have c6 : Continuous fun z : Phase => (F.hat Y t z.1 (w z.1)).ψ z.2 :=
    (Real.smoothTransition.continuous.comp (continuous_const.sub (c4.norm.div_const _))).mul c5
  unfold Loc.gas State.gas maxwellian
  refine Measurable.mul (Measurable.mul (c1.measurable.mul ((c3.measurable.const_mul (2 * Real.pi)).pow_const _)) ?_) (Real.measurable_exp.comp c6.measurable)
  exact Real.measurable_exp.comp (((c4.measurable.norm.pow_const 2).neg).div (c3.measurable.const_mul 2))

/-- The relative entropy as an integral over `x` of the integrals over `v`. -/
theorem relEnt_slices {g G : Phase → ℝ} (hg : Measurable g) (hG : Measurable G) :
    relEnt g G = ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) (G (x, v))) ∧
      Measurable fun x : ℝ => ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) (G (x, v))) := by
  have h1 := (SFlow.relDensity_meas hg hG).ennreal_ofReal
  refine ⟨?_, h1.lintegral_prod_right'⟩
  unfold relEnt
  rw [Measure.volume_eq_prod, lintegral_prod _ h1.aemeasurable]

/-! ### The gas and the two references -/

theorem setting_time (hS : Setting k T ε p T' U F r Y f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') : t ∈ Icc 0 (T / ε) := ⟨ht.1, ht.2.trans hS.hT'.2⟩

theorem setting_cY (hS : Setting k T ε p T' U F r Y f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') : Continuous (Y t) :=
  (massMap_continuousOn hS.approx hS.map).comp_continuous (by fun_prop : Continuous fun x : ℝ => (t, x)) fun _ => ⟨setting_time hS ht, mem_univ _⟩

theorem setting_cy (hS : Setting k T ε p T' U F r Y f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') : Continuous (y t) :=
  hS.coord.cont.comp_continuous (by fun_prop : Continuous fun x : ℝ => (t, x)) fun _ => ⟨ht, mem_univ _⟩

/-- The approximate solution as a reference with slopes of the order `ε`. -/
theorem approx_massFlow (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) :
    DispCore.MassFlow k.K⁻¹ k.K (k.K ^ 3 * ε) (T / ε) F.ρ (fun t x => F.u t (Y t x)) Y where
  R_box := fun t ht z => approx_ρ_box hF ht z
  V_box := fun t ht x => hF.box_u t ht _
  lip := fun t ht z z' => (approx_lip hF ht z z').1
  cR := fun q hq => (approx_contAt hF hq.1 q.2).1.continuousWithinAt
  cV := by
    have h1 : ContinuousOn (Function.uncurry F.u) (Icc 0 (T / ε) ×ˢ univ) := fun q hq => (approx_contAt hF hq.1 q.2).2.1.continuousWithinAt
    exact h1.comp (continuousOn_fst.prodMk (massMap_continuousOn hF hY)) fun q hq => ⟨hq.1, mem_univ _⟩
  Yx := hY.space
  Yt := hY.time
  Y00 := hY.zero

/-- The entropy relative to one of the two references bounds the distance over intervals. -/
theorem hat_dist_le (k : Consts) (hk : k.Good) : ∃ A ≥ (1 : ℝ), ∀ (ε T p T' : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), k.b * k.q ≤ 1 / 2 → Setting k T ε p T' U F r Y f f₀ y → ∀ t ∈ Icc 0 T', ∀ y₁ : ℝ → ℝ → ℝ,
      Continuous (y₁ t) → ∀ E ≥ (0 : ℝ), relEnt (f t) (fun z => (F.hat Y t z.1 (y₁ t z.1)).gas z.2) ≤ ENNReal.ofReal E → ∀ a b : ℝ, a ≤ b →
        ∫⁻ x in Icc a b, DispCore.gasDist F.ρ (fun t x => F.u t (Y t x)) f y₁ t x ≤ ENNReal.ofReal (A * (E + Real.sqrt (E * (b - a)))) := by
  have hK : 0 < k.K := by linarith [hk.one_le_K]
  obtain ⟨C, hC, h⟩ := loc_change (B := k.K) (inv_pos.mpr hK) (Consts.L_pos hk.one_le_K).le
  refine ⟨2 * (2 * C), by linarith, ?_⟩
  intro ε T p T' U F r Y f f₀ y hbq hS t ht y₁ hy₁ E hE hent a b hab
  refine DispCore.limit_e fun e he => ?_
  have ht' := setting_time hS ht
  have hfm : Measurable (f t) := hS.sol.meas.comp measurable_prodMk_left
  obtain ⟨W₀, hW₀⟩ := hS.sol.bounded T' ⟨hS.hT'.1, le_rfl⟩
  have hW : phaseNorm p (f t) ≤ ENNReal.ofReal (max W₀ 0) := (hW₀ t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨s1, s2⟩ := relEnt_slices hfm (hat_meas hS.approx ht' (setting_cY hS ht) hy₁)
  have hP := fun x => hat_bdd (Y := Y) hS.approx hbq ht' x (y₁ t x)
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ≥0∞, J = fun x => ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f t (x, v) - (F.hat Y t x (y₁ t x)).gas v|) := ⟨_, rfl⟩
  have h1 : ∫⁻ x in Icc a b, J x ≤ ENNReal.ofReal (2 * C * (e + Real.sqrt (e * (b - a)))) := by
    refine interval_young hC (hE.trans_lt he) (H := fun x => ∫⁻ v, ENNReal.ofReal (relDensity (f t (x, v)) ((F.hat Y t x (y₁ t x)).gas v))) ?_ ?_ hab
    · refine Eventually.of_forall fun x s hs => ?_
      have h2 := (h _ _ (hP x) (hP x) (fun v => f t (x, v)) (hfm.comp measurable_prodMk_left) (fun v => hS.sol.nonneg t ht _)).2 s hs
      refine le_trans (le_of_eq ?_) h2
      rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun v => ?_
      rw [← ENNReal.ofReal_mul hs.1, mul_assoc s]
    · rw [← s1]
      exact hent.trans (ENNReal.ofReal_le_ofReal he.le)
  have h3 : ∫⁻ x in Icc a b, DispCore.gasDist F.ρ (fun t x => F.u t (Y t x)) f y₁ t x ≤ ∫⁻ x in Icc a b, 2 * J x := by
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [SFlow.slice_moments hS.hp (le_max_right W₀ 0) hfm hW] with x hx
    obtain ⟨m1, m2, m3, m4⟩ := hat_moments (Y := Y) hS.approx hbq ht' x (y₁ t x)
    have hw : ∀ v : Vec3, 1 ≤ ang v ^ 2 := one_le_ang_sq
    have hc0 : ∀ v : Vec3, |v 0| ≤ ang v ^ 2 := fun v =>
      ((PiLp.norm_apply_le v 0).trans (norm_le_ang v)).trans (le_self_pow₀ (one_le_ang v) two_ne_zero)
    rw [two_mul]
    refine add_le_add ?_ ?_
    · rw [← m3]
      unfold dens
      rw [← integral_sub hx.1 m1, ← Real.enorm_eq_ofReal_abs, hJ]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v => ?_)
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) (hw v))
    · rw [← m4]
      unfold massFlux
      rw [← integral_sub hx.2.1 m2, ← Real.enorm_eq_ofReal_abs, hJ]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun v => ?_)
      rw [Real.enorm_eq_ofReal_abs, ← mul_sub, abs_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hc0 v) (abs_nonneg _))
  refine h3.trans ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  calc _ ≤ 2 * ENNReal.ofReal (2 * C * (e + Real.sqrt (e * (b - a)))) := mul_le_mul_right h1 2
    _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- From one reference to the other one. Here `w` and `w'` are `y(t, ·)` and `Y(t, ·)` in any order. -/
theorem hat_change (k : Consts) (hk : k.Good) : ∃ C ≥ (1 : ℝ), ∀ (ε T p T' : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), k.b * k.q ≤ 1 / 2 → Setting k T ε p T' U F r Y f f₀ y → ∀ t ∈ Icc 0 T', ∀ w w' : ℝ → ℝ,
      Continuous w → Continuous w' → ((w = y t ∧ w' = Y t) ∨ (w = Y t ∧ w' = y t)) → ∀ E ≥ (0 : ℝ), ∀ Z ≥ (0 : ℝ),
        relEnt (f t) (fun z => (F.hat Y t z.1 (w z.1)).gas z.2) ≤ ENNReal.ofReal E →
        (∫⁻ x in {x : ℝ | MixNear (k.C₁ T) ε x (y t x)}, ENNReal.ofReal (min 1 (ε * |y t x - Y t x|) ^ 2)) ≤ ENNReal.ofReal Z →
          relEnt (f t) (fun z => (F.hat Y t z.1 (w' z.1)).gas z.2) ≤ ENNReal.ofReal (C * (E + Z)) := by
  have hK : 0 < k.K := by linarith [hk.one_le_K]
  obtain ⟨C, hC, h⟩ := loc_change (B := k.K) (inv_pos.mpr hK) (Consts.L_pos hk.one_le_K).le
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC, ?_⟩
  intro ε T p T' U F r Y f f₀ y hbq hS t ht w w' hw hw' hcase E hE Z hZ hent hz
  have ht' := setting_time hS ht
  have hε0 := hS.approx.ε_pos
  have hfm : Measurable (f t) := hS.sol.meas.comp measurable_prodMk_left
  obtain ⟨s1, s2⟩ := relEnt_slices hfm (hat_meas hS.approx ht' (setting_cY hS ht) hw)
  obtain ⟨s1', -⟩ := relEnt_slices hfm (hat_meas hS.approx ht' (setting_cY hS ht) hw')
  have hwz : ∀ x, |w' x - w x| = |y t x - Y t x| := fun x => by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact abs_sub_comm _ _
    · rfl
  have hfar : ∀ x, ¬ MixNear (k.C₁ T) ε x (y t x) → F.hat Y t x (w' x) = F.hat Y t x (w x) := fun x hx => by
    have h1 := hat_far hS.approx hS.map ht' hx
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.symm
    · exact h1
  have hpt : ∀ x : ℝ, (∫⁻ v, ENNReal.ofReal (relDensity (f t (x, v)) ((F.hat Y t x (w' x)).gas v))) ≤
      ENNReal.ofReal C * (∫⁻ v, ENNReal.ofReal (relDensity (f t (x, v)) ((F.hat Y t x (w x)).gas v))) +
        ({x : ℝ | MixNear (k.C₁ T) ε x (y t x)}).indicator (fun x => ENNReal.ofReal C * ENNReal.ofReal (min 1 (ε * |y t x - Y t x|) ^ 2)) x := by
    intro x
    by_cases hx : MixNear (k.C₁ T) ε x (y t x)
    · rw [indicator_of_mem (show x ∈ {x : ℝ | MixNear (k.C₁ T) ε x (y t x)} from hx), ← ENNReal.ofReal_mul hC0.le]
      obtain ⟨d1, d2⟩ := hat_dist (Y := Y) hS.approx hbq ht' x (w' x) (w x)
      rw [hwz x] at d1 d2
      exact (h _ _ (hat_bdd hS.approx hbq ht' x (w x)) (hat_bdd hS.approx hbq ht' x (w' x)) (fun v => f t (x, v)) (hfm.comp measurable_prodMk_left)
        (fun v => hS.sol.nonneg t ht _)).1 _ ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩ d1 d2
    · rw [indicator_of_notMem (show x ∉ {x : ℝ | MixNear (k.C₁ T) ε x (y t x)} from hx), add_zero, hfar x hx]
      exact le_mul_of_one_le_left zero_le (by rw [ENNReal.one_le_ofReal]; exact hC)
  rw [s1']
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (s2.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have i1 : ENNReal.ofReal C * (∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f t (x, v)) ((F.hat Y t x (w x)).gas v))) ≤
      ENNReal.ofReal C * ENNReal.ofReal E := mul_le_mul' le_rfl (by rw [s1] at hent; exact hent)
  have i2 : (∫⁻ x : ℝ, ({x : ℝ | MixNear (k.C₁ T) ε x (y t x)}).indicator (fun x => ENNReal.ofReal C * ENNReal.ofReal (min 1 (ε * |y t x - Y t x|) ^ 2)) x) ≤
      ENNReal.ofReal C * ENNReal.ofReal Z := by
    refine (lintegral_indicator_le _ _).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl hz
  refine (add_le_add i1 i2).trans (le_of_eq ?_)
  rw [← mul_add, ← ENNReal.ofReal_add hE hZ, ← ENNReal.ofReal_mul hC0.le]

/-- The entropy with the weight `θ̄` and the one without it. -/
theorem ent_weight (hS : Setting k T ε p T' U F r Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 T') :
    relEnt (f t) (fun z => (F.hat Y t z.1 (y t z.1)).gas z.2) ≤ ENNReal.ofReal k.K * F.ent Y y f t ∧
    F.ent Y y f t ≤ ENNReal.ofReal k.K * relEnt (f t) (fun z => (F.hat Y t z.1 (y t z.1)).gas z.2) := by
  have hK : 0 < k.K := by linarith [hS.approx.good.one_le_K]
  have ht' := setting_time hS ht
  have hrel : ∀ z : Phase, 0 ≤ relDensity (f t z) ((F.hat Y t z.1 (y t z.1)).gas z.2) := fun z =>
    relEntropy_integrand_nonneg (hS.sol.nonneg t ht z) ((hat_bdd hS.approx hbq ht' z.1 _).gas_pos (inv_pos.mpr hK) z.2)
  unfold relEnt Approx.ent
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul hK.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ k.K * F.θ t (y t z.1) := by
      have := mul_le_mul_of_nonneg_left (hS.approx.box_θ t ht' (y t z.1)).1 hK.le
      rwa [mul_inv_cancel₀ hK.ne'] at this
    calc _ ≤ k.K * F.θ t (y t z.1) * relDensity (f t z) ((F.hat Y t z.1 (y t z.1)).gas z.2) := le_mul_of_one_le_left (hrel z) h1
      _ = _ := by ring
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul hK.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hS.approx.box_θ t ht' (y t z.1)).2 (hrel z))

end

end HilbertExpansion

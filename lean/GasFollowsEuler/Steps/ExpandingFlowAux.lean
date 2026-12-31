-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import Mathlib.Analysis.ODE.ExistUnique

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import Mathlib.Analysis.Calculus.Deriv.Prod

public import Mathlib.Analysis.Calculus.TangentCone.Prod

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Diagonal systems with a bounded speed: characteristics, signs of the slopes, uniqueness

The system is `r_t + F(c) r_y = 0`, `s_t - F(c) s_y = 0` with `c = (r - s) / 6`.
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- Smooth functions on `[0, T) × ℝ`. -/
def SmT (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop := ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ico 0 T ×ˢ univ)

theorem uniqueDiffOn_slab (T : ℝ) : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ

theorem SmT.hasFDeriv {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    HasFDerivWithinAt (Function.uncurry f) (fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, y))
      (Ico 0 T ×ˢ univ) (t, y) :=
  ((hf.differentiableOn (by simp)) (t, y) ⟨ht, mem_univ _⟩).hasFDerivWithinAt

theorem SmT.hasDerivAt_y' {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    HasDerivAt (f t) (fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, y) (0, 1)) y := by
  have h1 : HasDerivWithinAt (fun y' : ℝ => ((t, y') : ℝ × ℝ)) (0, 1) univ y :=
    ((hasDerivAt_const y t).prodMk (hasDerivAt_id y)).hasDerivWithinAt
  have h2 := (hf.hasFDeriv ht y).comp_hasDerivWithinAt y h1 (fun y' _ => ⟨ht, mem_univ _⟩)
  exact hasDerivWithinAt_univ.1 h2

theorem SmT.hasDerivAt_y {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) {t : ℝ} (ht : t ∈ Ico 0 T) (y : ℝ) :
    HasDerivAt (f t) (deriv (f t) y) y := (hf.hasDerivAt_y' ht y).differentiableAt.hasDerivAt

theorem SmT.dy {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) : SmT T fun t y => deriv (f t) y := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) q (0, 1))
      (Ico 0 T ×ˢ univ) :=
    (ContDiffOn.fderivWithin hf (uniqueDiffOn_slab T) (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun q hq => (hf.hasDerivAt_y' hq.1 q.2).deriv

theorem SmT.contDiffAt {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) {t : ℝ} (ht : t ∈ Ioo 0 T) (y : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry f) (t, y) :=
  ContDiffOn.contDiffAt hf (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) univ_mem)

theorem SmT.slice {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ (⊤ : ℕ∞) (f t) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => Function.uncurry f (t, y)) univ :=
    ContDiffOn.comp hf (by fun_prop) (fun y _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.1 h1

theorem SmT.mono {T T' : ℝ} (hT : T' ≤ T) {f : ℝ → ℝ → ℝ} (hf : SmT T f) : SmT T' f :=
  ContDiffOn.mono hf (prod_mono (Ico_subset_Ico_right hT) Subset.rfl)

theorem SmT.continuous_curve {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) {η : ℝ → ℝ} {S : Set ℝ} (hη : ContinuousOn η S)
    (hS : S ⊆ Ico 0 T) : ContinuousOn (fun τ => f τ (η τ)) S :=
  ContinuousOn.comp (g := Function.uncurry f) (f := fun τ => (τ, η τ)) (ContDiffOn.continuousOn hf)
    (continuousOn_id.prodMk hη) (fun τ hτ => ⟨hS hτ, mem_univ _⟩)

/-- The mixed second derivatives agree. -/
theorem hasDerivAt_mixed {f : ℝ → ℝ → ℝ} {t y : ℝ} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) :
    HasDerivAt (fun t' => deriv (f t') y) (deriv (fun y' => deriv (fun t' => f t' y') t) y) t ∧
      DifferentiableAt ℝ (fun y' => deriv (fun t' => f t' y') t) y := by
  set Φ := fderiv ℝ (Function.uncurry f) with hΦ
  have h1 : ∀ᶠ q in 𝓝 (t, y), HasFDerivAt (Function.uncurry f) (Φ q) q := by
    filter_upwards [hf.eventually (by simp)] with q hq
    exact (hq.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ (t, y)) (t, y) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually h1 h2 (1, 0) (0, 1)
  have ht : Tendsto (fun t' : ℝ => ((t', y) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, y)) :=
    (by fun_prop : Continuous fun t' : ℝ => ((t', y) : ℝ × ℝ)).tendsto t
  have hy : Tendsto (fun y' : ℝ => ((t, y') : ℝ × ℝ)) (𝓝 y) (𝓝 (t, y)) :=
    (by fun_prop : Continuous fun y' : ℝ => ((t, y') : ℝ × ℝ)).tendsto y
  have e1 : (fun t' => deriv (f t') y) =ᶠ[𝓝 t] fun t' => Φ (t', y) (0, 1) := by
    filter_upwards [ht.eventually h1] with t' ht'
    exact (ht'.comp_hasDerivAt y ((hasDerivAt_const y t').prodMk (hasDerivAt_id y))).deriv
  have e2 : (fun y' => deriv (fun t' => f t' y') t) =ᶠ[𝓝 y] fun y' => Φ (t, y') (1, 0) := by
    filter_upwards [hy.eventually h1] with y' hy'
    exact (hy'.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y'))).deriv
  have d1 : HasDerivAt (fun t' => Φ (t', y) (0, 1)) (fderiv ℝ Φ (t, y) (1, 0) (0, 1)) t := by
    have := h2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact (this.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))).congr_deriv (by simp)
  have d2 : HasDerivAt (fun y' => Φ (t, y') (1, 0)) (fderiv ℝ Φ (t, y) (0, 1) (1, 0)) y := by
    have := h2.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))
    exact (this.clm_apply (hasDerivAt_const y ((1, 0) : ℝ × ℝ))).congr_deriv (by simp)
  have d2' := d2.congr_of_eventuallyEq e2
  refine ⟨?_, d2'.differentiableAt⟩
  rw [d2'.deriv, ← hsym]
  exact d1.congr_of_eventuallyEq e1

/-- The chain rule along a curve. -/
theorem SmT.chain {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) {η : ℝ → ℝ} {t₁ t₂ τ v ft : ℝ} (h0 : 0 ≤ t₁) (hT : t₂ < T)
    (hτ : τ ∈ Icc t₁ t₂) (hη : HasDerivWithinAt η v (Icc t₁ t₂) τ)
    (hft : HasDerivWithinAt (fun t' => f t' (η τ)) ft (Ici 0) τ) :
    HasDerivWithinAt (fun τ' => f τ' (η τ')) (ft + v * deriv (f τ) (η τ)) (Icc t₁ t₂) τ := by
  have hτT : τ ∈ Ico 0 T := ⟨h0.trans hτ.1, hτ.2.trans_lt hT⟩
  have hD := hf.hasFDeriv hτT (η τ)
  set Φ := fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (τ, η τ) with hΦ
  have h1 : Φ (0, 1) = deriv (f τ) (η τ) := (hf.hasDerivAt_y' hτT (η τ)).deriv.symm
  have h2 : Φ (1, 0) = ft := by
    have h3 : HasDerivWithinAt (fun t' => f t' (η τ)) (Φ (1, 0)) (Ico 0 T) τ :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (l := Function.uncurry f) (f := fun t' : ℝ => ((t', η τ) : ℝ × ℝ)) τ hD
        (((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (η τ))).hasDerivWithinAt)
        (fun t' ht' => (mk_mem_prod ht' (mem_univ _) : ((t', η τ) : ℝ × ℝ) ∈ Ico 0 T ×ˢ (univ : Set ℝ)))
    exact (uniqueDiffOn_Ico 0 T τ hτT).eq_deriv _ h3 (hft.mono Ico_subset_Ici_self)
  have h4 := hD.comp_hasDerivWithinAt τ (((hasDerivWithinAt_id τ (Icc t₁ t₂)).prodMk hη))
    (fun t' ht' => (mk_mem_prod ⟨h0.trans ht'.1, ht'.2.trans_lt hT⟩ (mem_univ _) :
      ((t', η t') : ℝ × ℝ) ∈ Ico 0 T ×ˢ (univ : Set ℝ)))
  refine h4.congr_deriv ?_
  have h5 : ((1 : ℝ), v) = (1, 0) + v • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h5, map_add, map_smul, h1, h2, smul_eq_mul]

/-- Characteristics exist on the whole time interval, since the speed is bounded. -/
theorem exists_char {V : ℝ → ℝ → ℝ} {T Vm : ℝ} (hV : SmT T V) (hb : ∀ t y, |V t y| ≤ Vm) {t₁ t₀ t₂ : ℝ} (h0 : 0 ≤ t₁)
    (h1 : t₁ ≤ t₀) (h2 : t₀ ≤ t₂) (h3 : t₂ < T) (z : ℝ) :
    ∃ η : ℝ → ℝ, η t₀ = z ∧ ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt η (V τ (η τ)) (Icc t₁ t₂) τ := by
  have hVm : 0 ≤ Vm := (abs_nonneg _).trans (hb 0 0)
  have hsub : Icc t₁ t₂ ⊆ Ico 0 T := fun τ hτ => ⟨h0.trans hτ.1, hτ.2.trans_lt h3⟩
  have ha : 0 ≤ Vm * (t₂ - t₁) := mul_nonneg hVm (by linarith)
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := t₁) (b := t₂)).prod
    (isCompact_closedBall z (Vm * (t₂ - t₁)))).exists_bound_of_continuousOn
    ((ContDiffOn.continuousOn hV.dy).mono (prod_mono hsub (subset_univ _)))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (t₀, z) ⟨⟨h1, h2⟩, Metric.mem_closedBall_self ha⟩)
  have hPL : IsPicardLindelof V (tmin := t₁) (tmax := t₂) ⟨t₀, h1, h2⟩ z (Vm * (t₂ - t₁)).toNNReal 0 Vm.toNNReal
      K.toNNReal := by
    refine ⟨fun τ hτ => ?_, fun x _ => ?_, fun τ _ x _ => ?_, ?_⟩
    · rw [Real.coe_toNNReal _ ha]
      refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_closedBall _ _)
        (fun x _ => (hV.hasDerivAt_y (hsub hτ) x).hasDerivWithinAt) fun x hx => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hK0]
      exact hK (τ, x) ⟨hτ, hx⟩
    · exact hV.continuous_curve continuousOn_const hsub
    · rw [Real.coe_toNNReal _ hVm]; exact hb τ x
    · rw [Real.coe_toNNReal _ hVm, Real.coe_toNNReal _ ha]
      simp only [NNReal.coe_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hVm
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A linear equation keeps the sign. -/
theorem linear_ode_sign {q A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hd : ∀ τ ∈ Ioo a b, HasDerivAt q (-(A τ * q τ)) τ) : ∀ τ ∈ Icc a b, ∃ e > (0 : ℝ), q τ = e * q a := by
  set A' : ℝ → ℝ := IccExtend hab ((Icc a b).restrict A) with hA'
  have hA'c : Continuous A' := (continuousOn_iff_continuous_restrict.1 hA).Icc_extend'
  have hA'e : ∀ τ ∈ Icc a b, A' τ = A τ := fun τ hτ => by rw [hA', IccExtend_of_mem _ _ hτ]; rfl
  set E : ℝ → ℝ := fun τ => ∫ x in a..τ, A' x with hE
  have hED : ∀ τ, HasDerivAt E (A' τ) τ := fun τ => (hA'c.integral_hasStrictDerivAt a τ).hasDerivAt
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun τ => (hED τ).continuousAt
  have hconst : ∀ τ ∈ Icc a b, q τ * Real.exp (E τ) = q a * Real.exp (E a) := by
    have hD : ∀ x ∈ interior (Icc a b), HasDerivAt (fun τ => q τ * Real.exp (E τ)) 0 x := by
      intro x hx
      rw [interior_Icc] at hx
      refine ((hd x hx).fun_mul (hED x).exp).congr_deriv ?_
      rw [hA'e x (Ioo_subset_Icc_self hx)]
      ring
    have hco : ContinuousOn (fun τ => q τ * Real.exp (E τ)) (Icc a b) := hq.mul (by fun_prop)
    intro τ hτ
    refine le_antisymm ?_ ?_
    · exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hco
        (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hD x hx).deriv.le)
        (left_mem_Icc.2 hab) hτ hτ.1
    · exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hco
        (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hD x hx).deriv.ge)
        (left_mem_Icc.2 hab) hτ hτ.1
  intro τ hτ
  refine ⟨Real.exp (E a) * (Real.exp (E τ))⁻¹, by positivity, ?_⟩
  have := hconst τ hτ
  field_simp
  linarith

/-! ### The system -/

/-- The speed as a function of `c`. -/
structure Speed (F : ℝ → ℝ) (c₀ V : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) F
  pos : 0 < c₀
  lower : ∀ c, c₀ ≤ F c
  upper : ∀ c, F c ≤ V

theorem Speed.V_pos {F : ℝ → ℝ} {c₀ V : ℝ} (hF : Speed F c₀ V) : 0 < V :=
  hF.pos.trans_le ((hF.lower 0).trans (hF.upper 0))

theorem Speed.abs_le {F : ℝ → ℝ} {c₀ V : ℝ} (hF : Speed F c₀ V) (c : ℝ) : |F c| ≤ V := by
  rw [abs_of_nonneg (hF.pos.le.trans (hF.lower c))]; exact hF.upper c

/-- A smooth solution on `[0, T)`. -/
structure RSol (F : ℝ → ℝ) (T : ℝ) (r s : ℝ → ℝ → ℝ) : Prop where
  smooth_r : SmT T r
  smooth_s : SmT T s
  eq_r : ∀ t ∈ Ico 0 T, ∀ y,
    HasDerivWithinAt (fun t' => r t' y) (-(F ((r t y - s t y) / 6) * deriv (r t) y)) (Ici 0) t
  eq_s : ∀ t ∈ Ico 0 T, ∀ y,
    HasDerivWithinAt (fun t' => s t' y) (F ((r t y - s t y) / 6) * deriv (s t) y) (Ici 0) t

theorem RSol.mono {F : ℝ → ℝ} {T T' : ℝ} (hT : T' ≤ T) {r s : ℝ → ℝ → ℝ} (h : RSol F T r s) : RSol F T' r s :=
  ⟨h.smooth_r.mono hT, h.smooth_s.mono hT, fun t ht => h.eq_r t ⟨ht.1, ht.2.trans_le hT⟩,
    fun t ht => h.eq_s t ⟨ht.1, ht.2.trans_le hT⟩⟩

theorem SmT.neg_reflect {T : ℝ} {f : ℝ → ℝ → ℝ} (hf : SmT T f) : SmT T fun t y => -f t (-y) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Function.uncurry f (q.1, -q.2)) (Ico 0 T ×ˢ univ) :=
    ContDiffOn.comp hf (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
  exact h1.neg

theorem deriv_neg_reflect (f : ℝ → ℝ) (y : ℝ) : deriv (fun y' => -f (-y')) y = deriv f (-y) := by
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- The reflection `y ↦ -y` exchanges the two families. -/
theorem RSol.mirror {F : ℝ → ℝ} {T : ℝ} {r s : ℝ → ℝ → ℝ} (h : RSol F T r s) :
    RSol F T (fun t y => -s t (-y)) (fun t y => -r t (-y)) := by
  refine ⟨h.smooth_s.neg_reflect, h.smooth_r.neg_reflect, fun t ht y => ?_, fun t ht y => ?_⟩
  · rw [deriv_neg_reflect]
    have := (h.eq_s t ht (-y)).fun_neg
    refine this.congr_deriv ?_
    ring_nf
  · rw [deriv_neg_reflect]
    have := (h.eq_r t ht (-y)).fun_neg
    refine this.congr_deriv ?_
    ring_nf

theorem RSol.smooth_V {F : ℝ → ℝ} {c₀ V : ℝ} (hF : Speed F c₀ V) {T : ℝ} {r s : ℝ → ℝ → ℝ} (h : RSol F T r s) :
    SmT T fun t y => F ((r t y - s t y) / 6) :=
  hF.smooth.comp_contDiffOn ((ContDiffOn.sub h.smooth_r h.smooth_s).div_const 6)

/-- The slope of `r` solves a linear equation. -/
theorem RSol.eq_slope {F : ℝ → ℝ} {c₀ V : ℝ} (hF : Speed F c₀ V) {T : ℝ} {r s : ℝ → ℝ → ℝ} (h : RSol F T r s) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (y : ℝ) :
    HasDerivAt (fun t' => deriv (r t') y)
      (-(deriv F ((r t y - s t y) / 6) * ((deriv (r t) y - deriv (s t) y) / 6) * deriv (r t) y +
        F ((r t y - s t y) / 6) * deriv (deriv (r t)) y)) t := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have h1 := (hasDerivAt_mixed ((h.smooth_r.contDiffAt ht y).of_le two_le_infty)).1
  refine h1.congr_deriv ?_
  have h2 : (fun y' => deriv (fun t' => r t' y') t) = fun y' => -(F ((r t y' - s t y') / 6) * deriv (r t) y') :=
    funext fun y' => ((h.eq_r t ht' y').hasDerivAt (Ici_mem_nhds ht.1)).deriv
  rw [h2]
  have hc : HasDerivAt (fun y' => (r t y' - s t y') / 6) ((deriv (r t) y - deriv (s t) y) / 6) y :=
    ((h.smooth_r.hasDerivAt_y ht' y).fun_sub (h.smooth_s.hasDerivAt_y ht' y)).div_const 6
  have hFc : HasDerivAt (fun y' => F ((r t y' - s t y') / 6))
      (deriv F ((r t y - s t y) / 6) * ((deriv (r t) y - deriv (s t) y) / 6)) y :=
    (((hF.smooth.differentiable (by simp)) _).hasDerivAt).comp y hc
  exact ((hFc.fun_mul (h.smooth_r.dy.hasDerivAt_y ht' y)).fun_neg).deriv

/-- The characteristics of the first equation. Along them `r` is constant and the slope of `r` keeps its sign. -/
theorem RSol.char_r {F : ℝ → ℝ} {c₀ V : ℝ} (hF : Speed F c₀ V) {T : ℝ} {r s : ℝ → ℝ → ℝ} (h : RSol F T r s)
    {t₁ t₀ t₂ : ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ ≤ t₀) (h2 : t₀ ≤ t₂) (h3 : t₂ < T) (z : ℝ) :
    ∃ η : ℝ → ℝ, η t₀ = z ∧
      (∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt η (F ((r τ (η τ) - s τ (η τ)) / 6)) (Icc t₁ t₂) τ) ∧
      (∀ τ ∈ Icc t₁ t₂, r τ (η τ) = r t₀ z) ∧
      (∀ τ ∈ Icc t₁ t₂, ∀ τ' ∈ Icc t₁ t₂, τ ≤ τ' → η τ + c₀ * (τ' - τ) ≤ η τ' ∧ η τ' ≤ η τ + V * (τ' - τ)) ∧
      ∀ τ ∈ Icc t₁ t₂, ∃ e > (0 : ℝ), deriv (r τ) (η τ) = e * deriv (r t₁) (η t₁) := by
  obtain ⟨η, hη0, hη⟩ := exists_char (h.smooth_V hF) (fun t y => hF.abs_le _) h0 h1 h2 h3 z
  have hsub : Icc t₁ t₂ ⊆ Ico 0 T := fun τ hτ => ⟨h0.trans hτ.1, hτ.2.trans_lt h3⟩
  have hηc : ContinuousOn η (Icc t₁ t₂) := fun τ hτ => (hη τ hτ).continuousWithinAt
  have hr1 : ∀ τ ∈ Icc t₁ t₂, HasDerivWithinAt (fun τ' => r τ' (η τ')) 0 (Icc t₁ t₂) τ := fun τ hτ =>
    (h.smooth_r.chain h0 h3 hτ (hη τ hτ) (h.eq_r τ (hsub hτ) (η τ))).congr_deriv (by ring)
  have hr2 : ∀ τ ∈ Icc t₁ t₂, r τ (η τ) = r t₁ (η t₁) :=
    constant_of_has_deriv_right_zero (h.smooth_r.continuous_curve hηc hsub)
      (fun x hx => (hr1 x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
  refine ⟨η, hη0, hη, fun τ hτ => ?_, ?_, ?_⟩
  · rw [hr2 τ hτ, ← hη0, hr2 t₀ ⟨h1, h2⟩]
  · intro τ hτ τ' hτ' hττ
    have hsub2 : Icc τ τ' ⊆ Icc t₁ t₂ := Icc_subset_Icc hτ.1 hτ'.2
    constructor
    · have := image_le_of_deriv_right_le_deriv_boundary (f := fun x => η τ + c₀ * (x - τ)) (f' := fun _ => c₀)
        (B := η) (B' := fun x => F ((r x (η x) - s x (η x)) / 6)) (a := τ) (b := τ') (by fun_prop)
        (fun x _ => by
          have := ((((hasDerivAt_id x).sub_const τ).const_mul c₀).const_add (η τ)).hasDerivWithinAt (s := Ici x)
          simpa using this)
        (by simp) (hηc.mono hsub2)
        (fun x hx => (hη x (hsub2 (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨(hsub2 (Ico_subset_Icc_self hx)).1, hx.2.trans_le hτ'.2⟩))
        (fun x _ => hF.lower _) (right_mem_Icc.2 hττ)
      exact this
    · have := image_le_of_deriv_right_le_deriv_boundary (B := fun x => η τ + V * (x - τ)) (B' := fun _ => V)
        (f := η) (f' := fun x => F ((r x (η x) - s x (η x)) / 6)) (a := τ) (b := τ') (hηc.mono hsub2)
        (fun x hx => (hη x (hsub2 (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨(hsub2 (Ico_subset_Icc_self hx)).1, hx.2.trans_le hτ'.2⟩))
        (by simp) (by fun_prop)
        (fun x _ => by
          have := ((((hasDerivAt_id x).sub_const τ).const_mul V).const_add (η τ)).hasDerivWithinAt (s := Ici x)
          simpa using this)
        (fun x _ => hF.upper _) (right_mem_Icc.2 hττ)
      exact this
  · refine linear_ode_sign (q := fun τ => deriv (r τ) (η τ))
      (A := fun τ => deriv F ((r τ (η τ) - s τ (η τ)) / 6) * ((deriv (r τ) (η τ) - deriv (s τ) (η τ)) / 6))
      (h1.trans h2) (h.smooth_r.dy.continuous_curve hηc hsub) ?_ ?_
    · have hF' : Continuous (deriv F) := (((contDiff_infty_iff_deriv).1 hF.smooth).2).continuous
      exact (hF'.comp_continuousOn (((h.smooth_r.continuous_curve hηc hsub).sub
        (h.smooth_s.continuous_curve hηc hsub)).div_const 6)).mul
        (((h.smooth_r.dy.continuous_curve hηc hsub).sub (h.smooth_s.dy.continuous_curve hηc hsub)).div_const 6)
    · intro τ hτ
      have hτ' : τ ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hτ
      have hτT : τ ∈ Ioo 0 T := ⟨h0.trans_lt hτ.1, hτ.2.trans h3⟩
      have := h.smooth_r.dy.chain h0 h3 hτ' (hη τ hτ') ((h.eq_slope hF hτT (η τ)).hasDerivWithinAt)
      exact (this.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).congr_deriv (by ring)

end GasFollowsEuler.XFlow

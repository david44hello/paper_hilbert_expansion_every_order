-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMacro

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.ScaledFlowAuxSpace

public import GasFollowsEuler.Steps.TwoDispSet

import Mathlib.Tactic

@[expose] public section

/-!
# The displacement (Section 8.4, Lemma 8.6)

The mass coordinates of the gas and of the flow start at the same point: `y(0, 0) = y^E(0, 0) = 0`. The entropy bounds their difference.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The situation of Section 8: a solution on `[0, T']`, `T' ≤ T/ε`, in the units of the mean free path, near the smooth flow `U` with its mixed
reference `M`, and the mass coordinate `y` of the gas with `y(0, 0) = 0`. -/
structure FlowSetting (C C₀ ε T p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
    (y : ℝ → ℝ → ℝ) : Prop where
  mix : IsFlowMix C C₀ ε T U M
  ε_le : ε ≤ 1
  hp : 6 < p
  hT' : T' ∈ Icc 0 (T / ε)
  sol : IsSolution 1 p 0 (Icc 0 T') f f₀
  coord : IsMassCoord 0 0 (Icc 0 T') f y

/-- (8.11): the mass and the momentum of the gas over an interval `[a, b]` of `x`. The constant depends only on the box. -/
theorem interval_mass {m B : ℝ} (hm : 0 < m) :
    ∃ K ≥ (1 : ℝ), ∀ (S : ℝ → State) (g : Phase → ℝ), Measurable (fun z : Phase => (S z.1).gas z.2) →
      (∀ x, (S x).InBox m B) → Measurable g → (∀ z, 0 ≤ g z) → ∀ e ≥ (0 : ℝ),
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e → ∀ a b : ℝ, a ≤ b →
        (∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v * |g (x, v) - (S x).gas v|)) ≤
          ENNReal.ofReal (K * (e + Real.sqrt (e * (b - a)))) := by
  obtain ⟨C, hC, h⟩ := change_reference (B := max 1 B) hm (le_max_left _ _)
  have hC0 : 0 < C := by linarith
  refine ⟨2 * C, by linarith, fun S g hS hb hg hg0 e he h1 a b hab => DispCore.limit_e fun e' he' => ?_⟩
  replace h1 := h1.trans (ENNReal.ofReal_le_ofReal he'.le)
  replace he' : 0 < e' := he.trans_lt he'
  clear he
  have hb' : ∀ x, (S x).InBox m (max 1 B) := fun x =>
    ⟨(hb x).1, (hb x).2.1.trans (le_max_right _ _), (hb x).2.2.1.trans (le_max_right _ _), (hb x).2.2.2.1, (hb x).2.2.2.2.trans (le_max_right _ _)⟩
  obtain ⟨l, hl⟩ : ∃ l, l = b - a := ⟨_, rfl⟩
  rw [← hl]
  have hl0 : 0 ≤ l := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = Real.sqrt (e' * (e' + l)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact Real.sqrt_pos.2 (by positivity)
  have hws : w ^ 2 = e' * (e' + l) := by rw [hw]; exact Real.sq_sqrt (by positivity)
  have hew : e' ≤ w := by rw [hw]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  obtain ⟨s, hs⟩ : ∃ s, s = C⁻¹ * (e' / w) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsC : s ≤ C⁻¹ := by rw [hs]; exact mul_le_of_le_one_right (by positivity) ((div_le_one hw0).2 hew)
  have hrel : relEnt g (fun z => (S z.1).gas z.2) = ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v)) := by
    unfold relEnt
    rw [Measure.volume_eq_prod, lintegral_prod _ (SFlow.relDensity_meas hg hS).ennreal_ofReal.aemeasurable]
  rw [hrel] at h1
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|) := ⟨_, rfl⟩
  have hsum : ENNReal.ofReal s * J ≤ ENNReal.ofReal (2 * e') := by
    calc ENNReal.ofReal s * J = ∫⁻ x in Icc a b, ENNReal.ofReal s *
          ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|) := by
          rw [hJ]; exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in Icc a b, ((∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
            ENNReal.ofReal (C * s ^ 2)) := by
          refine lintegral_mono fun x => ?_
          have h3 := (h (S x) (S x) (fun v => g (x, v)) (hb' x) (hb' x) (hg.comp measurable_prodMk_left)
            (fun v => hg0 _)).2 s ⟨hs0.le, hsC⟩
          refine le_trans (le_of_eq ?_) h3
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun v => ?_
          rw [← ENNReal.ofReal_mul hs0.le, mul_assoc s]
      _ ≤ (∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
            ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal l := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, hl]
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal e' + ENNReal.ofReal e' := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine add_le_add h1 (ENNReal.ofReal_le_ofReal ?_)
          have h4 : C * s ^ 2 * l = C⁻¹ * (e' * (l / (e' + l))) := by
            rw [hs, mul_pow, div_pow, hws]
            have : e' + l ≠ 0 := by positivity
            field_simp
          rw [h4]
          have h5 : l / (e' + l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          calc C⁻¹ * (e' * (l / (e' + l))) ≤ 1 * (e' * 1) :=
                mul_le_mul (inv_le_one_of_one_le₀ hC) (mul_le_mul_of_nonneg_left h5 he'.le) (by positivity) zero_le_one
            _ = e' := by ring
      _ = _ := by rw [← ENNReal.ofReal_add he'.le he'.le, two_mul]
  have h6 : ENNReal.ofReal s⁻¹ * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs0.ne', ENNReal.ofReal_one]
  have h9 : (∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v * |g (x, v) - (S x).gas v|)) ≤ J := by
    rw [hJ]
    refine lintegral_mono fun x => lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_ang v) two_ne_zero) (abs_nonneg _)
  refine h9.trans ?_
  calc J = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * J) := by rw [← mul_assoc, h6, one_mul]
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (2 * e') := by gcongr
    _ = ENNReal.ofReal (s⁻¹ * (2 * e')) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : s⁻¹ * (2 * e') = 2 * C * w := by rw [hs]; field_simp
        have h8 : w ≤ e' + Real.sqrt (e' * l) := by
          rw [hw, Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ e' * l), Real.sqrt_nonneg (e' * l)]
        rw [h7]
        exact mul_le_mul_of_nonneg_left h8 (by positivity)

/-! ### The mixed reference as a reference with slopes of the order `ε` -/

section Mixed

variable {C C₀ ε T p T' : ℝ} {U : ℝ → ℝ → State} {M : MixRef} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

private lemma td_box_one (hC : 1 ≤ C) : 1 ≤ C * Real.exp C := one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by linarith))

private lemma td_T (hs : FlowSetting C C₀ ε T p T' U M f f₀ y) : 0 ≤ T := by
  have h1 := hs.hT'.1.trans hs.hT'.2
  rwa [le_div_iff₀ hs.mix.ε_pos, zero_mul] at h1

private lemma td_diff (h : IsFlowMix C C₀ ε T U M) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    DifferentiableAt ℝ (M.ρ t) y ∧ DifferentiableAt ℝ (M.θ t) y := by
  have h1 := (mix_sections ((h.smooth_p t ht y).differentiableAt one_ne_zero)).2
  have h2 := (mix_sections ((h.toIsMixRef.smooth_θ ht y).differentiableAt one_ne_zero)).2
  exact ⟨h1.div h2 (h.toIsMixRef.θ_pos ht y).ne', h2⟩

private lemma td_lip (h : IsFlowMix C C₀ ε T U M) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y y' : ℝ) :
    |M.ρ t y - M.ρ t y'| ≤ C * ε * |y - y'| ∧ |M.θ t y - M.θ t y'| ≤ C * ε * |y - y'| :=
  ⟨Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (td_diff h ht z).1) (fun z _ => (h.slopes t ht z).1) convex_univ (mem_univ y') (mem_univ y),
    Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (td_diff h ht z).2) (fun z _ => (h.slopes t ht z).2) convex_univ (mem_univ y') (mem_univ y)⟩

private lemma td_massFlow (h : IsFlowMix C C₀ ε T U M) : DispCore.MassFlow (C * Real.exp C)⁻¹ (C * Real.exp C) (C * ε) (T / ε) M.ρ M.u M.yE where
  R_box := fun t ht y => ⟨(h.toIsMixRef.box ht 0 y).1, (h.toIsMixRef.box ht 0 y).2.1⟩
  V_box := fun t ht x => (h.toIsMixRef.box ht x 0).2.2.1
  lip := fun t ht y y' => (td_lip h ht y y').1
  cR := fun q hq => by
    obtain ⟨t, y⟩ := q
    have h1 := (h.smooth_p t hq.1 y).continuousAt
    have h2 := (h.toIsMixRef.smooth_θ hq.1 y).continuousAt
    exact (h1.div h2 (h.toIsMixRef.θ_pos hq.1 y).ne').continuousWithinAt
  cV := fun q hq => (h.smooth_u q.1 hq.1 q.2).continuousAt.continuousWithinAt
  Yx := fun t ht x => by
    have h1 := h.yE_x t ht x
    rwa [← h.flow t ht x] at h1
  Yt := fun t ht x => by
    have h1 := h.yE_t t ht x
    rwa [← h.flow t ht x] at h1
  Y00 := h.yE_zero

private lemma td_cθ (h : IsFlowMix C C₀ ε T U M) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) :
    Continuous (M.ρ t) ∧ Continuous (M.u t) ∧ Continuous (M.θ t) :=
  ⟨continuous_iff_continuousAt.2 fun y => (td_diff h ht y).1.continuousAt,
    continuous_iff_continuousAt.2 fun x => (mix_sections ((h.smooth_u t ht x).differentiableAt one_ne_zero)).2.continuousAt,
    continuous_iff_continuousAt.2 fun y => (td_diff h ht y).2.continuousAt⟩

private lemma td_stateMeas (h : IsFlowMix C C₀ ε T U M) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {Y : ℝ → ℝ} (hY : Continuous Y) :
    SFlow.StateMeas fun x => M.state t x (Y x) := by
  obtain ⟨h1, h2, h3⟩ := td_cθ h ht
  exact ⟨(h1.comp hY).measurable, h2.measurable, (h3.comp hY).measurable⟩

private lemma td_cy (hs : FlowSetting C C₀ ε T p T' U M f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') : Continuous (y t) :=
  hs.coord.cont.comp_continuous (by fun_prop : Continuous fun x : ℝ => (t, x)) fun _ => ⟨ht, mem_univ _⟩

private lemma td_time (hs : FlowSetting C C₀ ε T p T' U M f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') : t ∈ Icc 0 (T / ε) :=
  ⟨ht.1, ht.2.trans hs.hT'.2⟩

/-- The entropy with the weight `θ̄` and the one without it. -/
private lemma td_ent (hs : FlowSetting C C₀ ε T p T' U M f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 T') :
    relEnt (f t) (fun z => (M.state t z.1 (y t z.1)).gas z.2) ≤ ENNReal.ofReal (C * Real.exp C) * M.ent y f t ∧
    M.ent y f t ≤ ENNReal.ofReal (C * Real.exp C) * relEnt (f t) (fun z => (M.state t z.1 (y t z.1)).gas z.2) := by
  have hb := fun x => hs.mix.toIsMixRef.box (td_time hs ht) x (y t x)
  have hB0 : 0 < C * Real.exp C := by have := hs.mix.C_pos; positivity
  have hrel : ∀ z : Phase, 0 ≤ relDensity (f t z) ((M.state t z.1 (y t z.1)).gas z.2) := fun z =>
    relEntropy_integrand_nonneg (hs.sol.nonneg t ht z)
      (maxwellian_pos ((inv_pos.2 hB0).trans_le (hb z.1).1) ((inv_pos.2 hB0).trans_le (hb z.1).2.2.2.1) _ _)
  constructor
  · unfold relEnt MixRef.ent
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul hB0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ C * Real.exp C * M.θ t (y t z.1) := by
      have := mul_le_mul_of_nonneg_left (hb z.1).2.2.2.1 hB0.le
      rwa [mul_inv_cancel₀ hB0.ne'] at this
    calc _ ≤ C * Real.exp C * M.θ t (y t z.1) * relDensity (f t z) ((M.state t z.1 (y t z.1)).gas z.2) := le_mul_of_one_le_left (hrel z) h1
      _ = _ := by unfold MixRef.entDens MixRef.gas; ring
  · unfold relEnt MixRef.ent
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul hB0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hb z.1).2.2.2.2 (hrel z))

/-- The entropy bounds the distance over intervals. -/
private lemma td_dist (hC : 1 ≤ C) : ∃ A ≥ (1 : ℝ), ∀ (C₀ ε T p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
    (y : ℝ → ℝ → ℝ), FlowSetting C C₀ ε T p T' U M f f₀ y → ∀ E ≥ (0 : ℝ), (∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal E) →
      DispCore.DistLe A E T' M.ρ M.u f y := by
  have hB1 := td_box_one hC
  have hB0 : 0 < C * Real.exp C := by linarith
  obtain ⟨A, hA, h⟩ := DispCore.dist_of_ent (inv_pos.2 hB0) hB1
  refine ⟨A * (C * Real.exp C), one_le_mul_of_one_le_of_one_le hA hB1, ?_⟩
  intro C₀ ε T p T' U M f f₀ y hs E hE hent t ht a b hab
  obtain ⟨W₀, hW₀⟩ := hs.sol.bounded T' ⟨hs.hT'.1, le_rfl⟩
  have h1 : relEnt (f t) (fun z => (M.state t z.1 (y t z.1)).gas z.2) ≤ ENNReal.ofReal (C * Real.exp C * E) := by
    rw [ENNReal.ofReal_mul hB0.le]
    exact (td_ent hs ht).1.trans (mul_le_mul' le_rfl (hent t ht))
  have h2 := h p (C * Real.exp C * E) (max W₀ 0) M.ρ M.u (fun x => M.θ t (y t x)) f y t hs.hp (by positivity) (le_max_right _ _)
    (td_stateMeas hs.mix (td_time hs ht) (td_cy hs ht)) (fun x => hs.mix.toIsMixRef.box (td_time hs ht) x (y t x))
    (hs.sol.meas.comp measurable_prodMk_left) (hs.sol.nonneg t ht) ((hW₀ t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) h1 a b hab
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : Real.sqrt (C * Real.exp C * E * (b - a)) ≤ C * Real.exp C * Real.sqrt (E * (b - a)) := by
    rw [mul_assoc]
    have h4 : 0 ≤ E * (b - a) := mul_nonneg hE (sub_nonneg.2 hab)
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt h4]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hB1 two_ne_zero) h4
  calc _ ≤ A * (C * Real.exp C * E + C * Real.exp C * Real.sqrt (E * (b - a))) := mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) (by linarith)
    _ = _ := by ring

end Mixed

private lemma td_near {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      FlowSetting C C₀ ε T p T' U M f f₀ y → ∀ E ≥ (0 : ℝ), (∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal E) →
        ∀ t ∈ Icc 0 T', (∀ x, MixNear C₀ ε x (y t x) → |x| ≤ K * (1 / ε + E)) ∧
          (∫⁻ x in {x : ℝ | MixNear C₀ ε x (y t x)}, ENNReal.ofReal (M.z ε t x (y t x) ^ 2)) ≤ ENNReal.ofReal (K * E) := by
  have hB1 := td_box_one hC
  obtain ⟨A, hA, h1⟩ := td_dist hC
  obtain ⟨K, hK, h2⟩ := DispCore.near_square (T := max T 0) (inv_pos.2 (zero_lt_one.trans_le hB1)) hB1 hA (zero_lt_one.trans_le hC) (le_max_right _ _) hC₀
  refine ⟨K, hK, ?_⟩
  intro ε p T' U M f f₀ y hs E hE hent t ht
  rw [max_eq_left (td_T hs)] at h2
  exact h2 ε p T' M.ρ M.u M.yE f f₀ y y hs.mix.ε_pos (td_massFlow hs.mix) hs.hp hs.hT' hs.sol hs.coord
    hs.coord.cont (fun _ _ _ => le_rfl) E hE (h1 _ _ _ _ _ _ _ _ _ _ hs E hE hent) t ht

/-- The set `S(t)` lies in an interval around zero of at most the length `C (1/ε + E)`. -/
theorem near_subset {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      FlowSetting C C₀ ε T p T' U M f f₀ y → ∀ E ≥ (0 : ℝ), (∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal E) →
        ∀ t ∈ Icc 0 T', ∀ x, MixNear C₀ ε x (y t x) → |x| ≤ K * (1 / ε + E) := by
  obtain ⟨K, hK, h⟩ := td_near hC hC₀ T
  exact ⟨K, hK, fun ε p T' U M f f₀ y hs E hE hent t ht => (h ε p T' U M f f₀ y hs E hE hent t ht).1⟩

/-- **Lemma 8.6, the first claim:** `∫_{S(t)} 𝗓(t, x)² dx ≤ C 𝓔_*`. -/
theorem disp_square {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      FlowSetting C C₀ ε T p T' U M f f₀ y → ∀ E ≥ (0 : ℝ), (∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal E) →
        ∀ t ∈ Icc 0 T', (∫⁻ x in {x : ℝ | MixNear C₀ ε x (y t x)}, ENNReal.ofReal (M.z ε t x (y t x) ^ 2)) ≤
          ENNReal.ofReal (K * E) := by
  obtain ⟨K, hK, h⟩ := td_near hC hC₀ T
  exact ⟨K, hK, fun ε p T' U M f f₀ y hs E hE hent t ht => (h ε p T' U M f f₀ y hs E hE hent t ht).2⟩

/-- **Lemma 8.6, the second claim:** the distance between the parameters of `M̂(t, x, ·)` and of the flow is at most `C 𝗓 𝟏_S`. -/
theorem mix_dist_flow {C : ℝ} (hC : 1 ≤ C) (C₀ : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε T : ℝ) (U : ℝ → ℝ → State) (M : MixRef), IsFlowMix C C₀ ε T U M → ∀ t ∈ Icc 0 (T / ε), ∀ x y' : ℝ,
      stateDist (M.state t x y') (scaleFlow ε U t x) ≤ K * M.z ε t x y' ∧
      (¬ MixNear C₀ ε x y' → M.state t x y' = scaleFlow ε U t x) := by
  have hB1 := td_box_one hC
  obtain ⟨B, hB⟩ : ∃ B, B = C * Real.exp C := ⟨_, rfl⟩
  rw [← hB] at hB1
  refine ⟨4 * B + 2 * C, by linarith, ?_⟩
  intro ε T U M h t ht x y'
  have hε := h.ε_pos
  have hbox := h.toIsMixRef.box ht x
  rw [← hB] at hbox
  constructor
  · rw [← h.flow t ht x]
    obtain ⟨a1, a2⟩ := td_lip h ht y' (M.yE t x)
    obtain ⟨b1, b2, -, b3, b4⟩ := hbox y'
    obtain ⟨c1, c2, -, c3, c4⟩ := hbox (M.yE t x)
    have hBi : 0 < B⁻¹ := inv_pos.2 (by linarith)
    have hd : stateDist (M.state t x y') (M.state t x (M.yE t x)) = |M.ρ t y' - M.ρ t (M.yE t x)| + |M.θ t y' - M.θ t (M.yE t x)| := by
      unfold stateDist MixRef.state
      simp
    rw [hd]
    unfold MixRef.z
    change B⁻¹ ≤ M.ρ t y' at b1
    change M.ρ t y' ≤ B at b2
    change B⁻¹ ≤ M.θ t y' at b3
    change M.θ t y' ≤ B at b4
    change B⁻¹ ≤ M.ρ t (M.yE t x) at c1
    change M.ρ t (M.yE t x) ≤ B at c2
    change B⁻¹ ≤ M.θ t (M.yE t x) at c3
    change M.θ t (M.yE t x) ≤ B at c4
    rcases le_total 1 (ε * |y' - M.yE t x|) with h1 | h1
    · rw [min_eq_left h1, mul_one]
      have e1 : |M.ρ t y' - M.ρ t (M.yE t x)| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
      have e2 : |M.θ t y' - M.θ t (M.yE t x)| ≤ 2 * B := by rw [abs_le]; constructor <;> linarith
      linarith
    · rw [min_eq_right h1]
      have : 0 ≤ 4 * B * (ε * |y' - M.yE t x|) := by positivity
      linarith
  · intro hS
    unfold MixNear at hS
    push Not at hS
    obtain ⟨h1, h2, h3⟩ := hS
    have hc : 0 < C₀ / ε := div_pos h.C₀_pos hε
    have hfl := h.flow t ht x
    have hu : M.u t x = (scaleFlow ε U t x).u := by rw [← hfl]; rfl
    rcases lt_trichotomy x 0 with hx | hx | hx
    · obtain ⟨S, hSt⟩ := h.left
      obtain ⟨s1, s2⟩ := hSt t ht
      rw [abs_of_neg hx] at h1
      have e1 := s1 x (by linarith)
      obtain ⟨e2, e3⟩ := s2 y' (by have := h3 hx; linarith)
      rw [e1] at hu ⊢
      unfold MixRef.state
      rw [e2, e3, hu]
    · rw [hx, abs_zero] at h1; linarith
    · obtain ⟨S, hSt⟩ := h.right
      obtain ⟨s1, s2⟩ := hSt t ht
      rw [abs_of_pos hx] at h1
      have e1 := s1 x h1.le
      obtain ⟨e2, e3⟩ := s2 y' (h2 hx).le
      rw [e1] at hu ⊢
      unfold MixRef.state
      rw [e2, e3, hu]

/-- The square of the distance between the two references, integrated over all `x`. -/
private lemma td_square {C : ℝ} (hC : 1 ≤ C) (C₀ : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε T : ℝ) (U : ℝ → ℝ → State) (M : MixRef), IsFlowMix C C₀ ε T U M → ∀ t ∈ Icc 0 (T / ε), ∀ (Y : ℝ → ℝ) (Z : ℝ), 0 ≤ Z →
      (∫⁻ x in {x : ℝ | MixNear C₀ ε x (Y x)}, ENNReal.ofReal (M.z ε t x (Y x) ^ 2)) ≤ ENNReal.ofReal Z →
        (∫⁻ x, ENNReal.ofReal (stateDist (M.state t x (Y x)) (scaleFlow ε U t x) ^ 2)) ≤ ENNReal.ofReal (K * Z) ∧
        (∫⁻ x, ENNReal.ofReal (stateDist (scaleFlow ε U t x) (M.state t x (Y x)) ^ 2)) ≤ ENNReal.ofReal (K * Z) := by
  obtain ⟨K, hK, h⟩ := mix_dist_flow hC C₀
  refine ⟨K ^ 2, one_le_pow₀ hK, ?_⟩
  intro ε T U M hM t ht Y Z hZ hz
  have hsym : ∀ S S' : State, stateDist S S' = stateDist S' S := fun S S' => by
    unfold stateDist
    rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]
  have h1 : (∫⁻ x, ENNReal.ofReal (stateDist (M.state t x (Y x)) (scaleFlow ε U t x) ^ 2)) ≤ ENNReal.ofReal (K ^ 2 * Z) := by
    have hpt : ∀ x, ENNReal.ofReal (stateDist (M.state t x (Y x)) (scaleFlow ε U t x) ^ 2) ≤
        ({x : ℝ | MixNear C₀ ε x (Y x)}).indicator (fun x => ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (M.z ε t x (Y x) ^ 2)) x := by
      intro x
      obtain ⟨g1, g2⟩ := h ε T U M hM t ht x (Y x)
      by_cases hx : MixNear C₀ ε x (Y x)
      · rw [indicator_of_mem (show x ∈ {x : ℝ | MixNear C₀ ε x (Y x)} from hx), ← ENNReal.ofReal_mul (sq_nonneg K), ← mul_pow]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ g1 2)
        unfold stateDist; positivity
      · rw [g2 hx]
        simp [stateDist]
    refine (lintegral_mono hpt).trans ((lintegral_indicator_le _ _).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg K)]
    exact mul_le_mul' le_rfl hz
  refine ⟨h1, ?_⟩
  simp only [hsym (scaleFlow ε U t _)]
  exact h1

/-- **Lemma 8.6, the last claim:** at the time zero the entropy relative to the flow itself bounds the displacement. In the original units the
number `h` is `ε⁻¹ H(f₀ | M^E(0))`. -/
theorem disp_start {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      FlowSetting C C₀ ε T p T' U M f f₀ y → ∀ h ≥ (0 : ℝ), relEnt f₀ (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal h →
        (∫⁻ x in {x : ℝ | MixNear C₀ ε x (y 0 x)}, ENNReal.ofReal (M.z ε 0 x (y 0 x) ^ 2)) ≤ ENNReal.ofReal (K * h) ∧
        M.ent y f 0 ≤ ENNReal.ofReal (K * h) := by
  have hB1 := td_box_one hC
  have hB0 : 0 < C * Real.exp C := by linarith
  obtain ⟨A, hA, h1⟩ := DispCore.dist_of_ent (inv_pos.2 hB0) hB1
  obtain ⟨K₁, hK₁, h2⟩ := DispCore.start_square (inv_pos.2 hB0) hA hC₀
  obtain ⟨K₂, hK₂, h3⟩ := td_square hC C₀
  obtain ⟨K₃, hK₃, h4⟩ := SFlow.relEnt_change (inv_pos.2 hB0) hB1
  have hp0 : 0 ≤ C * Real.exp C * (K₃ * (1 + K₂ * K₁)) := by positivity
  refine ⟨K₁ + C * Real.exp C * (K₃ * (1 + K₂ * K₁)), by linarith, ?_⟩
  intro ε p T' U M f f₀ y hs h hh hent
  have h0 : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hs.hT'.1⟩
  have h0' := td_time hs h0
  obtain ⟨W₀, hW₀⟩ := hs.sol.bounded T' ⟨hs.hT'.1, le_rfl⟩
  have hW : phaseNorm p (f 0) ≤ ENNReal.ofReal (max W₀ 0) := (hW₀ 0 h0).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfm : Measurable (f 0) := hs.sol.meas.comp measurable_prodMk_left
  have hfl : ∀ x, M.state 0 x (M.yE 0 x) = scaleFlow ε U 0 x := hs.mix.flow 0 h0'
  have hcE : Continuous (M.yE 0) := continuous_iff_continuousAt.2 fun x => (hs.mix.yE_x 0 h0' x).continuousAt
  have hent' : relEnt (f 0) (fun z => (M.state 0 z.1 (M.yE 0 z.1)).gas z.2) ≤ ENNReal.ofReal h := by
    refine le_trans (le_of_eq ?_) hent
    unfold relEnt
    refine lintegral_congr_ae ?_
    filter_upwards [hs.sol.init] with z hz
    rw [hz, hfl z.1]
    rfl
  have hSm := td_stateMeas hs.mix h0' hcE
  have hSb := fun x => hs.mix.toIsMixRef.box h0' x (M.yE 0 x)
  have hdist := h1 p h (max W₀ 0) M.ρ M.u (fun x => M.θ 0 (M.yE 0 x)) f M.yE 0 hs.hp hh (le_max_right _ _) hSm hSb hfm (hs.sol.nonneg 0 h0) hW hent'
  have hsq : (∫⁻ x in {x : ℝ | MixNear C₀ ε x (y 0 x)}, ENNReal.ofReal (M.z ε 0 x (y 0 x) ^ 2)) ≤ ENNReal.ofReal (K₁ * h) := by
    refine h2 ε h (fun x => dens (fun v => f 0 (x, v))) (fun x => M.ρ 0 (M.yE 0 x)) (y 0) (M.yE 0) hs.mix.ε_pos hh
      (fun a b => SFlow.dens_intervalIntegrable hs.hp (le_max_right _ _) hfm hW a b) ((td_cθ hs.mix h0').1.comp hcE)
      (fun x => (hSb x).1) hs.coord.base hs.mix.yE_zero (hs.coord.space 0 h0) (fun x => (td_massFlow hs.mix).Yx 0 h0' x) fun a b hab => ?_
    exact (lintegral_mono fun x => le_add_of_nonneg_right zero_le).trans (hdist a b hab)
  constructor
  · refine hsq.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hh))
  · obtain ⟨-, d2⟩ := h3 ε T U M hs.mix 0 h0' (y 0) (K₁ * h) (by positivity) hsq
    simp only [← hfl] at d2
    have h5 := h4 _ _ (f 0) hSm (td_stateMeas hs.mix h0' (td_cy hs h0)) hSb (fun x => hs.mix.toIsMixRef.box h0' x (y 0 x)) hfm (hs.sol.nonneg 0 h0)
      h (K₂ * (K₁ * h)) hh (by positivity) hent' d2
    refine (td_ent hs h0).2.trans ((mul_le_mul' le_rfl h5).trans ?_)
    rw [← ENNReal.ofReal_mul hB0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ K₁ * h := by positivity
    calc _ = C * Real.exp C * (K₃ * (1 + K₂ * K₁)) * h := by ring
      _ ≤ _ := by rw [add_mul]; linarith

/-- Back to the flow (Step 3 in Section 8.5): the entropy relative to the flow is at most `C 𝓔_*`. -/
theorem flow_ent_le {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ K ≥ (1 : ℝ), ∀ (ε p T' : ℝ) (U : ℝ → ℝ → State) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      FlowSetting C C₀ ε T p T' U M f f₀ y → ∀ E ≥ (0 : ℝ), (∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal E) →
        ∀ t ∈ Icc 0 T', relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (K * E) := by
  have hB1 := td_box_one hC
  have hB0 : 0 < C * Real.exp C := by linarith
  obtain ⟨K₁, hK₁, h1⟩ := disp_square hC hC₀ T
  obtain ⟨K₂, hK₂, h2⟩ := td_square hC C₀
  obtain ⟨K₃, hK₃, h3⟩ := SFlow.relEnt_change (inv_pos.2 hB0) hB1
  have h12 : 0 ≤ K₂ * K₁ := by positivity
  refine ⟨K₃ * (C * Real.exp C + K₂ * K₁), one_le_mul_of_one_le_of_one_le hK₃ (by linarith), ?_⟩
  intro ε p T' U M f f₀ y hs E hE hent t ht
  have ht' := td_time hs ht
  have hfl : ∀ x, M.state t x (M.yE t x) = scaleFlow ε U t x := hs.mix.flow t ht'
  have hcE : Continuous (M.yE t) := continuous_iff_continuousAt.2 fun x => (hs.mix.yE_x t ht' x).continuousAt
  obtain ⟨d1, -⟩ := h2 ε T U M hs.mix t ht' (y t) (K₁ * E) (by positivity) (h1 ε p T' U M f f₀ y hs E hE hent t ht)
  simp only [← hfl] at d1
  have h4 : relEnt (f t) (fun z => (M.state t z.1 (y t z.1)).gas z.2) ≤ ENNReal.ofReal (C * Real.exp C * E) := by
    rw [ENNReal.ofReal_mul hB0.le]
    exact (td_ent hs ht).1.trans (mul_le_mul' le_rfl (hent t ht))
  have h5 := h3 _ _ (f t) (td_stateMeas hs.mix ht' (td_cy hs ht)) (td_stateMeas hs.mix ht' hcE) (fun x => hs.mix.toIsMixRef.box ht' x (y t x))
    (fun x => hs.mix.toIsMixRef.box ht' x (M.yE t x)) (hs.sol.meas.comp measurable_prodMk_left) (hs.sol.nonneg t ht)
    (C * Real.exp C * E) (K₂ * (K₁ * E)) (by positivity) (by positivity) h4 d1
  have h6 : flowGas (scaleFlow ε U) t = fun z : Phase => (M.state t z.1 (M.yE t z.1)).gas z.2 := by
    funext z
    rw [hfl z.1]
    rfl
  rw [h6]
  refine h5.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

end GasFollowsEuler

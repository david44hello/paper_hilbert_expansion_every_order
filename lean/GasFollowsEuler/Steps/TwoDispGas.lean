-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoDispCore

import Mathlib.Tactic

@[expose] public section

/-!
# The mass coordinate of the gas and the one of a reference

The reference has the density `R(t, y)` as a function of the mass coordinate and the velocity `V(t, x)` at the point `x`, and `Y` is its mass
coordinate. The gas has the mass coordinate `y`. At the point `(t, x)` the gas is compared with `R(t, y(t, x))` and `V(t, x)`.
-/

namespace GasFollowsEuler.DispCore

open MeasureTheory Set Filter BoltzmannRelaxation SFlow

open scoped ENNReal Topology

/-- The density `R`, the velocity `V` and the mass coordinate `Y` of a reference on `[0, T₁]`. -/
structure MassFlow (m B L T₁ : ℝ) (R V Y : ℝ → ℝ → ℝ) : Prop where
  R_box : ∀ t ∈ Icc 0 T₁, ∀ y, m ≤ R t y ∧ R t y ≤ B
  V_box : ∀ t ∈ Icc 0 T₁, ∀ x, |V t x| ≤ B
  lip : ∀ t ∈ Icc 0 T₁, ∀ y y', |R t y - R t y'| ≤ L * |y - y'|
  cR : ContinuousOn (Function.uncurry R) (Icc 0 T₁ ×ˢ univ)
  cV : ContinuousOn (Function.uncurry V) (Icc 0 T₁ ×ˢ univ)
  Yx : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivAt (Y t) (R t (Y t x)) x
  Yt : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s => Y s x) (-(R t (Y t x) * V t x)) (Icc 0 T₁) t
  Y00 : Y 0 0 = 0

namespace MassFlow

variable {m B L T₁ : ℝ} {R V Y : ℝ → ℝ → ℝ}

theorem flux_le (h : MassFlow m B L T₁ R V Y) (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc 0 T₁) (y x : ℝ) : |R t y * V t x| ≤ B * B := by
  obtain ⟨h1, h2⟩ := h.R_box t ht y
  rw [abs_mul, abs_of_pos (hm.trans_le h1)]
  exact mul_le_mul h2 (h.V_box t ht x) (abs_nonneg _) ((hm.trans_le h1).le.trans h2)

theorem Y_time (h : MassFlow m B L T₁ R V Y) (hm : 0 < m) {t t' : ℝ} (ht : t ∈ Icc 0 T₁) (ht' : t' ∈ Icc 0 T₁) (x : ℝ) :
    |Y t' x - Y t x| ≤ B * B * |t' - t| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Y s x) (f' := fun s => -(R s (Y s x) * V s x)) (C := B * B)
    (s := Icc 0 T₁) (fun s hs => h.Yt s hs x) (fun s hs => by
      rw [Real.norm_eq_abs, abs_neg]
      exact h.flux_le hm hs _ _) (convex_Icc _ _) ht ht'
  exact h1

theorem cY (h : MassFlow m B L T₁ R V Y) (hm : 0 < m) : ContinuousOn (Function.uncurry Y) (Icc 0 T₁ ×ˢ univ) := by
  have hBB : 0 ≤ B * B := mul_self_nonneg B
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ (Real.toNNReal (B * B)) (fun t ht => ?_) fun x _ => ?_
  · exact (continuous_iff_continuousAt.2 fun x => (h.Yx t ht x).continuousAt).continuousOn
  · refine LipschitzOnWith.of_dist_le_mul fun t' ht' t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hBB]
    exact h.Y_time hm ht ht' x

end MassFlow

/-- The distance between the gas and the reference at one point. -/
noncomputable def gasDist (R V : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |dens (fun v => f t (x, v)) - R t (y t x)| + ENNReal.ofReal |massFlux (fun v => f t (x, v)) - R t (y t x) * V t x|

private lemma dg_split {a r r' L B D : ℝ} (hB : 1 ≤ B) (hL : 0 ≤ L) (h : |r - r'| ≤ L * |D|) :
    ENNReal.ofReal |a - r'| ≤ ENNReal.ofReal |a - r| + ENNReal.ofReal (L * B * |D|) := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := abs_add_le (a - r) (r - r')
  rw [sub_add_sub_cancel] at h1
  have h2 : L * |D| ≤ L * B * |D| := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL hB) (abs_nonneg _)
  linarith

/-- For almost every `x` the flux of the gas is bounded at almost every time. -/
private lemma dg_flux {p T' : ℝ} (hp : 6 < p) (hT : 0 ≤ T') {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀) :
    ∃ W : ℝ, ∀ᵐ x : ℝ, ∀ᵐ s ∂(volume.restrict (Icc 0 T')), |massFlux (fun v => f s (x, v))| ≤ W := by
  obtain ⟨W₀, hW₀⟩ := hf.bounded T' ⟨hT, le_rfl⟩
  have hfm : ∀ s, Measurable (f s) := fun s => hf.meas.comp measurable_prodMk_left
  refine ⟨max W₀ 0 * velConst, ?_⟩
  refine (Measure.ae_ae_comm (μ := volume.restrict (Icc 0 T')) (ν := (volume : Measure ℝ)) (p := fun s x =>
      |massFlux (fun v => f s (x, v))| ≤ max W₀ 0 * velConst)
      (measurableSet_le (continuous_abs.measurable.comp (measurable_massFlux hf.meas)) measurable_const)).1 ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun s hs => ?_
  filter_upwards [slice_moments hp (le_max_right W₀ 0) (hfm s) ((hW₀ s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))] with x hx
  exact hx.2.2.2

/-- The difference of the two mass coordinates on an interval that contains zero. The gas is compared with the reference at the mass coordinate `y₁`,
which is `y` or `Y`. -/
theorem gas_disp {m B L T₁ p T' : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hL : 0 < L) {R V Y : ℝ → ℝ → ℝ} (h : MassFlow m B L T₁ R V Y) (hp : 6 < p)
    (hT : T' ∈ Icc 0 T₁) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    (hy : IsMassCoord 0 0 (Icc 0 T') f y) {y₁ : ℝ → ℝ → ℝ} (hc₁ : ContinuousOn (Function.uncurry y₁) (Icc 0 T' ×ˢ univ))
    (hy₁ : ∀ t ∈ Icc 0 T', ∀ x, |y₁ t x - Y t x| ≤ |y t x - Y t x|) {Q c d : ℝ} (hQ : 0 ≤ Q) (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < d)
    (hI : ∀ t ∈ Icc 0 T', ∫⁻ x in Icc c d, gasDist R V f y₁ t x ≤ ENNReal.ofReal Q) :
    ∀ t ∈ Icc 0 T', ∀ x ∈ Icc c d,
      |y t x - Y t x| ≤ 2 * Real.exp (2 * (L * B) * (d - c)) *
        (2 * (2 * Real.exp (2 * (L * B) * (d - c)) + T' / (d - c)) * Real.exp (2 * (L * B) * T') + 1) * Q := by
  have hB0 : 0 < B := by linarith
  have hsub : Icc 0 T' ⊆ Icc 0 T₁ := Icc_subset_Icc le_rfl hT.2
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → ℝ, κ = fun t => max 0 (min T' t) := ⟨_, rfl⟩
  have hκc : Continuous κ := by rw [hκ]; fun_prop
  have hκm : ∀ t, κ t ∈ Icc 0 T' := fun t => by rw [hκ]; exact ⟨le_max_left _ _, max_le hT.1 (min_le_left _ _)⟩
  have hκe : ∀ t ∈ Icc 0 T', κ t = t := fun t ht => by rw [hκ]; simp only [min_eq_right ht.2, max_eq_right ht.1]
  have hpc : Continuous fun q : ℝ × ℝ => (κ q.1, q.2) := by fun_prop
  have cy : Continuous fun q : ℝ × ℝ => y (κ q.1) q.2 := hy.cont.comp_continuous hpc fun q => ⟨hκm _, mem_univ _⟩
  have cYc : Continuous fun q : ℝ × ℝ => Y (κ q.1) q.2 := (h.cY hm).comp_continuous hpc fun q => ⟨hsub (hκm _), mem_univ _⟩
  have cV : Continuous fun q : ℝ × ℝ => V (κ q.1) q.2 := h.cV.comp_continuous hpc fun q => ⟨hsub (hκm _), mem_univ _⟩
  have cy₁ : Continuous fun q : ℝ × ℝ => y₁ (κ q.1) q.2 := hc₁.comp_continuous hpc fun q => ⟨hκm _, mem_univ _⟩
  have cR : Continuous fun q : ℝ × ℝ => R (κ q.1) (y₁ (κ q.1) q.2) :=
    h.cR.comp_continuous ((hκc.comp continuous_fst).prodMk cy₁) fun q => ⟨hsub (hκm _), mem_univ _⟩
  have cRY : Continuous fun q : ℝ × ℝ => R (κ q.1) (Y (κ q.1) q.2) :=
    h.cR.comp_continuous ((hκc.comp continuous_fst).prodMk cYc) fun q => ⟨hsub (hκm _), mem_univ _⟩
  have mdens := measurable_dens hf.meas
  have mflux := measurable_massFlux hf.meas
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ → ℝ≥0∞, μ = fun t x => ENNReal.ofReal |dens (fun v => f t (x, v)) - R (κ t) (y₁ (κ t) x)| +
      ENNReal.ofReal |massFlux (fun v => f t (x, v)) - R (κ t) (y₁ (κ t) x) * V (κ t) x| := ⟨_, rfl⟩
  have hμe : ∀ t ∈ Icc 0 T', ∀ x, μ t x = gasDist R V f y₁ t x := fun t ht x => by rw [hμ]; simp only [hκe t ht, gasDist]
  have hμm : Measurable (Function.uncurry μ) := by
    rw [hμ]
    exact ((continuous_abs.measurable.comp (mdens.sub cR.measurable)).ennreal_ofReal).add
      ((continuous_abs.measurable.comp (mflux.sub (cR.measurable.mul cV.measurable))).ennreal_ofReal)
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ → ℝ, D = fun t x => y (κ t) x - Y (κ t) x := ⟨_, rfl⟩
  have hDe : ∀ t ∈ Icc 0 T', ∀ x, D t x = y t x - Y t x := fun t ht x => by rw [hD]; simp only [hκe t ht]
  have hDc : Continuous (Function.uncurry D) := by rw [hD]; exact cy.sub cYc
  have h00 : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT.1⟩
  obtain ⟨W₀, hW₀⟩ := hf.bounded T' ⟨hT.1, le_rfl⟩
  obtain ⟨W₁, hW₁⟩ := dg_flux hp hT.1 hf
  have hlip : ∀ t ∈ Icc 0 T', ∀ x, |R t (y₁ t x) - R t (Y t x)| ≤ L * |D t x| := fun t ht x => by
    rw [hDe t ht]; exact (h.lip t (hsub ht) _ _).trans (mul_le_mul_of_nonneg_left (hy₁ t ht x) hL.le)
  have space : ∀ t ∈ Icc 0 T', ∀ x x', x ≤ x' → ENNReal.ofReal |D t x' - D t x| ≤ ∫⁻ s in Icc x x', (μ t s + ENNReal.ofReal (L * B * |D t s|)) := by
    intro t ht x x' hxx
    have i1 : IntervalIntegrable (fun s => dens (fun v => f t (s, v))) volume x x' :=
      dens_intervalIntegrable hp (le_max_right W₀ 0) (hf.meas.comp measurable_prodMk_left)
        ((hW₀ t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) x x'
    have c2 : Continuous fun s => R t (Y t s) := by
      have := cRY.comp (by fun_prop : Continuous fun s : ℝ => (t, s))
      simpa only [Function.comp_def, hκe t ht] using this
    have e1 : D t x' - D t x = ∫ s in x..x', (dens (fun v => f t (s, v)) - R t (Y t s)) := by
      rw [intervalIntegral.integral_sub i1 (c2.intervalIntegrable _ _), ← hy.space t ht x x',
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h.Yx t (hsub ht) s) (c2.intervalIntegrable _ _), hDe t ht, hDe t ht]
      ring
    rw [e1]
    refine (ofReal_abs_integral_le _ _ _).trans ?_
    rw [min_eq_left hxx, max_eq_right hxx]
    refine lintegral_mono fun s => ?_
    rw [hμe t ht]
    exact (dg_split hB hL.le (hlip t ht s)).trans (add_le_add (le_add_of_nonneg_right zero_le) le_rfl)
  have time : ∀ᵐ x : ℝ, ∀ t ∈ Icc 0 T', ENNReal.ofReal |D t x - D 0 x| ≤ ∫⁻ s in Icc 0 t, (μ s x + ENNReal.ofReal (L * B * |D s x|)) := by
    filter_upwards [hW₁, hy.time] with x hx hxt t ht
    have hts : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc le_rfl ht.2
    have i1 : IntervalIntegrable (fun s => massFlux (fun v => f s (x, v))) volume 0 t := by
      rw [intervalIntegrable_iff, uIoc_of_le ht.1]
      refine (Integrable.of_bound (μ := volume.restrict (Icc 0 t)) (mflux.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable W₁
        (ae_restrict_of_ae_restrict_of_subset hts hx)).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have c2 : ContinuousOn (fun s => R s (Y s x) * V s x) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      have a1 := (cRY.mul cV).comp (by fun_prop : Continuous fun s : ℝ => (s, x))
      refine a1.continuousOn.congr fun s hs => ?_
      change _ = R (κ s) (Y (κ s) x) * V (κ s) x
      rw [hκe s (hts hs)]
    have e2 : Y t x - Y 0 x = ∫ s in (0 : ℝ)..t, -(R s (Y s x) * V s x) := by
      have hi : IntervalIntegrable (fun s => -(R s (Y s x) * V s x)) volume 0 t := c2.neg.intervalIntegrable
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => Y s x) ht.1 ?_ (fun s hs => ?_) hi).symm
      · intro s hs
        exact ((h.Yt s (hsub (hts hs)) x).continuousWithinAt).mono (hts.trans hsub)
      · exact (h.Yt s (hsub (hts (Ioo_subset_Icc_self hs))) x).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le (ht.2.trans hT.2)))
    have e1 : D t x - D 0 x = -∫ s in (0 : ℝ)..t, (massFlux (fun v => f s (x, v)) - R s (Y s x) * V s x) := by
      rw [intervalIntegral.integral_sub i1 c2.intervalIntegrable, hDe t ht, hDe 0 h00]
      rw [intervalIntegral.integral_neg] at e2
      have := hxt t ht
      linarith
    rw [e1, abs_neg]
    refine (ofReal_abs_integral_le _ _ _).trans ?_
    rw [min_eq_left ht.1, max_eq_right ht.1]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [hμe s (hts hs)]
    have b1 : |R s (y₁ s x) * V s x - R s (Y s x) * V s x| ≤ L * B * |D s x| := by
      rw [← sub_mul, abs_mul]
      calc _ ≤ L * |D s x| * B := mul_le_mul (hlip s (hts hs) x) (h.V_box s (hsub (hts hs)) x) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have b2 := dg_split (a := massFlux (fun v => f s (x, v))) (B := 1) le_rfl (by positivity) b1
    rw [mul_one] at b2
    exact b2.trans (add_le_add (le_add_of_nonneg_left zero_le) le_rfl)
  have hI' : ∀ t ∈ Icc 0 T', ∫⁻ s in Icc c d, μ t s ≤ ENNReal.ofReal Q := fun t ht => by
    simp only [hμe t ht]; exact hI t ht
  have h0 : D 0 0 = 0 := by rw [hDe 0 h00, hy.base, h.Y00, sub_zero]
  intro t ht x hx
  have := dc_main (mul_pos hL hB0) hQ hT.1 hc hd hcd hμm hDc space time hI' h0 t ht x hx
  rwa [hDe t ht] at this

end GasFollowsEuler.DispCore

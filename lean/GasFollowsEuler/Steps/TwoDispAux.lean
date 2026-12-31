-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ScaledFlowAux1

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

public import GasFollowsEuler.Steps.ScaledFlowAuxSpace

public import GasFollowsEuler.Steps.ScaledFlowAuxCore

public import GasFollowsEuler.Steps.TwoStartAux

public import GasFollowsEuler.Steps.SpaceAux

import Mathlib.Tactic

@[expose] public section

/-!
# From the mass coordinate of the gas to the coordinate `x`, for all times

The bounds of ScaledFlowAuxSpace.lean for a reference that is given for all times `t ≥ a`, with constants that depend only on the box.
-/

namespace GasFollowsEuler.Disp

open MeasureTheory Set Filter BoltzmannRelaxation SFlow

open scoped ENNReal Topology

/-- A reference for the times `t ≥ a` with values in a box, and the points `X(t, y)` with `∂_y X = τ` and `∂_t X = u`. -/
structure DispRef (m B a : ℝ) (F : Ref) (X : ℝ → ℝ → ℝ) : Prop where
  cτ : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.τ) (t, y)
  cu : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.u) (t, y)
  cθ : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.θ) (t, y)
  bτ : ∀ t ≥ a, ∀ y, m ≤ F.τ t y ∧ F.τ t y ≤ B
  bu : ∀ t ≥ a, ∀ y, |F.u t y| ≤ B
  bθ : ∀ t ≥ a, ∀ y, m ≤ F.θ t y ∧ F.θ t y ≤ B
  Xy : ∀ t ≥ a, ∀ y, HasDerivAt (X t) (F.τ t y) y
  Xt : ∀ t ≥ a, ∀ y, HasDerivWithinAt (fun s => X s y) (F.u t y) (Ici a) t

namespace DispRef

variable {m B a : ℝ} {F : Ref} {X : ℝ → ℝ → ℝ}

theorem box (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) (y : ℝ) :
    (F.state t y).InBox (min m B⁻¹) (max B m⁻¹) := by
  obtain ⟨h1, h2⟩ := h.bτ t ht y
  obtain ⟨h3, h4⟩ := h.bθ t ht y
  exact ⟨(min_le_right _ _).trans (inv_anti₀ (hm.trans_le h1) h2), (inv_anti₀ hm h1).trans (le_max_right _ _),
    (h.bu t ht y).trans (le_max_left _ _), (min_le_left _ _).trans h3, h4.trans (le_max_left _ _)⟩

theorem slice (h : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) :
    Continuous (F.τ t) ∧ Continuous (F.u t) ∧ Continuous (F.θ t) := by
  have key : ∀ {k : ℝ → ℝ → ℝ}, (∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry k) (t, y)) → Continuous (k t) := fun {k} hk =>
    continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := fun y : ℝ => (t, y)) (g := Function.uncurry k) (x := y) (hk t ht y) (by fun_prop)
  exact ⟨key h.cτ, key h.cu, key h.cθ⟩

theorem stateMeas (h : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) {Y : ℝ → ℝ} (hY : Measurable Y) :
    StateMeas fun x => F.state t (Y x) := by
  obtain ⟨h1, h2, h3⟩ := h.slice ht
  exact ⟨(h1.measurable.comp hY).inv, h2.measurable.comp hY, h3.measurable.comp hY⟩

theorem X_continuous (h : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) : Continuous (X t) :=
  continuous_iff_continuousAt.2 fun y => (h.Xy t ht y).continuousAt

end DispRef

theorem box_pos {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : 0 < min m B⁻¹ := lt_min hm (inv_pos.2 (by linarith))

theorem box_one {m B : ℝ} (hB : 1 ≤ B) : 1 ≤ max B m⁻¹ := hB.trans (le_max_left _ _)

/-- The displacement at one time: the difference between two points. -/
theorem disp_space {m B a C p W e : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hYB : YoungBound (min m B⁻¹) (max B m⁻¹) C) (hp : 6 < p) (hW : 0 ≤ W) {F : Ref} {X : ℝ → ℝ → ℝ}
    (hF : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) {g : Phase → ℝ} {Y : ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgW : phaseNorm p g ≤ ENNReal.ofReal W) (hYm : Measurable Y)
    (hY : ∀ x x', Y x' - Y x = ∫ s in x..x', dens (fun v => g (s, v))) (he : 0 < e)
    (hent : relEnt g (fun z => (F.state t (Y z.1)).gas z.2) ≤ ENNReal.ofReal e) {c d : ℝ} (hcd : c ≤ d) :
    |(X t (Y d) - d) - (X t (Y c) - c)| ≤ B * (C * (e + Real.sqrt (e * (d - c)))) := by
  have hv := velConst_nonneg
  have hS := hF.stateMeas ht hYm
  have hdm : Measurable fun x : ℝ => dens (fun v => g (x, v)) := by
    have h : StronglyMeasurable (fun q : ℝ × Vec3 => g q) := hg.stronglyMeasurable
    exact h.integral_prod_right.measurable
  have h1 := sf_comp (a := c) (b := d) (M := B + W * velConst) hcd (by positivity)
    (G := fun s y => X t y - s) (Gs := fun _ _ => -1) (Gy := fun _ y => F.τ t y) (Y := Y)
    (k := fun x => dens (fun v => g (x, v)))
    (fun s _ y => (hF.Xy t ht y).sub_const s)
    (fun s _ y => ((hasDerivAt_id s).const_sub (X t y)).hasDerivWithinAt)
    (((hF.slice ht).1.comp continuous_snd).continuousOn)
    (fun s _ y => by
      obtain ⟨g1, g2⟩ := hF.bτ t ht y
      rw [abs_of_nonneg (hm.le.trans g1)]
      nlinarith [mul_nonneg hW hv])
    (fun s _ y => by rw [abs_neg, abs_one]; nlinarith [mul_nonneg hW hv])
    hdm.aestronglyMeasurable
    (by
      refine ae_restrict_of_ae ?_
      filter_upwards [slice_moments hp hW hg hgW] with x hx
      linarith [hx.2.2.1])
    (fun s _ => hY c s)
  have h2 : (∫⁻ s in Icc c d, ENNReal.ofReal |(-1 : ℝ) + F.τ t (Y s) * dens (fun v => g (s, v))|) ≤
      ENNReal.ofReal B * ∫⁻ s in Icc c d, ENNReal.ofReal |dens (fun v => g (s, v)) - (F.state t (Y s)).ρ| := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    obtain ⟨g1, g2⟩ := hF.bτ t ht (Y s)
    have g3 : 0 < F.τ t (Y s) := hm.trans_le g1
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g4 : (-1 : ℝ) + F.τ t (Y s) * dens (fun v => g (s, v)) =
        F.τ t (Y s) * (dens (fun v => g (s, v)) - (F.state t (Y s)).ρ) := by
      change _ = F.τ t (Y s) * (dens (fun v => g (s, v)) - (F.τ t (Y s))⁻¹)
      rw [mul_sub, mul_inv_cancel₀ g3.ne']
      ring
    rw [g4, abs_mul, abs_of_pos g3]
    exact mul_le_mul_of_nonneg_right g2 (abs_nonneg _)
  have h3 := dens_diff_integral (box_pos hm hB) (box_one hB) hYB hp hW hS (fun x => hF.box hm ht _) hg hg0 hgW he hent hcd
  have h4 := (h1.trans h2).trans (mul_le_mul_right h3 (ENNReal.ofReal B))
  rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4

/-- The displacement changes little in time, at some point of an interval. -/
theorem disp_time {m B a C p e : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hYB : YoungBound (min m B⁻¹) (max B m⁻¹) C) (hp : 6 < p) {F : Ref} {X : ℝ → ℝ → ℝ} (hF : DispRef m B a F X)
    (hFm : Measurable (Function.uncurry F.τ) ∧ Measurable (Function.uncurry F.u) ∧ Measurable (Function.uncurry F.θ))
    {T' x₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hf : IsSolution 1 p a (Icc a T') f f₀) (hy : IsMassCoord a x₀ (Icc a T') f y) (hym : Measurable (Function.uncurry y))
    (he : 0 < e) (hent : ∀ t ∈ Icc a T', relEnt (f t) (refGas F y t) ≤ ENNReal.ofReal e) {t : ℝ} (ht : t ∈ Icc a T')
    (c : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ x' ∈ Icc c (c + l), |X t (y t x') - X a (y a x')| ≤ B * C * (e + Real.sqrt (e * l)) * ((t - a) / l) := by
  have hm' := box_pos hm hB
  have hB' := box_one (m := m) hB
  have hv := velConst_nonneg
  have hIcc : ∀ s ∈ Icc a t, a ≤ s := fun s hs => hs.1
  have hIcc' : ∀ s ∈ Icc a t, s ∈ Icc a T' := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨W₀, hW₀⟩ := hf.bounded T' ⟨ht.1.trans ht.2, le_rfl⟩
  set W := max W₀ 0 with hW
  have hW0 : 0 ≤ W := le_max_right _ _
  have hfW : ∀ s ∈ Icc a t, phaseNorm p (f s) ≤ ENNReal.ofReal W := fun s hs =>
    (hW₀ s (hIcc' s hs)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfm : ∀ s, Measurable (f s) := fun s => hf.meas.comp measurable_prodMk_left
  have hym' : ∀ s, Measurable (y s) := fun s => hym.comp measurable_prodMk_left
  have hmf := measurable_massFlux hf.meas
  let D : ℝ → ℝ → ℝ≥0∞ := fun s x => ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f s (x, v) - (F.state s (y s x)).gas v|)
  have hyp : Measurable fun q : ℝ × ℝ => (q.1, y q.1 q.2) := measurable_fst.prodMk hym
  have hgasm : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).gas q.2 := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).ρ :=
      ((hFm.1.comp hyp).inv).comp measurable_fst
    have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).u :=
      (hFm.2.1.comp hyp).comp measurable_fst
    have h3 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).θ :=
      (hFm.2.2.comp hyp).comp measurable_fst
    have h5 : Measurable fun q : (ℝ × ℝ) × Vec3 => ‖q.2 - (F.state q.1.1 (y q.1.1 q.1.2)).u • e1‖ ^ 2 :=
      ((measurable_snd.sub (h2.smul_const e1)).norm).pow_const 2
    unfold State.gas maxwellian
    exact (h1.mul ((h3.const_mul (2 * Real.pi)).pow_const (-(3 : ℝ) / 2))).mul
      (Real.measurable_exp.comp (h5.neg.div (h3.const_mul 2)))
  have hDm : Measurable (Function.uncurry D) := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 =>
        ENNReal.ofReal (ang q.2 ^ 2 * |f q.1.1 (q.1.2, q.2) - (F.state q.1.1 (y q.1.1 q.1.2)).gas q.2|) := by
      refine Measurable.ennreal_ofReal ?_
      refine ((measurable_ang.comp measurable_snd).pow_const 2).mul (continuous_abs.measurable.comp ?_)
      exact (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))).sub hgasm
    exact h1.lintegral_prod_right'
  have hDs : ∀ s ∈ Icc a t, (∫⁻ x in Icc c (c + l), D s x) ≤ ENNReal.ofReal (C * (e + Real.sqrt (e * l))) := by
    intro s hs
    have h1 := hYB (fun x => F.state s (y s x)) (f s) (hF.stateMeas hs.1 (hym' s)) (fun x => hF.box hm hs.1 _) (hfm s)
      (hf.nonneg s (hIcc' s hs)) e he (hent s (hIcc' s hs)) c (c + l) (by linarith)
    rwa [add_sub_cancel_left] at h1
  have hbd : ∀ᵐ x : ℝ, ∀ᵐ s ∂(volume.restrict (Icc a t)), Integrable (fun v => f s (x, v)) ∧
      Integrable (fun v : Vec3 => v 0 * f s (x, v)) ∧ |massFlux (fun v => f s (x, v))| ≤ W * velConst := by
    have hset : MeasurableSet {q : ℝ × ℝ | Integrable (fun v => f q.1 (q.2, v)) ∧
        Integrable (fun v : Vec3 => v 0 * f q.1 (q.2, v)) ∧ |massFlux (fun v => f q.1 (q.2, v))| ≤ W * velConst} := by
      have a1 : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2)) :=
        (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))).stronglyMeasurable
      have a2 : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => q.2 0 * f q.1.1 (q.1.2, q.2)) :=
        ((by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0).mul a1.measurable).stronglyMeasurable
      exact (measurableSet_integrable a1).inter ((measurableSet_integrable a2).inter
        (measurableSet_le (continuous_abs.measurable.comp hmf) measurable_const))
    refine (Measure.ae_ae_comm (μ := volume.restrict (Icc a t)) (ν := (volume : Measure ℝ)) (p := fun s x =>
      Integrable (fun v => f s (x, v)) ∧ Integrable (fun v : Vec3 => v 0 * f s (x, v)) ∧
        |massFlux (fun v => f s (x, v))| ≤ W * velConst) hset).1 ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs => ?_
    filter_upwards [slice_moments hp hW0 (hfm s) (hfW s hs)] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  have hae : ∀ᵐ x : ℝ, ENNReal.ofReal |X t (y t x) - X a (y a x)| ≤ ENNReal.ofReal B * ∫⁻ s in Icc a t, D s x := by
    filter_upwards [hbd, hy.time] with x hx hxt
    have h1 := sf_comp (a := a) (b := t) (M := B + W * velConst) ht.1 (by positivity)
      (G := X) (Gs := F.u) (Gy := F.τ) (Y := fun s => y s x) (k := fun s => -massFlux (fun v => f s (x, v)))
      (fun s hs => hF.Xy s hs.1)
      (fun s hs y' => (hF.Xt s hs.1 y').mono hIcc)
      (fun q hq => (hF.cτ q.1 hq.1.1 q.2).continuousWithinAt)
      (fun s hs y' => by
        obtain ⟨g1, g2⟩ := hF.bτ s hs.1 y'
        rw [abs_of_nonneg (hm.le.trans g1)]
        nlinarith [mul_nonneg hW0 hv])
      (fun s hs y' => by
        have := hF.bu s hs.1 y'
        nlinarith [mul_nonneg hW0 hv])
      ((hmf.comp (measurable_id.prodMk measurable_const)).neg.aestronglyMeasurable)
      (by
        filter_upwards [hx] with s hs
        rw [abs_neg]
        linarith [hs.2.2])
      (fun s hs => by
        rw [hxt s (hIcc' s hs), intervalIntegral.integral_neg])
    refine h1.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hx, ae_restrict_mem measurableSet_Icc] with s hs hsI
    obtain ⟨g1, g2⟩ := hF.bτ s hsI.1 (y s x)
    have g3 : 0 < F.τ s (y s x) := hm.trans_le g1
    have g4 : F.u s (y s x) + F.τ s (y s x) * -massFlux (fun v => f s (x, v)) =
        -(F.τ s (y s x) * (massFlux (fun v => f s (x, v)) - (F.state s (y s x)).ρ * (F.state s (y s x)).u)) := by
      change _ = -(F.τ s (y s x) * (massFlux (fun v => f s (x, v)) - (F.τ s (y s x))⁻¹ * F.u s (y s x)))
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ g3.ne']
      ring
    rw [g4, abs_neg, abs_mul, abs_of_pos g3, ENNReal.ofReal_mul g3.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal g2)
      (moment_diff hm' hB' (hF.box hm hsI.1 _) hs.1 hs.2.1).2
  set N := C * (e + Real.sqrt (e * l)) with hN
  have hN0 : 0 ≤ N := by positivity
  have hta : 0 ≤ t - a := by linarith [ht.1]
  have hint : (∫⁻ x in Icc c (c + l), ENNReal.ofReal |X t (y t x) - X a (y a x)|) ≤ ENNReal.ofReal (B * N * (t - a)) := by
    calc _ ≤ ∫⁻ x in Icc c (c + l), ENNReal.ofReal B * ∫⁻ s in Icc a t, D s x := lintegral_mono_ae (ae_restrict_of_ae hae)
      _ = ENNReal.ofReal B * ∫⁻ x in Icc c (c + l), ∫⁻ s in Icc a t, D s x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal B * ∫⁻ s in Icc a t, ∫⁻ x in Icc c (c + l), D s x := by
          congr 1
          have hsw : Measurable (Function.uncurry fun x s => D s x) := hDm.comp measurable_swap
          exact lintegral_lintegral_swap (f := fun x s => D s x) hsw.aemeasurable
      _ ≤ ENNReal.ofReal B * ∫⁻ _s in Icc a t, ENNReal.ofReal N := by
          gcongr ENNReal.ofReal B * ?_
          exact setLIntegral_mono' measurableSet_Icc hDs
      _ = ENNReal.ofReal (B * N * (t - a)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
  have hcont : Measurable fun x => ENNReal.ofReal |X t (y t x) - X a (y a x)| := by
    refine Measurable.ennreal_ofReal (continuous_abs.measurable.comp ?_)
    exact ((hF.X_continuous ht.1).measurable.comp (hym' t)).sub ((hF.X_continuous le_rfl).measurable.comp (hym' a))
  obtain ⟨x', hx', hle⟩ := exists_le_setLAverage (μ := volume) (s := Icc c (c + l)) (by simp [hl]) (by simp)
    hcont.aemeasurable
  refine ⟨x', hx', ?_⟩
  rw [setLAverage_eq, Real.volume_Icc, add_sub_cancel_left] at hle
  have h1 : ENNReal.ofReal |X t (y t x') - X a (y a x')| ≤ ENNReal.ofReal (B * N * ((t - a) / l)) := by
    refine hle.trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine hint.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1.trans (le_of_eq (by rw [hN]; ring))

/-! ### Functions of the mass coordinate -/

/-! ### The points `X(t, y)` of a smooth reference -/

/-! ### The inverse function of `X(a, ·)` -/

namespace DispRef

variable {m B a : ℝ} {F : Ref} {X : ℝ → ℝ → ℝ}

theorem X_dist (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) (y y' : ℝ) :
    m * |y - y'| ≤ |X t y - X t y'| ∧ |X t y - X t y'| ≤ B * |y - y'| := by
  have key : ∀ c d : ℝ, c ≤ d → m * (d - c) ≤ X t d - X t c ∧ X t d - X t c ≤ B * (d - c) := by
    intro c d hcd
    have hd : Differentiable ℝ (X t) := fun y => (h.Xy t ht y).differentiableAt
    constructor
    · exact mul_sub_le_image_sub_of_le_deriv hd (fun y => by rw [(h.Xy t ht y).deriv]; exact (h.bτ t ht y).1) hcd
    · exact image_sub_le_mul_sub_of_deriv_le hd (fun y => by rw [(h.Xy t ht y).deriv]; exact (h.bτ t ht y).2) hcd
  rcases le_total y y' with hy | hy
  · obtain ⟨h1, h2⟩ := key y y' hy
    have h3 : 0 ≤ m * (y' - y) := mul_nonneg hm.le (by linarith)
    rw [abs_sub_comm y, abs_sub_comm (X t y), abs_of_nonneg (by linarith : 0 ≤ y' - y),
      abs_of_nonneg (by linarith : 0 ≤ X t y' - X t y)]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := key y' y hy
    have h3 : 0 ≤ m * (y - y') := mul_nonneg hm.le (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ y - y'), abs_of_nonneg (by linarith : 0 ≤ X t y - X t y')]
    exact ⟨h1, h2⟩

theorem X_mono (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) : StrictMono (X t) :=
  strictMono_of_deriv_pos fun y => by rw [(h.Xy t ht y).deriv]; exact hm.trans_le (h.bτ t ht y).1

theorem X_surjective (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) : Function.Surjective (X t) := by
  have hd : Differentiable ℝ (X t) := fun y => (h.Xy t ht y).differentiableAt
  have key : ∀ c d : ℝ, c ≤ d → m * (d - c) ≤ X t d - X t c := fun c d hcd =>
    mul_sub_le_image_sub_of_le_deriv hd (fun y => by rw [(h.Xy t ht y).deriv]; exact (h.bτ t ht y).1) hcd
  intro x
  have h1 : ∃ c, X t c ≤ x := ⟨-(|X t 0 - x| / m), by
    have h2 := key (-(|X t 0 - x| / m)) 0 (by have : 0 ≤ |X t 0 - x| / m := by positivity
                                              linarith)
    have h3 : m * (0 - -(|X t 0 - x| / m)) = |X t 0 - x| := by field_simp; ring
    rw [h3] at h2
    linarith [le_abs_self (X t 0 - x)]⟩
  have h1' : ∃ b, x ≤ X t b := ⟨|X t 0 - x| / m, by
    have h2 := key 0 (|X t 0 - x| / m) (by positivity)
    have h3 : m * (|X t 0 - x| / m - 0) = |X t 0 - x| := by field_simp; ring
    rw [h3] at h2
    linarith [neg_abs_le (X t 0 - x)]⟩
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd'⟩ := h1'
  exact mem_range_of_exists_le_of_exists_ge (h.X_continuous ht) ⟨c, hc⟩ ⟨d, hd'⟩

theorem exists_inverse (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) :
    ∃ Y : ℝ → ℝ, (∀ x, X t (Y x) = x) ∧ (∀ y, Y (X t y) = y) ∧ Continuous Y ∧ ∀ x, HasDerivAt Y (F.τ t (Y x))⁻¹ x := by
  choose Y hY using h.X_surjective hm ht
  have hinj : ∀ y, Y (X t y) = y := fun y => (h.X_mono hm ht).injective (hY _)
  have hlip : ∀ x x', |Y x - Y x'| ≤ m⁻¹ * |x - x'| := fun x x' => by
    have h1 := (h.X_dist hm ht (Y x) (Y x')).1
    rw [hY, hY] at h1
    rw [← div_eq_inv_mul, le_div_iff₀ hm]; linarith
  have hcont : Continuous Y := by
    have : LipschitzWith (Real.toNNReal m⁻¹) Y := LipschitzWith.of_dist_le_mul fun x x' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact hlip x x'
    exact this.continuous
  refine ⟨Y, hY, hinj, hcont, fun x => ?_⟩
  exact HasDerivAt.of_local_left_inverse hcont.continuousAt (h.Xy t ht (Y x))
    (hm.trans_le (h.bτ t ht _).1).ne' (Eventually.of_forall hY)

end DispRef

/-- The entropy relative to a flow at the first time bounds the displacement. -/
theorem disp_start {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (a p W e x₀ : ℝ) (F : Ref) (X : ℝ → ℝ → ℝ) (S : ℝ → State) (g : Phase → ℝ) (Y : ℝ → ℝ),
      DispRef m B a F X → 6 < p → 0 ≤ W → X a 0 = x₀ → 0 < e → (∀ y, F.state a y = S (X a y)) → Measurable g →
      (∀ z, 0 ≤ g z) → phaseNorm p g ≤ ENNReal.ofReal W → Y x₀ = 0 →
      (∀ x x', Y x' - Y x = ∫ s in x..x', dens (fun v => g (s, v))) →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e → ∀ x, |X a (Y x) - x| ≤ C * (e + Real.sqrt (e * |x - x₀|)) := by
  obtain ⟨Cy, hCy, hYB⟩ : ∃ C ≥ (1 : ℝ), YoungBound (min m B⁻¹) (max B m⁻¹) C := young_interval (box_pos hm hB) (box_one hB)
  refine ⟨B * Cy, one_le_mul_of_one_le_of_one_le hB hCy, ?_⟩
  intro a p W e x₀ F X S g Y hF hp hW hX he hS hg hg0 hgW hY0 hY hent x
  obtain ⟨Yi, hYi1, hYi2, hYic, hYid⟩ := hF.exists_inverse hm le_rfl
  have hSe : ∀ x, S x = F.state a (Yi x) := fun x => by rw [hS, hYi1]
  have hSm : StateMeas S := by
    have h1 := hF.stateMeas le_rfl hYic.measurable
    simpa only [← hSe] using h1
  have hSb : ∀ x, (S x).InBox (min m B⁻¹) (max B m⁻¹) := fun x => by rw [hSe]; exact hF.box hm le_rfl _
  have hYi0 : Yi x₀ = 0 := by rw [← hX]; exact hYi2 0
  have hτi : Continuous fun x => (F.τ a (Yi x))⁻¹ :=
    ((hF.slice le_rfl).1.comp hYic).inv₀ fun x => (hm.trans_le (hF.bτ a le_rfl _).1).ne'
  have h1 : Yi x - Yi x₀ = ∫ s in x₀..x, (F.τ a (Yi s))⁻¹ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hYid s) (hτi.intervalIntegrable _ _)).symm
  have h2 := hY x₀ x
  rw [hY0, sub_zero] at h2
  rw [hYi0, sub_zero] at h1
  have h3 : Y x - Yi x = ∫ s in x₀..x, (dens (fun v => g (s, v)) - (S s).ρ) := by
    rw [h1, h2, ← intervalIntegral.integral_sub (dens_intervalIntegrable hp hW hg hgW _ _) (hτi.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hSe s]
    rfl
  have h4 := (ofReal_abs_integral_le (fun s => dens (fun v => g (s, v)) - (S s).ρ) x₀ x).trans
    (dens_diff_integral (box_pos hm hB) (box_one hB) hYB hp hW hSm hSb hg hg0 hgW he hent min_le_max)
  rw [← h3, max_sub_min_eq_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 := (hF.X_dist hm le_rfl (Y x) (Yi x)).2
  rw [hYi1] at h5
  calc _ ≤ _ := h5
    _ ≤ B * (Cy * (e + Real.sqrt (e * |x - x₀|))) := mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = _ := by ring

/-! ### The integral of the square of a distance -/

end GasFollowsEuler.Disp

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalanceAuxB

public import GasFollowsEuler.Steps.CorrBounds

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: joint measurability
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The projection of the time to the interval. -/
noncomputable def pj (t₀ T q : ℝ) : ℝ := max t₀ (min T q)

lemma pj_mem (hT : t₀ ≤ T) (q : ℝ) : pj t₀ T q ∈ Icc t₀ T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

lemma pj_eq {q : ℝ} (hq : q ∈ Icc t₀ T) : pj t₀ T q = q := by
  unfold pj; rw [min_eq_right hq.2, max_eq_right hq.1]

lemma pj_cont : Continuous (pj t₀ T) := by unfold pj; fun_prop

lemma y_cont (h : Ctx c p W t₀ T x₀ F A r f f₀ y) : Continuous fun q : ℝ × ℝ => y (pj t₀ T q.1) q.2 :=
  h.coord.cont.comp_continuous (f := fun q : ℝ × ℝ => (pj t₀ T q.1, q.2))
    ((pj_cont.comp continuous_fst).prodMk continuous_snd) fun _ => ⟨pj_mem h.hT _, mem_univ _⟩

lemma gl_cont (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ t ∈ Icc t₀ T, ∀ y', ContinuousAt (Function.uncurry φ) (t, y')) :
    Continuous fun q : ℝ × ℝ => φ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (pj t₀ T q.1, y (pj t₀ T q.1) q.2)) (g := Function.uncurry φ)
    (hφ _ (pj_mem h.hT _) _) ((pj_cont.comp continuous_fst).prodMk (y_cont h)).continuousAt

/-- The partial derivatives of a function of the class `C²` are continuous. -/
lemma slope_cont {k : ℝ → ℝ → ℝ} {q₀ : ℝ × ℝ} (hk : ContDiffAt ℝ 2 (Function.uncurry k) q₀) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (k q.1) q.2) q₀ ∧
      ContinuousAt (fun q : ℝ × ℝ => deriv (fun s => k s q.2) q.1) q₀ := by
  have h1 : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ (Function.uncurry k) q := by
    filter_upwards [hk.eventually (by simp)] with q hq
    exact hq.differentiableAt (by norm_num)
  have h2 : ContinuousAt (fderiv ℝ (Function.uncurry k)) q₀ := hk.continuousAt_fderiv (by norm_num)
  constructor
  · have h3 : ContinuousAt (fun q => fderiv ℝ (Function.uncurry k) q (0, 1)) q₀ := h2.clm_apply continuousAt_const
    refine h3.congr ?_
    filter_upwards [h1] with q hq
    have h4 : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hq.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (q.1, s)) q.2 h4).deriv.symm
  · have h3 : ContinuousAt (fun q => fderiv ℝ (Function.uncurry k) q (1, 0)) q₀ := h2.clm_apply continuousAt_const
    refine h3.congr ?_
    filter_upwards [h1] with q hq
    have h4 : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hq.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, q.2)) q.1 h4).deriv.symm

lemma pres_cont (hF : IsRef c t₀ T F A r) (hc : c.Good) {t : ℝ} (ht : t ∈ Icc t₀ T) (y' : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry F.pres) (t, y') :=
  (hF.smooth_θ t ht y').div (hF.smooth_τ t ht y') (hc.m_pos.trans_le (hF.box_τ t ht y').1).ne'

lemma τ_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => F.τ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  (gl_cont h fun t ht y' => (h.ref.smooth_τ t ht y').continuousAt).measurable

lemma u_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => F.u (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  (gl_cont h fun t ht y' => (h.ref.smooth_u t ht y').continuousAt).measurable

lemma θ_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => F.θ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  (gl_cont h fun t ht y' => (h.ref.smooth_θ t ht y').continuousAt).measurable

lemma a_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => F.a (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  (gl_cont h (φ := F.a) fun t ht y' => (slope_cont (h.ref.smooth_u t ht y')).1).measurable

lemma b_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => F.b (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  (gl_cont h (φ := F.b) fun t ht y' => (slope_cont (h.ref.smooth_θ t ht y')).1).measurable

lemma r₀_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => F.r₀ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  (gl_cont h (φ := F.r₀) fun t ht y' =>
    (slope_cont (h.ref.smooth_u t ht y')).2.add (slope_cont (pres_cont h.ref h.good ht y')).1).measurable

lemma ent_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => F.ent (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  (Real.measurable_log.comp (τ_gl h)).add ((Real.measurable_log.comp (θ_gl h)).const_mul (3 / 2))

lemma A_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => A (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  h.ref.A_meas.comp ((pj_cont.comp continuous_fst).prodMk (y_cont h)).measurable

lemma r_gl (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => r (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) :=
  h.ref.r_meas.comp ((pj_cont.comp continuous_fst).prodMk (y_cont h)).measurable

/-! ### Moments of the solution -/

lemma f_joint (hf : Measurable (Function.uncurry f)) : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) := by
  have hg : Measurable (fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))) := by fun_prop
  exact hf.comp hg

lemma int_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {g : (ℝ × ℝ) × Vec3 → E} (hg : Measurable g) :
    Measurable fun q : ℝ × ℝ => ∫ v, g (q, v) :=
  hg.stronglyMeasurable.integral_prod_right'.measurable

lemma snd0 : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0 := by fun_prop

lemma flux_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => massFlux fun v => f q.1 (q.2, v) :=
  int_joint (snd0.mul (f_joint hf))

lemma meanV_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => meanV fun v => f q.1 (q.2, v) :=
  (dens_meas hf).inv.smul (int_joint ((f_joint hf).smul measurable_snd))

lemma tempV_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => tempV fun v => f q.1 (q.2, v) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => ‖q.2 - meanV fun v => f q.1.1 (q.1.2, v)‖ ^ 2 :=
    ((measurable_snd.sub ((meanV_joint hf).comp measurable_fst)).norm).pow_const 2
  exact ((dens_meas hf).const_mul 3).inv.mul (int_joint (h1.mul (f_joint hf)))

lemma velU_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => velU fun v => f q.1 (q.2, v) :=
  (flux_joint hf).div (dens_meas hf)

lemma stress_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => stress fun v => f q.1 (q.2, v) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.2 0 - velU fun v => f q.1.1 (q.1.2, v)) ^ 2 :=
    (snd0.sub ((velU_joint hf).comp measurable_fst)).pow_const 2
  exact (int_joint (h1.mul (f_joint hf))).sub ((dens_meas hf).mul (tempV_joint hf))

lemma entFlux_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => entFlux fun v => f q.1 (q.2, v) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.2 0 - velU fun v => f q.1.1 (q.1.2, v)) :=
    snd0.sub ((velU_joint hf).comp measurable_fst)
  exact int_joint (h1.mul ((f_joint hf).mul (Real.measurable_log.comp (f_joint hf))))

lemma gasEnt_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => gasEnt fun v => f q.1 (q.2, v) :=
  (Real.measurable_log.comp (dens_meas hf)).neg.add ((Real.measurable_log.comp (tempV_joint hf)).const_mul (3 / 2))

lemma maxw_joint {α : Type*} [MeasurableSpace α] {ρ θ : α → ℝ} {U v : α → Vec3} (hρ : Measurable ρ)
    (hU : Measurable U) (hθ : Measurable θ) (hv : Measurable v) :
    Measurable fun a => maxwellian (ρ a) (U a) (θ a) (v a) := by
  unfold maxwellian
  have h1 : Measurable fun a => ‖v a - U a‖ ^ 2 := ((hv.sub hU).norm).pow_const 2
  exact (hρ.mul (((measurable_const.mul hθ)).pow_const _)).mul
    (Real.measurable_exp.comp (h1.neg.div (measurable_const.mul hθ)))

lemma relLoc_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => ∫ v, relDensity (f q.1 (q.2, v)) (locMax (fun v => f q.1 (q.2, v)) v) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => locMax (fun v => f q.1.1 (q.1.2, v)) q.2 :=
    maxw_joint ((dens_meas hf).comp measurable_fst) ((meanV_joint hf).comp measurable_fst)
      ((tempV_joint hf).comp measurable_fst) measurable_snd
  exact int_joint (relDensity_meas (f_joint hf) h1)

lemma pressureFn_meas {α : Type*} [MeasurableSpace α] {τ s : α → ℝ} (hτ : Measurable τ) (hs : Measurable s) :
    Measurable fun a => pressureFn (τ a) (s a) :=
  (hτ.pow_const _).mul (Real.measurable_exp.comp ((hs.const_mul 2).div_const 3))

lemma macroP_joint (hf : Measurable (Function.uncurry f)) {τ s : ℝ × ℝ → ℝ} (hτ : Measurable τ) (hs : Measurable s) :
    Measurable fun q : ℝ × ℝ => macroP (τ q) (s q) fun v => f q.1 (q.2, v) := by
  have hd := dens_meas hf
  have hP := pressureFn_meas hτ hs
  have hR : Measurable fun q : ℝ × ℝ => relPressure (dens fun v => f q.1 (q.2, v))⁻¹ (gasEnt fun v => f q.1 (q.2, v))
      (τ q) (s q) := by
    unfold relPressure
    exact (((pressureFn_meas hd.inv (gasEnt_joint hf)).sub hP).add
      (((hP.div hτ).const_mul (5 / 3)).mul (hd.inv.sub hτ))).sub ((hP.const_mul (2 / 3)).mul ((gasEnt_joint hf).sub hs))
  unfold macroP
  exact Measurable.ite (measurableSet_eq_fun hd measurable_const) ((hP.div hτ).const_mul _)
    ((hd.mul hR).add ((hP.const_mul _).mul (relLoc_joint hf)))

/-- The macroscopic part of the balance is measurable in `(t, x)`. -/
lemma balance_joint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => balance F (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) fun v => f q.1 (q.2, v) := by
  have hf := h.sol.meas
  have hd := dens_meas hf
  unfold balance
  exact ((((a_gl h).mul (macroP_joint hf (τ_gl h) (ent_gl h))).neg.sub ((hd.mul (a_gl h)).mul (stress_joint hf))).add
    ((hd.mul (b_gl h)).mul (entFlux_joint hf))).sub (((flux_joint hf).sub (hd.mul (u_gl h))).mul (r₀_gl h))

lemma gas_joint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => F.gas (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2 :=
  gas_param_meas ((τ_gl h).comp measurable_fst).inv ((u_gl h).comp measurable_fst) ((θ_gl h).comp measurable_fst)
    measurable_snd

lemma velEnt_joint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    Measurable fun q : ℝ × ℝ => velEnt (fun v => f q.1 (q.2, v)) (F.gas (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)) :=
  int_joint (relDensity_meas (f_joint h.sol.meas) (gas_joint h))

/-! ### The correction -/

lemma cutAt_meas {α : Type*} [MeasurableSpace α] {χ : Vec3 → ℝ} (hχ : Continuous χ) {R : α → ℝ} {w : α → Vec3}
    (hR : Measurable R) (hw : Measurable w) : Measurable fun a => cutAt (R a) χ (w a) := by
  unfold cutAt
  exact (Real.smoothTransition.continuous.measurable.comp (measurable_const.sub (hw.norm.div hR))).mul
    (hχ.measurable.comp hw)

lemma corrector_meas {α : Type*} [MeasurableSpace α] {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    {R a b θ u : α → ℝ} {v : α → Vec3} (hR : Measurable R) (ha : Measurable a) (hb : Measurable b) (hθ : Measurable θ)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun s => corrector χ₁ χ₄ (R s) (a s) (b s) (θ s) (u s) (v s) := by
  have hs : Measurable fun s => Real.sqrt (θ s) := Real.continuous_sqrt.measurable.comp hθ
  have hw : Measurable fun s => (Real.sqrt (θ s))⁻¹ • (v s - u s • e1) := hs.inv.smul (hv.sub (hu.smul_const e1))
  unfold corrector
  exact ((hs.mul ha).mul (cutAt_meas h₁ hR hw)).neg.sub (hb.mul (cutAt_meas h₄ hR hw))

lemma cutRadius_meas (β t₀ : ℝ) : Measurable (cutRadius β t₀) := by unfold cutRadius; fun_prop

lemma corr_joint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄) (β : ℝ) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => corr F χ₁ χ₄ β t₀ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2 :=
  corrector_meas h₁ h₄ ((cutRadius_meas β t₀).comp (pj_cont.measurable.comp (measurable_fst.comp measurable_fst)))
    ((a_gl h).comp measurable_fst) ((b_gl h).comp measurable_fst) ((θ_gl h).comp measurable_fst)
    ((u_gl h).comp measurable_fst) measurable_snd

lemma logMean_meas {α : Type*} [MeasurableSpace α] {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun s => logMean (a s) (b s) := by
  unfold logMean
  exact Measurable.ite (measurableSet_eq_fun ha hb) ha (Measurable.ite
    ((measurableSet_le ha measurable_const).union (measurableSet_le hb measurable_const)) measurable_const
    ((hb.sub ha).div ((Real.measurable_log.comp hb).sub (Real.measurable_log.comp ha))))

lemma sqTerm_meas {α : Type*} [MeasurableSpace α] {a b d : α → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hd : Measurable d) : Measurable fun s => sqTerm (a s) (b s) (d s) := by
  have hL := logMean_meas ha hb
  unfold sqTerm
  exact Measurable.ite ((measurableSet_eq_fun ha measurable_const).inter (measurableSet_eq_fun hb measurable_const))
    measurable_const (Measurable.ite
      ((measurableSet_le ha measurable_const).union (measurableSet_le hb measurable_const)) measurable_const
      (ENNReal.measurable_ofReal.comp ((((hb.sub ha).sub (hL.mul hd)).pow_const 2).div hL)))

/-- The entropy production with the completed square is measurable in `(t, x)`. -/
lemma entProdCorr_joint (hf : Measurable (Function.uncurry f)) {θ : ℝ × ℝ → ℝ} (hθ : Measurable θ)
    {φ : ℝ × ℝ → Vec3 → ℝ} (hφ : Measurable fun q : (ℝ × ℝ) × Vec3 => φ q.1 q.2) :
    Measurable fun q : ℝ × ℝ => entProdCorr (θ q) (φ q) fun v => f q.1 (q.2, v) := by
  unfold entProdCorr
  have hz : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1) := measurable_fst.fst.fst
  have hv : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.2) := measurable_fst.fst.snd
  have hw : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.2) := measurable_fst.snd
  have hσ : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.2.1) :=
    continuous_subtypeVal.measurable.comp measurable_snd
  have hv' := vPost_meas hv hw hσ
  have hw' := wPost_meas hv hw hσ
  have hj := f_joint hf
  have h_inner : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1.2 - q.1.2‖ *
        sqTerm (f q.1.1.1.1 (q.1.1.1.2, q.1.1.2) * f q.1.1.1.1 (q.1.1.1.2, q.1.2))
          (f q.1.1.1.1 (q.1.1.1.2, vPost q.1.1.2 q.1.2 q.2.1) * f q.1.1.1.1 (q.1.1.1.2, wPost q.1.1.2 q.1.2 q.2.1))
          (collDiff (φ q.1.1.1) q.1.1.2 q.1.2 q.2.1 / θ q.1.1.1)) := by
    refine (ENNReal.measurable_ofReal.comp (hv.sub hw).norm).mul (sqTerm_meas
      ((hj.comp (hz.prodMk hv)).mul (hj.comp (hz.prodMk hw)))
      ((hj.comp (hz.prodMk hv')).mul (hj.comp (hz.prodMk hw'))) ?_)
    unfold collDiff
    exact ((((hφ.comp (hz.prodMk hv')).add (hφ.comp (hz.prodMk hw'))).sub (hφ.comp (hz.prodMk hv))).sub
      (hφ.comp (hz.prodMk hw))).div (hθ.comp hz)
  exact measurable_const.mul h_inner.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

/-! ### A correction that is measurable everywhere, and its derivatives -/

/-- The set where the reference is smooth. -/
def smoothSet (F : Ref) : Set (ℝ × ℝ) :=
  {q | ContDiffAt ℝ 2 (Function.uncurry F.u) q ∧ ContDiffAt ℝ 2 (Function.uncurry F.θ) q}

lemma smoothSet_open (F : Ref) : IsOpen (smoothSet F) := by
  refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
  filter_upwards [hq.1.eventually (by simp), hq.2.eventually (by simp)] with q' h1 h2
  exact ⟨h1, h2⟩

lemma mem_smoothSet (hF : IsRef c t₀ T F A r) {t : ℝ} (ht : t ∈ Icc t₀ T) (y' : ℝ) : (t, y') ∈ smoothSet F :=
  ⟨hF.smooth_u t ht y', hF.smooth_θ t ht y'⟩

open Classical in
/-- A function on the smooth set, continued by zero. -/
noncomputable def ext0 (F : Ref) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := (smoothSet F).piecewise φ fun _ => 0

lemma ext0_meas {φ : ℝ × ℝ → ℝ} (hφ : ∀ q ∈ smoothSet F, ContinuousAt φ q) : Measurable (ext0 F φ) := by
  classical
  unfold ext0
  exact ContinuousOn.measurable_piecewise (fun q hq => (hφ q hq).continuousWithinAt) continuousOn_const
    (smoothSet_open F).measurableSet

lemma ext0_eq {φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ smoothSet F) : ext0 F φ q = φ q := by
  classical
  unfold ext0; exact Set.piecewise_eq_of_mem _ _ _ hq

/-- The correction, changed outside of the smooth set. -/
noncomputable def corrG (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ t y' : ℝ) (v : Vec3) : ℝ :=
  corrector χ₁ χ₄ (cutRadius β t₀ t) (ext0 F (fun q => F.a q.1 q.2) (t, y')) (ext0 F (fun q => F.b q.1 q.2) (t, y'))
    (ext0 F (fun q => F.θ q.1 q.2) (t, y')) (ext0 F (fun q => F.u q.1 q.2) (t, y')) v

lemma corrG_meas {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄) (β t₀ : ℝ) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => corrG F χ₁ χ₄ β t₀ q.1.1 q.1.2 q.2 := by
  refine corrector_meas h₁ h₄ ((cutRadius_meas β t₀).comp measurable_fst.fst)
    ((ext0_meas fun q hq => ?_).comp measurable_fst) ((ext0_meas fun q hq => ?_).comp measurable_fst)
    ((ext0_meas fun q hq => ?_).comp measurable_fst) ((ext0_meas fun q hq => ?_).comp measurable_fst) measurable_snd
  · exact (slope_cont hq.1).1
  · exact (slope_cont hq.2).1
  · exact hq.2.continuousAt
  · exact hq.1.continuousAt

lemma corrG_eq {χ₁ χ₄ : Vec3 → ℝ} {β t₀ : ℝ} {q : ℝ × ℝ} (hq : q ∈ smoothSet F) (v : Vec3) :
    corrG F χ₁ χ₄ β t₀ q.1 q.2 v = corr F χ₁ χ₄ β t₀ q.1 q.2 v := by
  unfold corrG corr
  rw [ext0_eq hq, ext0_eq hq, ext0_eq hq, ext0_eq hq]

lemma corrG_ev {χ₁ χ₄ : Vec3 → ℝ} {β t₀ : ℝ} {q : ℝ × ℝ} (hq : q ∈ smoothSet F) (v : Vec3) :
    (fun q : ℝ × ℝ => corrG F χ₁ χ₄ β t₀ q.1 q.2 v) =ᶠ[𝓝 q] fun q => corr F χ₁ χ₄ β t₀ q.1 q.2 v := by
  filter_upwards [(smoothSet_open F).mem_nhds hq] with q' hq'
  exact corrG_eq hq' v

lemma corrG_deriv {χ₁ χ₄ : Vec3 → ℝ} {β t₀ t y' : ℝ} (hq : (t, y') ∈ smoothSet F) (v : Vec3) :
    deriv (fun s => corrG F χ₁ χ₄ β t₀ s y' v) t = deriv (fun s => corr F χ₁ χ₄ β t₀ s y' v) t ∧
      deriv (fun y'' => corrG F χ₁ χ₄ β t₀ t y'' v) y' = deriv (fun y'' => corr F χ₁ χ₄ β t₀ t y'' v) y' := by
  have h1 := corrG_ev (χ₁ := χ₁) (χ₄ := χ₄) (β := β) (t₀ := t₀) hq v
  constructor
  · have h2 : Tendsto (fun s : ℝ => (s, y')) (𝓝 t) (𝓝 (t, y')) :=
      (by fun_prop : Continuous fun s : ℝ => (s, y')).tendsto t
    exact Filter.EventuallyEq.deriv_eq (h2.eventually h1)
  · have h2 : Tendsto (fun s : ℝ => (t, s)) (𝓝 y') (𝓝 (t, y')) :=
      (by fun_prop : Continuous fun s : ℝ => (t, s)).tendsto y'
    exact Filter.EventuallyEq.deriv_eq (h2.eventually h1)

/-- A derivative that exists on a measurable set is measurable there. -/
lemma deriv_param_meas {α : Type*} [MeasurableSpace α] {k : ℝ × α → ℝ} (hk : Measurable k) {s : α → ℝ}
    (hs : Measurable s) (hd : ∀ a, DifferentiableAt ℝ (fun q => k (q, a)) (s a)) :
    Measurable fun a => deriv (fun q => k (q, a)) (s a) := by
  have hlim : ∀ a, Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1))⁻¹ • (k (s a + 1 / ((n : ℝ) + 1), a) - k (s a, a)))) atTop
      (𝓝 (deriv (fun q => k (q, a)) (s a))) := by
    intro a
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hd a).hasDerivAt)
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne'
    exact h1.comp h2
  refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr hlim)
  have h1 : Measurable fun a => k (s a + 1 / ((n : ℝ) + 1), a) := hk.comp ((hs.add_const _).prodMk measurable_id)
  have h2 : Measurable fun a => k (s a, a) := hk.comp (hs.prodMk measurable_id)
  have h3 : Measurable fun a => (1 / ((n : ℝ) + 1))⁻¹ * (k (s a + 1 / ((n : ℝ) + 1), a) - k (s a, a)) :=
    measurable_const.mul (h1.sub h2)
  exact h3

lemma corrG_dt_meas {α : Type*} [MeasurableSpace α] {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    {β t₀ : ℝ} {s₁ s₂ : α → ℝ} {v : α → Vec3} (hs₁ : Measurable s₁) (hs₂ : Measurable s₂) (hv : Measurable v)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => corrG F χ₁ χ₄ β t₀ s (s₂ a) (v a)) (s₁ a)) :
    Measurable fun a => deriv (fun s => corrG F χ₁ χ₄ β t₀ s (s₂ a) (v a)) (s₁ a) := by
  have hm : Measurable fun b : ℝ × α => ((b.1, s₂ b.2), v b.2) :=
    (measurable_fst.prodMk (hs₂.comp measurable_snd)).prodMk (hv.comp measurable_snd)
  exact deriv_param_meas (k := fun b : ℝ × α => corrG F χ₁ χ₄ β t₀ b.1 (s₂ b.2) (v b.2))
    ((corrG_meas (F := F) h₁ h₄ β t₀).comp hm) hs₁ hd

lemma corrG_dy_meas {α : Type*} [MeasurableSpace α] {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    {β t₀ : ℝ} {s₁ s₂ : α → ℝ} {v : α → Vec3} (hs₁ : Measurable s₁) (hs₂ : Measurable s₂) (hv : Measurable v)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => corrG F χ₁ χ₄ β t₀ (s₁ a) s (v a)) (s₂ a)) :
    Measurable fun a => deriv (fun s => corrG F χ₁ χ₄ β t₀ (s₁ a) s (v a)) (s₂ a) := by
  have hm : Measurable fun b : ℝ × α => ((s₁ b.2, b.1), v b.2) :=
    ((hs₁.comp measurable_snd).prodMk measurable_fst).prodMk (hv.comp measurable_snd)
  exact deriv_param_meas (k := fun b : ℝ × α => corrG F χ₁ χ₄ β t₀ (s₁ b.2) b.1 (v b.2))
    ((corrG_meas (F := F) h₁ h₄ β t₀).comp hm) hs₂ hd

/-- The derivative of the correction along the flow of the gas is measurable. -/
lemma corrDeriv_joint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    {β : ℝ} (hd : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3,
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => corr F χ₁ χ₄ β t₀ q.1 q.2 v) (t, y')) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => corrDeriv F χ₁ χ₄ β t₀ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2)
      (fun v => v 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) q.2 := by
  have hs1 : Measurable fun q : (ℝ × ℝ) × Vec3 => pj t₀ T q.1.1 := pj_cont.measurable.comp measurable_fst.fst
  have hs2 : Measurable fun q : (ℝ × ℝ) × Vec3 => y (pj t₀ T q.1.1) q.1.2 := (y_cont h).measurable.comp measurable_fst
  have hcd : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => corrG F χ₁ χ₄ β t₀ q.1 q.2 v) (t, y') := fun t ht y' v =>
    ((hd t ht y' v).congr_of_eventuallyEq (corrG_ev (mem_smoothSet h.ref ht y') v)).differentiableAt (by norm_num)
  have m1 := corrG_dt_meas (F := F) h₁ h₄ (β := β) (t₀ := t₀) hs1 hs2 measurable_snd fun q =>
    DifferentiableAt.comp (f := fun s : ℝ => (s, y (pj t₀ T q.1.1) q.1.2)) (pj t₀ T q.1.1)
      (hcd _ (pj_mem h.hT q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2) (by fun_prop)
  have m2 := corrG_dy_meas (F := F) h₁ h₄ (β := β) (t₀ := t₀) hs1 hs2 measurable_snd fun q =>
    DifferentiableAt.comp (f := fun s : ℝ => (pj t₀ T q.1.1, s)) (y (pj t₀ T q.1.1) q.1.2)
      (hcd _ (pj_mem h.hT q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2) (by fun_prop)
  have m3 : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0 * dens (fun v => f q.1.1 (q.1.2, v)) -
      massFlux fun v => f q.1.1 (q.1.2, v) :=
    (snd0.mul ((dens_meas h.sol.meas).comp measurable_fst)).sub ((flux_joint h.sol.meas).comp measurable_fst)
  have m4 := m1.add (m3.mul m2)
  have he : (fun q : (ℝ × ℝ) × Vec3 => corrDeriv F χ₁ χ₄ β t₀ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2)
      (fun v => v 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) q.2) =
      fun q : (ℝ × ℝ) × Vec3 => deriv (fun s => corrG F χ₁ χ₄ β t₀ s (y (pj t₀ T q.1.1) q.1.2) q.2) (pj t₀ T q.1.1) +
        (q.2 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) *
          deriv (fun s => corrG F χ₁ χ₄ β t₀ (pj t₀ T q.1.1) s q.2) (y (pj t₀ T q.1.1) q.1.2) := by
    funext q
    have hq := mem_smoothSet h.ref (pj_mem h.hT q.1.1) (y (pj t₀ T q.1.1) q.1.2)
    have hq2 := corrG_deriv (χ₁ := χ₁) (χ₄ := χ₄) (β := β) (t₀ := t₀) hq q.2
    unfold corrDeriv
    rw [hq2.1, hq2.2]
  rw [he]
  exact m4

lemma Q_joint (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => Q (fun w => f q.1.1 (q.1.2, w)) q.2 := by
  have hj := f_joint hf
  have hz : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1) := measurable_fst.fst.fst
  have hv : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.2) := measurable_fst.fst.snd
  have hw : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.2) := measurable_fst.snd
  have hσ : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.2.1) :=
    continuous_subtypeVal.measurable.comp measurable_snd
  have h1 : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2 - q.1.2‖ *
      (f q.1.1.1.1 (q.1.1.1.2, vPost q.1.1.2 q.1.2 q.2.1) * f q.1.1.1.1 (q.1.1.1.2, wPost q.1.1.2 q.1.2 q.2.1))) :=
    (hv.sub hw).norm.mul ((hj.comp (hz.prodMk (vPost_meas hv hw hσ))).mul (hj.comp (hz.prodMk (wPost_meas hv hw hσ))))
  have h2 : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 => ‖q.1.2 - q.2‖ * f q.1.1.1 (q.1.1.2, q.2)) :=
    (measurable_fst.snd.sub measurable_snd).norm.mul (hj.comp (measurable_fst.fst.prodMk measurable_snd))
  unfold Q Qplus nu
  exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable.sub
    (hj.mul h2.stronglyMeasurable.integral_prod_right'.measurable)

end EntAux

end GasFollowsEuler

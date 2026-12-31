-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCrudeAuxB

public import Mathlib.MeasureTheory.Function.JacobianOneDim

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: integrals over space
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The hypotheses on the solution, the reference and the mass coordinate. -/
structure Ctx (c : RefConst) (p W t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ) : Prop where
  good : c.Good
  hp : 6 < p
  hW : 1 ≤ W
  ht₀ : 1 ≤ t₀
  hT : t₀ ≤ T
  ref : IsRef c t₀ T F A r
  sol : IsSolution 1 p t₀ (Icc t₀ T) f f₀
  norm : ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W
  coord : IsMassCoord t₀ x₀ (Icc t₀ T) f y

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

lemma state_inBox (hF : IsRef c t₀ T F A r) (hc : c.Good) {t : ℝ} (ht : t ∈ Icc t₀ T) (y' : ℝ) :
    (F.state t y').InBox (min c.m c.B⁻¹) (max c.B c.m⁻¹) := by
  have hτ := hF.box_τ t ht y'
  have hτ0 : 0 < F.τ t y' := hc.m_pos.trans_le hτ.1
  have hB : 0 < c.B := by linarith [hc.one_le_B]
  refine ⟨(min_le_right _ _).trans ?_, ?_, (hF.box_u t ht y').trans (le_max_left _ _),
    (min_le_left _ _).trans (hF.box_θ t ht y').1, (hF.box_θ t ht y').2.trans (le_max_left _ _)⟩
  · exact inv_anti₀ hτ0 hτ.2
  · exact (inv_anti₀ hc.m_pos hτ.1).trans (le_max_right _ _)

/-- The lower bound for the parameters of the reference. -/
noncomputable def lo (c : RefConst) : ℝ := min c.m c.B⁻¹

/-- The upper bound for the parameters of the reference. -/
noncomputable def hi (c : RefConst) : ℝ := max c.B c.m⁻¹

lemma lo_pos (hc : c.Good) : 0 < lo c :=
  lt_min hc.m_pos (inv_pos.mpr (by linarith [hc.one_le_B]))

lemma one_le_hi (hc : c.Good) : 1 ≤ hi c := hc.one_le_B.trans (le_max_left _ _)

lemma lo_le_m : lo c ≤ c.m := min_le_left _ _

lemma phase_ae (h : phaseNorm p (f t₀) ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ, weightedSupENNVel p (fun v => f t₀ (x, v)) ≤ ENNReal.ofReal W := by
  have hae : ∀ᵐ z : ℝ × Vec3 ∂(volume.prod volume),
      ENNReal.ofReal (ang z.2 ^ p * |f t₀ z|) ≤ ENNReal.ofReal W := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f t₀ z|))] with z hz
    exact le_trans hz h
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  exact essSup_le_of_ae_le _ hx

lemma f_meas (hf : Measurable (Function.uncurry f)) (t : ℝ) : Measurable (f t) :=
  hf.comp (measurable_const.prodMk measurable_id)

lemma slice_meas (hf : Measurable (Function.uncurry f)) (t x : ℝ) : Measurable fun v => f t (x, v) :=
  hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma slice_adm (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ∀ᵐ x : ℝ, VelAdm p W fun v => f t (x, v) := by
  filter_upwards [phase_ae (h.norm t ht)] with x hx
  exact ⟨slice_meas h.sol.meas t x, fun v => h.sol.nonneg t ht _, hx⟩

lemma dens_meas (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => dens fun v => f q.1 (q.2, v) := by
  have hg : Measurable (fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))) := by fun_prop
  have h : Measurable (fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2)) := hf.comp hg
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma dens_meas_x (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    Measurable fun x : ℝ => dens fun v => f t (x, v) :=
  (dens_meas hf).comp (measurable_const.prodMk measurable_id)

lemma dens_nonneg (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) (x : ℝ) :
    0 ≤ dens fun v => f t (x, v) := integral_nonneg fun _ => h.sol.nonneg t ht _

lemma dens_locInt (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    LocallyIntegrable fun x : ℝ => dens fun v => f t (x, v) := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  refine (locallyIntegrable_const (W * angInt (p - 2))).mono (dens_meas_x h.sol.meas t).aestronglyMeasurable ?_
  filter_upwards [slice_adm h ht] with x hx
  have h1 := adm_int h.hp hW0 hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1.2.1]
  exact h1.2.2.trans (le_abs_self _)

lemma y_mono (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) : Monotone (y t) := by
  intro x x' hx
  have h1 := h.coord.space t ht x x'
  have h2 : 0 ≤ ∫ r in x..x', dens (fun v => f t (r, v)) :=
    intervalIntegral.integral_nonneg_of_forall hx fun r => dens_nonneg h ht r
  linarith

lemma y_deriv (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ∀ᵐ x : ℝ, HasDerivAt (y t) (dens fun v => f t (x, v)) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (dens_locInt h ht)] with x hx
  have h1 : y t = fun x' => y t 0 + ∫ r in (0 : ℝ)..x', dens (fun v => f t (r, v)) := by
    funext x'
    have := h.coord.space t ht 0 x'
    linarith
  rw [h1]
  exact (hx 0).const_add _

/-- The change of variables `dy = ρ dx`. -/
lemma change_var (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) (k : ℝ → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (dens fun v => f t (x, v)) * k (y t x)) ≤ ∫⁻ y', k y' := by
  set ρ : ℝ → ℝ := fun x => dens fun v => f t (x, v) with hρ
  set S : Set ℝ := {x | DifferentiableAt ℝ (y t) x} ∩ {x | deriv (y t) x = ρ x} with hS
  have hSm : MeasurableSet S := (measurableSet_of_differentiableAt ℝ (y t)).inter
    (measurableSet_eq_fun (measurable_deriv _) (dens_meas_x h.sol.meas t))
  have hSae : ∀ᵐ x : ℝ, x ∈ S := by
    filter_upwards [y_deriv h ht] with x hx
    exact ⟨hx.differentiableAt, hx.deriv⟩
  have h1 := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (f := y t) (f' := ρ) hSm
    (fun x hx => by
      have h2 := hx.1.hasDerivAt
      rw [show deriv (y t) x = ρ x from hx.2] at h2
      exact h2.hasDerivWithinAt) ((y_mono h ht).monotoneOn S) k
  have h3 : volume.restrict S = (volume : Measure ℝ) := Measure.restrict_eq_self_of_ae_mem hSae
  rw [h3] at h1
  rw [← h1]
  exact setLIntegral_le_lintegral _ _

/-- The integral of a function of `(t, y(t, x))` over `x`. -/
lemma space_int (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {k : ℝ → ℝ≥0∞}
    (hk : Measurable k) {K : ℝ≥0∞} (hK : K ≠ ⊤) (hkK : ∀ y', k y' ≤ K) (w : ℝ → ℝ≥0∞) (hw : ∀ x, w x ≤ 1) :
    (∫⁻ x, w x * k (y t x)) ≤ ENNReal.ofReal (4 / lo c) * (∫⁻ y', k y') +
      K * (ENNReal.ofReal (4 / lo c) * ∫⁻ x, w x * ent0 (fun v => f t (x, v)) (F.gas t (y t x))) := by
  have hlo := lo_pos h.good
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hym : Measurable (y t) := (y_mono h ht).measurable
  have hm1 : Measurable fun x => ENNReal.ofReal (dens fun v => f t (x, v)) * k (y t x) :=
    (ENNReal.measurable_ofReal.comp (dens_meas_x h.sol.meas t)).mul (hk.comp hym)
  have hpt : ∀ᵐ x : ℝ, w x * k (y t x) ≤
      ENNReal.ofReal (4 / lo c) * (ENNReal.ofReal (dens fun v => f t (x, v)) * k (y t x)) +
        K * (ENNReal.ofReal (4 / lo c) * (w x * ent0 (fun v => f t (x, v)) (F.gas t (y t x)))) := by
    filter_upwards [slice_adm h ht] with x hx
    rcases le_total (dens fun v => f t (x, v)) (lo c / 4) with hd | hd
    · have h1 := thin_ent hlo (one_le_hi h.good) h.hp h.hW (state_inBox h.ref h.good ht (y t x)) hx hd
      refine le_add_left ?_
      calc w x * k (y t x) ≤ w x * K := by gcongr; exact hkK _
        _ = K * (w x * 1) := by ring
        _ ≤ K * (w x * (ENNReal.ofReal (4 / lo c) * ent0 (fun v => f t (x, v)) (F.gas t (y t x)))) := by
            gcongr; exact h1
        _ = _ := by ring
    · refine le_add_right ?_
      calc w x * k (y t x) ≤ 1 * k (y t x) := by gcongr; exact hw x
        _ ≤ (ENNReal.ofReal (4 / lo c) * ENNReal.ofReal (dens fun v => f t (x, v))) * k (y t x) := by
            gcongr
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            calc (1 : ℝ) = 4 / lo c * (lo c / 4) := by field_simp
              _ ≤ _ := by gcongr
        _ = _ := by ring
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ hK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add (mul_le_mul' le_rfl (change_var h ht k)) le_rfl

/-! ### The weighted entropy as an integral over `x` -/

lemma cont_τ (hF : IsRef c t₀ T F A r) {t : ℝ} (ht : t ∈ Icc t₀ T) : Continuous (F.τ t) :=
  continuous_iff_continuousAt.mpr fun y' =>
    (hF.smooth_τ t ht y').continuousAt.comp (f := fun y'' => (t, y'')) (by fun_prop)

lemma cont_u (hF : IsRef c t₀ T F A r) {t : ℝ} (ht : t ∈ Icc t₀ T) : Continuous (F.u t) :=
  continuous_iff_continuousAt.mpr fun y' =>
    (hF.smooth_u t ht y').continuousAt.comp (f := fun y'' => (t, y'')) (by fun_prop)

lemma cont_θ (hF : IsRef c t₀ T F A r) {t : ℝ} (ht : t ∈ Icc t₀ T) : Continuous (F.θ t) :=
  continuous_iff_continuousAt.mpr fun y' =>
    (hF.smooth_θ t ht y').continuousAt.comp (f := fun y'' => (t, y'')) (by fun_prop)

/-- The Maxwellian depends measurably on its parameters. -/
lemma gas_param_meas {α : Type*} [MeasurableSpace α] {ρ u θ : α → ℝ} {v : α → Vec3} (hρ : Measurable ρ)
    (hu : Measurable u) (hθ : Measurable θ) (hv : Measurable v) :
    Measurable fun a => State.gas ⟨ρ a, u a, θ a⟩ (v a) := by
  unfold State.gas maxwellian
  have h1 : Measurable fun a => ‖v a - u a • e1‖ ^ 2 := ((hv.sub (hu.smul_const e1)).norm).pow_const 2
  exact (hρ.mul (((measurable_const.mul hθ)).pow_const _)).mul
    (Real.measurable_exp.comp (h1.neg.div (measurable_const.mul hθ)))

lemma refGas_meas (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Measurable (refGas F y t) := by
  have hym : Measurable (y t) := (y_mono h ht).measurable
  exact gas_param_meas (((cont_τ h.ref ht).measurable.comp (hym.comp measurable_fst)).inv)
    ((cont_u h.ref ht).measurable.comp (hym.comp measurable_fst))
    ((cont_θ h.ref ht).measurable.comp (hym.comp measurable_fst)) measurable_snd

lemma wEnt_meas (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Measurable (wEnt F y f t) := by
  have hym : Measurable (y t) := (y_mono h ht).measurable
  exact ((cont_θ h.ref ht).measurable.comp (hym.comp measurable_fst)).mul
    (relDensity_meas (f_meas h.sol.meas t) (refGas_meas h ht))

lemma θ_pos (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) (y' : ℝ) : 0 < F.θ t y' :=
  h.good.m_pos.trans_le (h.ref.box_θ t ht y').1

lemma wEnt_nonneg (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) (z : Phase) :
    0 ≤ wEnt F y f t z :=
  mul_nonneg (θ_pos h ht _).le (relDensity_nonneg' (h.sol.nonneg t ht z)
    (gas_pos (lo_pos h.good) (state_inBox h.ref h.good ht (y t z.1)) z.2))

/-- A weighted integral of the density of the entropy. -/
lemma wEnt_lint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) {k : Vec3 → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z : Phase, w z.1 * (k z.2 * ENNReal.ofReal (wEnt F y f t z))) =
      ∫⁻ x, w x * (ENNReal.ofReal (F.θ t (y t x)) *
        ∫⁻ v, k v * ENNReal.ofReal (relDensity (f t (x, v)) (F.gas t (y t x) v))) := by
  have hm : Measurable fun z : Phase => w z.1 * (k z.2 * ENNReal.ofReal (wEnt F y f t z)) :=
    (hw.comp measurable_fst).mul ((hk.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (wEnt_meas h ht)))
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hsl : Measurable fun v => relDensity (f t (x, v)) (F.gas t (y t x) v) :=
    relDensity_meas (slice_meas h.sol.meas t x) (gas_meas _)
  have hk2 : Measurable fun v => k v * ENNReal.ofReal (relDensity (f t (x, v)) (F.gas t (y t x) v)) :=
    hk.mul (ENNReal.measurable_ofReal.comp hsl)
  rw [← lintegral_const_mul _ hk2, ← lintegral_const_mul _ (hk2.const_mul _)]
  refine lintegral_congr fun v => ?_
  simp only [wEnt]
  rw [ENNReal.ofReal_mul (θ_pos h ht _).le]
  change w x * (k v * (ENNReal.ofReal (F.θ t (y t x)) *
    ENNReal.ofReal (relDensity (f t (x, v)) (F.gas t (y t x) v)))) = _
  ring

/-- The entropy with a weight in space. -/
noncomputable def entW (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (w : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, w z.1 * ENNReal.ofReal (wEnt F y f t z)

lemma entW_eq (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) : entW F y f w t =
      ∫⁻ x, w x * (ENNReal.ofReal (F.θ t (y t x)) * ent0 (fun v => f t (x, v)) (F.gas t (y t x))) := by
  have := wEnt_lint h ht hw (k := fun _ => 1) measurable_const
  simp only [one_mul] at this
  exact this

lemma entW_le (w : ℝ → ℝ≥0∞) (hw : ∀ x, w x ≤ 1) (t : ℝ) : entW F y f w t ≤ weightedEnt F y f t := by
  refine lintegral_mono fun z => ?_
  calc w z.1 * ENNReal.ofReal (wEnt F y f t z) ≤ 1 * ENNReal.ofReal (wEnt F y f t z) := by gcongr; exact hw _
    _ = _ := one_mul _

lemma ent0_int_le (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) : (∫⁻ x, w x * ent0 (fun v => f t (x, v)) (F.gas t (y t x))) ≤
      ENNReal.ofReal (lo c)⁻¹ * entW F y f w t := by
  have hlo := lo_pos h.good
  rw [entW_eq h ht hw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h1 : 1 ≤ ENNReal.ofReal (lo c)⁻¹ * ENNReal.ofReal (F.θ t (y t x)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc (1 : ℝ) = (lo c)⁻¹ * lo c := by field_simp
      _ ≤ _ := by gcongr; exact lo_le_m.trans (h.ref.box_θ t ht _).1
  calc w x * ent0 (fun v => f t (x, v)) (F.gas t (y t x))
      = w x * (1 * ent0 (fun v => f t (x, v)) (F.gas t (y t x))) := by rw [one_mul]
    _ ≤ w x * ((ENNReal.ofReal (lo c)⁻¹ * ENNReal.ofReal (F.θ t (y t x))) *
          ent0 (fun v => f t (x, v)) (F.gas t (y t x))) := by gcongr
    _ = _ := by ring

/-- The integral of the slope over space with a weight. -/
lemma slope_int (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {t : ℝ} (ht : t ∈ Icc t₀ T) {k : ℝ → ℝ≥0∞}
    (hk : Measurable k) {K : ℝ≥0∞} (hK : K ≠ ⊤) (hkK : ∀ y', k y' ≤ K) {w : ℝ → ℝ≥0∞} (hwm : Measurable w)
    (hw : ∀ x, w x ≤ 1) :
    (∫⁻ x, w x * k (y t x)) ≤ ENNReal.ofReal (4 / lo c) * (∫⁻ y', k y') +
      K * (ENNReal.ofReal (4 / lo c * (lo c)⁻¹) * entW F y f w t) := by
  refine (space_int h ht hk hK hkK w hw).trans ?_
  have hlo := lo_pos h.good
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal (4 / lo c))]
  gcongr
  exact ent0_int_le h ht hwm

/-! ### Cut-off functions -/

lemma exists_cutoff : ∃ Cχ ≥ (1 : ℝ), ∀ L ≥ (1 : ℝ), ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
    (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x ∈ Icc (-L) L, χ x = 1) ∧ (∀ x, x ∉ Icc (-(2 * L)) (2 * L) → χ x = 0) ∧
    (∀ x, |deriv χ x| ≤ Cχ / L) ∧ (∀ x, x ∉ Icc (-(2 * L)) (2 * L) → deriv χ x = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb1 : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hbs : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  obtain ⟨C₀, hC₀⟩ := (hb1.continuous_deriv le_rfl).bounded_above_of_compact_support hbs.deriv
  refine ⟨max C₀ 1, le_max_right _ _, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hd : ∀ x, HasDerivAt (fun x => b (x / L)) (deriv b (x / L) / L) x := by
    intro x
    have h1 : HasDerivAt (b : ℝ → ℝ) (deriv b (x / L)) (x / L) :=
      (hb1.differentiable (by norm_num) _).hasDerivAt
    have h2 := h1.comp x ((hasDerivAt_id x).div_const L)
    simpa [div_eq_mul_inv, Function.comp_def] using h2
  have hz : ∀ x, x ∉ Icc (-(2 * L)) (2 * L) → 2 < |x / L| := by
    intro x hx
    rw [abs_div, abs_of_pos hL0, lt_div_iff₀ hL0]
    by_contra hcon
    exact hx (abs_le.mp (not_lt.mp hcon))
  have hzero : ∀ s : ℝ, 2 ≤ |s| → b s = 0 := fun s hs =>
    b.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  refine ⟨fun x => b (x / L), hb1.comp (contDiff_id.div_const L), ?_, fun x => b.nonneg, fun x => b.le_one, ?_, ?_,
    ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * L)) (b := 2 * L)) fun x hx => hzero _ (hz x hx).le
  · intro x hx
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    rw [show b.rIn = 1 from rfl, one_mul]
    exact abs_le.mpr hx
  · exact fun x hx => hzero _ (hz x hx).le
  · intro x
    rw [(hd x).deriv, abs_div, abs_of_pos hL0]
    gcongr
    exact (hC₀ _).trans (le_max_left _ _)
  · intro x hx
    rw [(hd x).deriv]
    have h1 : (b : ℝ → ℝ) =ᶠ[𝓝 (x / L)] fun _ => 0 := by
      have : {s : ℝ | 2 < |s|} ∈ 𝓝 (x / L) := (isOpen_lt continuous_const continuous_abs).mem_nhds (hz x hx)
      filter_upwards [this] with s hs
      exact hzero s (le_of_lt hs)
    rw [h1.deriv_eq]; simp

/-! ### Integrals of real functions and of extended functions -/

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  by_cases hg : Integrable g μ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  · rw [integral_undef hg]; simp

lemma ofReal_interval_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : ℝ} (hst : s ≤ t)
    {G : ℝ → α → ℝ} {H : ℝ → ℝ≥0∞} (hGH : ∀ q ∈ Icc s t, (∫⁻ x, ENNReal.ofReal (G q x) ∂μ) ≤ H q) :
    ENNReal.ofReal (∫ q in s..t, ∫ x, G q x ∂μ) ≤ ∫⁻ q in Icc s t, H q := by
  rw [intervalIntegral.integral_of_le hst]
  refine (ofReal_integral_le _).trans ?_
  refine (lintegral_mono_set Ioc_subset_Icc_self).trans ?_
  refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
  exact (ofReal_integral_le _).trans (hGH q hq)

/-- Gronwall's inequality for functions that need not be measurable. -/
lemma gronwall {s T' : ℝ} {u : ℝ → ℝ≥0∞} {a : ℝ≥0∞} {C : ℝ} (hC : 0 < C) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (huK : ∀ t ∈ Icc s T', u t ≤ K)
    (hu : ∀ t ∈ Icc s T', u t ≤ a + ∫⁻ q in Icc s t, ENNReal.ofReal C * u q) :
    ∀ t ∈ Icc s T', u t ≤ 2 * a * ENNReal.ofReal (Real.exp (2 * C * (t - s))) := by
  set e : ℝ → ℝ := fun t => Real.exp (2 * C * (t - s)) with he
  have he0 : ∀ t, 0 < e t := fun t => Real.exp_pos _
  set S : ℝ≥0∞ := ⨆ t ∈ Icc s T', ENNReal.ofReal (e t)⁻¹ * u t with hS
  have hSu : ∀ t ∈ Icc s T', u t ≤ ENNReal.ofReal (e t) * S := by
    intro t ht
    have h1 : ENNReal.ofReal (e t)⁻¹ * u t ≤ S :=
      le_iSup₂ (f := fun t _ => ENNReal.ofReal (e t)⁻¹ * u t) t ht
    calc u t = ENNReal.ofReal (e t) * (ENNReal.ofReal (e t)⁻¹ * u t) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (he0 t).le, mul_inv_cancel₀ (he0 t).ne', ENNReal.ofReal_one,
            one_mul]
      _ ≤ _ := by gcongr
  have hSK : S ≤ K := by
    refine iSup₂_le fun t ht => ?_
    calc ENNReal.ofReal (e t)⁻¹ * u t ≤ 1 * K := by
          gcongr
          · rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            apply inv_le_one_of_one_le₀
            exact Real.one_le_exp (by nlinarith [ht.1])
          · exact huK t ht
      _ = K := one_mul K
  have hStop : S ≠ ⊤ := ne_top_of_le_ne_top hK hSK
  have hexp : ∀ t ∈ Icc s T', (∫⁻ q in Icc s t, ENNReal.ofReal (C * e q)) ≤ ENNReal.ofReal (e t / 2) := by
    intro t ht
    have hi : IntegrableOn (fun q => C * e q) (Icc s t) :=
      (by fun_prop : Continuous fun q => C * e q).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun q => by have := he0 q; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    have hder : ∀ q ∈ uIcc s t, HasDerivAt (fun q => e q / 2) (C * e q) q := by
      intro q _
      have h1 : HasDerivAt (fun q => 2 * C * (q - s)) (2 * C) q := by
        simpa using ((hasDerivAt_id q).sub_const s).const_mul (2 * C)
      have h2 := h1.exp.div_const 2
      convert h2 using 1
      simp only [he]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun q => C * e q).intervalIntegrable _ _)]
    have : 0 < e s := he0 s
    linarith
  have hhalf : S ≤ a + S / 2 := by
    refine iSup₂_le fun t ht => ?_
    have h1 : u t ≤ a + ENNReal.ofReal (e t / 2) * S := by
      refine (hu t ht).trans ?_
      gcongr
      calc (∫⁻ q in Icc s t, ENNReal.ofReal C * u q) ≤ ∫⁻ q in Icc s t, ENNReal.ofReal (C * e q) * S := by
            refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
            rw [ENNReal.ofReal_mul hC.le, mul_assoc]
            gcongr
            exact hSu q ⟨hq.1, hq.2.trans ht.2⟩
        _ = (∫⁻ q in Icc s t, ENNReal.ofReal (C * e q)) * S := lintegral_mul_const' _ _ hStop
        _ ≤ _ := by gcongr; exact hexp t ht
    calc ENNReal.ofReal (e t)⁻¹ * u t ≤ ENNReal.ofReal (e t)⁻¹ * (a + ENNReal.ofReal (e t / 2) * S) := by gcongr
      _ = ENNReal.ofReal (e t)⁻¹ * a + ENNReal.ofReal ((e t)⁻¹ * (e t / 2)) * S := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr (he0 t)).le]
      _ ≤ 1 * a + S / 2 := by
          gcongr
          · rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            apply inv_le_one_of_one_le₀
            exact Real.one_le_exp (by nlinarith [ht.1])
          · rw [show (e t)⁻¹ * (e t / 2) = 2⁻¹ by have := (he0 t).ne'; field_simp,
              ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
      _ = _ := by rw [one_mul]
  have hS2 : S ≤ 2 * a := by
    have h2 : S / 2 ≠ ⊤ := ENNReal.div_ne_top hStop (by norm_num)
    have h3 : S / 2 + S / 2 ≤ a + S / 2 := by rwa [ENNReal.add_halves]
    have h4 : S / 2 ≤ a := (ENNReal.add_le_add_iff_right h2).mp h3
    calc S = 2 * (S / 2) := by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ ≤ 2 * a := by gcongr
  intro t ht
  calc u t ≤ ENNReal.ofReal (e t) * S := hSu t ht
    _ ≤ ENNReal.ofReal (e t) * (2 * a) := by gcongr
    _ = _ := by rw [mul_comm]

/-! ### Measurability of the entropy production -/

lemma dissip_meas : Measurable (fun p : ℝ × ℝ => dissipTerm p.1 p.2) := by
  unfold dissipTerm
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  have h3 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) * Real.log (p.1 / p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const h3)

lemma vPost_meas {α : Type*} [MeasurableSpace α] {v w σ : α → Vec3} (hv : Measurable v) (hw : Measurable w)
    (hσ : Measurable σ) : Measurable fun a => vPost (v a) (w a) (σ a) := by
  unfold vPost
  exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add (((hv.sub hw).norm.div_const 2).smul hσ)

lemma wPost_meas {α : Type*} [MeasurableSpace α] {v w σ : α → Vec3} (hv : Measurable v) (hw : Measurable w)
    (hσ : Measurable σ) : Measurable fun a => wPost (v a) (w a) (σ a) := by
  unfold wPost
  exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub (((hv.sub hw).norm.div_const 2).smul hσ)

lemma entProd_meas (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => entProd fun v => f q.1 (q.2, v) := by
  unfold entProd
  have h_inner : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1.2 - q.1.2‖ *
        dissipTerm
          (f q.1.1.1.1 (q.1.1.1.2, q.1.1.2) * f q.1.1.1.1 (q.1.1.1.2, q.1.2))
          (f q.1.1.1.1 (q.1.1.1.2, vPost q.1.1.2 q.1.2 q.2.1) *
           f q.1.1.1.1 (q.1.1.1.2, wPost q.1.1.2 q.1.2 q.2.1))) := by
    have ht : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1.1) :=
      measurable_fst.fst.fst.fst
    have hx : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1.2) :=
      measurable_fst.fst.fst.snd
    have hv : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.2) :=
      measurable_fst.fst.snd
    have hw : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.2) :=
      measurable_fst.snd
    have hσ : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.2.1) :=
      continuous_subtypeVal.measurable.comp measurable_snd
    have h1 := hf.comp (ht.prodMk (hx.prodMk hv))
    have h2 := hf.comp (ht.prodMk (hx.prodMk hw))
    have h3 := hf.comp (ht.prodMk (hx.prodMk (vPost_meas hv hw hσ)))
    have h4 := hf.comp (ht.prodMk (hx.prodMk (wPost_meas hv hw hσ)))
    exact (ENNReal.measurable_ofReal.comp (hv.sub hw).norm).mul
      (dissip_meas.comp ((h1.mul h2).prodMk (h3.mul h4)))
  exact measurable_const.mul h_inner.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

end EntAux

end GasFollowsEuler

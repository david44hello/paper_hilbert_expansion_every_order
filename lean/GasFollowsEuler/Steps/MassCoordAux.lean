-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartG

public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section

/-!
# The balance of the mass for test functions of `x`

For a solution `f` with the density `ρ` and the flux of mass `ρ u`, and for a continuously differentiable `φ(x)` with
compact support, `∫ φ ρ(t) dx - ∫ φ ρ(t₀) dx = ∫ φ' ∫_{t₀}^t ρ u ds dx`.
-/

namespace GasFollowsEuler.MassCoordAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The density `ρ(t, x)`. -/
noncomputable def rho (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ := dens (fun v => f t (x, v))

/-- The flux of mass `(ρ u)(t, x)`. -/
noncomputable def flux (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ := massFlux (fun v => f t (x, v))

/-- The bound for the density and the flux of mass. -/
noncomputable def momC (p W : ℝ) : NNReal :=
  ⟨∫ v : Vec3, |W| * ang v ^ (-(p - 1)),
    integral_nonneg fun v => mul_nonneg (abs_nonneg W) (Real.rpow_nonneg (ang_pos v).le _)⟩

/-! ### Functions of the velocity -/

lemma measurable_v0 : Measurable (fun v : Vec3 => v 0) := by fun_prop

lemma abs_v0_le (v : Vec3) : |v 0| ≤ ang v := by
  have h : v 0 ^ 2 ≤ ang v ^ 2 := by
    rw [ang_sq, norm_sq_vec3]
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  exact abs_le_of_sq_le_sq h (ang_pos v).le

lemma velAdm_slice {p W : ℝ} {g : Phase → ℝ} (hm : Measurable g) (hb : phaseNorm p g ≤ ENNReal.ofReal W)
    (hn : ∀ z, 0 ≤ g z) : ∀ᵐ x : ℝ ∂volume, VelAdm p W (fun v => g (x, v)) := by
  have h : ∀ᵐ z : ℝ × Vec3 ∂(volume.prod volume), ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ ENNReal.ofReal W := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
    exact hz.trans hb
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact ⟨hm.comp (measurable_const.prodMk measurable_id), fun v => hn (x, v), essSup_le_of_ae_le _ hx⟩

lemma velAdm_moments {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable g volume ∧ Integrable (fun v => v 0 * g v) volume ∧
      (∫ v, ‖g v‖) ≤ (momC p W : ℝ) ∧ (∫ v, ‖v 0 * g v‖) ≤ (momC p W : ℝ) := by
  let B : Vec3 → ℝ := fun v => |W| * ang v ^ (-(p - 1))
  have hB : Integrable B volume := (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul |W|
  have hdom : ∀ᵐ v : Vec3 ∂volume, ‖g v‖ ≤ B v ∧ ‖v 0 * g v‖ ≤ B v := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))] with v hv
    have hv' : ang v ^ p * |g v| ≤ W := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)
    have he : ang v ^ (p - 1) * ang v = ang v ^ p := by
      calc ang v ^ (p - 1) * ang v = ang v ^ (p - 1) * ang v ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ang v ^ p := by rw [← Real.rpow_add (ang_pos v), sub_add_cancel]
    have hmain : ang v * |g v| ≤ B v := by
      dsimp [B]
      rw [abs_of_nonneg hW, Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) (p - 1))]
      calc ang v * |g v| * ang v ^ (p - 1) = (ang v ^ (p - 1) * ang v) * |g v| := by ring
        _ ≤ W := by rw [he]; exact hv'
    constructor
    · rw [Real.norm_eq_abs]
      exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)).trans hmain
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_v0_le v) (abs_nonneg _)).trans hmain
  have h₁ : Integrable g volume := hB.mono' hg.meas.aestronglyMeasurable (hdom.mono fun _ h => h.1)
  have h₂ : Integrable (fun v => v 0 * g v) volume :=
    hB.mono' (measurable_v0.mul hg.meas).aestronglyMeasurable (hdom.mono fun _ h => h.2)
  exact ⟨h₁, h₂, integral_mono_ae h₁.norm hB (hdom.mono fun _ h => h.1),
    integral_mono_ae h₂.norm hB (hdom.mono fun _ h => h.2)⟩

/-- The bound for `∫ |Q(g, g)| dv`. -/
noncomputable def collC (p W : ℝ) : ℝ≥0∞ :=
  4 * (ENNReal.ofReal (2 * 1 * W * W) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))))

lemma collC_lt_top {p W : ℝ} (hp : 6 < p) : collC p W < ⊤ := by
  have h : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h) h)

lemma lintegral_Q_le {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    (∫⁻ v : Vec3, ‖Q g v‖ₑ) ≤ collC p W := by
  refine le_trans (lintegral_mono fun v => ?_)
    (lintegral_ang_sq_Q_majorant_le hp hW hg.meas hg.meas hg.nonneg hg.nonneg hg.bound hg.bound)
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 ≤ Qplus g g v :=
    integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))
  have h2 : 0 ≤ g v * nu g v :=
    mul_nonneg (hg.nonneg _) (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg.nonneg _))
  have h3 : |Q g v| ≤ Qplus g g v + g v * nu g v := by
    unfold Q; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : (1 : ℝ) ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
  nlinarith

lemma integral_Q_zero {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (Q g) volume ∧ (∫ v, Q g v) = 0 := by
  have hψ : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 := by
    intro v
    rw [abs_one, one_mul]; exact one_le_pow₀ (one_le_ang v)
  obtain ⟨hi, _, he⟩ := integral_mul_Q_eq_quarter hp hW (show (0 : ℝ) ≤ 1 by norm_num) hg.meas
    (show Measurable (fun _ : Vec3 => (1 : ℝ)) from measurable_const) hg.nonneg hg.bound hψ
  exact ⟨by simpa only [one_mul] using hi, by simpa using he⟩

/-! ### Measurability -/

lemma measurable_Qf {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase => Q (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have hm_Qplus : Measurable (fun p : ℝ × Phase =>
      Qplus (fun u => f p.1 (p.2.1, u)) (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
        ‖q.1.1.2.2 - q.1.2‖ *
          (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
           f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by
        fun_prop
      have hb : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
          (q.1.1.1, ((q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
          (q.1.1.1, ((q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1) : Phase))) := by
        unfold wPost; fun_prop
      exact ha.mul ((hf.comp hb).mul (hf.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun p : ℝ × Phase => nu (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : (ℝ × Phase) × Vec3 =>
        ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
      have ha : Measurable (fun q : (ℝ × Phase) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (ℝ × Phase) × Vec3 => (q.1.1, ((q.1.2.1, q.2) : Phase))) := by fun_prop
      exact ha.mul (hf.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hf.mul hm_nu)

lemma measurable_time {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (t : ℝ) : Measurable (f t) :=
  hf.comp (measurable_const.prodMk measurable_id)

lemma measurable_rho {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (rho f)) := by
  have h := hf.comp (show Measurable (fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase))) by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_flux {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (flux f)) := by
  have h := hf.comp (show Measurable (fun q : (ℝ × ℝ) × Vec3 => (q.1.1, ((q.1.2, q.2) : Phase))) by fun_prop)
  exact ((measurable_v0.comp measurable_snd).mul h).stronglyMeasurable.integral_prod_right'.measurable

/-! ### Free transport -/

lemma shift_meas (a : ℝ) : Measurable (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) := by
  fun_prop

/-- The free transport `(x, v) ↦ (x + a v₁, v)`. -/
noncomputable def shift (a : ℝ) : Phase ≃ᵐ Phase where
  toFun := fun z => (z.1 + a * z.2 0, z.2)
  invFun := fun z => (z.1 + (-a) * z.2 0, z.2)
  left_inv := fun z => by ext <;> simp
  right_inv := fun z => by ext <;> simp
  measurable_toFun := shift_meas a
  measurable_invFun := shift_meas (-a)

lemma shift_apply (a : ℝ) (z : Phase) : shift a z = (z.1 + a * z.2 0, z.2) := rfl

lemma shift_mp (a : ℝ) : MeasurePreserving (shift a) (volume : Measure Phase) volume := by
  refine ⟨(shift a).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (shift a).measurable hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((shift a).measurable hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

/-! ### Integrability -/

lemma integrable_of_slices {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν] {F : ℝ × β → ℝ}
    (hF : Measurable F) {a t : ℝ} {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ s ∈ Ioc a t, (∫⁻ z, ‖F (s, z)‖ₑ ∂ν) ≤ C) : Integrable F ((volume.restrict (Ioc a t)).prod ν) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [MeasureTheory.lintegral_prod _ hF.eNorm.aemeasurable]
  have hle : (∫⁻ s in Ioc a t, ∫⁻ z, ‖F (s, z)‖ₑ ∂ν) ≤ ∫⁻ _ in Ioc a t, C := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact h s hs
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top hC measure_Ioc_lt_top

/-- A solution with a bound for the norm. -/
structure Bdd (p W a b : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  hp : 6 < p
  hW : 0 ≤ W
  hab : a ≤ b
  sol : IsSolution 1 p a (Icc a b) f f₀
  bd : ∀ t ∈ Icc a b, phaseNorm p (f t) ≤ ENNReal.ofReal W

lemma Bdd.exists {p a b : ℝ} (hp : 6 < p) (hab : a ≤ b) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Icc a b) f f₀) : ∃ W, Bdd p W a b f f₀ := by
  obtain ⟨W, hW⟩ := hf.bounded b ⟨hab, le_rfl⟩
  exact ⟨max W 0, hp, le_max_right _ _, hab, hf, fun t ht =>
    (hW t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩

variable {p W a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma Bdd.slice (h : Bdd p W a b f f₀) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ x : ℝ ∂volume, VelAdm p W (fun v => f t (x, v)) :=
  velAdm_slice (measurable_time h.sol.meas t) (h.bd t ht) (h.sol.nonneg t ht)

lemma Bdd.bounds (h : Bdd p W a b f f₀) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ x : ℝ ∂volume, |rho f t x| ≤ momC p W ∧ |flux f t x| ≤ momC p W := by
  filter_upwards [h.slice ht] with x hx
  obtain ⟨_, _, hd, hj⟩ := velAdm_moments h.hp h.hW hx
  exact ⟨(norm_integral_le_integral_norm _).trans hd, (norm_integral_le_integral_norm _).trans hj⟩

lemma lintegral_v0_le (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    (∫⁻ v : Vec3, ‖g v‖ₑ) ≤ momC p W ∧ (∫⁻ v : Vec3, ‖v 0 * g v‖ₑ) ≤ momC p W := by
  obtain ⟨h1, h2, h3, h4⟩ := velAdm_moments hp hW hg
  constructor
  · rw [← ofReal_integral_norm_eq_lintegral_eNorm h1, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h3
  · rw [← ofReal_integral_norm_eq_lintegral_eNorm h2, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h4

/-- The term `v₁ φ' f + φ Q(f, f)` in the balance. -/
noncomputable def rate (φ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  deriv φ z.1 * (z.2 0 * f s z) + φ z.1 * Q (fun w => f s (z.1, w)) z.2

lemma measurable_rate {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (rate φ f)) := by
  have h1 : Measurable (fun q : ℝ × Phase => deriv φ q.2.1) :=
    (measurable_deriv φ).comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable (fun q : ℝ × Phase => φ q.2.1) :=
    hφ.continuous.measurable.comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable (fun q : ℝ × Phase => q.2.2 0) := by fun_prop
  exact (h1.mul (h3.mul hf)).add (h2.mul (measurable_Qf hf))

lemma test_integrable {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    Integrable φ volume ∧ Integrable (deriv φ) volume :=
  ⟨hφ.continuous.integrable_of_hasCompactSupport hφs,
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hφs.deriv⟩

/-- The bound for `∫ |v₁ φ' f + φ Q(f, f)| dv dx`. -/
noncomputable def rateC (p W : ℝ) (φ : ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ‖deriv φ x‖ₑ) * momC p W + (∫⁻ x, ‖φ x‖ₑ) * collC p W

lemma rateC_lt_top (hp : 6 < p) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    rateC p W φ < ⊤ := by
  obtain ⟨h1, h2⟩ := test_integrable hφ hφs
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h2.2 ENNReal.coe_lt_top, ENNReal.mul_lt_top h1.2 (collC_lt_top hp)⟩

lemma Bdd.lintegral_rate (h : Bdd p W a b f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {s : ℝ} (hs : s ∈ Icc a b) :
    (∫⁻ z : Phase, ‖rate φ f s z‖ₑ) ≤ rateC p W φ := by
  have hm : Measurable (rate φ f s) := measurable_time (measurable_rate hφ h.sol.meas) s
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.eNorm.aemeasurable]
  have h1 : Measurable (fun x => ‖deriv φ x‖ₑ) := (measurable_deriv φ).eNorm
  have h2 : Measurable (fun x => ‖φ x‖ₑ) := hφ.continuous.measurable.eNorm
  have he : rateC p W φ = ∫⁻ x, (‖deriv φ x‖ₑ * momC p W + ‖φ x‖ₑ * collC p W) := by
    rw [lintegral_add_left (h1.mul_const _), lintegral_mul_const _ h1, lintegral_mul_const _ h2]; rfl
  rw [he]
  refine lintegral_mono_ae ?_
  filter_upwards [h.slice hs] with x hx
  have h3 : Measurable (fun v : Vec3 => ‖v 0 * f s (x, v)‖ₑ) := (measurable_v0.mul hx.meas).eNorm
  calc (∫⁻ v : Vec3, ‖rate φ f s (x, v)‖ₑ)
      ≤ ∫⁻ v : Vec3, (‖deriv φ x‖ₑ * ‖v 0 * f s (x, v)‖ₑ + ‖φ x‖ₑ * ‖Q (fun w => f s (x, w)) v‖ₑ) := by
        refine lintegral_mono fun v => ?_
        rw [← eNorm_mul, ← eNorm_mul]
        exact eNorm_add_le _ _
    _ = ‖deriv φ x‖ₑ * (∫⁻ v : Vec3, ‖v 0 * f s (x, v)‖ₑ) + ‖φ x‖ₑ * ∫⁻ v : Vec3, ‖Q (fun w => f s (x, w)) v‖ₑ := by
        rw [lintegral_add_left (h3.const_mul _), lintegral_const_mul _ h3, lintegral_const_mul' _ _ eNorm_ne_top]
    _ ≤ _ := add_le_add (mul_le_mul_right (lintegral_v0_le h.hp h.hW hx).2 _)
        (mul_le_mul_right (lintegral_Q_le h.hp h.hW hx) _)

lemma Bdd.integral_rate (h : Bdd p W a b f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {s : ℝ} (hs : s ∈ Icc a b) : (∫ z : Phase, rate φ f s z) = ∫ x, deriv φ x * flux f s x := by
  have hm : Measurable (rate φ f s) := measurable_time (measurable_rate hφ h.sol.meas) s
  have hi : Integrable (rate φ f s) ((volume : Measure ℝ).prod (volume : Measure Vec3)) := by
    rw [← Measure.volume_eq_prod]
    exact ⟨hm.aestronglyMeasurable, (h.lintegral_rate hφ hs).trans_lt (rateC_lt_top h.hp hφ hφs)⟩
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [h.slice hs] with x hx
  obtain ⟨_, h2, _, _⟩ := velAdm_moments h.hp h.hW hx
  obtain ⟨h3, h4⟩ := integral_Q_zero h.hp h.hW hx
  unfold rate
  simp only
  rw [integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul, h4, mul_zero, add_zero]
  rfl

lemma Bdd.integral_test (h : Bdd p W a b f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {s : ℝ} (hs : s ∈ Icc a b) : Integrable (fun z : Phase => φ z.1 * f s z) volume ∧
      (∫ z : Phase, φ z.1 * f s z) = ∫ x, φ x * rho f s x := by
  have hm : Measurable (fun z : Phase => φ z.1 * f s z) :=
    (hφ.continuous.measurable.comp measurable_fst).mul (measurable_time h.sol.meas s)
  have hi : Integrable (fun z : Phase => φ z.1 * f s z) volume := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have h2 : Measurable (fun x => ‖φ x‖ₑ) := hφ.continuous.measurable.eNorm
    refine lt_of_le_of_lt (b := (∫⁻ x, ‖φ x‖ₑ) * momC p W) ?_
      (ENNReal.mul_lt_top (test_integrable hφ hφs).1.2 ENNReal.coe_lt_top)
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.eNorm.aemeasurable, ← lintegral_mul_const _ h2]
    refine lintegral_mono_ae ?_
    filter_upwards [h.slice hs] with x hx
    simp only [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact mul_le_mul_right (lintegral_v0_le h.hp h.hW hx).1 _
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp only [integral_const_mul]
  rfl

/-! ### The balance -/

lemma Bdd.path (h : Bdd p W a b f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ z : Phase ∂volume, φ (shift (t - a) z).1 * f t (shift (t - a) z) - φ z.1 * f a z =
      ∫ s in Ioc a t, rate φ f s (shift (s - a) z) := by
  filter_upwards [h.sol.mild] with z hz
  let q : ℝ → ℝ := fun s => Q (fun w => f s (z.1 + (s - a) * z.2 0, w)) z.2
  let w' : ℝ → ℝ := fun s => deriv φ (z.1 + (s - a) * z.2 0) * z.2 0
  have hw'c : Continuous w' := ((hφ.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const
  have hza : ((z.1 + (a - a) * z.2 0, z.2) : Phase) = z := by simp
  have hq : ∀ s ∈ Icc a t, f s (z.1 + (s - a) * z.2 0, z.2) = f a (z.1 + (a - a) * z.2 0, z.2) + ∫ τ in a..s, q τ := by
    intro s hs
    rw [hza, (hz s ⟨hs.1, hs.2.trans ht.2⟩).2, inv_one, one_mul]
  have hw : ∀ s ∈ Icc a t, φ (z.1 + (s - a) * z.2 0) = φ (z.1 + (a - a) * z.2 0) + ∫ τ in a..s, w' τ := by
    intro s _
    have hd : ∀ τ ∈ uIcc a s, HasDerivAt (fun τ => φ (z.1 + (τ - a) * z.2 0)) (w' τ) τ := by
      intro τ _
      have h1 : HasDerivAt (fun τ : ℝ => z.1 + (τ - a) * z.2 0) (z.2 0) τ := by
        simpa using (((hasDerivAt_id τ).sub_const a).mul_const (z.2 0)).const_add z.1
      exact ((hφ.differentiable one_ne_zero _).hasDerivAt).comp τ h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw'c.intervalIntegrable _ _)]
    ring
  have hmain := ac_prod_sub_eq_integral ht.1 (y := fun s => f s (z.1 + (s - a) * z.2 0, z.2)) (y' := q)
    (w := fun s => φ (z.1 + (s - a) * z.2 0)) (w' := w') (hz t ht).1 (hw'c.intervalIntegrable _ _) hq hw
  rw [intervalIntegral.integral_of_le ht.1, hza] at hmain
  have hz1 : φ (z.1 + (a - a) * z.2 0) = φ z.1 := by simp
  rw [hz1] at hmain
  calc _ = f t (z.1 + (t - a) * z.2 0, z.2) * φ (z.1 + (t - a) * z.2 0) - f a z * φ z.1 := by
        simp only [shift_apply]; ring
    _ = _ := by
        rw [hmain]
        congr 1; ext s
        simp only [rate, shift_apply, q, w']
        ring

lemma Bdd.shift_integrable (h : Bdd p W a b f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun q : ℝ × Phase => rate φ f q.1 (shift (q.1 - a) q.2))
      ((volume.restrict (Ioc a t)).prod volume) := by
  have hm := measurable_rate hφ h.sol.meas
  have hsh : Measurable (fun q : ℝ × Phase => (q.1, shift (q.1 - a) q.2)) := by
    simp only [shift_apply]; fun_prop
  refine integrable_of_slices (hm.comp hsh) (C := rateC p W φ) (rateC_lt_top h.hp hφ hφs) fun s hs => ?_
  have h1 := (shift_mp (s - a)).lintegral_comp (measurable_time hm s).eNorm
  exact h1.le.trans (h.lintegral_rate hφ ⟨hs.1.le, hs.2.trans ht.2⟩)

lemma Bdd.flux_integrable (h : Bdd p W a b f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Integrable (fun q : ℝ × ℝ => deriv φ q.2 * flux f q.1 q.2) ((volume.restrict (Ioc a t)).prod volume) := by
  have h1 : Measurable (fun x => ‖deriv φ x‖ₑ) := (measurable_deriv φ).eNorm
  refine integrable_of_slices (((measurable_deriv φ).comp measurable_snd).mul (measurable_flux h.sol.meas))
    (C := (∫⁻ x, ‖deriv φ x‖ₑ) * momC p W)
    (ENNReal.mul_lt_top (test_integrable hφ hφs).2.2 ENNReal.coe_lt_top) fun s hs => ?_
  rw [← lintegral_mul_const _ h1]
  refine lintegral_mono_ae ?_
  filter_upwards [h.bounds ⟨hs.1.le, hs.2.trans ht.2⟩] with x hx
  change ‖deriv φ x * flux f s x‖ₑ ≤ _
  rw [eNorm_mul]
  refine mul_le_mul_right ?_ _
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hx.2

/-- The balance of the mass with a test function of `x`. -/
theorem Bdd.weak (h : Bdd p W a b f f₀) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (∫ x, φ x * rho f t x) - (∫ x, φ x * rho f a x) = ∫ x, deriv φ x * ∫ s in a..t, flux f s x := by
  have ha : a ∈ Icc a b := ⟨le_rfl, h.hab⟩
  obtain ⟨hit, het⟩ := h.integral_test hφ hφs ht
  obtain ⟨hia, hea⟩ := h.integral_test hφ hφs ha
  have hmp := shift_mp (t - a)
  have hcomp := hmp.integral_comp (shift (t - a)).measurableEmbedding (fun z : Phase => φ z.1 * f t z)
  have hci : Integrable (fun z : Phase => φ (shift (t - a) z).1 * f t (shift (t - a) z)) volume :=
    hmp.integrable_comp_of_integrable hit
  have hG := h.shift_integrable hφ hφs ht
  have hF := h.flux_integrable hφ hφs ht
  rw [← het, ← hea, ← hcomp, ← integral_sub hci hia, integral_congr_ae (h.path hφ ht)]
  calc (∫ z : Phase, ∫ s in Ioc a t, rate φ f s (shift (s - a) z))
      = ∫ s in Ioc a t, ∫ z : Phase, rate φ f s (shift (s - a) z) := by
        rw [← integral_prod_symm _ hG, integral_prod _ hG]
    _ = ∫ s in Ioc a t, ∫ x, deriv φ x * flux f s x := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have h1 := (shift_mp (s - a)).integral_comp (shift (s - a)).measurableEmbedding (rate φ f s)
        exact h1.trans (h.integral_rate hφ hφs ⟨hs.1.le, hs.2.trans ht.2⟩)
    _ = ∫ x, ∫ s in Ioc a t, deriv φ x * flux f s x := by
        rw [← integral_prod_symm _ hF, integral_prod _ hF]
    _ = _ := by
        simp only [integral_const_mul, intervalIntegral.integral_of_le ht.1]

end GasFollowsEuler.MassCoordAux

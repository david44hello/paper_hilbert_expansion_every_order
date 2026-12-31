-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GoodTimesAuxBase

public import Mathlib.MeasureTheory.Measure.SeparableMeasure

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-!
# Weak limits and velocity averages on the line

A bounded sequence of functions has a subsequence that converges weakly-`*`. For solutions of the free transport equation the
weak limit is taken at the time zero and transported. The averages in the velocity then converge strongly, by the theorem of
Golse, Lions, Perthame and Sentis.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology NNReal

/-- Weak-`*` compactness for a finite measure. -/
lemma weak_star_finite {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] {ν : Measure X}
    [IsFiniteMeasure ν] {W : ℝ} (hW : 0 ≤ W) (h : ℕ → X → ℝ) (hm : ∀ n, Measurable (h n))
    (hb : ∀ n x, 0 ≤ h n x ∧ h n x ≤ W) :
    ∃ (φ : ℕ → ℕ) (H : X → ℝ), StrictMono φ ∧ Measurable H ∧ (∀ x, 0 ≤ H x ∧ H x ≤ W) ∧
      ∀ ψ : X → ℝ, Integrable ψ ν →
        Tendsto (fun k => ∫ x, h (φ k) x * ψ x ∂ν) atTop (𝓝 (∫ x, H x * ψ x ∂ν)) := by
  have hLp : ∀ n, MemLp (h n) 2 ν := fun n =>
    MemLp.of_bound (hm n).aestronglyMeasurable W
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hb n x).1]; exact (hb n x).2)
  let u : ℕ → Lp ℝ 2 ν := fun n => (hLp n).toLp (h n)
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R :=
    ⟨_, fun n => Lp.norm_le_of_ae_bound (f := u n) (C := W) hW (by
      filter_upwards [(hLp n).coeFn_toLp] with x hx
      rw [hx, Real.norm_of_nonneg (hb n x).1]; exact (hb n x).2)⟩
  let toW : Lp ℝ 2 ν → WeakDual ℝ (Lp ℝ 2 ν) := fun F =>
    (WeakDual.toStrongDual.symm : StrongDual ℝ (Lp ℝ 2 ν) → _) (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν) F)
  have hmem : ∀ n, toW (u n) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 ν)) R := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, toW,
      LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    exact hR n
  obtain ⟨L, _, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 ν) 0 R hmem
  let K : Lp ℝ 2 ν := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm (WeakDual.toStrongDual L)
  -- convergence for functions in `L²`
  have hL2 : ∀ ψ : X → ℝ, MemLp ψ 2 ν →
      Tendsto (fun k => ∫ x, h (φ k) x * ψ x ∂ν) atTop (𝓝 (∫ x, K x * ψ x ∂ν)) := by
    intro ψ hψ
    have h1 : Tendsto (fun k => (toW (u (φ k))) (hψ.toLp ψ)) atTop (𝓝 (L (hψ.toLp ψ))) :=
      ((WeakDual.continuous_eval continuous_id (hψ.toLp ψ)).tendsto L).comp hlim
    have h2 : L (hψ.toLp ψ) = ∫ x, K x * ψ x ∂ν := by
      have h3 : L (hψ.toLp ψ) = (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν) K) (hψ.toLp ψ) := by simp [K]
      rw [h3, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with x hx
      simp [RCLike.inner_apply, mul_comm, hx]
    have h4 : ∀ k, (toW (u (φ k))) (hψ.toLp ψ) = ∫ x, h (φ k) x * ψ x ∂ν := by
      intro k
      have h5 : (toW (u (φ k))) (hψ.toLp ψ) = (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν) (u (φ k))) (hψ.toLp ψ) := rfl
      rw [h5, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hLp (φ k)).coeFn_toLp, hψ.coeFn_toLp] with x hx hx'
      simp only [RCLike.inner_apply, conj_trivial, u]
      rw [hx, hx', mul_comm]
    simp_rw [h4, h2] at h1
    exact h1
  have hKint : Integrable K ν := (Lp.memLp K).integrable one_le_two
  have hset : ∀ s : Set X, MeasurableSet s → Tendsto (fun k => ∫ x in s, h (φ k) x ∂ν) atTop (𝓝 (∫ x in s, K x ∂ν)) := by
    intro s hs
    have h1 := hL2 (s.indicator fun _ => 1) ((memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet)
    have h2 : ∀ F : X → ℝ, (∫ x, F x * s.indicator (fun _ => (1 : ℝ)) x ∂ν) = ∫ x in s, F x ∂ν := by
      intro F
      rw [← integral_indicator hs]
      congr 1; ext x
      by_cases hx : x ∈ s <;> simp [hx]
    simp_rw [h2] at h1
    exact h1
  have hint : ∀ n, Integrable (h n) ν := fun n => (hLp n).integrable one_le_two
  have hK0 : 0 ≤ᵐ[ν] K := ae_nonneg_of_forall_setIntegral_nonneg hKint fun s hs _ =>
    ge_of_tendsto' (hset s hs) fun k => integral_nonneg fun x => (hb _ x).1
  have hKW : 0 ≤ᵐ[ν] fun x => W - K x :=
    ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const W).sub hKint) fun s hs _ => by
      have h1 : (∫ x in s, (W - K x) ∂ν) = (∫ _ in s, W ∂ν) - ∫ x in s, K x ∂ν :=
        integral_sub (integrable_const W).integrableOn hKint.integrableOn
      rw [h1, sub_nonneg]
      exact le_of_tendsto' (hset s hs) fun k =>
        integral_mono (hint _).integrableOn (integrable_const W).integrableOn fun x => (hb _ x).2
  let K' : X → ℝ := (Lp.aestronglyMeasurable K).mk K
  have hK'm : Measurable K' := (Lp.aestronglyMeasurable K).stronglyMeasurable_mk.measurable
  let H : X → ℝ := fun x => max 0 (min W (K' x))
  have hHK : (K : X → ℝ) =ᵐ[ν] H := by
    filter_upwards [(Lp.aestronglyMeasurable K).ae_eq_mk, hK0, hKW] with x h1 h2 h3
    change K x = max 0 (min W (K' x))
    have h4 : K' x = K x := h1.symm
    simp only [Pi.zero_apply] at h2 h3
    rw [h4, min_eq_right (by linarith), max_eq_right h2]
  have hHb : ∀ x, 0 ≤ H x ∧ H x ≤ W := fun x => ⟨le_max_left _ _, max_le hW (min_le_left _ _)⟩
  have hHm : Measurable H := measurable_const.max (measurable_const.min hK'm)
  refine ⟨φ, H, hφ, hHm, hHb, fun ψ hψ => ?_⟩
  -- approximation of `ψ` by bounded functions
  have hbdd : ∀ F : X → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ W) → ∀ χ : X → ℝ, Integrable χ ν →
      Integrable (fun x => F x * χ x) ν ∧ |∫ x, F x * χ x ∂ν| ≤ W * ∫ x, |χ x| ∂ν := by
    intro F hF hFb χ hχ
    have h1 : Integrable (fun x => F x * χ x) ν :=
      (hχ.abs.const_mul W).mono' (hF.aestronglyMeasurable.mul hχ.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hFb x).1]
          exact mul_le_mul_of_nonneg_right (hFb x).2 (abs_nonneg _))
    refine ⟨h1, abs_integral_le_integral_abs.trans ?_⟩
    rw [← integral_const_mul]
    refine integral_mono h1.abs (hχ.abs.const_mul W) fun x => ?_
    simp only
    rw [abs_mul, abs_of_nonneg (hFb x).1]
    exact mul_le_mul_of_nonneg_right (hFb x).2 (abs_nonneg _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ', hψ', hψ'2⟩ : ∃ ψ' : X → ℝ, (∫ x, |ψ x - ψ' x| ∂ν) ≤ ε / (4 * (W + 1)) ∧ MemLp ψ' 2 ν := by
    have hε' : 0 < ε / (4 * (W + 1)) := by positivity
    obtain ⟨g, hg, hg'⟩ := (memLp_one_iff_integrable.mpr hψ).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
      (ENNReal.ofReal_pos.mpr hε').ne'
    refine ⟨g, ?_, g.memLp_of_isFiniteMeasure 2 ν⟩
    have h1 : Integrable (ψ - ⇑g) ν := hψ.sub (memLp_one_iff_integrable.mp hg')
    have h2 : ENNReal.ofReal (∫ x, |ψ x - g x| ∂ν) ≤ ENNReal.ofReal (ε / (4 * (W + 1))) := by
      rw [eLpNorm_one_eq_lintegral_enorm h1.aestronglyMeasurable] at hg
      refine le_trans (le_of_eq ?_) hg.le
      change ENNReal.ofReal (∫ x, |(ψ - ⇑g) x| ∂ν) = _
      rw [ofReal_integral_eq_lintegral_ofReal h1.abs (Eventually.of_forall fun _ => abs_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal_iff hε'.le).mp h2
  have hψ'i : Integrable ψ' ν := hψ'2.integrable one_le_two
  have hd : Integrable (fun x => ψ x - ψ' x) ν := hψ.sub hψ'i
  have h1 := hL2 ψ' hψ'2
  have h2 : (∫ x, K x * ψ' x ∂ν) = ∫ x, H x * ψ' x ∂ν :=
    integral_congr_ae (by filter_upwards [hHK] with x hx; rw [hx])
  rw [h2, Metric.tendsto_atTop] at h1
  obtain ⟨k₀, hk₀⟩ := h1 (ε / 2) (by positivity)
  refine ⟨k₀, fun k hk => ?_⟩
  have h3 := hk₀ k hk
  rw [Real.dist_eq] at h3 ⊢
  have hsplit : ∀ F : X → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ W) →
      (∫ x, F x * ψ x ∂ν) = (∫ x, F x * ψ' x ∂ν) + ∫ x, F x * (ψ x - ψ' x) ∂ν := by
    intro F hF hFb
    rw [← integral_add (hbdd F hF hFb ψ' hψ'i).1 (hbdd F hF hFb _ hd).1]
    congr 1; ext x; ring
  rw [hsplit _ (hm _) (hb _), hsplit H hHm hHb]
  have h4 := (hbdd _ (hm (φ k)) (hb _) _ hd).2
  have h5 := (hbdd H hHm hHb _ hd).2
  have h6 : W * (∫ x, |ψ x - ψ' x| ∂ν) < ε / 4 := by
    calc W * (∫ x, |ψ x - ψ' x| ∂ν) ≤ W * (ε / (4 * (W + 1))) := mul_le_mul_of_nonneg_left hψ' hW
      _ < (W + 1) * (ε / (4 * (W + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h4 h5
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- Weak-`*` compactness for a `σ`-finite measure. -/
lemma weak_star {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] {μ : Measure X}
    [SigmaFinite μ] {W : ℝ} (hW : 0 ≤ W) (h : ℕ → X → ℝ) (hm : ∀ n, Measurable (h n))
    (hb : ∀ n x, 0 ≤ h n x ∧ h n x ≤ W) :
    ∃ (φ : ℕ → ℕ) (H : X → ℝ), StrictMono φ ∧ Measurable H ∧ (∀ x, 0 ≤ H x ∧ H x ≤ W) ∧
      ∀ ψ : X → ℝ, Integrable ψ μ →
        Tendsto (fun k => ∫ x, h (φ k) x * ψ x ∂μ) atTop (𝓝 (∫ x, H x * ψ x ∂μ)) := by
  obtain ⟨e, he0, hem, he⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  let ν : Measure X := μ.withDensity fun x => (e x : ℝ≥0∞)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity (ne_top_of_lt he)
  obtain ⟨φ, H, hφ, hH, hHb, hlim⟩ := weak_star_finite (ν := ν) hW h hm hb
  refine ⟨φ, H, hφ, hH, hHb, fun ψ hψ => ?_⟩
  have he0' : ∀ x, (e x : ℝ) ≠ 0 := fun x => (NNReal.coe_pos.mpr (he0 x)).ne'
  have h1 : Integrable (fun x => (e x : ℝ)⁻¹ * ψ x) ν := by
    rw [integrable_withDensity_iff_integrable_smul hem]
    refine hψ.congr (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [mul_inv_cancel_left₀ (he0' x)]
  have h2 := hlim _ h1
  have h3 : ∀ F : X → ℝ, (∫ x, F x * ((e x : ℝ)⁻¹ * ψ x) ∂ν) = ∫ x, F x * ψ x ∂μ := by
    intro F
    rw [integral_withDensity_eq_integral_smul hem]
    congr 1; ext x
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_comm (e x : ℝ) (F x), mul_assoc (F x), mul_inv_cancel₀ (he0' x), mul_one]
  simp_rw [h3] at h2
  exact h2

/-! ### Transport of the limit -/

/-- The solution of the free transport equation with the datum `⟨v⟩^{-p} H`. -/
noncomputable def adv (p : ℝ) (H : Phase → ℝ) (t : ℝ) (z : Phase) : ℝ := ang z.2 ^ (-p) * H (sh (-t) z)

lemma adv_sh (p : ℝ) (H : Phase → ℝ) (t : ℝ) (z : Phase) : adv p H t (sh t z) = ang z.2 ^ (-p) * H z := by
  unfold adv; rw [sh_add, add_neg_cancel, sh_zero, sh_snd]

lemma adv_meas (p : ℝ) {H : Phase → ℝ} (hH : Measurable H) : Measurable (Function.uncurry (adv p H)) := by
  unfold adv Function.uncurry
  exact ((measurable_ang'.comp measurable_snd.snd).pow_const _).mul
    (hH.comp (measurable_sh_uncurry.comp (measurable_fst.neg.prodMk measurable_snd)))

lemma adv_bound {p W : ℝ} {H : Phase → ℝ} (hH : ∀ z, 0 ≤ H z ∧ H z ≤ W) (t : ℝ) (z : Phase) :
    0 ≤ adv p H t z ∧ ang z.2 ^ p * adv p H t z ≤ W := by
  have h1 : 0 < ang z.2 ^ (-p) := Real.rpow_pos_of_pos (ang_pos _) _
  refine ⟨mul_nonneg h1.le (hH _).1, ?_⟩
  unfold adv
  rw [← mul_assoc, ← Real.rpow_add (ang_pos _), add_neg_cancel, Real.rpow_zero, one_mul]
  exact (hH _).2

lemma adv_le {p W : ℝ} (hp : 0 ≤ p) {H : Phase → ℝ} (hH : ∀ z, 0 ≤ H z ∧ H z ≤ W) (t : ℝ) (z : Phase) :
    0 ≤ adv p H t z ∧ adv p H t z ≤ W := by
  obtain ⟨h1, h2⟩ := adv_bound (p := p) hH t z
  exact ⟨h1, (le_mul_of_one_le_left h1 (Real.one_le_rpow (one_le_ang _) hp)).trans h2⟩

lemma core_ang_neg_le_one' {p : ℝ} (hp : 0 ≤ p) (v : Vec3) : ang v ^ (-p) ≤ 1 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (neg_nonpos.mpr hp)

/-- Transport preserves the weak convergence. -/
lemma adv_weak {p W : ℝ} (hp : 0 ≤ p) {h : ℕ → Phase → ℝ} {H : Phase → ℝ} (hm : ∀ n, Measurable (h n))
    (hH : Measurable H) (hb : ∀ n z, 0 ≤ h n z ∧ h n z ≤ W) (hHb : ∀ z, 0 ≤ H z ∧ H z ≤ W)
    (hlim : ∀ ψ : Phase → ℝ, Integrable ψ volume →
      Tendsto (fun k => ∫ z, h k z * ψ z) atTop (𝓝 (∫ z, H z * ψ z)))
    (ψ : ℝ × Phase → ℝ) (hψ : IntegrableOn ψ (Ioo (0 : ℝ) 1 ×ˢ univ) volume) :
    Tendsto (fun n => ∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), adv p (h n) q.1 q.2 * ψ q) atTop
      (𝓝 (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), adv p H q.1 q.2 * ψ q)) := by
  let μI : Measure (ℝ × Phase) := ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure Phase)
  have hμI : (volume : Measure (ℝ × Phase)).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) = μI := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hψI : Integrable ψ μI := by rwa [IntegrableOn, hμI] at hψ
  let SM : ℝ × Phase → ℝ × Phase := fun q => (q.1, sh q.1 q.2)
  have hSM : MeasurePreserving SM μI μI :=
    (MeasurePreserving.id _).skew_product (g := sh) measurable_sh_uncurry
      (Eventually.of_forall fun t => (sh_mp t).map_eq)
  have hψS : Integrable (fun q => ψ (SM q)) μI := hSM.integrable_comp_of_integrable hψI
  let Ψ : Phase → ℝ := fun z => ang z.2 ^ (-p) * ∫ t in Ioo (0 : ℝ) 1, ψ (SM (t, z))
  have hangm : Measurable (fun z : Phase => ang z.2 ^ (-p)) := (measurable_ang'.comp measurable_snd).pow_const _
  have hang1 : ∀ v : Vec3, 0 ≤ ang v ^ (-p) ∧ ang v ^ (-p) ≤ 1 := fun v =>
    ⟨Real.rpow_nonneg (ang_pos v).le _, core_ang_neg_le_one' hp v⟩
  have hΨ : Integrable Ψ volume := by
    have h1 : Integrable (fun z : Phase => ∫ t in Ioo (0 : ℝ) 1, ψ (SM (t, z))) volume := hψS.integral_prod_right
    refine h1.norm.mono' (hangm.aestronglyMeasurable.mul h1.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hang1 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hang1 _).2
  have hform : ∀ k : Phase → ℝ, Measurable k → (∀ z, 0 ≤ k z ∧ k z ≤ W) →
      (∫ q in Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase), adv p k q.1 q.2 * ψ q) = ∫ z, k z * Ψ z := by
    intro k hk hkb
    rw [hμI]
    have hmeas : AEStronglyMeasurable (fun q : ℝ × Phase => adv p k q.1 q.2 * ψ q) μI :=
      (adv_meas p hk).aestronglyMeasurable.mul hψI.aestronglyMeasurable
    have h1 : (∫ q, adv p k q.1 q.2 * ψ q ∂μI) = ∫ q, adv p k (SM q).1 (SM q).2 * ψ (SM q) ∂μI := by
      conv_lhs => rw [← hSM.map_eq]
      rw [integral_map hSM.measurable.aemeasurable (by rw [hSM.map_eq]; exact hmeas)]
    have h2 : Integrable (fun q : ℝ × Phase => (ang q.2.2 ^ (-p) * k q.2) * ψ (SM q)) μI := by
      refine (hψS.norm.const_mul W).mono' (((hangm.comp measurable_snd).mul
        (hk.comp measurable_snd)).aestronglyMeasurable.mul hψS.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (hang1 _).1 (hkb _).1)]
      exact (mul_le_of_le_one_left (hkb _).1 (hang1 _).2).trans (hkb _).2
    rw [h1]
    simp only [SM, adv_sh]
    rw [integral_prod_symm _ h2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_const_mul]
    simp only [Ψ, SM]
    ring
  simp_rw [hform _ (hm _) (hb _)]
  rw [hform H hH hHb]
  exact hlim Ψ hΨ

/-- **Averages in the velocity** converge strongly. -/
lemma adv_avg (hA : GLPSLine) {p W : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ W) {h : ℕ → Phase → ℝ} {H : Phase → ℝ}
    (hm : ∀ n, Measurable (h n)) (hH : Measurable H) (hb : ∀ n z, 0 ≤ h n z ∧ h n z ≤ W)
    (hHb : ∀ z, 0 ≤ H z ∧ H z ≤ W)
    (hlim : ∀ ψ : Phase → ℝ, Integrable ψ volume →
      Tendsto (fun k => ∫ z, h k z * ψ z) atTop (𝓝 (∫ z, H z * ψ z)))
    (φ : Vec3 → ℝ) (L : ℝ) (hφ : Continuous φ) (hφ' : HasCompactSupport φ) :
    Tendsto (fun n => ∫⁻ q in Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioo (-L) L,
      ENNReal.ofReal |∫ v : Vec3, (adv p (h n) q.1 (q.2, v) - adv p H q.1 (q.2, v)) * φ v|) atTop (𝓝 0) := by
  refine hA W hW (fun n => adv p (h n)) (adv p H) (fun n => adv_meas p (hm n)) (adv_meas p hH)
    (fun n t z => adv_le hp (hb n) t z) (adv_le hp hHb) (fun n => Eventually.of_forall fun z t _ => ?_)
    (adv_weak hp hm hH hb hHb hlim) φ L hφ hφ'
  have h1 : adv p (h n) 0 z = ang z.2 ^ (-p) * h n z := by
    have := adv_sh p (h n) 0 z
    rwa [sh_zero] at this
  rw [h1]
  exact adv_sh p (h n) t z

end GasFollowsEuler.GoodTimesAux

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 800000

private lemma sq_logMean_facts {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    0 < logMean y z ∧ logMean y z ≤ (y + z) / 2 ∧
    (y - z) * Real.log (y / z) = (z - y) ^ 2 / logMean y z := by
  by_cases he : y = z
  · subst z
    rw [show logMean y y = y by simp [logMean]]
    exact ⟨hy, by linarith, by simp⟩
  have hb : ¬ (y ≤ 0 ∨ z ≤ 0) :=
    not_or.mpr ⟨hy.not_ge, hz.not_ge⟩
  have hm : logMean y z = (z - y) / (Real.log z - Real.log y) := by
    rw [logMean, if_neg he, if_neg hb]
  have hl : 0 < logMean y z := by
    rw [hm]
    rcases lt_or_gt_of_ne he with h | h
    · exact div_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hy h))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (Real.log_lt_log hz h))
  have hn : Real.log z - Real.log y ≠ 0 := by
    intro h
    rw [hm, h, div_zero] at hl
    exact (lt_irrefl _ hl)
  have hprod :
      (y - z) * Real.log (y / z) * logMean y z = (z - y) ^ 2 := by
    rw [Real.log_div hy.ne' hz.ne', hm]
    field_simp
    <;> ring
  have hp : 0 < (y - z) * Real.log (y / z) := by
    apply lt_of_not_ge
    intro h
    have h' := mul_nonpos_of_nonpos_of_nonneg h hl.le
    rw [hprod] at h'
    have hne : z - y ≠ 0 := sub_ne_zero.mpr (fun hzy => he hzy.symm)
    exact (sq_pos_of_ne_zero hne).not_ge h'
  refine ⟨hl, ?_, (eq_div_iff hl.ne').mpr hprod⟩
  apply le_of_mul_le_mul_left _ hp
  rw [hprod]
  nlinarith only [two_mul_sub_sq_le_entropy_prod hy hz]

private lemma sq_algebra {θ m a : ℝ} (hθ : 0 < θ) (hm : 0 < m)
    (hma : m ≤ a / 2) (x d : ℝ) :
    θ * ((x - m * (d / θ)) ^ 2 / m) ≤
      θ * (x ^ 2 / m) + 2 * (-d * x) + (2 * θ)⁻¹ * (a * d ^ 2) ∧
    x ^ 2 / m ≤ 2 * ((x - m * (d / θ)) ^ 2 / m) +
      (θ ^ 2)⁻¹ * (a * d ^ 2) := by
  have ha : 2 * m * d ^ 2 ≤ a * d ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  constructor
  · calc
      _ = θ * (x ^ 2 / m) + 2 * (-d * x) +
          (2 * θ)⁻¹ * (2 * m * d ^ 2) := by
            field_simp
            <;> ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity))
  · calc
      _ ≤ x ^ 2 / m + (x - 2 * m * (d / θ)) ^ 2 / m :=
        le_add_of_nonneg_right (by positivity)
      _ = 2 * ((x - m * (d / θ)) ^ 2 / m) +
          (θ ^ 2)⁻¹ * (2 * m * d ^ 2) := by
            field_simp
            <;> ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by positivity))

private lemma sq_pointwise {r y z θ d : ℝ} (hr : 0 ≤ r) (hθ : 0 < θ)
    (hf : ENNReal.ofReal r * dissipTerm y z ≠ ⊤) :
    ENNReal.ofReal r * sqTerm y z (d / θ) ≠ ⊤ ∧
    θ * (ENNReal.ofReal r * sqTerm y z (d / θ)).toReal ≤
      θ * (ENNReal.ofReal r * dissipTerm y z).toReal +
        2 * (r * (-d) * (z - y)) +
        (2 * θ)⁻¹ * (r * y * d ^ 2 + r * z * d ^ 2) ∧
    (ENNReal.ofReal r * dissipTerm y z).toReal ≤
      2 * (ENNReal.ofReal r * sqTerm y z (d / θ)).toReal +
        (θ ^ 2)⁻¹ * (r * y * d ^ 2 + r * z * d ^ 2) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp
  by_cases hv : y = 0 ∧ z = 0
  · rcases hv with ⟨rfl, rfl⟩
    simp [sqTerm, dissipTerm]
  by_cases hb : y ≤ 0 ∨ z ≤ 0
  · rw [dissipTerm, if_neg hv, if_pos hb,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne'] at hf
    exact (hf rfl).elim
  have hy : 0 < y := lt_of_not_ge (fun h => hb (Or.inl h))
  have hz : 0 < z := lt_of_not_ge (fun h => hb (Or.inr h))
  obtain ⟨hm, hma, hd⟩ := sq_logMean_facts hy hz
  obtain ⟨h₁, h₂⟩ := sq_algebra hθ hm hma (z - y) d
  have hd0 : 0 ≤ (z - y) ^ 2 / logMean y z :=
    div_nonneg (sq_nonneg _) hm.le
  have hs0 : 0 ≤ (z - y - logMean y z * (d / θ)) ^ 2 / logMean y z :=
    div_nonneg (sq_nonneg _) hm.le
  rw [sqTerm, if_neg hv, if_neg hb, dissipTerm, if_neg hv, if_neg hb, hd]
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_, ?_⟩
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal hd0, ENNReal.toReal_ofReal hs0]
    linarith only [mul_le_mul_of_nonneg_left h₁ hr.le]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal hd0, ENNReal.toReal_ofReal hs0]
    linarith only [mul_le_mul_of_nonneg_left h₂ hr.le]

private lemma sq_meas_logMean {α : Type*} [MeasurableSpace α]
    {y z : α → ℝ} (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun x => logMean (y x) (z x)) := by
  have h0 : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold logMean
  refine Measurable.ite (measurableSet_eq_fun hy hz) hy ?_
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_le hy h0).union (measurableSet_le hz h0)
  · exact (hz.sub hy).div ((Real.measurable_log.comp hz).sub
      (Real.measurable_log.comp hy))

private lemma sq_meas_dissipTerm {α : Type*} [MeasurableSpace α]
    {y z : α → ℝ} (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun x => dissipTerm (y x) (z x)) := by
  have h0 : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold dissipTerm
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_eq_fun hy h0).inter (measurableSet_eq_fun hz h0)
  · refine Measurable.ite ?_ measurable_const ?_
    · exact (measurableSet_le hy h0).union (measurableSet_le hz h0)
    · exact ((hy.sub hz).mul (Real.measurable_log.comp (hy.div hz))).ennreal_ofReal

private lemma sq_meas_sqTerm {α : Type*} [MeasurableSpace α]
    {y z d : α → ℝ} (hy : Measurable y) (hz : Measurable z) (hd : Measurable d) :
    Measurable (fun x => sqTerm (y x) (z x) (d x)) := by
  have h0 : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  have hl := sq_meas_logMean hy hz
  unfold sqTerm
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_eq_fun hy h0).inter (measurableSet_eq_fun hz h0)
  · refine Measurable.ite ?_ measurable_const ?_
    · exact (measurableSet_le hy h0).union (measurableSet_le hz h0)
    · exact ((((hz.sub hy).sub (hl.mul hd)).pow_const 2).div hl).ennreal_ofReal

private abbrev SqPoint := (Vec3 × Vec3) × Sphere2

private noncomputable def sqRate (q : SqPoint) : ℝ :=
  ‖q.1.1 - q.1.2‖

private noncomputable def sqY (g : Vec3 → ℝ) (q : SqPoint) : ℝ :=
  g q.1.1 * g q.1.2

private noncomputable def sqZ (g : Vec3 → ℝ) (q : SqPoint) : ℝ :=
  g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)

private noncomputable def sqDelta (φ : Vec3 → ℝ) (q : SqPoint) : ℝ :=
  collDiff φ q.1.1 q.1.2 q.2.1

private noncomputable def sqB (φ g : Vec3 → ℝ) (q : SqPoint) : ℝ :=
  sqRate q * (-sqDelta φ q) * (sqZ g q - sqY g q)

private noncomputable def sqU (φ g : Vec3 → ℝ) (q : SqPoint) : ℝ :=
  sqRate q * sqY g q * sqDelta φ q ^ 2

private noncomputable def sqV (φ g : Vec3 → ℝ) (q : SqPoint) : ℝ :=
  sqRate q * sqZ g q * sqDelta φ q ^ 2

private noncomputable def sqD (g : Vec3 → ℝ) (q : SqPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (sqRate q) * dissipTerm (sqY g q) (sqZ g q)

private noncomputable def sqS (θ : ℝ) (φ g : Vec3 → ℝ) (q : SqPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (sqRate q) * sqTerm (sqY g q) (sqZ g q) (sqDelta φ q / θ)

private lemma sq_meas_delta {φ : Vec3 → ℝ} (hφ : Measurable φ) :
    Measurable (sqDelta φ) := by
  unfold sqDelta collDiff vPost wPost
  fun_prop

private lemma sq_meas_terms {φ g : Vec3 → ℝ} (θ : ℝ)
    (hg : Measurable g) (hφ : Measurable φ) :
    Measurable (sqD g) ∧ Measurable (sqS θ φ g) := by
  have hr : Measurable sqRate := by
    unfold sqRate
    fun_prop
  have hy : Measurable (sqY g) := by
    unfold sqY
    fun_prop
  have hz : Measurable (sqZ g) := by
    unfold sqZ vPost wPost
    fun_prop
  have hd : Measurable (fun q => sqDelta φ q / θ) :=
    (sq_meas_delta hφ).div measurable_const
  exact ⟨hr.ennreal_ofReal.mul (sq_meas_dissipTerm hy hz),
    hr.ennreal_ofReal.mul (sq_meas_sqTerm hy hz hd)⟩

private lemma sq_fubini (F : SqPoint → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, F q ∂collMeasure) =
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F ((v, w), σ) ∂sphereProb := by
  have hm : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ, F (p, σ) ∂sphereProb) :=
    hF.lintegral_prod_right'
  rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_prod _ hm.aemeasurable

private lemma sq_one_le_ang_sq (v : Vec3) : 1 ≤ ang v ^ 2 := by
  rw [ang_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma sq_weak {p W K : ℝ} (hp : 6 < p) {g φ : Vec3 → ℝ}
    (hg : VelAdm p W g) (hφ : Measurable φ) (hφb : ∀ v, |φ v| ≤ K) :
    Integrable (sqB φ g) collMeasure ∧
    (∫ v, Q g v * φ v) = (1 / 4 : ℝ) * ∫ q, sqB φ g q ∂collMeasure := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hφb 0)
  have hW : 0 ≤ max W 0 := le_max_right _ _
  have hg' : weightedSupENNVel p g ≤ ENNReal.ofReal (max W 0) :=
    hg.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb : ∀ v, |φ v| ≤ K * ang v ^ 2 := fun v =>
    (hφb v).trans (le_mul_of_one_le_right hK (sq_one_le_ang_sq v))
  obtain ⟨_, hi, he⟩ :=
    integral_mul_Q_eq_quarter hp hW hK hg.meas hφ hg.nonneg hg' hb
  have hfun :
      (fun q : SqPoint =>
        ‖q.1.1 - q.1.2‖ *
          (φ q.1.1 + φ q.1.2 - φ (vPost q.1.1 q.1.2 q.2.1) -
            φ (wPost q.1.1 q.1.2 q.2.1)) *
          (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) -
            g q.1.1 * g q.1.2)) = sqB φ g := by
    funext q
    unfold sqB sqRate sqDelta sqZ sqY collDiff
    ring
  rw [hfun] at hi he
  refine ⟨hi, ?_⟩
  calc
    (∫ v, Q g v * φ v) = ∫ v, φ v * Q g v := by
      apply integral_congr_ae
      exact Eventually.of_forall fun v => mul_comm _ _
    _ = _ := he

private lemma sq_delta_bound {K : ℝ} {φ : Vec3 → ℝ}
    (hφb : ∀ v, |φ v| ≤ K) (q : SqPoint) :
    |sqDelta φ q| ≤ 4 * K := by
  have h₁ := abs_le.mp (hφb q.1.1)
  have h₂ := abs_le.mp (hφb q.1.2)
  have h₃ := abs_le.mp (hφb (vPost q.1.1 q.1.2 q.2.1))
  have h₄ := abs_le.mp (hφb (wPost q.1.1 q.1.2 q.2.1))
  unfold sqDelta collDiff
  apply abs_le.mpr
  constructor <;> linarith

private lemma sq_times_delta {K : ℝ} {φ : Vec3 → ℝ} {f : SqPoint → ℝ}
    (hf : Integrable f collMeasure) (hφ : Measurable φ)
    (hφb : ∀ v, |φ v| ≤ K) :
    Integrable (fun q => f q * sqDelta φ q ^ 2) collMeasure := by
  have hm : Measurable (fun q => sqDelta φ q ^ 2) :=
    (sq_meas_delta hφ).pow_const 2
  refine (hf.norm.mul_const ((4 * K) ^ 2)).mono'
    (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with q
  change ‖f q * sqDelta φ q ^ 2‖ ≤ ‖f q‖ * (4 * K) ^ 2
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (sq_delta_bound hφb q) 2
  rwa [sq_abs] at h

private lemma sq_quad_terms {p W K : ℝ} (hp : 6 < p) {g φ : Vec3 → ℝ}
    (hg : VelAdm p W g) (hφ : Measurable φ) (hφb : ∀ v, |φ v| ≤ K) :
    Integrable (sqU φ g) collMeasure ∧ Integrable (sqV φ g) collMeasure ∧
    (∫ q, sqV φ g q ∂collMeasure) = ∫ q, sqU φ g q ∂collMeasure := by
  have hW : 0 ≤ max W 0 := le_max_right _ _
  have hg' : weightedSupENNVel p g ≤ ENNReal.ofReal (max W 0) :=
    hg.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have htest : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 := by
    intro v
    simpa only [abs_one, one_mul] using sq_one_le_ang_sq v
  obtain ⟨hpost, hpre, _⟩ :=
    integrable_mul_Qplus_and_loss (ψ := fun _ => 1) hp hW hW
      zero_le_one hg.meas hg.meas measurable_const hg.nonneg hg.nonneg hg' hg' htest
  simp only [abs_one, mul_one] at hpre hpost
  have hu : Integrable (sqU φ g) collMeasure :=
    sq_times_delta (f := fun q => sqRate q * sqY g q) hpre hφ hφb
  have hv : Integrable (sqV φ g) collMeasure :=
    sq_times_delta (f := fun q => sqRate q * sqZ g q) hpost hφ hφb
  refine ⟨hu, hv, ?_⟩
  have hgm := hg.meas
  have hex := collision_exchange_integral
    (fun v w a b => g v * g w * (φ a + φ b - φ v - φ w) ^ 2)
    (by fun_prop)
    (by
      refine hu.congr (Eventually.of_forall fun q => ?_)
      exact mul_assoc (sqRate q) (sqY g q) (sqDelta φ q ^ 2))
  refine Eq.trans ?_ (hex.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with q
    unfold sqV sqRate sqZ sqDelta collDiff
    ring
  · apply integral_congr_ae
    filter_upwards with q
    exact (mul_assoc (sqRate q) (sqY g q) (sqDelta φ q ^ 2)).symm

private lemma sq_real_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ≥0∞} (hm : Measurable F)
    (hf : ∀ᵐ x ∂μ, F x ≠ ⊤) :
    (Integrable (fun x => (F x).toReal) μ ↔ (∫⁻ x, F x ∂μ) ≠ ⊤) ∧
    (∫ x, (F x).toReal ∂μ) = (∫⁻ x, F x ∂μ).toReal := by
  have he : (∫⁻ x, ‖(F x).toReal‖ₑ ∂μ) = ∫⁻ x, F x ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]
  have hiff : HasFiniteIntegral (fun x => (F x).toReal) μ ↔
      (∫⁻ x, F x ∂μ) ≠ ⊤ := by
    change (∫⁻ x, ‖(F x).toReal‖ₑ ∂μ) < ⊤ ↔ _
    rw [he, lt_top_iff_ne_top]
  constructor
  · exact ⟨fun h => hiff.mp h.hasFiniteIntegral,
      fun h => ⟨hm.ennreal_toReal.aestronglyMeasurable, hiff.mpr h⟩⟩
  · have hn : ∀ᵐ x ∂μ, 0 ≤ (F x).toReal :=
      Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hn hm.ennreal_toReal.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    exact ENNReal.ofReal_toReal hx

private lemma sq_integrate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {θ : ℝ} (hθ : 0 < θ) {D S : α → ℝ≥0∞} {B U V : α → ℝ}
    (hd : Measurable D) (hs : Measurable S)
    (hD : (∫⁻ q, D q ∂μ) ≠ ⊤)
    (hB : Integrable B μ) (hU : Integrable U μ) (hV : Integrable V μ)
    (hp : ∀ q, D q ≠ ⊤ →
      S q ≠ ⊤ ∧
      θ * (S q).toReal ≤ θ * (D q).toReal + 2 * B q +
        (2 * θ)⁻¹ * (U q + V q) ∧
      (D q).toReal ≤ 2 * (S q).toReal + (θ ^ 2)⁻¹ * (U q + V q)) :
    (∫⁻ q, S q ∂μ) ≠ ⊤ ∧
    θ * (∫⁻ q, S q ∂μ).toReal ≤
      θ * (∫⁻ q, D q ∂μ).toReal + 2 * (∫ q, B q ∂μ) +
        (2 * θ)⁻¹ * ((∫ q, U q ∂μ) + (∫ q, V q ∂μ)) ∧
    (∫⁻ q, D q ∂μ).toReal ≤
      2 * (∫⁻ q, S q ∂μ).toReal +
        (θ ^ 2)⁻¹ * ((∫ q, U q ∂μ) + (∫ q, V q ∂μ)) := by
  have hdf : ∀ᵐ q ∂μ, D q ≠ ⊤ :=
    (ae_lt_top hd hD).mono fun _ h => h.ne
  have hgood := hdf.mono fun q hq => hp q hq
  have hsf : ∀ᵐ q ∂μ, S q ≠ ⊤ := hgood.mono fun _ h => h.1
  obtain ⟨hid, hed⟩ := sq_real_integral hd hdf
  obtain ⟨his, hes⟩ := sq_real_integral hs hsf
  have hiD : Integrable (fun q => (D q).toReal) μ := hid.mpr hD
  have hsum : Integrable (fun q => U q + V q) μ := hU.add hV
  have hbase : Integrable (fun q => θ * (D q).toReal + 2 * B q) μ :=
    (hiD.const_mul θ).add (hB.const_mul 2)
  have hright : Integrable (fun q =>
      θ * (D q).toReal + 2 * B q + (2 * θ)⁻¹ * (U q + V q)) μ :=
    hbase.add (hsum.const_mul (2 * θ)⁻¹)
  have hiS : Integrable (fun q => (S q).toReal) μ := by
    refine (hright.div_const θ).mono' hs.ennreal_toReal.aestronglyMeasurable ?_
    filter_upwards [hgood] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    apply (le_div_iff₀ hθ).mpr
    rw [mul_comm]
    exact hq.2.1
  have h₁ := integral_mono_ae (hiS.const_mul θ) hright
    (hgood.mono fun _ h => h.2.1)
  have hright₂ : Integrable (fun q =>
      2 * (S q).toReal + (θ ^ 2)⁻¹ * (U q + V q)) μ :=
    (hiS.const_mul 2).add (hsum.const_mul (θ ^ 2)⁻¹)
  have h₂ := integral_mono_ae hiD hright₂
    (hgood.mono fun _ h => h.2.2)
  rw [integral_add hbase (hsum.const_mul (2 * θ)⁻¹),
    integral_add (hiD.const_mul θ) (hB.const_mul 2)] at h₁
  rw [integral_add (hiS.const_mul 2) (hsum.const_mul (θ ^ 2)⁻¹)] at h₂
  simp only [integral_const_mul, integral_add hU hV, hed, hes] at h₁ h₂
  exact ⟨his.mp hiS, h₁, h₂⟩

private lemma sq_scale {θ d s b a : ℝ} (hθ : 0 < θ)
    (h₁ : θ * s ≤ θ * d + 2 * b + (2 * θ)⁻¹ * (a + a))
    (h₂ : d ≤ 2 * s + (θ ^ 2)⁻¹ * (a + a)) :
    θ * ((1 / 4 : ℝ) * s) ≤
      θ * ((1 / 4 : ℝ) * d) + 2 * ((1 / 4 : ℝ) * b) + (4 * θ)⁻¹ * a ∧
    (1 / 4 : ℝ) * d ≤
      2 * ((1 / 4 : ℝ) * s) + 2 / θ * ((4 * θ)⁻¹ * a) := by
  constructor
  · calc
      _ = (1 / 4 : ℝ) * (θ * s) := by ring
      _ ≤ (1 / 4 : ℝ) * (θ * d + 2 * b + (2 * θ)⁻¹ * (a + a)) :=
        mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = _ := by
        field_simp
        <;> ring
  · calc
      _ ≤ (1 / 4 : ℝ) * (2 * s + (θ ^ 2)⁻¹ * (a + a)) :=
        mul_le_mul_of_nonneg_left h₂ (by norm_num)
      _ = _ := by
        field_simp
        <;> ring

/-- **Lemma 2.4, first part:** the square in the entropy production is completed. -/
theorem complete_square {p W θb K : ℝ} (hp : 6 < p) (hθ : 0 < θb) {g φ : Vec3 → ℝ} (hg : VelAdm p W g)
    (hφ : Measurable φ) (hφb : ∀ v, |φ v| ≤ K) (hD : entProd g ≠ ⊤) :
    entProdCorr θb φ g ≠ ⊤ ∧
    θb * (entProdCorr θb φ g).toReal ≤
      θb * (entProd g).toReal + 2 * (∫ v, Q g v * φ v) + quadForm θb φ g ∧
    (entProd g).toReal ≤ 2 * (entProdCorr θb φ g).toReal + 2 / θb * quadForm θb φ g := by
  obtain ⟨hd, hs⟩ := sq_meas_terms θb hg.meas hφ
  have hprod : entProd g =
      (1 / 4 : ℝ≥0∞) * ∫⁻ q, sqD g q ∂collMeasure := by
    rw [sq_fubini _ hd]
    rfl
  have hcorr : entProdCorr θb φ g =
      (1 / 4 : ℝ≥0∞) * ∫⁻ q, sqS θb φ g q ∂collMeasure := by
    rw [sq_fubini _ hs]
    rfl
  have hquad : quadForm θb φ g =
      (4 * θb)⁻¹ * ∫ q, sqU φ g q ∂collMeasure := by
    rfl
  have hc : (1 / 4 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    rw [ENNReal.toReal_div]
    norm_num
  have hc0 : (1 / 4 : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hc
    norm_num at hc
  have hct : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hc
    norm_num at hc
  have hdf : (∫⁻ q, sqD g q ∂collMeasure) ≠ ⊤ := by
    intro h
    apply hD
    rw [hprod, h, ENNReal.mul_top hc0]
  obtain ⟨hB, hweak⟩ := sq_weak hp hg hφ hφb
  obtain ⟨hU, hV, hVU⟩ := sq_quad_terms hp hg hφ hφb
  obtain ⟨hsf, h₁, h₂⟩ :=
    sq_integrate hθ hd hs hdf hB hU hV
      (fun q hq => sq_pointwise (r := sqRate q) (y := sqY g q)
        (z := sqZ g q) (d := sqDelta φ q) (norm_nonneg _) hθ hq)
  rw [hVU] at h₁ h₂
  rw [hcorr, hprod, hweak, hquad]
  refine ⟨ENNReal.mul_ne_top hct hsf, ?_⟩
  simp only [ENNReal.toReal_mul, hc]
  exact sq_scale hθ h₁ h₂

end GasFollowsEuler

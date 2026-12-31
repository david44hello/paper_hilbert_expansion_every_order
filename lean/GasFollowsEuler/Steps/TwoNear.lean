-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBig

public import GasFollowsEuler.Steps.LinInverse

import GasFollowsEuler.Steps.TwoNearAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# Near equilibrium (Lemma 7.6)

For a normal function with `𝔇(g) ≤ R^{-16}` there is one Maxwellian near `M^♮` with the same moments on the ball `|v| ≤ R`.
The distance to it, the entropy flux and the linear parts of the heat flux and of the stress have bounds by `𝔇(g)`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- (7.8): on the ball `|v| ≤ R` the functions `g` and `M` have the same integrals with `1`, `v` and `|v|²`. -/
def SameMoments (R : ℝ) (g M : Vec3 → ℝ) : Prop :=
  (∫ v in Metric.closedBall (0 : Vec3) R, (g v - M v)) = 0 ∧
  (∫ v in Metric.closedBall (0 : Vec3) R, (g v - M v) • v) = 0 ∧
  (∫ v in Metric.closedBall (0 : Vec3) R, (g v - M v) * ‖v‖ ^ 2) = 0

/-- The distance of the parameters of `maxwellian a U θ` from the ones of `M^♮`. -/
noncomputable def natDist (a : ℝ) (U : Vec3) (θ : ℝ) : ℝ := |a - 1| + ‖U‖ + |θ - natTemp|

/-- The bounds (7.9) to (7.12) for `g` and the Maxwellian `M` with the density `a`, the mean velocity `U` and the temperature
`θ`, where `𝖼 = v - U`. The number `E` stands for the error `C_N R^{-N}`. -/
structure NearBounds (C R E : ℝ) (g : Vec3 → ℝ) (a : ℝ) (U : Vec3) (θ : ℝ) : Prop where
  /-- (7.9) -/
  dist : (∫ v in Metric.closedBall (0 : Vec3) R, ang v ^ 4 * |g v - maxwellian a U θ v|) ≤
    C * R ^ 3 * Real.sqrt (entProd g).toReal + E
  /-- (7.10) -/
  ent : (∫ v in Metric.closedBall (0 : Vec3) R, ang v * relDensity (g v) (maxwellian a U θ v)) ≤
    C * R ^ 12 * (entProd g).toReal + E
  /-- (7.11) -/
  flux : |entFlux g + (2 * θ)⁻¹ * ∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v| ≤
    C * R ^ 12 * (entProd g).toReal + E
  /-- (7.12) -/
  linear : |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v| +
      |∫ v in Metric.closedBall (0 : Vec3) R, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * g v| +
      (|∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 1 - U 1) * g v| +
        |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 2 - U 2) * g v|) ≤
    C * Real.sqrt (entProd g).toReal + E

private abbrev TNParam := ℝ × Vec3 × ℝ

private noncomputable abbrev tnμ (R : ℝ) : Measure Vec3 :=
  volume.restrict (Metric.closedBall (0 : Vec3) R)

private noncomputable def tnT (p : TNParam) (v : Vec3) : ℝ :=
  p.1 + inner ℝ p.2.1 v + p.2.2 * ‖v‖ ^ 2

private noncomputable def tnZ (p : TNParam) (v : Vec3) : ℝ :=
  Real.exp (tnT p v)

private noncomputable def tnPref (θ : ℝ) : ℝ :=
  (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)

private noncomputable def tnEncode (a : ℝ) (U : Vec3) (θ : ℝ) : TNParam :=
  (Real.log (a * tnPref θ) - ‖U‖ ^ 2 / (2 * θ), θ⁻¹ • U, -(2 * θ)⁻¹)

private noncomputable def tnDecode (p : TNParam) : TNParam :=
  let θ := -(2 * p.2.2)⁻¹
  let U := θ • p.2.1
  (Real.exp (p.1 + ‖U‖ ^ 2 / (2 * θ)) / tnPref θ, U, θ)

private noncomputable def tnBase : TNParam :=
  tnEncode 1 0 natTemp

private noncomputable def tnPair (R : ℝ) (f : Vec3 → ℝ) (d : TNParam) : ℝ :=
  ∫ v, f v * tnT d v ∂tnμ R

private noncomputable def tnLoss (R : ℝ) (g : Vec3 → ℝ) (p : TNParam) : ℝ :=
  ∫ v, tnZ p v - g v * tnT p v ∂tnμ R

private noncomputable def tnGapFn (p q : TNParam) (v : Vec3) : ℝ :=
  tnZ q v - tnZ p v - tnZ p v * tnT (q - p) v

private noncomputable def tnGap (R : ℝ) (p q : TNParam) : ℝ :=
  ∫ v, tnGapFn p q v ∂tnμ R

private lemma tn_pref_pos {θ : ℝ} (hθ : 0 < θ) : 0 < tnPref θ := by
  unfold tnPref
  positivity

private lemma tnT_sub (p q : TNParam) (v : Vec3) :
    tnT (p - q) v = tnT p v - tnT q v := by
  simp only [tnT, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

private lemma tnT_smul (t : ℝ) (p : TNParam) (v : Vec3) :
    tnT (t • p) v = t * tnT p v := by
  simp [tnT, inner_smul_left]
  <;> ring

private lemma tnT_cont (p : TNParam) : Continuous (tnT p) := by
  unfold tnT
  fun_prop

private lemma tnZ_cont (p : TNParam) : Continuous (tnZ p) :=
  (tnT_cont p).rexp

private lemma tnGapFn_cont (p q : TNParam) : Continuous (tnGapFn p q) := by
  exact ((tnZ_cont q).sub (tnZ_cont p)).sub ((tnZ_cont p).mul (tnT_cont (q - p)))

private lemma tn_encode_eq {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U : Vec3) :
    tnZ (tnEncode a U θ) = maxwellian a U θ := by
  funext v
  have hp := mul_pos ha (tn_pref_pos hθ)
  have hsym : inner ℝ U v = inner ℝ v U := real_inner_comm _ _
  have he : tnT (tnEncode a U θ) v =
      Real.log (a * tnPref θ) + -‖v - U‖ ^ 2 / (2 * θ) := by
    simp only [tnT, tnEncode, real_inner_smul_left, norm_sub_sq_real, hsym]
    field_simp
    <;> ring
  rw [tnZ, he, Real.exp_add, Real.exp_log hp]
  rfl

private lemma tn_decode_encode {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U : Vec3) :
    tnDecode (tnEncode a U θ) = (a, U, θ) := by
  have ht : -(2 * (-(2 * θ)⁻¹))⁻¹ = θ := by
    field_simp
    <;> ring
  have hu : θ • (θ⁻¹ • U) = U := by
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have hp := tn_pref_pos hθ
  simp only [tnDecode, tnEncode, ht, hu, sub_add_cancel,
    Real.exp_log (mul_pos ha hp), mul_div_cancel_right₀ _ hp.ne']

private lemma tn_encode_decode (p : TNParam) (hp : p.2.2 < 0) :
    tnEncode (tnDecode p).1 (tnDecode p).2.1 (tnDecode p).2.2 = p := by
  let θ := -(2 * p.2.2)⁻¹
  have ht : 0 < θ := by
    unfold θ
    rw [← inv_neg]
    exact inv_pos.mpr (by linarith)
  have ht' : -(2 * θ)⁻¹ = p.2.2 := by
    unfold θ
    have hn := ne_of_lt hp
    field_simp
    <;> ring
  have hu : θ⁻¹ • (θ • p.2.1) = p.2.1 := by
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hpre := tn_pref_pos ht
  change
    (Real.log ((Real.exp (p.1 + ‖θ • p.2.1‖ ^ 2 / (2 * θ)) / tnPref θ) * tnPref θ) -
        ‖θ • p.2.1‖ ^ 2 / (2 * θ),
      θ⁻¹ • (θ • p.2.1), -(2 * θ)⁻¹) = p
  rw [div_mul_cancel₀ _ hpre.ne', Real.log_exp, add_sub_cancel_right, hu, ht']

private lemma tn_pref_cont {θ : ℝ} (hθ : 0 < θ) :
    ContinuousAt tnPref θ := by
  have hc : ContinuousAt (fun s : ℝ => 2 * Real.pi * s) θ :=
    continuousAt_const.mul continuousAt_id
  exact hc.rpow_const (Or.inl (by positivity : 2 * Real.pi * θ ≠ 0))

private lemma tn_decode_cont (p : TNParam) (hp : p.2.2 < 0) :
    ContinuousAt tnDecode p := by
  let t : TNParam → ℝ := fun q => -(2 * q.2.2)⁻¹
  have ht : 0 < t p := by
    change 0 < -(2 * p.2.2)⁻¹
    rw [← inv_neg]
    exact inv_pos.mpr (by linarith)
  have hc : ContinuousAt t p := by
    have h : ContinuousAt (fun q : TNParam => 2 * q.2.2) p :=
      continuousAt_const.mul continuousAt_snd.snd
    exact (h.inv₀ (by change 2 * p.2.2 ≠ 0; linarith)).neg
  have hpre : ContinuousAt (fun q => tnPref (t q)) p :=
    (tn_pref_cont ht).comp hc
  have hu : ContinuousAt (fun q : TNParam => t q • q.2.1) p :=
    hc.smul continuousAt_snd.fst
  have hd : ContinuousAt (fun q : TNParam => 2 * t q) p :=
    continuousAt_const.mul hc
  have hn : ContinuousAt (fun q : TNParam =>
      Real.exp (q.1 + ‖t q • q.2.1‖ ^ 2 / (2 * t q))) p :=
    (continuousAt_fst.add ((hu.norm.pow 2).div hd
      (by change 2 * t p ≠ 0; positivity))).rexp
  exact (hn.div hpre (tn_pref_pos ht).ne').prodMk (hu.prodMk hc)

private lemma tn_small_positive {η a θ : ℝ} {U : Vec3}
    (h₁ : η ≤ 1 / 2) (h₂ : η ≤ natTemp / 2)
    (ht : 0 < natTemp) (h : natDist a U θ ≤ η) :
    0 < a ∧ 0 < θ := by
  unfold natDist at h
  constructor
  · linarith [neg_le_abs (a - 1), norm_nonneg U, abs_nonneg (θ - natTemp)]
  · linarith [neg_le_abs (θ - natTemp), norm_nonneg U, abs_nonneg (a - 1)]

private lemma tn_mem (R : ℝ) :
    ∀ᵐ v ∂tnμ R, v ∈ Metric.closedBall (0 : Vec3) R :=
  ae_restrict_mem measurableSet_closedBall

private lemma tn_int {f : Vec3 → ℝ} (R : ℝ) (hf : Continuous f) :
    Integrable f (tnμ R) :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

private lemma tn_mul_int {f F : Vec3 → ℝ} {R : ℝ}
    (hf : Integrable f (tnμ R)) (hF : Continuous F) :
    Integrable (fun v => f v * F v) (tnμ R) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec3) R).exists_bound_of_continuousOn
    hF.continuousOn
  refine (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards [tn_mem R] with v hv
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC v hv) (norm_nonneg _)

private lemma tn_vec_int {f : Vec3 → ℝ} {R : ℝ}
    (hf : Integrable f (tnμ R)) :
    Integrable (fun v => f v • v) (tnμ R) := by
  refine (hf.norm.mul_const R).mono'
    (hf.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable) ?_
  filter_upwards [tn_mem R] with v hv
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv) (norm_nonneg _)

private lemma tn_pair_eval {R : ℝ} {f : Vec3 → ℝ} (hf : Integrable f (tnμ R))
    (d : TNParam) :
    tnPair R f d =
      d.1 * (∫ v, f v ∂tnμ R) +
        inner ℝ d.2.1 (∫ v, f v • v ∂tnμ R) +
        d.2.2 * (∫ v, f v * ‖v‖ ^ 2 ∂tnμ R) := by
  have hi := tn_vec_int hf
  have h₂ := tn_mul_int hf (F := fun v => ‖v‖ ^ 2) (by fun_prop)
  have h₁ := tn_mul_int hf (F := fun v => inner ℝ d.2.1 v) (by fun_prop)
  have he : (∫ v, f v * inner ℝ d.2.1 v ∂tnμ R) =
      inner ℝ d.2.1 (∫ v, f v • v ∂tnμ R) := by
    have h := (innerSL ℝ d.2.1).integral_comp_comm hi
    simpa only [innerSL_apply_apply, inner_smul_right] using h
  calc
    tnPair R f d =
        ∫ v, (d.1 * f v + f v * inner ℝ d.2.1 v) +
          d.2.2 * (f v * ‖v‖ ^ 2) ∂tnμ R := by
      apply integral_congr_ae
      filter_upwards with v
      unfold tnT
      ring
    _ = _ := by
      have hadd : Integrable
          (fun v => d.1 * f v + f v * inner ℝ d.2.1 v) (tnμ R) :=
        (hf.const_mul d.1).add h₁
      rw [integral_add hadd (h₂.const_mul d.2.2),
        integral_add (hf.const_mul d.1) h₁, integral_const_mul, integral_const_mul, he]

private lemma tn_pair_zero_iff {R : ℝ} {g M : Vec3 → ℝ}
    (hi : Integrable (fun v => g v - M v) (tnμ R)) :
    (∀ d, tnPair R (fun v => g v - M v) d = 0) ↔ SameMoments R g M := by
  constructor
  · intro h
    have h₀ := h (1, 0, 0)
    have h₂ := h (0, 0, 1)
    let u := ∫ v, (g v - M v) • v ∂tnμ R
    have h₁ := h (0, u, 0)
    rw [tn_pair_eval hi] at h₀ h₁ h₂
    refine ⟨?_, ?_, ?_⟩
    · simpa using h₀
    · change u = 0
      have hu : inner ℝ u u = 0 := by simpa [u] using h₁
      exact inner_self_eq_zero.mp hu
    · simpa using h₂
  · rintro ⟨h₀, h₁, h₂⟩ d
    rw [tn_pair_eval hi]
    change d.1 * (∫ v in Metric.closedBall (0 : Vec3) R, (g v - M v)) +
      inner ℝ d.2.1 (∫ v in Metric.closedBall (0 : Vec3) R, (g v - M v) • v) +
      d.2.2 * (∫ v in Metric.closedBall (0 : Vec3) R, (g v - M v) * ‖v‖ ^ 2) = 0
    simp [h₀, h₁, h₂]

private lemma tn_pair_smul (R : ℝ) (f : Vec3 → ℝ) (t : ℝ) (d : TNParam) :
    tnPair R f (t • d) = t * tnPair R f d := by
  unfold tnPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [tnT_smul]
  ring

private lemma tn_ball_continuous (R : ℝ) (F : TNParam → Vec3 → ℝ)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p => ∫ v, F p v ∂tnμ R) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall p 1).prod (isCompact_closedBall (0 : Vec3) R)).exists_bound_of_continuousOn
      hF.continuousOn
  have hi : Integrable (fun _ : Vec3 => C) (tnμ R) :=
    tn_int R continuous_const
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ hi ?_
  · filter_upwards with q
    have hc : Continuous (fun v => F q v) :=
      hF.comp (continuous_const.prodMk continuous_id)
    exact hc.aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds p (by norm_num : (0 : ℝ) < 1)] with q hq
    filter_upwards [tn_mem R] with v hv
    exact hC (q, v) ⟨hq, hv⟩
  · filter_upwards with v
    have hc : Continuous (fun q => F q v) :=
      hF.comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt

private lemma tn_loss_cont {R : ℝ} {g : Vec3 → ℝ} (hg : Integrable g (tnμ R)) :
    Continuous (tnLoss R g) := by
  have he : tnLoss R g = fun p =>
      (∫ v, tnZ p v ∂tnμ R) - tnPair R g p := by
    funext p
    exact integral_sub (tn_int R (tnZ_cont p)) (tn_mul_int hg (tnT_cont p))
  rw [he]
  apply Continuous.sub
  · apply tn_ball_continuous
    unfold Function.uncurry tnZ tnT
    fun_prop
  · have hp : tnPair R g = fun d =>
        d.1 * (∫ v, g v ∂tnμ R) +
          inner ℝ d.2.1 (∫ v, g v • v ∂tnμ R) +
          d.2.2 * (∫ v, g v * ‖v‖ ^ 2 ∂tnμ R) :=
      funext (tn_pair_eval hg)
    rw [hp]
    fun_prop

private lemma tn_score_cont {R : ℝ} {g : Vec3 → ℝ}
    (hg : Integrable g (tnμ R)) (d : TNParam) :
    Continuous (fun p => tnPair R (fun v => g v - tnZ p v) d) := by
  have he : (fun p => tnPair R (fun v => g v - tnZ p v) d) =
      fun p => tnPair R g d - ∫ v, tnZ p v * tnT d v ∂tnμ R := by
    funext p
    unfold tnPair
    simp only [sub_mul]
    exact integral_sub (tn_mul_int hg (tnT_cont d))
      (tn_int R ((tnZ_cont p).mul (tnT_cont d)))
  rw [he]
  apply continuous_const.sub
  apply tn_ball_continuous
  unfold Function.uncurry tnZ tnT
  fun_prop

private lemma tn_loss_diff {R : ℝ} {g : Vec3 → ℝ}
    (hg : Integrable g (tnμ R)) (p q : TNParam) :
    tnLoss R g q - tnLoss R g p =
      tnGap R p q - tnPair R (fun v => g v - tnZ p v) (q - p) := by
  have hp : Integrable (fun v => tnZ p v - g v * tnT p v) (tnμ R) :=
    (tn_int R (tnZ_cont p)).sub (tn_mul_int hg (tnT_cont p))
  have hq : Integrable (fun v => tnZ q v - g v * tnT q v) (tnμ R) :=
    (tn_int R (tnZ_cont q)).sub (tn_mul_int hg (tnT_cont q))
  have hgap := tn_int R (tnGapFn_cont p q)
  have hpair : Integrable (fun v => (g v - tnZ p v) * tnT (q - p) v) (tnμ R) :=
    tn_mul_int (hg.sub (tn_int R (tnZ_cont p))) (tnT_cont (q - p))
  unfold tnLoss tnGap tnPair
  rw [← integral_sub hq hp, ← integral_sub hgap hpair]
  apply integral_congr_ae
  filter_upwards with v
  simp only [tnGapFn, tnT_sub, Pi.sub_apply]
  ring

private lemma tn_gap_cont (R : ℝ) (p : TNParam) :
    Continuous (tnGap R p) := by
  apply tn_ball_continuous
  unfold Function.uncurry tnGapFn tnZ tnT
  fun_prop

private lemma tn_gap_factor (p q : TNParam) (v : Vec3) :
    tnGapFn p q v =
      tnZ p v * (Real.exp (tnT (q - p) v) - (tnT (q - p) v + 1)) := by
  have he : tnZ q v = tnZ p v * Real.exp (tnT (q - p) v) := by
    unfold tnZ
    rw [← Real.exp_add, tnT_sub, add_sub_cancel]
  unfold tnGapFn
  rw [he]
  ring

private lemma tn_gap_nonneg (p q : TNParam) (v : Vec3) :
    0 ≤ tnGapFn p q v := by
  rw [tn_gap_factor]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.add_one_le_exp _))

private lemma tn_gap_integral_nonneg (R : ℝ) (p q : TNParam) :
    0 ≤ tnGap R p q :=
  integral_nonneg (tn_gap_nonneg p q)

private lemma tn_poly_nonzero {d : TNParam} (hd : d ≠ 0) :
    ∃ v : Vec3, ‖v‖ < 2 ∧ tnT d v ≠ 0 := by
  by_contra! h
  have h₀ : d.1 = 0 := by
    simpa [tnT] using h 0 (by norm_num)
  have hi : ∀ i : Fin 3, d.2.1 i = 0 ∧ d.2.2 = 0 := by
    intro i
    have hs : inner ℝ d.2.1 (stdBasis i) = d.2.1 i := by
      rw [real_inner_comm, inner_stdBasis_left]
    have hpos := h (stdBasis i) (by rw [stdBasis_norm]; norm_num)
    have hneg := h (-stdBasis i) (by rw [norm_neg, stdBasis_norm]; norm_num)
    simp only [tnT, h₀, hs, inner_neg_right, norm_neg, stdBasis_norm] at hpos hneg
    constructor <;> linarith
  have hv : d.2.1 = 0 := by
    ext i
    exact (hi i).1
  exact hd (Prod.ext h₀ (Prod.ext hv (hi 0).2))

private lemma tn_gap_pos {p q : TNParam} (hne : q ≠ p) :
    0 < tnGap 2 p q := by
  obtain ⟨v, hv, hd⟩ := tn_poly_nonzero (sub_ne_zero.mpr hne)
  have hpos : 0 < tnGapFn p q v := by
    rw [tn_gap_factor]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.add_one_lt_exp hd))
  let S := {x : Vec3 | 0 < tnGapFn p q x}
  have hS : IsOpen S := isOpen_lt continuous_const (tnGapFn_cont p q)
  have hV : 0 < volume (S ∩ Metric.ball (0 : Vec3) 2) := by
    apply (hS.inter Metric.isOpen_ball).measure_pos volume
    exact ⟨v, hpos, by simpa only [Metric.mem_ball, dist_zero_right] using hv⟩
  have hμ : 0 < tnμ 2 S := by
    rw [tnμ, Measure.restrict_apply hS.measurableSet]
    exact hV.trans_le (measure_mono (fun _ hx =>
      ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩))
  refine lt_of_le_of_ne (tn_gap_integral_nonneg 2 p q) ?_
  intro hz
  have hae : tnGapFn p q =ᵐ[tnμ 2] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg (tn_gap_nonneg p q)
      (tn_int 2 (tnGapFn_cont p q))).mp hz.symm
  have hzero : tnμ 2 S = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    intro x hx
    exact ne_of_gt hx
  exact hμ.ne' hzero

private lemma tn_gap_mono {R : ℝ} (hR : 2 ≤ R) (p q : TNParam) :
    tnGap 2 p q ≤ tnGap R p q := by
  apply integral_mono_measure
  · exact Measure.restrict_mono (Metric.closedBall_subset_closedBall hR) le_rfl
  · exact Filter.Eventually.of_forall (tn_gap_nonneg p q)
  · exact tn_int R (tnGapFn_cont p q)

private lemma tn_gap_sphere (p : TNParam) {r : ℝ} (hr : 0 < r) :
    ∃ ε > (0 : ℝ), ∀ q : TNParam, dist q p = r → ε ≤ tnGap 2 p q := by
  by_cases h : (Metric.sphere p r).Nonempty
  · obtain ⟨q, hq, hm⟩ :=
      (isCompact_sphere p r).exists_isMinOn h (tn_gap_cont 2 p).continuousOn
    have hne : q ≠ p := by
      intro he
      have hd := Metric.mem_sphere.mp hq
      rw [he, dist_self] at hd
      exact hr.ne hd
    refine ⟨tnGap 2 p q, tn_gap_pos hne, ?_⟩
    intro x hx
    exact hm (Metric.mem_sphere.mpr hx)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro q hq
    exact (h ⟨q, Metric.mem_sphere.mpr hq⟩).elim

private lemma tn_min_score {R : ℝ} {g : Vec3 → ℝ} {p : TNParam}
    (hg : Integrable g (tnμ R))
    (hm : ∀ᶠ q in 𝓝 p, tnLoss R g p ≤ tnLoss R g q) :
    ∀ d, tnPair R (fun v => g v - tnZ p v) d = 0 := by
  have hle : ∀ d, tnPair R (fun v => g v - tnZ p v) d ≤ 0 := by
    intro d
    by_contra! hs
    have hc : Tendsto (fun t : ℝ => p + t • d) (𝓝[>] 0) (𝓝 p) := by
      have h : Continuous (fun t : ℝ => p + t • d) := by fun_prop
      have hh : Tendsto (fun t : ℝ => p + t • d) (𝓝[>] 0) (𝓝 (p + (0 : ℝ) • d)) :=
        (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi (0 : ℝ))
      simpa using hh
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < tnPair R (fun v => g v - tnZ (p + t • d) v) d :=
      ((tn_score_cont hg d).continuousAt.tendsto.comp hc).eventually (lt_mem_nhds hs)
    have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hmin, hscore⟩ :=
      (ht₀.and ((hc.eventually hm).and he)).exists
    have ht' : 0 < t := ht
    change tnLoss R g p ≤ tnLoss R g (p + t • d) at hmin
    change 0 < tnPair R (fun v => g v - tnZ (p + t • d) v) d at hscore
    have hd : p - (p + t • d) = (-t) • d := by
      rw [neg_smul]
      abel
    have hdiff := tn_loss_diff hg (p + t • d) p
    rw [hd, tn_pair_smul] at hdiff
    have hh := mul_pos ht' hscore
    have hn := tn_gap_integral_nonneg R (p + t • d) p
    linarith
  intro d
  have h := hle ((-1 : ℝ) • d)
  rw [tn_pair_smul] at h
  exact le_antisymm (hle d) (by linarith)

private lemma tn_compact_solve {R r ε : ℝ} {g : Vec3 → ℝ} {p : TNParam}
    (hR : 2 ≤ R) (hr : 0 < r) (hg : Integrable g (tnμ R))
    (hgap : ∀ q : TNParam, dist q p = r → ε ≤ tnGap 2 p q)
    (hscore : ∀ d : TNParam, ‖d‖ ≤ r →
      |tnPair R (fun v => g v - tnZ p v) d| < ε) :
    ∃ q : TNParam, dist q p < r ∧ SameMoments R g (tnZ q) := by
  have hmem : p ∈ Metric.closedBall p r := Metric.mem_closedBall_self hr.le
  obtain ⟨q, hq, hmin⟩ := (isCompact_closedBall p r).exists_isMinOn
    ⟨p, hmem⟩ (tn_loss_cont hg).continuousOn
  have hdist : dist q p ≤ r := Metric.mem_closedBall.mp hq
  have hi : dist q p < r := by
    apply lt_of_le_of_ne hdist
    intro he
    have h₁ : tnLoss R g q ≤ tnLoss R g p := hmin hmem
    have h₂ := (hgap q he).trans (tn_gap_mono hR p q)
    have h₃ := (abs_lt.mp (hscore (q - p) (by rwa [← dist_eq_norm]))).2
    have h₄ := tn_loss_diff hg p q
    linarith
  have hm : ∀ᶠ x in 𝓝 q, tnLoss R g q ≤ tnLoss R g x := by
    have hb : Metric.ball p r ∈ 𝓝 q :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi)
    filter_upwards [hb] with x hx
    exact hmin (Metric.ball_subset_closedBall hx)
  exact ⟨q, hi, (tn_pair_zero_iff (hg.sub (tn_int R (tnZ_cont q)))).mp
    (tn_min_score hg hm)⟩

private lemma tn_unique_param {R : ℝ} {g : Vec3 → ℝ} {p q : TNParam}
    (hR : 2 ≤ R) (hg : Integrable g (tnμ R))
    (hp : SameMoments R g (tnZ p)) (hq : SameMoments R g (tnZ q)) :
    q = p := by
  by_contra hne
  have zp := (tn_pair_zero_iff (hg.sub (tn_int R (tnZ_cont p)))).mpr hp (q - p)
  have zq := (tn_pair_zero_iff (hg.sub (tn_int R (tnZ_cont q)))).mpr hq (p - q)
  have hd₁ := tn_loss_diff hg p q
  have hd₂ := tn_loss_diff hg q p
  have hpos := (tn_gap_pos hne).trans_le (tn_gap_mono hR p q)
  have hn := tn_gap_integral_nonneg R q p
  linarith

private lemma tn_unique {R : ℝ} {g : Vec3 → ℝ}
    (hR : 2 ≤ R) (hg : Integrable g (tnμ R))
    {a a' θ θ' : ℝ} {U U' : Vec3}
    (ha : 0 < a) (hθ : 0 < θ) (ha' : 0 < a') (hθ' : 0 < θ')
    (hm : SameMoments R g (maxwellian a U θ))
    (hm' : SameMoments R g (maxwellian a' U' θ')) :
    a' = a ∧ U' = U ∧ θ' = θ := by
  rw [← tn_encode_eq ha hθ U] at hm
  rw [← tn_encode_eq ha' hθ' U'] at hm'
  have he := congrArg tnDecode (tn_unique_param hR hg hm hm')
  rw [tn_decode_encode ha hθ U, tn_decode_encode ha' hθ' U'] at he
  exact ⟨congrArg Prod.fst he, congrArg (fun p : TNParam => p.2.1) he,
    congrArg (fun p : TNParam => p.2.2) he⟩

private lemma tn_base_neighborhood (ht : 0 < natTemp) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), ∀ p : TNParam, dist p tnBase < r →
      p.2.2 < 0 ∧ natDist (tnDecode p).1 (tnDecode p).2.1 (tnDecode p).2.2 ≤ η := by
  have hb : tnBase.2.2 < 0 := by
    change -(2 * natTemp)⁻¹ < 0
    exact neg_neg_of_pos (by positivity)
  have hd : tnDecode tnBase = (1, 0, natTemp) :=
    tn_decode_encode zero_lt_one ht 0
  have hc := tn_decode_cont tnBase hb
  have hf : ContinuousAt
      (fun p : TNParam => natDist (tnDecode p).1 (tnDecode p).2.1
        (tnDecode p).2.2) tnBase := by
    unfold natDist
    fun_prop
  have hz : natDist (tnDecode tnBase).1 (tnDecode tnBase).2.1
      (tnDecode tnBase).2.2 = 0 := by
    simp [hd, natDist]
  have h₁ : ∀ᶠ p : TNParam in 𝓝 tnBase, p.2.2 < 0 :=
    (show Continuous (fun p : TNParam => p.2.2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds hb)
  have h₂ : ∀ᶠ p : TNParam in 𝓝 tnBase,
      natDist (tnDecode p).1 (tnDecode p).2.1 (tnDecode p).2.2 < η :=
    hf.eventually (gt_mem_nhds (hz.trans_lt hη))
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  refine ⟨r, hr, ?_⟩
  intro p hp
  have h := hh (Metric.mem_ball.mpr hp)
  exact ⟨h.1, h.2.le⟩

private lemma tn_ang_cont : Continuous ang := by
  have he : ang = fun v : Vec3 => Real.sqrt (1 + ‖v‖ ^ 2) := by
    funext v
    rw [← ang_sq, Real.sqrt_sq (ang_pos v).le]
  rw [he]
  fun_prop

private lemma tn_normal_data {g : Vec3 → ℝ} (hg : IsNormal g) :
    Integrable g ∧ Measurable g ∧ ∀ v, 0 ≤ g v := by
  have hm : dens g = 1 := by
    cases hg
    assumption
  have hi : Integrable g := by
    by_contra h
    have hz : dens g = 0 := integral_undef h
    linarith
  exact ⟨hi, hg.fin.meas, hg.fin.nonneg⟩

private lemma tn_nat_prod : entProd natMax = 0 := by
  have hz : ∀ v w : Vec3, dissipTerm (natMax v * natMax w) (natMax v * natMax w) = 0 := by
    intro v w
    have hp : 0 < natMax v * natMax w :=
      mul_pos (maxwellian_pos zero_lt_one natTemp_pos 0 v)
        (maxwellian_pos zero_lt_one natTemp_pos 0 w)
    simp [dissipTerm, hp, hp.ne', not_le.mpr hp]
  have he : ∀ v w : Vec3, ∀ σ : Sphere2,
      natMax (vPost v w σ.1) * natMax (wPost v w σ.1) = natMax v * natMax w :=
    fun v w σ => maxwellian_mul_post 1 natTemp 0 v w σ
  simp [entProd, he, hz]

private def tnOuter (K : ℝ) : Set Vec3 := {v | K ≤ ‖v‖}

private lemma tn_outer_meas (K : ℝ) : MeasurableSet (tnOuter K) :=
  measurableSet_le measurable_const measurable_id.norm

private lemma tn_real_of_bound {μ : Measure Vec3} {f : Vec3 → ℝ} {B : ℝ}
    (hf : Measurable f) (hn : ∀ v, 0 ≤ f v) (hB : 0 ≤ B)
    (hb : (∫⁻ v, ENNReal.ofReal (f v) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ v, f v ∂μ) ≤ B := by
  have hnn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall hn
  have hi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rwa [ENNReal.toReal_ofReal hB] at h

private lemma tn_fast_tail {g : Vec3 → ℝ} {K C : ℝ}
    (hgm : Measurable g) (hgn : ∀ v, 0 ≤ g v)
    (hK : 2 ≤ K) (hC : 1 ≤ C)
    (hD : entProd g ≤ ENNReal.ofReal (K ^ 2)⁻¹)
    (hfast : (∫⁻ v in tnOuter K, ENNReal.ofReal
      (ang v * g v * (Real.log (ang v) + |Real.log (g v)|))) ≤
        ENNReal.ofReal C * (entProd g + ENNReal.ofReal (K ^ 2)⁻¹)) :
    Integrable (fun v => ang v * g v) (volume.restrict (tnOuter K)) ∧
      (∫ v in tnOuter K, ang v * g v) ≤ 4 * C / K ^ 2 := by
  have hC₀ : 0 ≤ C := by linarith
  have hK₀ : 0 < K := by linarith
  have hn : ∀ v, 0 ≤ ang v * g v :=
    fun v => mul_nonneg (ang_pos v).le (hgn v)
  refine tn_real_of_bound (tn_ang_cont.measurable.mul hgm) hn (by positivity) ?_
  let F := fun v => ang v * g v * (Real.log (ang v) + |Real.log (g v)|)
  have habs : Measurable (fun v => |Real.log (g v)|) := by
    simpa only [Real.norm_eq_abs] using hgm.log.norm
  have hFm : Measurable F :=
    (tn_ang_cont.measurable.mul hgm).mul
      (tn_ang_cont.measurable.log.add habs)
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [two_mul_sub_div_add_le_log (by norm_num : (1 : ℝ) ≤ 2)]
  calc
    _ ≤ ∫⁻ v in tnOuter K, ENNReal.ofReal 2 * ENNReal.ofReal (F v) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (tn_outer_meas K)] with v hv
      have hv' : K ≤ ‖v‖ := hv
      have ha : 2 ≤ ang v := hK.trans (hv'.trans (norm_le_ang v))
      have hl : 1 ≤ 2 * (Real.log (ang v) + |Real.log (g v)|) := by
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ha,
          abs_nonneg (Real.log (g v))]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      unfold F
      calc
        _ ≤ ang v * g v * (2 * (Real.log (ang v) + |Real.log (g v)|)) :=
          le_mul_of_one_le_right (hn v) hl
        _ = _ := by ring
    _ = ENNReal.ofReal 2 * ∫⁻ v in tnOuter K, ENNReal.ofReal (F v) :=
      lintegral_const_mul _ hFm.ennreal_ofReal
    _ ≤ ENNReal.ofReal 2 *
        (ENNReal.ofReal C * (entProd g + ENNReal.ofReal (K ^ 2)⁻¹)) :=
      mul_le_mul_right hfast _
    _ ≤ ENNReal.ofReal 2 *
        (ENNReal.ofReal C * (ENNReal.ofReal (K ^ 2)⁻¹ + ENNReal.ofReal (K ^ 2)⁻¹)) := by
      gcongr
    _ = ENNReal.ofReal (4 * C / K ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

private lemma tn_first_integrable {g : Vec3 → ℝ} (hg : Integrable g)
    (ht : Integrable (fun v => ang v * g v) (volume.restrict (tnOuter 2))) :
    Integrable (fun v => ang v * g v) := by
  have hi : IntegrableOn (fun v => ang v * g v) (Metric.closedBall (0 : Vec3) 2) volume := by
    have hi' := tn_mul_int (R := 2) hg.integrableOn tn_ang_cont
    change Integrable (fun v => ang v * g v) (tnμ 2)
    simpa only [mul_comm] using hi'
  have hu : Metric.closedBall (0 : Vec3) 2 ∪ tnOuter 2 = univ := by
    apply eq_univ_of_forall
    intro v
    rcases le_total ‖v‖ 2 with hv | hv
    · exact Or.inl (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
    · exact Or.inr hv
  have h : IntegrableOn (fun v => ang v * g v)
      (Metric.closedBall (0 : Vec3) 2 ∪ tnOuter 2) volume :=
    integrableOn_union.mpr ⟨hi, ht⟩
  rwa [hu, integrableOn_univ] at h

private noncomputable def tnExcess (K : ℝ) (v : Vec3) : ℝ :=
  max (ang v - 2 * K) 0

private lemma tn_excess_cont (K : ℝ) : Continuous (tnExcess K) :=
  (tn_ang_cont.sub continuous_const).max continuous_const

private lemma tn_excess_zero {K : ℝ} {v : Vec3} (hK : 2 ≤ K) (hv : ‖v‖ ≤ K) :
    tnExcess K v = 0 := by
  have hs : ‖v‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have ha : ang v ≤ 2 * K := by
    nlinarith [ang_sq v, ang_pos v]
  exact max_eq_right (sub_nonpos.mpr ha)

private lemma tn_excess_step {K : ℝ} (hK : 2 ≤ K)
    {f : Vec3 → ℝ} (hn : ∀ v, 0 ≤ f v) (v : Vec3) :
    f v * tnExcess K v ≤
      2 * K * (tnOuter K).indicator f v + f v * tnExcess (2 * K) v := by
  by_cases hv : v ∈ tnOuter K
  · rw [Set.indicator_of_mem hv]
    have hh : tnExcess K v ≤ 2 * K + tnExcess (2 * K) v := by
      unfold tnExcess
      apply max_le
      · linarith [le_max_left (ang v - 2 * (2 * K)) 0]
      · linarith [le_max_right (ang v - 2 * (2 * K)) 0]
    calc
      _ ≤ f v * (2 * K + tnExcess (2 * K) v) :=
        mul_le_mul_of_nonneg_left hh (hn v)
      _ = _ := by ring
  · have hv' : ¬ K ≤ ‖v‖ := hv
    rw [Set.indicator_of_notMem hv, tn_excess_zero hK (lt_of_not_ge hv').le,
      mul_zero, mul_zero, zero_add]
    exact mul_nonneg (hn v) (le_max_right _ _)

private lemma tn_excess_bound {R B : ℝ} {f : Vec3 → ℝ}
    (hf : Integrable f) (hn : ∀ v, 0 ≤ f v) (hB : 0 ≤ B)
    (ht : ∀ K ≥ (2 : ℝ), K ≤ R → (∫ v in tnOuter K, f v) ≤ B / K ^ 2)
    (n : ℕ) :
    ∀ K ≥ (2 : ℝ), R ≤ 2 ^ n * K →
      (∫ v, f v * tnExcess K v ∂tnμ R) ≤ 4 * B / K := by
  have hsmall : ∀ K ≥ (2 : ℝ), R ≤ K →
      (∫ v, f v * tnExcess K v ∂tnμ R) ≤ 4 * B / K := by
    intro K hK hRK
    have hz : (∫ v, f v * tnExcess K v ∂tnμ R) = 0 := by
      calc
        _ = ∫ _v : Vec3, (0 : ℝ) ∂tnμ R := by
          apply integral_congr_ae
          filter_upwards [tn_mem R] with v hv
          have hv' : ‖v‖ ≤ R := by
            simpa only [Metric.mem_closedBall, dist_zero_right] using hv
          simp [tn_excess_zero hK (hv'.trans hRK)]
        _ = 0 := integral_zero _ _
    rw [hz]
    have hK₀ : 0 < K := by linarith
    positivity
  induction n with
  | zero =>
    intro K hK hRK
    exact hsmall K hK (by simpa using hRK)
  | succ n ih =>
    intro K hK hRK
    by_cases h : R ≤ K
    · exact hsmall K hK h
    have hK₀ : 0 < K := by linarith
    have hrec := ih (2 * K) (by linarith) (by
      rw [pow_succ] at hRK
      linarith)
    have hi : Integrable (fun v => f v * tnExcess K v) (tnμ R) :=
      tn_mul_int hf.integrableOn (tn_excess_cont K)
    have hj : Integrable (fun v => f v * tnExcess (2 * K) v) (tnμ R) :=
      tn_mul_int hf.integrableOn (tn_excess_cont (2 * K))
    have hiF : Integrable ((tnOuter K).indicator f) :=
      hf.indicator (tn_outer_meas K)
    have hFi : Integrable ((tnOuter K).indicator f) (tnμ R) :=
      hiF.integrableOn
    have hF : (∫ v, (tnOuter K).indicator f v ∂tnμ R) ≤ B / K ^ 2 := by
      calc
        _ ≤ ∫ v, (tnOuter K).indicator f v := by
          apply integral_mono_measure
          · exact Measure.restrict_le_self
          · filter_upwards with v
            by_cases hv : v ∈ tnOuter K
            · simpa [hv] using hn v
            · simp [hv]
          · exact hiF
        _ = ∫ v in tnOuter K, f v := integral_indicator (tn_outer_meas K)
        _ ≤ _ := ht K hK (lt_of_not_ge h).le
    have hsum : Integrable (fun v =>
        2 * K * (tnOuter K).indicator f v + f v * tnExcess (2 * K) v) (tnμ R) :=
      (hFi.const_mul (2 * K)).add hj
    calc
      _ ≤ ∫ v, 2 * K * (tnOuter K).indicator f v +
          f v * tnExcess (2 * K) v ∂tnμ R :=
        integral_mono hi hsum (tn_excess_step hK hn)
      _ = 2 * K * (∫ v, (tnOuter K).indicator f v ∂tnμ R) +
          ∫ v, f v * tnExcess (2 * K) v ∂tnμ R := by
        rw [integral_add (hFi.const_mul (2 * K)) hj, integral_const_mul]
      _ ≤ 2 * K * (B / K ^ 2) + 4 * B / (2 * K) :=
        add_le_add (mul_le_mul_of_nonneg_left hF (by positivity)) hrec
      _ = _ := by field_simp <;> ring

private lemma tn_second_from_tail {R B K : ℝ} {f : Vec3 → ℝ}
    (hf : Integrable f) (hn : ∀ v, 0 ≤ f v) (hB : 0 ≤ B) (hK : 2 ≤ K)
    (ht : ∀ L ≥ (2 : ℝ), L ≤ R → (∫ v in tnOuter L, f v) ≤ B / L ^ 2) :
    (∫ v, ang v * f v ∂tnμ R) ≤ 2 * K * (∫ v, f v) + 4 * B / K := by
  have hK₀ : 0 < K := by linarith
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (R / K) (by norm_num : (1 : ℝ) < 2)
  have hex := tn_excess_bound hf hn hB ht n K hK ((div_lt_iff₀ hK₀).mp hn').le
  have hi : Integrable f (tnμ R) := hf.integrableOn
  have hw : Integrable (fun v => ang v * f v) (tnμ R) := by
    simpa only [mul_comm] using tn_mul_int hi tn_ang_cont
  have he := tn_mul_int hi (tn_excess_cont K)
  have hs : Integrable (fun v => 2 * K * f v + f v * tnExcess K v) (tnμ R) :=
    (hi.const_mul (2 * K)).add he
  have hmono : (∫ v, f v ∂tnμ R) ≤ ∫ v, f v :=
    integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall hn) hf
  calc
    _ ≤ ∫ v, 2 * K * f v + f v * tnExcess K v ∂tnμ R := by
      apply integral_mono hw hs
      intro v
      change ang v * f v ≤ 2 * K * f v + f v * tnExcess K v
      have hv : ang v - 2 * K ≤ tnExcess K v := le_max_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hv (hn v)]
    _ = 2 * K * (∫ v, f v ∂tnμ R) + ∫ v, f v * tnExcess K v ∂tnμ R := by
      rw [integral_add (hi.const_mul (2 * K)) he, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hmono (by positivity)) hex

private lemma tn_inv_bound {R δ : ℝ} (hδ : 0 < δ) (hR : 2 ≤ R) (hr : δ⁻¹ ≤ R) :
    (R ^ 16)⁻¹ ≤ δ := by
  have hp : δ⁻¹ ≤ R ^ 16 := by
    calc
      _ ≤ R := hr
      _ = R ^ 1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  simpa only [one_div, inv_inv] using
    one_div_le_one_div_of_le (inv_pos.mpr hδ) hp

private lemma tn_truncated_moments (H : CitedInputs) :
    0 < natTemp ∧
    ∀ ε > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g →
      entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
      Integrable g (tnμ R) ∧
      (∫ v, ang v ^ 2 * |g v - tnZ tnBase v| ∂tnμ R) ≤ ε := by
  refine ⟨natTemp_pos, ?_⟩
  intro ε hε
  obtain ⟨δ₀, hδ₀, A₁, hA₁, C₀, hC₀, _, hfast⟩ := large_and_fast H
  obtain ⟨C, hC, htail⟩ := hfast 2
  let B := 8 * C
  have hB : 0 < B := by unfold B; linarith
  let K := max (2 : ℝ) (8 * B / ε)
  have hK : 2 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := by linarith
  have hKe : 4 * B / K ≤ ε / 2 := by
    have hb : 8 * B / ε ≤ K := le_max_right _ _
    rw [div_le_iff₀ hε] at hb
    rw [div_le_iff₀ hK₀]
    linarith
  obtain ⟨δ, hδ, hclose⟩ := close_natMax H (κ := ε / (4 * K)) (by positivity)
  refine ⟨max 2 (max δ₀⁻¹ δ⁻¹), le_max_left _ _, ?_⟩
  intro R hR g hg hD
  have hR₂ : 2 ≤ R := (le_max_left _ _).trans hR
  have hδg : entProd g ≤ ENNReal.ofReal δ :=
    hD.trans (ENNReal.ofReal_le_ofReal
      (tn_inv_bound hδ hR₂ ((le_max_of_le_right (le_max_right _ _)).trans hR)))
  have hδg₀ : entProd g ≤ ENNReal.ofReal δ₀ :=
    hD.trans (ENNReal.ofReal_le_ofReal
      (tn_inv_bound hδ₀ hR₂ ((le_max_of_le_right (le_max_left _ _)).trans hR)))
  obtain ⟨hgi, hgm, hgn⟩ := tn_normal_data hg
  obtain ⟨hmi, hmm, hmn⟩ := tn_normal_data isNormal_natMax
  have hδm : entProd natMax ≤ ENNReal.ofReal δ₀ := by
    rw [tn_nat_prod]
    exact bot_le
  have hgTail : ∀ L ≥ (2 : ℝ), L ≤ R →
      Integrable (fun v => ang v * g v) (volume.restrict (tnOuter L)) ∧
        (∫ v in tnOuter L, ang v * g v) ≤ 4 * C / L ^ 2 := by
    intro L hL hLR
    have hL₀ : 0 < L := by linarith
    have hp : L ^ 2 ≤ R ^ 16 :=
      (pow_le_pow_left₀ hL₀.le hLR 2).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hd : entProd g ≤ ENNReal.ofReal (L ^ 2)⁻¹ := by
      apply hD.trans
      apply ENNReal.ofReal_le_ofReal
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hp
    exact tn_fast_tail hgm hgn hL hC hd (htail g hg hδg₀ L hL)
  have hmTail : ∀ L ≥ (2 : ℝ),
      Integrable (fun v => ang v * natMax v) (volume.restrict (tnOuter L)) ∧
        (∫ v in tnOuter L, ang v * natMax v) ≤ 4 * C / L ^ 2 := by
    intro L hL
    exact tn_fast_tail hmm hmn hL hC (by rw [tn_nat_prod]; exact bot_le)
      (htail natMax isNormal_natMax hδm L hL)
  have hi := tn_first_integrable hgi (hgTail 2 le_rfl hR₂).1
  have hj := tn_first_integrable hmi (hmTail 2 le_rfl).1
  let f := fun v => ang v * |g v - natMax v|
  have hf : Integrable f := by
    have hsub : Integrable (fun v => ang v * g v - ang v * natMax v) := hi.sub hj
    simpa only [f, ← mul_sub, abs_mul, abs_of_pos (ang_pos _)] using hsub.abs
  have hn : ∀ v, 0 ≤ f v := fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have ht : ∀ L ≥ (2 : ℝ), L ≤ R → (∫ v in tnOuter L, f v) ≤ B / L ^ 2 := by
    intro L hL hLR
    obtain ⟨h₁, hb₁⟩ := hgTail L hL hLR
    obtain ⟨h₂, hb₂⟩ := hmTail L hL
    have hs : Integrable (fun v => ang v * g v + ang v * natMax v)
        (volume.restrict (tnOuter L)) := h₁.add h₂
    calc
      _ ≤ ∫ v in tnOuter L, ang v * g v + ang v * natMax v := by
        apply integral_mono hf.integrableOn hs
        intro v
        change ang v * |g v - natMax v| ≤ ang v * g v + ang v * natMax v
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (ang_pos v).le
        exact abs_le.mpr ⟨by linarith [hgn v], by linarith [hmn v]⟩
      _ = (∫ v in tnOuter L, ang v * g v) + ∫ v in tnOuter L, ang v * natMax v :=
        integral_add h₁ h₂
      _ ≤ 4 * C / L ^ 2 + 4 * C / L ^ 2 := add_le_add hb₁ hb₂
      _ = _ := by unfold B; ring
  have hsmall : (∫ v, f v) ≤ ε / (4 * K) := by
    simpa only [wInt, Real.rpow_one, f] using hclose g hg hδg
  have hbase : tnZ tnBase = natMax :=
    tn_encode_eq zero_lt_one natTemp_pos 0
  refine ⟨hgi.integrableOn, ?_⟩
  rw [hbase]
  calc
    _ = ∫ v, ang v * f v ∂tnμ R := by
      apply integral_congr_ae
      filter_upwards with v
      unfold f
      ring
    _ ≤ 2 * K * (∫ v, f v) + 4 * B / K :=
      tn_second_from_tail hf hn hB.le hK ht
    _ ≤ 2 * K * (ε / (4 * K)) + ε / 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity)) hKe
    _ = ε := by field_simp <;> ring

private lemma tn_test_bound (d : TNParam) (v : Vec3) :
    |tnT d v| ≤ 3 * ‖d‖ * ang v ^ 2 := by
  have h₀ : |d.1| ≤ ‖d‖ := by
    change |d.1| ≤ max ‖d.1‖ ‖d.2‖
    rw [Real.norm_eq_abs]
    exact le_max_left _ _
  have h₁ : ‖d.2.1‖ ≤ ‖d‖ := by
    change ‖d.2.1‖ ≤ max ‖d.1‖ (max ‖d.2.1‖ ‖d.2.2‖)
    exact le_max_of_le_right (le_max_left _ _)
  have h₂ : |d.2.2| ≤ ‖d‖ := by
    change |d.2.2| ≤ max ‖d.1‖ (max ‖d.2.1‖ ‖d.2.2‖)
    rw [Real.norm_eq_abs]
    exact le_max_of_le_right (le_max_right _ _)
  have ha : 1 ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
  have hn : ‖v‖ ≤ ang v ^ 2 := by nlinarith [norm_le_ang v, one_le_ang v]
  have hv : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [ang_sq]; linarith
  have h₃ : |inner ℝ d.2.1 v| ≤ ‖d‖ * ang v ^ 2 :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h₁ hn (norm_nonneg _) (norm_nonneg _))
  have h₄ : |d.2.2 * ‖v‖ ^ 2| ≤ ‖d‖ * ang v ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
    exact mul_le_mul h₂ hv (sq_nonneg _) (norm_nonneg _)
  have h₅ := mul_le_mul_of_nonneg_left ha (norm_nonneg d)
  unfold tnT
  calc
    _ ≤ |d.1| + |inner ℝ d.2.1 v| + |d.2.2 * ‖v‖ ^ 2| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

private lemma tn_score_bound {R : ℝ} {g : Vec3 → ℝ}
    (hg : Integrable g (tnμ R)) (d : TNParam) :
    |tnPair R (fun v => g v - tnZ tnBase v) d| ≤
      3 * ‖d‖ * (∫ v, ang v ^ 2 * |g v - tnZ tnBase v| ∂tnμ R) := by
  let f := fun v => g v - tnZ tnBase v
  have hi : Integrable f (tnμ R) := hg.sub (tn_int R (tnZ_cont tnBase))
  have hw : Continuous (fun v : Vec3 => ang v ^ 2) := by
    simp only [ang_sq]
    fun_prop
  have hwi : Integrable (fun v => ang v ^ 2 * |f v|) (tnμ R) := by
    simpa only [mul_comm] using tn_mul_int hi.abs hw
  change |∫ v, f v * tnT d v ∂tnμ R| ≤
    3 * ‖d‖ * (∫ v, ang v ^ 2 * |f v| ∂tnμ R)
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono (tn_mul_int hi (tnT_cont d)).abs (hwi.const_mul _)
  intro v
  change |f v * tnT d v| ≤ 3 * ‖d‖ * (ang v ^ 2 * |f v|)
  rw [abs_mul]
  calc
    _ ≤ |f v| * (3 * ‖d‖ * ang v ^ 2) :=
      mul_le_mul_of_nonneg_left (tn_test_bound d v) (abs_nonneg _)
    _ = _ := by ring

private lemma tn_solve_close (H : CitedInputs) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ ≥ (2 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g →
      entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
      Integrable g (tnμ R) ∧
      ∃ (a : ℝ) (U : Vec3) (θ : ℝ), 0 < a ∧ 0 < θ ∧
        natDist a U θ ≤ η ∧ SameMoments R g (maxwellian a U θ) := by
  obtain ⟨ht, htr⟩ := tn_truncated_moments H
  obtain ⟨r, hr, hdec⟩ := tn_base_neighborhood ht hη
  obtain ⟨ε, hε, hgap⟩ := tn_gap_sphere tnBase hr
  obtain ⟨R₀, hR₀, h₀⟩ := htr (ε / (6 * r)) (by positivity)
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR g hg hD
  obtain ⟨hi, hsmall⟩ := h₀ R hR g hg hD
  have hs : ∀ d : TNParam, ‖d‖ ≤ r →
      |tnPair R (fun v => g v - tnZ tnBase v) d| < ε := by
    intro d hd
    have hn : 0 ≤ ∫ v, ang v ^ 2 * |g v - tnZ tnBase v| ∂tnμ R :=
      integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    calc
      _ ≤ _ := tn_score_bound hi d
      _ ≤ 3 * r * (ε / (6 * r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hsmall hn (by positivity)
      _ = ε / 2 := by field_simp <;> ring
      _ < ε := by linarith
  obtain ⟨p, hp, hm⟩ := tn_compact_solve (hR₀.trans hR) hr hi hgap hs
  obtain ⟨hp₀, hp₁⟩ := hdec p hp
  have hθ : 0 < (tnDecode p).2.2 := by
    change 0 < -(2 * p.2.2)⁻¹
    rw [← inv_neg]
    exact inv_pos.mpr (by linarith)
  have ha : 0 < (tnDecode p).1 := by
    change 0 < Real.exp _ / tnPref (tnDecode p).2.2
    exact div_pos (Real.exp_pos _) (tn_pref_pos hθ)
  refine ⟨hi, (tnDecode p).1, (tnDecode p).2.1, (tnDecode p).2.2,
    ha, hθ, hp₁, ?_⟩
  rw [← tn_encode_eq ha hθ, tn_encode_decode p hp₀]
  exact hm

/-- The Maxwellian: near `M^♮` there is exactly one with the same moments, and its parameters tend to the ones of `M^♮` for
`R → ∞`. -/
theorem near_exists (H : CitedInputs) :
    ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 2 ∧ η₀ ≤ natTemp / 2 ∧
      (∃ R₀ ≥ (2 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
        ∃ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η₀ ∧ SameMoments R g (maxwellian a U θ) ∧
          ∀ (a' : ℝ) (U' : Vec3) (θ' : ℝ), natDist a' U' θ' ≤ η₀ → SameMoments R g (maxwellian a' U' θ') →
            a' = a ∧ U' = U ∧ θ' = θ) ∧
      ∀ η > (0 : ℝ), ∃ R₁ ≥ (2 : ℝ), ∀ R ≥ R₁, ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
        ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η₀ → SameMoments R g (maxwellian a U θ) → natDist a U θ ≤ η := by
  have ht := (tn_truncated_moments H).1
  let η₀ := min (1 / 2 : ℝ) (natTemp / 2)
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have h₁ : η₀ ≤ 1 / 2 := min_le_left _ _
  have h₂ : η₀ ≤ natTemp / 2 := min_le_right _ _
  refine ⟨η₀, hη₀, h₁, h₂, ?_, ?_⟩
  · obtain ⟨R₀, hR₀, hs⟩ := tn_solve_close H hη₀
    refine ⟨R₀, hR₀, ?_⟩
    intro R hR g hg hD
    obtain ⟨hi, a, U, θ, ha, hθ, hc, hm⟩ := hs R hR g hg hD
    refine ⟨a, U, θ, hc, hm, ?_⟩
    intro a' U' θ' hc' hm'
    obtain ⟨ha', hθ'⟩ := tn_small_positive h₁ h₂ ht hc'
    exact tn_unique (hR₀.trans hR) hi ha hθ ha' hθ' hm hm'
  · intro η hη
    obtain ⟨R₁, hR₁, hs⟩ := tn_solve_close H hη
    refine ⟨R₁, hR₁, ?_⟩
    intro R hR g hg hD a U θ hc hm
    obtain ⟨hi, a', U', θ', ha', hθ', hc', hm'⟩ := hs R hR g hg hD
    obtain ⟨ha, hθ⟩ := tn_small_positive h₁ h₂ ht hc
    obtain ⟨ea, eU, eθ⟩ := tn_unique (hR₁.trans hR) hi ha hθ ha' hθ' hm hm'
    rwa [ea, eU, eθ] at hc'

private noncomputable def tnDist (R : ℝ) (g M : Vec3 → ℝ) : ℝ :=
  ∫ v, ang v ^ 4 * |g v - M v| ∂tnμ R

private noncomputable def tnEnt (R : ℝ) (g M : Vec3 → ℝ) : ℝ :=
  ∫ v, ang v * relDensity (g v) (M v) ∂tnμ R

private noncomputable def tnFlux (R : ℝ) (g : Vec3 → ℝ) (U : Vec3) (θ : ℝ) : ℝ :=
  |entFlux g + (2 * θ)⁻¹ *
    ∫ v, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v ∂tnμ R|

private noncomputable def tnLinear (R : ℝ) (g : Vec3 → ℝ) (U : Vec3) : ℝ :=
  |∫ v, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v ∂tnμ R| +
    |∫ v, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * g v ∂tnμ R| +
    (|∫ v, (v 0 - U 0) * (v 1 - U 1) * g v ∂tnμ R| +
      |∫ v, (v 0 - U 0) * (v 2 - U 2) * g v ∂tnμ R|)

private noncomputable def tnRatio (g M : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ang v * ((g v - M v) / (g v + M v))

private noncomputable def tnX (R : ℝ) (g M : Vec3 → ℝ) : ℝ :=
  ∫ v, (g v - M v) * tnRatio g M v ∂tnμ R

private noncomputable def tnJ (R : ℝ) (g M ψ : Vec3 → ℝ) : ℝ :=
  ∫ v, (g v + M v) / ang v * (ψ v) ^ 2 ∂tnμ R

private def TNDual (K R E : ℝ) (g M : Vec3 → ℝ) : Prop :=
  ∀ ψ : Vec3 → ℝ, Measurable ψ → (∀ v, |ψ v| ≤ ang v ^ 4) →
    |∫ v, (g v - M v) * ψ v ∂tnμ R| ≤
      K * Real.sqrt (entProd g).toReal * min 1 (Real.sqrt (tnJ R g M ψ)) +
        K * R ^ 6 * (entProd g).toReal + E

private lemma tn_duality (H : CitedInputs) :
    ∃ η > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∃ K ≥ (1 : ℝ), ∀ N : ℕ, ∃ A ≥ (1 : ℝ),
      ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
      ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η →
        SameMoments R g (maxwellian a U θ) →
        Measurable g ∧ (∀ v, 0 ≤ g v) ∧ 0 < a ∧ 0 < θ ∧
        TNDual K R (A * (R ^ N)⁻¹) g (maxwellian a U θ) := by
  obtain ⟨η, hη, R₀, hR₀, K, hK, h⟩ := NearDual.duality H
  refine ⟨η, hη, R₀, hR₀, K, hK, fun N => ?_⟩
  obtain ⟨A, hA, h'⟩ := h N
  refine ⟨A, hA, fun R hR g hg hD a U θ hd hs => ?_⟩
  obtain ⟨o₀, o₁, o₂⟩ := hs
  obtain ⟨ha, hθ, hψ⟩ := h' R hR g hg hD a U θ hd o₀ o₁ o₂
  exact ⟨hg.meas, hg.nonneg, ha, hθ, hψ⟩

private lemma tn_ang_meas : Measurable ang := by
  have he : ang = fun v : Vec3 => Real.sqrt (1 + ‖v‖ ^ 2) := by
    funext v
    rw [← ang_sq, Real.sqrt_sq (ang_pos v).le]
  rw [he]
  fun_prop

private lemma tn_ratio_meas {g M : Vec3 → ℝ} (hg : Measurable g) (hM : Measurable M) :
    Measurable (tnRatio g M) :=
  tn_ang_meas.mul ((hg.sub hM).div (hg.add hM))

private lemma tn_ratio_bound {g M : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v)
    (hM : ∀ v, 0 < M v) (v : Vec3) :
    |tnRatio g M v| ≤ ang v ^ 4 := by
  have hp := add_pos_of_nonneg_of_pos (hg v) (hM v)
  have hratio : |(g v - M v) / (g v + M v)| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact abs_le.mpr ⟨by linarith [hg v], by linarith [hM v]⟩
  rw [tnRatio, abs_mul, abs_of_pos (ang_pos v)]
  calc
    _ ≤ ang v * 1 := mul_le_mul_of_nonneg_left hratio (ang_pos v).le
    _ = ang v ^ 1 := by simp
    _ ≤ ang v ^ 4 := pow_le_pow_right₀ (one_le_ang v) (by norm_num)

private lemma tn_X_nonneg {g M : Vec3 → ℝ} (R : ℝ)
    (hg : ∀ v, 0 ≤ g v) (hM : ∀ v, 0 < M v) :
    0 ≤ tnX R g M := by
  apply integral_nonneg
  intro v
  have hp := add_pos_of_nonneg_of_pos (hg v) (hM v)
  have he : (g v - M v) * tnRatio g M v =
      ang v * (g v - M v) ^ 2 / (g v + M v) := by
    unfold tnRatio
    ring
  change 0 ≤ (g v - M v) * tnRatio g M v
  rw [he]
  exact div_nonneg (mul_nonneg (ang_pos v).le (sq_nonneg _)) hp.le

private lemma tn_J_ratio {g M : Vec3 → ℝ} (R : ℝ)
    (hg : ∀ v, 0 ≤ g v) (hM : ∀ v, 0 < M v) :
    tnJ R g M (tnRatio g M) = tnX R g M := by
  unfold tnJ tnX
  apply integral_congr_ae
  filter_upwards with v
  have hp := add_pos_of_nonneg_of_pos (hg v) (hM v)
  have hv := ang_pos v
  unfold tnRatio
  field_simp
  <;> ring

private noncomputable def tnSignTest (g M : Vec3 → ℝ) (v : Vec3) : ℝ :=
  if 0 ≤ g v - M v then ang v ^ 4 else -(ang v ^ 4)

private lemma tn_sign_meas {g M : Vec3 → ℝ} (hg : Measurable g) (hM : Measurable M) :
    Measurable (tnSignTest g M) := by
  have hs : MeasurableSet {v | 0 ≤ g v - M v} :=
    measurableSet_le measurable_const (hg.sub hM)
  have hw : Measurable (fun v => ang v ^ 4) := tn_ang_meas.pow_const _
  exact hw.ite hs hw.neg

private lemma tn_sign_bound (g M : Vec3 → ℝ) (v : Vec3) :
    |tnSignTest g M v| ≤ ang v ^ 4 := by
  have hn : 0 ≤ ang v ^ 4 := pow_nonneg (ang_pos v).le _
  unfold tnSignTest
  split <;> simp [abs_of_nonneg hn]

private lemma tn_sign_eq (R : ℝ) (g M : Vec3 → ℝ) :
    (∫ v, (g v - M v) * tnSignTest g M v ∂tnμ R) = tnDist R g M := by
  unfold tnDist
  apply integral_congr_ae
  filter_upwards with v
  unfold tnSignTest
  split
  · rename_i h
    rw [abs_of_nonneg h, mul_comm]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    ring

private lemma tn_prod_small {R : ℝ} {g : Vec3 → ℝ} (hR : 2 ≤ R)
    (hD : entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹) :
    (entProd g).toReal ≤ (R ^ 16)⁻¹ := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (R ^ 16)⁻¹)] at h

private lemma tn_sqrt_absorb {R D : ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hd : D ≤ (R ^ 16)⁻¹) :
    R ^ 6 * D ≤ Real.sqrt D := by
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hpow : R ^ 12 ≤ R ^ 16 := pow_le_pow_right₀ hR₁ (by norm_num)
  have hbound : R ^ 12 * D ≤ 1 := by
    calc
      _ ≤ R ^ 16 * (R ^ 16)⁻¹ :=
        mul_le_mul hpow hd hD (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hsq : (R ^ 6 * D) ^ 2 ≤ (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt hD]
    calc
      _ = (R ^ 12 * D) * D := by ring
      _ ≤ 1 * D := mul_le_mul_of_nonneg_right hbound hD
      _ = D := one_mul _
  nlinarith [Real.sqrt_nonneg D]

private lemma tn_dual_dist {K R E : ℝ} {g M : Vec3 → ℝ}
    (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hg : Measurable g) (hM : Measurable M)
    (hD : entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹)
    (hd : TNDual K R E g M) :
    tnDist R g M ≤ 2 * K * Real.sqrt (entProd g).toReal + E := by
  have h := hd (tnSignTest g M) (tn_sign_meas hg hM) (tn_sign_bound g M)
  rw [tn_sign_eq] at h
  have hK₀ : 0 ≤ K := by linarith
  have h₁ := mul_le_mul_of_nonneg_left
    (min_le_left (1 : ℝ) (Real.sqrt (tnJ R g M (tnSignTest g M))))
    (mul_nonneg hK₀ (Real.sqrt_nonneg (entProd g).toReal))
  have h₂ := mul_le_mul_of_nonneg_left
    (tn_sqrt_absorb hR ENNReal.toReal_nonneg (tn_prod_small hR hD)) hK₀
  linarith [le_abs_self (tnDist R g M)]

private lemma tn_dual_X {K R E : ℝ} {g M : Vec3 → ℝ}
    (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hgm : Measurable g) (hMm : Measurable M)
    (hg : ∀ v, 0 ≤ g v) (hM : ∀ v, 0 < M v)
    (hd : TNDual K R E g M) :
    tnX R g M ≤ (K ^ 2 + 2 * K) * R ^ 6 * (entProd g).toReal + 2 * E := by
  have h := hd (tnRatio g M) (tn_ratio_meas hgm hMm) (tn_ratio_bound hg hM)
  rw [tn_J_ratio R hg hM] at h
  change |tnX R g M| ≤ _ at h
  have hx := tn_X_nonneg R hg hM
  rw [abs_of_nonneg hx] at h
  have hK₀ : 0 ≤ K := by linarith
  have hD : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_left
    (min_le_right (1 : ℝ) (Real.sqrt (tnX R g M)))
    (mul_nonneg hK₀ (Real.sqrt_nonneg (entProd g).toReal))
  have h₂ : 2 * (K * Real.sqrt (entProd g).toReal * Real.sqrt (tnX R g M)) ≤
      K ^ 2 * (entProd g).toReal + tnX R g M := by
    have hs := sq_nonneg (K * Real.sqrt (entProd g).toReal - Real.sqrt (tnX R g M))
    rw [sub_sq, mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hx] at hs
    linarith
  have hr : 1 ≤ R ^ 6 := one_le_pow₀ (by linarith : 1 ≤ R)
  have h₃ := mul_le_mul_of_nonneg_left hr (mul_nonneg (sq_nonneg K) hD)
  linarith

private lemma tn_error_shift {R A : ℝ} (hR : 2 ≤ R) (N : ℕ) :
    R ^ 2 * (A * (R ^ (N + 2))⁻¹) = A * (R ^ N)⁻¹ := by
  have hr : 0 < R := by linarith
  rw [pow_add]
  field_simp

private lemma tn_rel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ relDensity x y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [relDensity] using hy.le
  have hl := Real.log_le_sub_one_of_pos (div_pos hy h)
  have he : Real.log (y / x) = -Real.log (x / y) := by
    rw [Real.log_div hy.ne' h.ne', Real.log_div h.ne' hy.ne']
    ring
  rw [he] at hl
  have hm := mul_le_mul_of_nonneg_left hl h.le
  have hc : x * (y / x - 1) = y - x := by
    field_simp
    <;> ring
  rw [hc] at hm
  unfold relDensity
  linarith

private lemma tn_rel_quadratic {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hxy : x ≤ 2 * y) :
    relDensity x y ≤ 3 * ((x - y) ^ 2 / (x + y)) := by
  have hp := add_pos_of_nonneg_of_pos hx hy
  have h₁ : relDensity x y ≤ (x - y) ^ 2 / y := by
    rcases hx.eq_or_lt with h | h
    · subst x
      simp only [relDensity, zero_mul, sub_zero, zero_add, zero_sub, neg_sq]
      rw [sq, mul_div_cancel_right₀ _ hy.ne']
    · have hl := Real.log_le_sub_one_of_pos (div_pos h hy)
      unfold relDensity
      calc
        _ ≤ x * (x / y - 1) - x + y := by
          gcongr
        _ = _ := by field_simp <;> ring
  apply h₁.trans
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hy hp).mpr
  have hm := mul_le_mul_of_nonneg_left
    (show x + y ≤ 3 * y by linarith) (sq_nonneg (x - y))
  linarith

private lemma tn_rel_major {x y A C P : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hA : 2 ≤ A) (hC : 0 ≤ C)
    (hlog : |Real.log y| ≤ C) (hP : 0 ≤ P)
    (hlarge : A ≤ x → x * Real.log x ≤ P) :
    relDensity x y ≤
      (3 + 6 * (Real.log A + C)) * ((x - y) ^ 2 / (x + y)) + P := by
  have hp := add_pos_of_nonneg_of_pos hx hy
  have hlA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have hq : 0 ≤ (x - y) ^ 2 / (x + y) := by positivity
  by_cases h : x ≤ 2 * y
  · apply (tn_rel_quadratic hx hy h).trans
    have hm := mul_le_mul_of_nonneg_right
      (show 3 ≤ 3 + 6 * (Real.log A + C) by linarith) hq
    linarith
  have hx₀ : 0 < x := by linarith
  have hq' : x ≤ 6 * ((x - y) ^ 2 / (x + y)) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    have ht := mul_nonneg (show 0 ≤ x - 2 * y by linarith)
      (show 0 ≤ 5 * x - 3 * y by linarith)
    nlinarith
  have hxl : x * Real.log x ≤ x * Real.log A + P := by
    by_cases ha : A ≤ x
    · linarith [hlarge ha, mul_nonneg hx hlA]
    · have hh := Real.log_le_log hx₀ (lt_of_not_ge ha).le
      linarith [mul_le_mul_of_nonneg_left hh hx]
  have hyl := mul_le_mul_of_nonneg_left (abs_le.mp hlog).1 hx
  have hm := mul_le_mul_of_nonneg_right hq' (add_nonneg hlA hC)
  unfold relDensity
  rw [Real.log_div hx₀.ne' hy.ne']
  linarith

private lemma tn_log_window :
    ∃ η > (0 : ℝ), ∃ K ≥ (1 : ℝ),
      ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η →
        0 < a ∧ 0 < θ ∧ ‖U‖ ≤ 1 ∧
        |Real.log (a * tnPref θ)| ≤ K ∧ (2 * θ)⁻¹ ≤ K := by
  let F : ℝ × ℝ → ℝ := fun p => Real.log (p.1 * tnPref p.2)
  let p : ℝ × ℝ := (1, natTemp)
  have ht := natTemp_pos
  have hpre : ContinuousAt (fun q : ℝ × ℝ => tnPref q.2) p := by
    let f : ℝ × ℝ → ℝ := Prod.snd
    have hp : 0 < f p := ht
    have hf : ContinuousAt f p := continuousAt_snd
    exact (tn_pref_cont hp).comp hf
  have hpos : 0 < p.1 * tnPref p.2 := mul_pos one_pos (tn_pref_pos ht)
  have hc : ContinuousAt F p :=
    (continuousAt_fst.mul hpre).log hpos.ne'
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds
      (Metric.ball_mem_nhds (F p) (by norm_num : (0 : ℝ) < 1)))
  let η := min (r / 2) (min (1 / 2 : ℝ) (natTemp / 2))
  let K := max (|F p| + 1) natTemp⁻¹
  have hη : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have h₁ : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : η ≤ natTemp / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, K, le_max_of_le_left (by linarith [abs_nonneg (F p)]), ?_⟩
  intro a U θ h
  obtain ⟨ha, hθ⟩ := tn_small_positive h₁ h₂ ht h
  unfold natDist at h
  have hU : ‖U‖ ≤ 1 := by
    linarith [abs_nonneg (a - 1), abs_nonneg (θ - natTemp)]
  have hr' : η < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd : (a, θ) ∈ Metric.ball p r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    change max (dist a 1) (dist θ natTemp) < r
    rw [Real.dist_eq, Real.dist_eq]
    exact max_lt
      (by linarith [norm_nonneg U, abs_nonneg (θ - natTemp)])
      (by linarith [norm_nonneg U, abs_nonneg (a - 1)])
  have hf : dist (F (a, θ)) (F p) < 1 := hball hd
  rw [Real.dist_eq] at hf
  refine ⟨ha, hθ, hU, ?_, ?_⟩
  · apply le_max_of_le_left
    change |F (a, θ)| ≤ |F p| + 1
    have hh := abs_add_le (F (a, θ) - F p) (F p)
    rw [sub_add_cancel] at hh
    linarith
  · apply le_max_of_le_right
    have hth : natTemp ≤ 2 * θ := by
      linarith [neg_le_abs (θ - natTemp), abs_nonneg (a - 1), norm_nonneg U]
    simpa only [one_div] using one_div_le_one_div_of_le ht hth

private lemma tn_log_formula {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (U v : Vec3) :
    Real.log (maxwellian a U θ v) =
      Real.log (a * tnPref θ) - (2 * θ)⁻¹ * ‖v - U‖ ^ 2 := by
  change Real.log (a * tnPref θ * Real.exp (-‖v - U‖ ^ 2 / (2 * θ))) = _
  rw [Real.log_mul (mul_pos ha (tn_pref_pos hθ)).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

private lemma tn_log_ball {a θ R K : ℝ} {U v : Vec3}
    (ha : 0 < a) (hθ : 0 < θ) (hR : 2 ≤ R) (hK : 1 ≤ K)
    (hU : ‖U‖ ≤ 1) (hc : |Real.log (a * tnPref θ)| ≤ K)
    (ht : (2 * θ)⁻¹ ≤ K) (hv : ‖v‖ ≤ R) :
    |Real.log (maxwellian a U θ v)| ≤ 5 * K * R ^ 2 := by
  have hK₀ : 0 ≤ K := by linarith
  have hn : ‖v - U‖ ≤ 2 * R := (norm_sub_le v U).trans (by linarith)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hm := mul_le_mul ht hs (sq_nonneg _) hK₀
  have h₁ := mul_le_mul_of_nonneg_left
    (show 1 ≤ R ^ 2 by nlinarith) hK₀
  rw [tn_log_formula ha hθ U v]
  apply abs_le.mpr
  have ht₀ : 0 ≤ (2 * θ)⁻¹ * ‖v - U‖ ^ 2 := by positivity
  constructor <;> linarith [(abs_le.mp hc).1, (abs_le.mp hc).2]

private noncomputable def tnLarge (A : ℝ) (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  if A ≤ g v then g v * Real.log (g v) else 0

private lemma tn_large_nonneg {A : ℝ} (hA : 2 ≤ A) (g : Vec3 → ℝ) (v : Vec3) :
    0 ≤ tnLarge A g v := by
  unfold tnLarge
  split
  · rename_i h
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  · exact le_rfl

private lemma tn_large_integral {g : Vec3 → ℝ} {A C R : ℝ}
    (hg : Measurable g) (hA : 2 ≤ A) (hC : 1 ≤ C)
    (hD : entProd g ≠ ⊤)
    (hb : (∫⁻ v in {v | A ≤ g v},
        ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤
      ENNReal.ofReal C * entProd g) :
    Integrable (fun v => ang v * tnLarge A g v) (tnμ R) ∧
      (∫ v, ang v * tnLarge A g v ∂tnμ R) ≤ C * (entProd g).toReal := by
  let S := {v | A ≤ g v}
  have hS : MeasurableSet S := measurableSet_le measurable_const hg
  have hm : Measurable (tnLarge A g) :=
    (hg.mul hg.log).ite hS measurable_const
  have hn : ∀ v, 0 ≤ ang v * tnLarge A g v :=
    fun v => mul_nonneg (ang_pos v).le (tn_large_nonneg hA g v)
  have hC₀ : 0 ≤ C := by linarith
  have he : (fun v => ENNReal.ofReal (ang v * tnLarge A g v)) =
      S.indicator (fun v => ENNReal.ofReal (ang v * (g v * Real.log (g v)))) := by
    funext v
    by_cases hv : A ≤ g v
    · rw [Set.indicator_of_mem (show v ∈ S from hv)]
      simp [tnLarge, hv]
    · rw [Set.indicator_of_notMem (show v ∉ S from hv)]
      simp [tnLarge, hv]
  have hbound : (∫⁻ v, ENNReal.ofReal (ang v * tnLarge A g v)) ≤
      ENNReal.ofReal (C * (entProd g).toReal) := by
    rw [he, lintegral_indicator hS, ENNReal.ofReal_mul hC₀,
      ENNReal.ofReal_toReal hD]
    exact hb
  obtain ⟨hi, he'⟩ := tn_real_of_bound (tn_ang_meas.mul hm) hn
    (mul_nonneg hC₀ ENNReal.toReal_nonneg) hbound
  exact ⟨hi.integrableOn,
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall hn) hi).trans he'⟩

private lemma tn_X_integrable {g M : Vec3 → ℝ} {R : ℝ}
    (hgm : Measurable g) (hMm : Measurable M)
    (hg : ∀ v, 0 ≤ g v) (hM : ∀ v, 0 < M v)
    (hi : Integrable (fun v => g v - M v) (tnμ R)) :
    Integrable (fun v => (g v - M v) * tnRatio g M v) (tnμ R) := by
  have hw : Continuous (fun v => ang v ^ 4) := tn_ang_cont.pow 4
  refine (tn_mul_int hi.abs hw).mono'
    ((hgm.sub hMm).mul (tn_ratio_meas hgm hMm)).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (tn_ratio_bound hg hM v) (abs_nonneg _)

set_option maxHeartbeats 800000 in
private lemma tn_entropy_comparison {g : Vec3 → ℝ} {a θ R A C K : ℝ} {U : Vec3}
    (hg : IsNormal g) (ha : 0 < a) (hθ : 0 < θ)
    (hR : 2 ≤ R) (hA : 2 ≤ A) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hU : ‖U‖ ≤ 1) (hc : |Real.log (a * tnPref θ)| ≤ K)
    (ht : (2 * θ)⁻¹ ≤ K) (hD : entProd g ≠ ⊤)
    (hb : (∫⁻ v in {v | A ≤ g v},
        ENNReal.ofReal (ang v * (g v * Real.log (g v)))) ≤
      ENNReal.ofReal C * entProd g) :
    let M := maxwellian a U θ
    Integrable (fun v => ang v * relDensity (g v) (M v)) (tnμ R) ∧
    tnEnt R g M ≤ (3 + 6 * (Real.log A + 5 * K)) * R ^ 2 * tnX R g M +
      C * (entProd g).toReal := by
  let M := maxwellian a U θ
  let L := 3 + 6 * (Real.log A + 5 * K)
  let X := fun v => (g v - M v) * tnRatio g M v
  let P := fun v => ang v * tnLarge A g v
  let F := fun v => ang v * relDensity (g v) (M v)
  have hK₀ : 0 ≤ K := by linarith
  have hlA := Real.log_nonneg (show 1 ≤ A by linarith)
  have hL : 0 ≤ L := by unfold L; linarith
  obtain ⟨hgi, hgm, hgn⟩ := tn_normal_data hg
  have hMc : Continuous M := by
    unfold M
    rw [← tn_encode_eq ha hθ U]
    exact tnZ_cont _
  have hMm := hMc.measurable
  have hMp : ∀ v, 0 < M v := maxwellian_pos ha hθ U
  have hXi : Integrable X (tnμ R) :=
    tn_X_integrable hgm hMm hgn hMp (hgi.integrableOn.sub (tn_int R hMc))
  obtain ⟨hPi, hPb⟩ := tn_large_integral (R := R) hgm hA hC hD hb
  have hFm : Measurable F :=
    tn_ang_meas.mul (((hgm.mul (hgm.div hMm).log).sub hgm).add hMm)
  have hFn : ∀ v, 0 ≤ F v :=
    fun v => mul_nonneg (ang_pos v).le (tn_rel_nonneg (hgn v) (hMp v))
  have hdom : ∀ᵐ v ∂tnμ R, F v ≤ L * R ^ 2 * X v + P v := by
    filter_upwards [tn_mem R] with v hv
    have hv' : ‖v‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    have hlog : |Real.log (M v)| ≤ 5 * K * R ^ 2 :=
      tn_log_ball ha hθ hR hK hU hc ht hv'
    have hp := add_pos_of_nonneg_of_pos (hgn v) (hMp v)
    have hq : 0 ≤ (g v - M v) ^ 2 / (g v + M v) :=
      div_nonneg (sq_nonneg _) hp.le
    have hmajor := tn_rel_major (hgn v) (hMp v) hA
      (by positivity : 0 ≤ 5 * K * R ^ 2) hlog (tn_large_nonneg hA g v)
        (fun h => by simp [tnLarge, h])
    have hcoef : 3 + 6 * (Real.log A + 5 * K * R ^ 2) ≤ L * R ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left
        (show 1 ≤ R ^ 2 by nlinarith) (show 0 ≤ 3 + 6 * Real.log A by linarith)
      unfold L
      linarith
    have hh := hmajor.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hcoef hq) _)
    calc
      F v ≤ ang v * (L * R ^ 2 * ((g v - M v) ^ 2 / (g v + M v)) +
          tnLarge A g v) :=
        mul_le_mul_of_nonneg_left hh (ang_pos v).le
      _ = _ := by
        unfold P X tnRatio
        ring
  have hs : Integrable (fun v => L * R ^ 2 * X v + P v) (tnμ R) :=
    (hXi.const_mul _).add hPi
  have hFi : Integrable F (tnμ R) := by
    refine hs.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [hdom] with v hv
    rw [Real.norm_of_nonneg (hFn v)]
    exact hv
  refine ⟨hFi, ?_⟩
  change (∫ v, F v ∂tnμ R) ≤ L * R ^ 2 * tnX R g M + C * (entProd g).toReal
  calc
    _ ≤ ∫ v, L * R ^ 2 * X v + P v ∂tnμ R :=
      integral_mono_ae hFi hs hdom
    _ = L * R ^ 2 * tnX R g M + ∫ v, P v ∂tnμ R := by
      rw [integral_add (hXi.const_mul _) hPi, integral_const_mul]
      rfl
    _ ≤ _ := add_le_add_right hPb _

private lemma tn_coord_cont (i : Fin 3) :
    Continuous (fun v : Vec3 => v i) := by
  have he : (fun v : Vec3 => v i) = fun v => inner ℝ (stdBasis i) v :=
    funext fun v => (inner_stdBasis_left i v).symm
  rw [he]
  fun_prop

private lemma tn_coord_abs (v : Vec3) (i : Fin 3) :
    |v i| ≤ ‖v‖ := by
  rw [← inner_stdBasis_left]
  simpa only [stdBasis_norm, one_mul] using
    abs_real_inner_le_norm (stdBasis i) v

private lemma tn_center_coord {U : Vec3} (hU : ‖U‖ ≤ 1)
    (v : Vec3) (i : Fin 3) :
    |v i - U i| ≤ 2 * ang v := by
  have h := tn_coord_abs (v - U) i
  simp only [PiLp.sub_apply] at h
  exact h.trans ((norm_sub_le v U).trans
    (by linarith [norm_le_ang v, one_le_ang v]))

private lemma tn_weighted_diff {R : ℝ} {g M P : Vec3 → ℝ}
    (hgi : Integrable g (tnμ R)) (hMi : Integrable M (tnμ R))
    (hc : Continuous P) (hb : ∀ v, |P v| ≤ 8 * ang v ^ 4) :
    |∫ v, P v * g v ∂tnμ R| ≤
      |∫ v, P v * M v ∂tnμ R| + 8 * tnDist R g M := by
  have hi : Integrable (fun v => g v - M v) (tnμ R) := hgi.sub hMi
  have hi₁ : Integrable (fun v => P v * M v) (tnμ R) := by
    simpa only [mul_comm] using tn_mul_int hMi hc
  have hi₂ : Integrable (fun v => P v * (g v - M v)) (tnμ R) := by
    simpa only [mul_comm] using tn_mul_int hi hc
  have hw : Integrable (fun v => ang v ^ 4 * |g v - M v|) (tnμ R) := by
    have hc' : Continuous (fun v => ang v ^ 4) := tn_ang_cont.pow 4
    simpa only [mul_comm] using tn_mul_int hi.abs hc'
  have he : (∫ v, P v * g v ∂tnμ R) =
      (∫ v, P v * M v ∂tnμ R) + ∫ v, P v * (g v - M v) ∂tnμ R := by
    rw [← integral_add hi₁ hi₂]
    apply integral_congr_ae
    filter_upwards with v
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  unfold tnDist
  rw [← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono hi₂.abs (hw.const_mul _)
  intro v
  change |P v * (g v - M v)| ≤ 8 * (ang v ^ 4 * |g v - M v|)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb v) (abs_nonneg _)

set_option maxHeartbeats 800000 in
private lemma tn_four_tests {U : Vec3} (hU : ‖U‖ ≤ 1)
    (T : (Vec3 → ℝ) → Prop)
    (hT : ∀ P, Continuous P → (∀ v, |P v| ≤ 8 * ang v ^ 4) → T P) :
    T (fun v => (v 0 - U 0) * ‖v - U‖ ^ 2) ∧
    T (fun v => (v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) ∧
    T (fun v => (v 0 - U 0) * (v 1 - U 1)) ∧
    T (fun v => (v 0 - U 0) * (v 2 - U 2)) := by
  have hc : ∀ i : Fin 3, Continuous (fun v : Vec3 => v i - U i) :=
    fun i => (tn_coord_cont i).sub continuous_const
  have hn : Continuous (fun v : Vec3 => ‖v - U‖ ^ 2) := by fun_prop
  have hs : ∀ v : Vec3, ‖v - U‖ ^ 2 ≤ 4 * ang v ^ 2 := by
    intro v
    have h : ‖v - U‖ ≤ 2 * ang v :=
      (norm_sub_le v U).trans (by linarith [norm_le_ang v, one_le_ang v])
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have h₂ : ∀ v : Vec3, ang v ^ 2 ≤ ang v ^ 4 :=
    fun v => pow_le_pow_right₀ (one_le_ang v) (by norm_num)
  have h₃ : ∀ v : Vec3, ang v ^ 3 ≤ ang v ^ 4 :=
    fun v => pow_le_pow_right₀ (one_le_ang v) (by norm_num)
  have hh := hT (fun v => (v 0 - U 0) * ‖v - U‖ ^ 2) ((hc 0).mul hn) (by
    intro v
    change |(v 0 - U 0) * ‖v - U‖ ^ 2| ≤ 8 * ang v ^ 4
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v - U‖)]
    have hv := ang_pos v
    calc
      _ ≤ 2 * ang v * (4 * ang v ^ 2) :=
        mul_le_mul (tn_center_coord hU v 0) (hs v) (sq_nonneg _) (by positivity)
      _ = 8 * ang v ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₃ v) (by norm_num))
  have hd := hT (fun v => (v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3)
    (((hc 0).pow 2).sub (hn.div_const 3)) (by
      intro v
      change |(v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3| ≤ 8 * ang v ^ 4
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (tn_center_coord hU v 0) 2
      rw [sq_abs] at hsq
      apply abs_le.mpr
      constructor <;> linarith [hs v, h₂ v, sq_nonneg (v 0 - U 0),
        sq_nonneg ‖v - U‖, sq_nonneg (ang v)])
  have ho (i : Fin 3) := hT (fun v => (v 0 - U 0) * (v i - U i))
    ((hc 0).mul (hc i)) (by
    intro v
    change |(v 0 - U 0) * (v i - U i)| ≤ 8 * ang v ^ 4
    rw [abs_mul]
    have hv := ang_pos v
    apply (mul_le_mul (tn_center_coord hU v 0) (tn_center_coord hU v i)
      (abs_nonneg _) (by positivity)).trans
    linarith [h₂ v, sq_nonneg (ang v)])
  exact ⟨hh, hd, ho 1, ho 2⟩

private lemma tn_linear_comparison {R : ℝ} {g M : Vec3 → ℝ} {U : Vec3}
    (hgi : Integrable g (tnμ R)) (hMi : Integrable M (tnμ R))
    (hU : ‖U‖ ≤ 1) :
    tnLinear R g U ≤ 32 * tnDist R g M + tnLinear R M U := by
  obtain ⟨hh, hd, h₁, h₂⟩ := tn_four_tests hU
    (fun P => |∫ v, P v * g v ∂tnμ R| ≤
      |∫ v, P v * M v ∂tnμ R| + 8 * tnDist R g M)
    (fun _ hc hb => tn_weighted_diff hgi hMi hc hb)
  unfold tnLinear
  linarith

private lemma tn_entropy_identity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log x = relDensity x y + (x - y) + x * Real.log y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [relDensity]
  · unfold relDensity
    rw [Real.log_div h.ne' hy.ne']
    ring

private lemma tn_flux_test {u K : ℝ} (hu : |u| ≤ K) (v : Vec3) :
    |v 0 - u| ≤ (1 + K) * ang v := by
  have hK := (abs_nonneg _).trans hu
  have h := abs_add_le (v 0) (-u)
  rw [abs_neg, ← sub_eq_add_neg] at h
  have hm := mul_le_mul_of_nonneg_left (one_le_ang v) hK
  linarith [tn_coord_abs v 0, norm_le_ang v]

private lemma tn_flux_rel {g M : Vec3 → ℝ} {R u K : ℝ}
    (hgm : Measurable g) (hMm : Measurable M)
    (hg : ∀ v, 0 ≤ g v) (hM : ∀ v, 0 < M v)
    (hu : |u| ≤ K)
    (hi : Integrable (fun v => ang v * relDensity (g v) (M v)) (tnμ R)) :
    Integrable (fun v => (v 0 - u) * relDensity (g v) (M v)) (tnμ R) ∧
      |∫ v, (v 0 - u) * relDensity (g v) (M v) ∂tnμ R| ≤
        (1 + K) * tnEnt R g M := by
  have hm : Measurable (fun v => relDensity (g v) (M v)) :=
    ((hgm.mul (hgm.div hMm).log).sub hgm).add hMm
  have hn := fun v => tn_rel_nonneg (hg v) (hM v)
  have hb : ∀ v : Vec3, |(v 0 - u) * relDensity (g v) (M v)| ≤
      (1 + K) * (ang v * relDensity (g v) (M v)) := by
    intro v
    rw [abs_mul, abs_of_nonneg (hn v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tn_flux_test hu v) (hn v)
  have hj : Integrable (fun v => (v 0 - u) * relDensity (g v) (M v)) (tnμ R) := by
    refine (hi.const_mul (1 + K)).mono'
      ((((tn_coord_cont 0).sub continuous_const).measurable.mul hm).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_eq_abs]
    exact hb v
  refine ⟨hj, ?_⟩
  unfold tnEnt
  rw [← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono hj.abs (hi.const_mul _) hb)

set_option maxHeartbeats 1000000 in
private lemma tn_flux_identity {g : Vec3 → ℝ} {a θ R u : ℝ} {U : Vec3}
    (ha : 0 < a) (hθ : 0 < θ)
    (hgi : Integrable g (tnμ R)) (hgn : ∀ v, 0 ≤ g v)
    (hmatch : SameMoments R g (maxwellian a U θ))
    (hi : Integrable (fun v => (v 0 - u) *
      relDensity (g v) (maxwellian a U θ v)) (tnμ R)) :
    let M := maxwellian a U θ
    (∫ v, (v 0 - u) * (g v * Real.log (g v)) ∂tnμ R) +
        (2 * θ)⁻¹ * (∫ v, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v ∂tnμ R) =
      (∫ v, (v 0 - u) * relDensity (g v) (M v) ∂tnμ R) +
      Real.log (a * tnPref θ) * (∫ v, (v 0 - u) * g v ∂tnμ R) +
      (2 * θ)⁻¹ * (u - U 0) * (∫ v, ‖v - U‖ ^ 2 * g v ∂tnμ R) := by
  let M := maxwellian a U θ
  let c := Real.log (a * tnPref θ)
  let t := (2 * θ)⁻¹
  let F := fun v : Vec3 => (v 0 - u) * relDensity (g v) (M v)
  let G := fun v : Vec3 => (v 0 - u) * (g v - M v)
  let P := fun v : Vec3 => (v 0 - u) * g v
  let Q := fun v : Vec3 => ‖v - U‖ ^ 2 * g v
  let W := fun v : Vec3 => (v 0 - U 0) * ‖v - U‖ ^ 2 * g v
  have hMc : Continuous M := by
    unfold M
    rw [← tn_encode_eq ha hθ U]
    exact tnZ_cont _
  have hsub : Integrable (fun v => g v - M v) (tnμ R) :=
    hgi.sub (tn_int R hMc)
  have hcoord : Continuous (fun v : Vec3 => v 0 - u) :=
    (tn_coord_cont 0).sub continuous_const
  have hs : Continuous (fun v : Vec3 => ‖v - U‖ ^ 2) := by fun_prop
  have hG : Integrable G (tnμ R) := by
    simpa only [G, mul_comm] using tn_mul_int hsub hcoord
  have hP : Integrable P (tnμ R) := by
    simpa only [P, mul_comm] using tn_mul_int hgi hcoord
  have hQ : Integrable Q (tnμ R) := by
    simpa only [Q, mul_comm] using tn_mul_int hgi hs
  have hW : Integrable W (tnμ R) := by
    have hc : Continuous (fun v : Vec3 => (v 0 - U 0) * ‖v - U‖ ^ 2) :=
      ((tn_coord_cont 0).sub continuous_const).mul hs
    simpa only [W, mul_comm] using tn_mul_int hgi hc
  have hz : (∫ v, G v ∂tnμ R) = 0 := by
    have h := (tn_pair_zero_iff hsub).mpr hmatch (-u, stdBasis 0, 0)
    calc
      _ = tnPair R (fun v => g v - M v) (-u, stdBasis 0, 0) := by
        apply integral_congr_ae
        filter_upwards with v
        simp only [G, tnT, inner_stdBasis_left]
        ring
      _ = 0 := h
  have hF : Integrable F (tnμ R) := hi
  have hFG : Integrable (fun v => F v + G v) (tnμ R) := hF.add hG
  have hFGP : Integrable (fun v => F v + G v + c * P v) (tnμ R) :=
    hFG.add (hP.const_mul c)
  have hFGPQ : Integrable (fun v => F v + G v + c * P v +
      t * (u - U 0) * Q v) (tnμ R) := hFGP.add (hQ.const_mul _)
  have he : (∫ v, (v 0 - u) * (g v * Real.log (g v)) ∂tnμ R) =
      ∫ v, F v + G v + c * P v + t * (u - U 0) * Q v - t * W v ∂tnμ R := by
    apply integral_congr_ae
    filter_upwards with v
    rw [tn_entropy_identity (hgn v) (maxwellian_pos ha hθ U v),
      tn_log_formula ha hθ U v]
    unfold F G P Q W M c t
    ring
  rw [he, integral_sub hFGPQ (hW.const_mul t),
    integral_add hFGP (hQ.const_mul _), integral_add hFG (hP.const_mul c),
    integral_add hF hG, hz, integral_const_mul, integral_const_mul, integral_const_mul]
  change (∫ v, F v ∂tnμ R) + 0 + c * (∫ v, P v ∂tnμ R) +
      t * (u - U 0) * (∫ v, Q v ∂tnμ R) - t * (∫ v, W v ∂tnμ R) +
      t * (∫ v, W v ∂tnμ R) =
    (∫ v, F v ∂tnμ R) + c * (∫ v, P v ∂tnμ R) +
      t * (u - U 0) * (∫ v, Q v ∂tnμ R)
  ring

private lemma tn_ball_energy {g : Vec3 → ℝ} {R : ℝ} {U : Vec3}
    (hg : IsNormal g) (hR : 2 ≤ R) (hU : ‖U‖ ≤ 1) :
    |∫ v, ‖v - U‖ ^ 2 * g v ∂tnμ R| ≤ 4 * R ^ 2 := by
  obtain ⟨hi, _, hn⟩ := tn_normal_data hg
  have hc : Continuous (fun v : Vec3 => ‖v - U‖ ^ 2) := by fun_prop
  have hgi : Integrable g (tnμ R) := hi.integrableOn
  have hj : Integrable (fun v => ‖v - U‖ ^ 2 * g v) (tnμ R) := by
    simpa only [mul_comm] using tn_mul_int hgi hc
  have hm : (∫ v, g v ∂tnμ R) ≤ 1 := by
    have h := integral_mono_measure (μ := tnμ R) Measure.restrict_le_self
      (Filter.Eventually.of_forall hn) hi
    exact h.trans hg.mass.le
  have hnn : 0 ≤ ∫ v, ‖v - U‖ ^ 2 * g v ∂tnμ R :=
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hn v)
  rw [abs_of_nonneg hnn]
  calc
    _ ≤ ∫ v, 4 * R ^ 2 * g v ∂tnμ R := by
      apply integral_mono_ae hj (hgi.const_mul _)
      filter_upwards [tn_mem R] with v hv
      have hv' : ‖v‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv
      have hs : ‖v - U‖ ≤ 2 * R := (norm_sub_le v U).trans (by linarith)
      exact mul_le_mul_of_nonneg_right
        (by linarith [pow_le_pow_left₀ (norm_nonneg _) hs 2]) (hn v)
    _ = 4 * R ^ 2 * (∫ v, g v ∂tnμ R) := integral_const_mul _ _
    _ ≤ 4 * R ^ 2 := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * R ^ 2)

private lemma tn_outside_bound {R : ℝ} {F W : Vec3 → ℝ}
    (hF : Integrable F) (hW : Integrable W (volume.restrict (tnOuter R)))
    (hn : ∀ v, 0 ≤ W v)
    (hb : ∀ v, R ≤ ‖v‖ → |F v| ≤ W v) :
    |(∫ v, F v) - ∫ v, F v ∂tnμ R| ≤ ∫ v in tnOuter R, W v := by
  let S := Metric.closedBall (0 : Vec3) R
  have hS : MeasurableSet S := measurableSet_closedBall
  have hsub : Sᶜ ⊆ tnOuter R := by
    intro v hv
    have h : ¬ ‖v‖ ≤ R := by
      simpa only [S, mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hv
    exact (lt_of_not_ge h).le
  have hw : Integrable W (volume.restrict Sᶜ) :=
    hW.mono_measure (Measure.restrict_mono hsub le_rfl)
  have he : (∫ v, F v) - ∫ v, F v ∂tnμ R = ∫ v in Sᶜ, F v := by
    have h := integral_add_compl hS hF
    change (∫ v, F v) - (∫ v in S, F v) = _
    linarith
  rw [he]
  calc
    _ ≤ ∫ v in Sᶜ, |F v| := abs_integral_le_integral_abs
    _ ≤ ∫ v in Sᶜ, W v := by
      apply integral_mono_ae hF.abs.integrableOn hw
      filter_upwards [ae_restrict_mem hS.compl] with v hv
      exact hb v (hsub hv)
    _ ≤ _ := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Filter.Eventually.of_forall hn) hW

private lemma tn_velocity_bound {g : Vec3 → ℝ} {C : ℝ}
    (hg : IsNormal g) (hC : 1 ≤ C)
    (ht : Integrable (fun v => ang v * g v) (volume.restrict (tnOuter 2)))
    (hb : (∫ v in tnOuter 2, ang v * g v) ≤ 4 * C / 2 ^ 2) :
    Integrable (fun v => v 0 * g v) ∧ |velU g| ≤ 2 + C := by
  obtain ⟨hi, hm, hn⟩ := tn_normal_data hg
  have hw := tn_first_integrable hi ht
  have hpoint : ∀ v : Vec3, |v 0 * g v| ≤ ang v * g v := by
    intro v
    rw [abs_mul, abs_of_nonneg (hn v)]
    exact mul_le_mul_of_nonneg_right
      ((tn_coord_abs v 0).trans (norm_le_ang v)) (hn v)
  have hj : Integrable (fun v => v 0 * g v) := by
    refine hw.mono' ((tn_coord_cont 0).measurable.mul hm).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs]
    exact hpoint v
  have htail := tn_outside_bound hj ht
    (fun v => mul_nonneg (ang_pos v).le (hn v)) (fun v _ => hpoint v)
  have hball : |∫ v, v 0 * g v ∂tnμ 2| ≤ 2 := by
    have hgi : Integrable g (tnμ 2) := hi.integrableOn
    have hmass : (∫ v, g v ∂tnμ 2) ≤ 1 :=
      (integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall hn) hi).trans hg.mass.le
    calc
      _ ≤ ∫ v, |v 0 * g v| ∂tnμ 2 := abs_integral_le_integral_abs
      _ ≤ ∫ v, 2 * g v ∂tnμ 2 := by
        apply integral_mono_ae hj.abs.integrableOn (hgi.const_mul _)
        filter_upwards [tn_mem 2] with v hv
        have hv' : ‖v‖ ≤ 2 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using hv
        rw [abs_mul, abs_of_nonneg (hn v)]
        exact mul_le_mul_of_nonneg_right ((tn_coord_abs v 0).trans hv') (hn v)
      _ = 2 * (∫ v, g v ∂tnμ 2) := integral_const_mul _ _
      _ ≤ 2 := by linarith
  refine ⟨hj, ?_⟩
  rw [velU, hg.mass, div_one, massFlux]
  have h := abs_add_le
    ((∫ v, v 0 * g v) - ∫ v, v 0 * g v ∂tnμ 2)
    (∫ v, v 0 * g v ∂tnμ 2)
  rw [sub_add_cancel] at h
  linarith

private lemma tn_full_center {g : Vec3 → ℝ} (hg : IsNormal g)
    (hi : Integrable (fun v => v 0 * g v)) (b : ℝ) :
    Integrable (fun v => (v 0 - b) * g v) ∧
      (∫ v, (v 0 - b) * g v) = velU g - b := by
  have hgi := (tn_normal_data hg).1
  have he : (fun v => (v 0 - b) * g v) =
      fun v => v 0 * g v - b * g v := by
    funext v
    ring
  rw [he]
  refine ⟨hi.sub (hgi.const_mul b), ?_⟩
  rw [integral_sub hi (hgi.const_mul b), integral_const_mul, velU, hg.mass,
    div_one]
  change massFlux g - b * dens g = massFlux g - b
  rw [hg.mass, mul_one]

private lemma tn_full_flux_int {g : Vec3 → ℝ} {K : ℝ}
    (hg : IsNormal g) (hu : |velU g| ≤ K) :
    Integrable (fun v => (v 0 - velU g) * (g v * Real.log (g v))) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hu
  have hm := hg.fin.meas
  have hi := hg.fin.integrable_mul_log
  have hmeas : Measurable (fun v => (v 0 - velU g) * (g v * Real.log (g v))) :=
    (((tn_coord_cont 0).sub continuous_const).measurable).mul (hm.mul hm.log)
  refine (hi.abs.const_mul (1 + K)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with v
  change ‖(v 0 - velU g) * (g v * Real.log (g v))‖ ≤
    (1 + K) * |ang v ^ 2 * (g v * Real.log (g v))|
  rw [Real.norm_eq_abs, abs_mul, abs_mul (ang v ^ 2),
    abs_of_nonneg (sq_nonneg (ang v)), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (tn_flux_test hu v).trans
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [one_le_ang v]) (by positivity)

private noncomputable def tnTailWeight (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ang v * g v * (Real.log (ang v) + |Real.log (g v)|)

private lemma tn_tail_weight_nonneg {g : Vec3 → ℝ} (hg : ∀ v, 0 ≤ g v)
    (v : Vec3) : 0 ≤ tnTailWeight g v :=
  mul_nonneg (mul_nonneg (ang_pos v).le (hg v))
    (add_nonneg (Real.log_nonneg (one_le_ang v)) (abs_nonneg _))

private lemma tn_tail_weight_bound {g : Vec3 → ℝ} {R C : ℝ} {N : ℕ}
    (hg : IsNormal g) (hR : 2 ≤ R) (hC : 1 ≤ C)
    (hfin : entProd g ≠ ⊤)
    (hb : (∫⁻ v in tnOuter R, ENNReal.ofReal (tnTailWeight g v)) ≤
      ENNReal.ofReal C * (entProd g + ENNReal.ofReal (R ^ N)⁻¹)) :
    Integrable (tnTailWeight g) (volume.restrict (tnOuter R)) ∧
      (∫ v in tnOuter R, tnTailWeight g v) ≤
        C * ((entProd g).toReal + (R ^ N)⁻¹) := by
  have hC₀ : 0 ≤ C := by linarith
  have hR₀ : 0 < R := by linarith
  have hm := hg.fin.meas
  have hlog : Measurable (fun v => |Real.log (g v)|) := by
    simpa only [Real.norm_eq_abs] using hm.log.norm
  have hw : Measurable (tnTailWeight g) :=
    (tn_ang_meas.mul hm).mul (tn_ang_meas.log.add hlog)
  refine tn_real_of_bound hw (tn_tail_weight_nonneg hg.fin.nonneg)
    (by positivity) ?_
  rw [ENNReal.ofReal_mul hC₀, ENNReal.ofReal_add ENNReal.toReal_nonneg
    (by positivity), ENNReal.ofReal_toReal hfin]
  exact hb

private lemma tn_tail_centered {g : Vec3 → ℝ} {R K b : ℝ}
    (hg : IsNormal g) (hR : 2 ≤ R) (hb : |b| ≤ K)
    (hw : Integrable (tnTailWeight g) (volume.restrict (tnOuter R)))
    (f : Vec3 → ℝ)
    (hf : Integrable (fun v => (v 0 - b) * f v))
    (hsize : ∀ v, R ≤ ‖v‖ → |f v| ≤
      2 * (g v * (Real.log (ang v) + |Real.log (g v)|))) :
    |(∫ v, (v 0 - b) * f v) - ∫ v, (v 0 - b) * f v ∂tnμ R| ≤
      2 * (1 + K) * (∫ v in tnOuter R, tnTailWeight g v) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hb
  rw [← integral_const_mul]
  apply tn_outside_bound hf (hw.const_mul (2 * (1 + K)))
  · intro v
    exact mul_nonneg (by positivity) (tn_tail_weight_nonneg hg.fin.nonneg v)
  · intro v hv
    rw [abs_mul]
    have ha := ang_pos v
    calc
      _ ≤ (1 + K) * ang v *
          (2 * (g v * (Real.log (ang v) + |Real.log (g v)|))) :=
        mul_le_mul (tn_flux_test hb v) (hsize v hv) (abs_nonneg _) (by positivity)
      _ = _ := by unfold tnTailWeight; ring

private lemma tn_tail_mass_size {g : Vec3 → ℝ} {R : ℝ}
    (hg : ∀ v, 0 ≤ g v) (hR : 2 ≤ R) (v : Vec3) (hv : R ≤ ‖v‖) :
    |g v| ≤ 2 * (g v * (Real.log (ang v) + |Real.log (g v)|)) := by
  have ha : 2 ≤ ang v := hR.trans (hv.trans (norm_le_ang v))
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [two_mul_sub_div_add_le_log (by norm_num : (1 : ℝ) ≤ 2)]
  have h : 1 ≤ 2 * (Real.log (ang v) + |Real.log (g v)|) := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ha,
      abs_nonneg (Real.log (g v))]
  rw [abs_of_nonneg (hg v)]
  linarith [mul_le_mul_of_nonneg_left h (hg v)]

private lemma tn_tail_entropy_size {g : Vec3 → ℝ}
    (hg : ∀ v, 0 ≤ g v) (v : Vec3) :
    |g v * Real.log (g v)| ≤
      2 * (g v * (Real.log (ang v) + |Real.log (g v)|)) := by
  rw [abs_mul, abs_of_nonneg (hg v)]
  have h : |Real.log (g v)| ≤ 2 * (Real.log (ang v) + |Real.log (g v)|) := by
    linarith [Real.log_nonneg (one_le_ang v), abs_nonneg (Real.log (g v))]
  linarith [mul_le_mul_of_nonneg_left h (hg v)]

private lemma tn_center_match {g M : Vec3 → ℝ} {R : ℝ}
    (hgi : Integrable g (tnμ R)) (hMi : Integrable M (tnμ R))
    (hm : SameMoments R g M) (b : ℝ) :
    (∫ v, (v 0 - b) * g v ∂tnμ R) = ∫ v, (v 0 - b) * M v ∂tnμ R := by
  have hc : Continuous (fun v : Vec3 => v 0 - b) :=
    (tn_coord_cont 0).sub continuous_const
  have hg' : Integrable (fun v => (v 0 - b) * g v) (tnμ R) := by
    simpa only [mul_comm] using tn_mul_int hgi hc
  have hM' : Integrable (fun v => (v 0 - b) * M v) (tnμ R) := by
    simpa only [mul_comm] using tn_mul_int hMi hc
  have hz := (tn_pair_zero_iff (hgi.sub hMi)).mpr hm (-b, stdBasis 0, 0)
  apply sub_eq_zero.mp
  rw [← integral_sub hg' hM']
  calc
    _ = tnPair R (fun v => g v - M v) (-b, stdBasis 0, 0) := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [tnT, inner_stdBasis_left]
      ring
    _ = 0 := hz

private lemma tn_absorb_tail {T B D R : ℝ} (N : ℕ)
    (hT : 1 ≤ T) (hR : 2 ≤ R) (hD : 0 ≤ D) (hd : D ≤ 1) :
    T * (D + (R ^ N)⁻¹) + B * (R ^ N)⁻¹ ≤
      R ^ 10 * D + (T * T ^ N + T + B) * (R ^ N)⁻¹ := by
  have hr : 0 < R := by linarith
  have ht : 0 < T := by linarith
  have hs : 0 ≤ (R ^ N)⁻¹ := by positivity
  by_cases h : T ≤ R
  · have hp : T ≤ R ^ 10 := by
      calc
        _ ≤ R := h
        _ = R ^ 1 := by simp
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hn : 0 ≤ T * T ^ N * (R ^ N)⁻¹ := by positivity
    linarith [mul_le_mul_of_nonneg_right hp hD]
  · have hp := pow_le_pow_left₀ hr.le (lt_of_not_ge h).le N
    have h₁ : 1 ≤ T ^ N * (R ^ N)⁻¹ := by
      calc
        1 = R ^ N * (R ^ N)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hp hs
    have h₂ := mul_le_mul_of_nonneg_left (hd.trans h₁) ht.le
    have hn : 0 ≤ R ^ 10 * D := by positivity
    linarith

private lemma tn_max_center_tail :
    ∃ η > (0 : ℝ), ∀ N : ℕ, ∃ B ≥ (1 : ℝ),
      ∀ R ≥ (2 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η →
        0 < a ∧ 0 < θ ∧ ‖U‖ ≤ 1 ∧
        |∫ v, (v 0 - U 0) * maxwellian a U θ v ∂tnμ R| ≤ B * (R ^ N)⁻¹ ∧
        tnLinear R (maxwellian a U θ) U ≤ B * (R ^ N)⁻¹ :=
  NearDual.center_tail

set_option maxHeartbeats 1600000 in
private lemma tn_center_errors (H : CitedInputs) :
    ∃ η > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∃ K ≥ (1 : ℝ), ∀ N : ℕ, ∃ B ≥ (1 : ℝ),
      ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
      ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η →
        SameMoments R g (maxwellian a U θ) →
        let u := velU g
        let E := R ^ 10 * (entProd g).toReal + B * (R ^ N)⁻¹
        |u| ≤ K ∧
        |entFlux g - ∫ v, (v 0 - u) * (g v * Real.log (g v)) ∂tnμ R| ≤ E ∧
        |∫ v, (v 0 - u) * g v ∂tnμ R| ≤ E ∧
        |u - U 0| ≤ E ∧
        tnLinear R (maxwellian a U θ) U ≤ B * (R ^ N)⁻¹ := by
  obtain ⟨η, hη, hmax⟩ := tn_max_center_tail
  obtain ⟨δ, hδ, A, hA, C₀, hC₀, _, hfast⟩ := large_and_fast H
  obtain ⟨C₂, hC₂, hfast₂⟩ := hfast 2
  let K := 2 + C₂
  have hK : 1 ≤ K := by unfold K; linarith
  have hK₀ : 0 ≤ K := by linarith
  refine ⟨η, hη, max 4 δ⁻¹, le_max_of_le_left (by norm_num), K, hK, ?_⟩
  intro N
  obtain ⟨B, hB, hM⟩ := hmax N
  obtain ⟨C, hC, hfastN⟩ := hfast N
  let T := 2 * (1 + K) * C
  let B' := T * T ^ N + T + B
  have hT : 1 ≤ T := by
    unfold T
    exact one_le_mul_of_one_le_of_one_le (by linarith) hC
  have hT₀ : 0 < T := by linarith
  have hBB : B ≤ B' := by
    unfold B'
    linarith [show 0 ≤ T * T ^ N by positivity]
  refine ⟨B', hB.trans hBB, ?_⟩
  intro R hR g hg hD a U θ hc hm
  have hR₄ : 4 ≤ R := (le_max_left _ _).trans hR
  have hR₂ : 2 ≤ R := by linarith
  have hr : 0 < R := by linarith
  have hδg : entProd g ≤ ENNReal.ofReal δ :=
    hD.trans (ENNReal.ofReal_le_ofReal
      (tn_inv_bound hδ hR₂ ((le_max_right _ _).trans hR)))
  have hsmall : entProd g ≤ ENNReal.ofReal ((2 : ℝ) ^ 2)⁻¹ := by
    apply hD.trans
    apply ENNReal.ofReal_le_ofReal
    apply tn_inv_bound (by norm_num) hR₂
    norm_num
    exact hR₄
  have hfin : entProd g ≠ ⊤ := (hD.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨hgi, hgm, hgn⟩ := tn_normal_data hg
  obtain ⟨hi₂, hb₂⟩ :=
    tn_fast_tail hgm hgn (le_refl (2 : ℝ)) hC₂ hsmall
      (hfast₂ g hg hδg 2 le_rfl)
  obtain ⟨hcoord, hu⟩ := tn_velocity_bound hg hC₂ hi₂ hb₂
  obtain ⟨ha, hθ, hU, hcenter, hlin⟩ := hM R hR₂ a U θ hc
  have hU₀ : |U 0| ≤ K := (tn_coord_abs U 0).trans (hU.trans hK)
  obtain ⟨hw, hwb⟩ := tn_tail_weight_bound (N := N) hg hR₂ hC hfin
    (hfastN g hg hδg R hR₂)
  let D := (entProd g).toReal
  let s := (R ^ N)⁻¹
  let E := R ^ 10 * D + B' * s
  have hDn : 0 ≤ D := ENNReal.toReal_nonneg
  have hs : 0 ≤ s := by unfold s; positivity
  have hd : D ≤ 1 := by
    apply (tn_prod_small hR₂ hD).trans
    exact tn_inv_bound zero_lt_one hR₂ (by rw [inv_one]; linarith)
  have hB₀ : 0 ≤ B := by linarith
  have hsum : 2 * (1 + K) * (∫ v in tnOuter R, tnTailWeight g v) +
      B * s ≤ E := by
    calc
      _ ≤ 2 * (1 + K) * (C * (D + s)) + B * s :=
        add_le_add_left (mul_le_mul_of_nonneg_left hwb (by positivity)) _
      _ = T * (D + s) + B * s := by unfold T; ring
      _ ≤ E := tn_absorb_tail N hT hR₂ hDn hd
  have htail : 2 * (1 + K) * (∫ v in tnOuter R, tnTailWeight g v) ≤ E := by
    linarith [mul_nonneg hB₀ hs]
  have hF := tn_tail_centered hg hR₂ hu hw
    (fun v => g v * Real.log (g v)) (tn_full_flux_int hg hu)
    (fun v _ => tn_tail_entropy_size hgn v)
  have hP (b : ℝ) (hb : |b| ≤ K) :
      |velU g - b - ∫ v, (v 0 - b) * g v ∂tnμ R| ≤
        2 * (1 + K) * (∫ v in tnOuter R, tnTailWeight g v) := by
    obtain ⟨hi, he⟩ := tn_full_center hg hcoord b
    have h := tn_tail_centered hg hR₂ hb hw g hi (tn_tail_mass_size hgn hR₂)
    rwa [he] at h
  have hMc : Continuous (maxwellian a U θ) := by
    rw [← tn_encode_eq ha hθ U]
    exact tnZ_cont _
  have hmatch := tn_center_match hgi.integrableOn (tn_int R hMc) hm (U 0)
  refine ⟨hu, hF.trans htail, ?_, ?_, ?_⟩
  · have h := (hP (velU g) hu).trans htail
    simpa only [sub_self, zero_sub, abs_neg] using h
  · have h := hP (U 0) hU₀
    rw [hmatch] at h
    let I := ∫ v, (v 0 - U 0) * maxwellian a U θ v ∂tnμ R
    have ht := abs_add_le (velU g - U 0 - I) I
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add h hcenter).trans hsum)
  · exact hlin.trans (mul_le_mul_of_nonneg_right hBB hs)

set_option maxHeartbeats 1000000 in
private lemma tn_flux_comparison {g : Vec3 → ℝ} {a θ R K J E : ℝ} {U : Vec3}
    (hg : IsNormal g) (ha : 0 < a) (hθ : 0 < θ)
    (hR : 2 ≤ R) (hU : ‖U‖ ≤ 1) (hK : 1 ≤ K)
    (hc : |Real.log (a * tnPref θ)| ≤ K) (ht : (2 * θ)⁻¹ ≤ K)
    (hmatch : SameMoments R g (maxwellian a U θ))
    (hi : Integrable (fun v => ang v * relDensity (g v)
      (maxwellian a U θ v)) (tnμ R))
    (hu : |velU g| ≤ J)
    (hF : |entFlux g - ∫ v, (v 0 - velU g) * (g v * Real.log (g v)) ∂tnμ R| ≤ E)
    (hP : |∫ v, (v 0 - velU g) * g v ∂tnμ R| ≤ E)
    (hV : |velU g - U 0| ≤ E) :
    tnFlux R g U θ ≤ (1 + J) * tnEnt R g (maxwellian a U θ) +
      (1 + 5 * K) * R ^ 2 * E := by
  let u := velU g
  let M := maxwellian a U θ
  let c := Real.log (a * tnPref θ)
  let t := (2 * θ)⁻¹
  let F := ∫ v, (v 0 - u) * (g v * Real.log (g v)) ∂tnμ R
  let P := ∫ v, (v 0 - u) * g v ∂tnμ R
  let Q := ∫ v, ‖v - U‖ ^ 2 * g v ∂tnμ R
  let W := ∫ v, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v ∂tnμ R
  let Z := ∫ v, (v 0 - u) * relDensity (g v) (M v) ∂tnμ R
  have hE : 0 ≤ E := (abs_nonneg _).trans hV
  have hK₀ : 0 ≤ K := by linarith
  have ht₀ : 0 < t := by unfold t; positivity
  obtain ⟨hgi, hgm, hgn⟩ := tn_normal_data hg
  have hMm : Measurable M := by
    unfold M
    rw [← tn_encode_eq ha hθ U]
    exact (tnZ_cont _).measurable
  obtain ⟨hZi, hZ⟩ := tn_flux_rel hgm hMm hgn (maxwellian_pos ha hθ U) hu hi
  have he : F + t * W = Z + c * P + t * (u - U 0) * Q :=
    tn_flux_identity ha hθ hgi.integrableOn hgn hmatch hZi
  have he' : entFlux g + t * W =
      (entFlux g - F) + (Z + c * P + t * (u - U 0) * Q) := by
    rw [← he]
    ring
  have hp : |c * P| ≤ K * E := by
    rw [abs_mul]
    exact mul_le_mul hc hP (abs_nonneg _) hK₀
  have hq : |t * (u - U 0) * Q| ≤ K * E * (4 * R ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos ht₀]
    exact mul_le_mul (mul_le_mul ht hV (abs_nonneg _) hK₀)
      (tn_ball_energy hg hR hU) (abs_nonneg _) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right
    (show 1 ≤ R ^ 2 by nlinarith) (mul_nonneg (show 0 ≤ 1 + K by linarith) hE)
  change |entFlux g + t * W| ≤ (1 + J) * tnEnt R g M + (1 + 5 * K) * R ^ 2 * E
  change |entFlux g - F| ≤ E at hF
  change |Z| ≤ (1 + J) * tnEnt R g M at hZ
  rw [he']
  calc
    _ ≤ |entFlux g - F| + |Z + c * P + t * (u - U 0) * Q| :=
      abs_add_le _ _
    _ ≤ E + (|Z + c * P| + |t * (u - U 0) * Q|) :=
      add_le_add hF (abs_add_le _ _)
    _ ≤ E + ((|Z| + |c * P|) + K * E * (4 * R ^ 2)) :=
      add_le_add_right (add_le_add (abs_add_le _ _) hq) _
    _ ≤ _ := by linarith

set_option maxHeartbeats 1600000 in
private lemma tn_remainders (H : CitedInputs) :
    ∃ η > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∃ L ≥ (1 : ℝ), ∀ N : ℕ, ∃ B ≥ (1 : ℝ),
      ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
      ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η →
        SameMoments R g (maxwellian a U θ) →
        let M := maxwellian a U θ
        let D := (entProd g).toReal
        let E := B * (R ^ N)⁻¹
        tnEnt R g M ≤ L * (R ^ 2 * tnX R g M + R ^ 12 * D) + E ∧
        tnFlux R g U θ ≤ L * (tnEnt R g M + R ^ 12 * D) + E ∧
        tnLinear R g U ≤ L * tnDist R g M + E := by
  obtain ⟨η₁, hη₁, K, hK, hbox⟩ := tn_log_window
  obtain ⟨δ, hδ, A, hA, C, hC, hlarge⟩ := large_values H
  obtain ⟨η₂, hη₂, R₀, hR₀, J, hJ, hcenter⟩ := tn_center_errors H
  let L₁ := 3 + 6 * (Real.log A + 5 * K)
  let L₂ := 1 + 5 * K
  let L := max (max L₁ C) (max (max (1 + J) L₂) 32)
  have h₁ : L₁ ≤ L := le_max_of_le_left (le_max_left _ _)
  have h₂ : C ≤ L := le_max_of_le_left (le_max_right _ _)
  have h₃ : 1 + J ≤ L := le_max_of_le_right
    (le_max_of_le_left (le_max_left _ _))
  have h₄ : L₂ ≤ L := le_max_of_le_right
    (le_max_of_le_left (le_max_right _ _))
  have h₅ : 32 ≤ L := le_max_of_le_right (le_max_right _ _)
  have hL : 1 ≤ L := hC.trans h₂
  have hL₂ : 1 ≤ L₂ := by unfold L₂; linarith
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, max R₀ δ⁻¹, le_max_of_le_left hR₀,
    L, hL, ?_⟩
  intro N
  obtain ⟨B, hB, hb⟩ := hcenter (N + 2)
  refine ⟨L₂ * B, one_le_mul_of_one_le_of_one_le hL₂ hB, ?_⟩
  intro R hR g hg hD a U θ hclose hmatch
  have hR' : R₀ ≤ R := (le_max_left _ _).trans hR
  have hR₂ := hR₀.trans hR'
  have hR₁ : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hδg : entProd g ≤ ENNReal.ofReal δ :=
    hD.trans (ENNReal.ofReal_le_ofReal
      (tn_inv_bound hδ hR₂ ((le_max_right _ _).trans hR)))
  have hfin : entProd g ≠ ⊤ := (hD.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨ha, hθ, hU, hc, ht⟩ := hbox a U θ (hclose.trans (min_le_left _ _))
  obtain ⟨hu, hF, hP, hV, hMtail⟩ :=
    hb R hR' g hg hD a U θ (hclose.trans (min_le_right _ _)) hmatch
  let M := maxwellian a U θ
  let D := (entProd g).toReal
  let s := (R ^ N)⁻¹
  let e := B * (R ^ (N + 2))⁻¹
  have hD₀ : 0 ≤ D := ENNReal.toReal_nonneg
  have hB₀ : 0 ≤ B := by linarith
  have hL₂₀ : 0 ≤ L₂ := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  have he₀ : 0 ≤ e := by unfold e; positivity
  have hshift : R ^ 2 * e = B * s := tn_error_shift hR₂ N
  have herr : e ≤ L₂ * B * s := by
    calc
      _ ≤ R ^ 2 * e := le_mul_of_one_le_left he₀ (one_le_pow₀ hR₁)
      _ = B * s := hshift
      _ ≤ L₂ * B * s := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hB₀ hL₂) hs
  have hMc : Continuous M := by
    unfold M
    rw [← tn_encode_eq ha hθ U]
    exact tnZ_cont _
  have hMp : ∀ v, 0 < M v := maxwellian_pos ha hθ U
  obtain ⟨hgi, _, hgn⟩ := tn_normal_data hg
  obtain ⟨hi, he⟩ := tn_entropy_comparison hg ha hθ hR₂ hA hC hK hU hc ht
    hfin (hlarge g hg hδg)
  have hX := tn_X_nonneg R hgn hMp
  have hEnt : 0 ≤ tnEnt R g M := by
    apply integral_nonneg
    intro v
    exact mul_nonneg (ang_pos v).le (tn_rel_nonneg (hgn v) (hMp v))
  have hdist : 0 ≤ tnDist R g M :=
    integral_nonneg fun v => mul_nonneg (pow_nonneg (ang_pos v).le _) (abs_nonneg _)
  have hf := tn_flux_comparison hg ha hθ hR₂ hU hK hc ht hmatch hi hu hF hP hV
  have hl := tn_linear_comparison (R := R) hgi.integrableOn (tn_int R hMc) hU
  change tnEnt R g M ≤ L * (R ^ 2 * tnX R g M + R ^ 12 * D) + L₂ * B * s ∧
    tnFlux R g U θ ≤ L * (tnEnt R g M + R ^ 12 * D) + L₂ * B * s ∧
    tnLinear R g U ≤ L * tnDist R g M + L₂ * B * s
  refine ⟨?_, ?_, ?_⟩
  · change tnEnt R g M ≤ L₁ * R ^ 2 * tnX R g M + C * D at he
    have hx' := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg R) hX)
    have hd' : C * D ≤ L * (R ^ 12 * D) := by
      calc
        _ ≤ C * (R ^ 12 * D) := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hD₀ (one_le_pow₀ hR₁)) hC₀
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
    have hn := mul_nonneg (mul_nonneg hL₂₀ hB₀) hs
    linarith
  · change tnFlux R g U θ ≤ (1 + J) * tnEnt R g M +
        L₂ * R ^ 2 * (R ^ 10 * D + e) at hf
    have h₁' := mul_le_mul_of_nonneg_right h₃ hEnt
    have h₂' := mul_le_mul_of_nonneg_right h₄
      (show 0 ≤ R ^ 12 * D by positivity)
    calc
      _ ≤ (1 + J) * tnEnt R g M + L₂ * R ^ 2 * (R ^ 10 * D + e) := hf
      _ = (1 + J) * tnEnt R g M + L₂ * (R ^ 12 * D) +
          L₂ * (R ^ 2 * e) := by ring
      _ ≤ _ := by rw [hshift]; linarith
  · have hd' := mul_le_mul_of_nonneg_right h₅ hdist
    have htail : tnLinear R M U ≤ e := hMtail
    exact hl.trans (add_le_add hd' (htail.trans herr))

private lemma tn_package {K L R A B : ℝ} {N : ℕ}
    {g M : Vec3 → ℝ} {a θ : ℝ} {U : Vec3}
    (hM : M = maxwellian a U θ)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 2 ≤ R)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hdist : tnDist R g M ≤ 2 * K * Real.sqrt (entProd g).toReal +
      A * (R ^ (N + 2))⁻¹)
    (hx : tnX R g M ≤ (K ^ 2 + 2 * K) * R ^ 6 * (entProd g).toReal +
      2 * (A * (R ^ (N + 2))⁻¹))
    (he : tnEnt R g M ≤ L * (R ^ 2 * tnX R g M +
      R ^ 12 * (entProd g).toReal) + B * (R ^ N)⁻¹)
    (hf : tnFlux R g U θ ≤ L * (tnEnt R g M +
      R ^ 12 * (entProd g).toReal) + B * (R ^ N)⁻¹)
    (hl : tnLinear R g U ≤ L * tnDist R g M + B * (R ^ N)⁻¹) :
    let C₁ := L * (K ^ 2 + 2 * K + 1)
    let E₁ := 2 * L * A + B
    NearBounds
      (max (max (2 * K) C₁) (max (L * (C₁ + 1)) (L * (2 * K))))
      R ((max (max A E₁) (max (L * E₁ + B) (L * A + B))) * (R ^ N)⁻¹)
      g a U θ := by
  let C₁ := L * (K ^ 2 + 2 * K + 1)
  let E₁ := 2 * L * A + B
  let C := max (max (2 * K) C₁) (max (L * (C₁ + 1)) (L * (2 * K)))
  let E := max (max A E₁) (max (L * E₁ + B) (L * A + B))
  let D := (entProd g).toReal
  let s := (R ^ N)⁻¹
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hK₀ : 0 ≤ K := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hA₀ : 0 ≤ A := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  have hshift : R ^ 2 * (A * (R ^ (N + 2))⁻¹) = A * s :=
    tn_error_shift hR N
  have herr : A * (R ^ (N + 2))⁻¹ ≤ A * s := by
    rw [← hshift]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR₁)
  have hd : tnDist R g M ≤ 2 * K * Real.sqrt D + A * s :=
    hdist.trans (add_le_add_right herr _)
  have hpow : R ^ 8 ≤ R ^ 12 := pow_le_pow_right₀ hR₁ (by norm_num)
  have hx' : R ^ 2 * tnX R g M ≤
      (K ^ 2 + 2 * K) * R ^ 12 * D + 2 * A * s := by
    calc
      _ ≤ R ^ 2 * ((K ^ 2 + 2 * K) * R ^ 6 * D +
          2 * (A * (R ^ (N + 2))⁻¹)) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = (K ^ 2 + 2 * K) * R ^ 8 * D +
          2 * (R ^ 2 * (A * (R ^ (N + 2))⁻¹)) := by ring
      _ ≤ (K ^ 2 + 2 * K) * R ^ 12 * D + 2 * A * s := by
        rw [hshift, ← mul_assoc 2 A s]
        exact add_le_add_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) hD) _
  have he' : tnEnt R g M ≤ C₁ * R ^ 12 * D + E₁ * s := by
    calc
      _ ≤ L * (R ^ 2 * tnX R g M + R ^ 12 * D) + B * s := he
      _ ≤ L * ((K ^ 2 + 2 * K) * R ^ 12 * D + 2 * A * s + R ^ 12 * D) + B * s :=
        add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hx' _) hL₀) _
      _ = _ := by unfold C₁ E₁; ring
  have hf' : tnFlux R g U θ ≤ L * (C₁ + 1) * R ^ 12 * D + (L * E₁ + B) * s := by
    calc
      _ ≤ L * (tnEnt R g M + R ^ 12 * D) + B * s := hf
      _ ≤ L * (C₁ * R ^ 12 * D + E₁ * s + R ^ 12 * D) + B * s :=
        add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left he' _) hL₀) _
      _ = _ := by ring
  have hl' : tnLinear R g U ≤ L * (2 * K) * Real.sqrt D + (L * A + B) * s := by
    calc
      _ ≤ L * tnDist R g M + B * s := hl
      _ ≤ L * (2 * K * Real.sqrt D + A * s) + B * s :=
        add_le_add_left (mul_le_mul_of_nonneg_left hd hL₀) _
      _ = _ := by ring
  have hc₀ : 2 * K ≤ C := le_max_of_le_left (le_max_left _ _)
  have hc₁ : C₁ ≤ C := le_max_of_le_left (le_max_right _ _)
  have hc₂ : L * (C₁ + 1) ≤ C := le_max_of_le_right (le_max_left _ _)
  have hc₃ : L * (2 * K) ≤ C := le_max_of_le_right (le_max_right _ _)
  have he₀ : A ≤ E := le_max_of_le_left (le_max_left _ _)
  have he₁ : E₁ ≤ E := le_max_of_le_left (le_max_right _ _)
  have he₂ : L * E₁ + B ≤ E := le_max_of_le_right (le_max_left _ _)
  have he₃ : L * A + B ≤ E := le_max_of_le_right (le_max_right _ _)
  have hc : 0 ≤ C := le_trans (by positivity : 0 ≤ 2 * K) hc₀
  subst M
  change NearBounds C R (E * s) g a U θ
  constructor
  · apply hd.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        (hc₀.trans (le_mul_of_one_le_right hc (one_le_pow₀ hR₁)))
        (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right he₀ hs)
  · apply he'.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₁ (by positivity)) hD)
      (mul_le_mul_of_nonneg_right he₁ hs)
  · apply hf'.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₂ (by positivity)) hD)
      (mul_le_mul_of_nonneg_right he₂ hs)
  · apply hl'.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_right hc₃ (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right he₃ hs)

/-- The bounds for a Maxwellian near `M^♮` with the same moments. -/
theorem near_bounds (H : CitedInputs) :
    ∃ η₁ > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g →
      entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ → ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η₁ →
        SameMoments R g (maxwellian a U θ) → NearBounds C R (CN * (R ^ N)⁻¹) g a U θ := by
  obtain ⟨η, hη, R₁, hR₁, K, hK, hd⟩ := tn_duality H
  obtain ⟨η', hη', R₂, hR₂, L, hL, hr⟩ := tn_remainders H
  let C₁ := L * (K ^ 2 + 2 * K + 1)
  let C := max (max (2 * K) C₁) (max (L * (C₁ + 1)) (L * (2 * K)))
  have hC : 1 ≤ C :=
    le_max_of_le_left (le_max_of_le_left (by linarith))
  refine ⟨min η η', lt_min hη hη', max R₁ R₂, le_max_of_le_left hR₁, C, hC, ?_⟩
  intro N
  obtain ⟨A, hA, hdual⟩ := hd (N + 2)
  obtain ⟨B, hB, hrest⟩ := hr N
  let E₁ := 2 * L * A + B
  let CN := max (max A E₁) (max (L * E₁ + B) (L * A + B))
  have hCN : 1 ≤ CN := le_max_of_le_left (le_max_of_le_left hA)
  refine ⟨CN, hCN, ?_⟩
  intro R hR g hg hD a U θ hc hm
  have hR₀ : 2 ≤ R := hR₁.trans ((le_max_left _ _).trans hR)
  obtain ⟨hgm, hgn, ha, hθ, ht⟩ :=
    hdual R ((le_max_left _ _).trans hR) g hg hD a U θ
      (hc.trans (min_le_left _ _)) hm
  obtain ⟨he, hf, hl⟩ :=
    hrest R ((le_max_right _ _).trans hR) g hg hD a U θ
      (hc.trans (min_le_right _ _)) hm
  have hMm : Measurable (maxwellian a U θ) := by
    rw [← tn_encode_eq ha hθ U]
    exact (tnZ_cont _).measurable
  have hMp : ∀ v, 0 < maxwellian a U θ v := maxwellian_pos ha hθ U
  have hdist := tn_dual_dist hK hR₀ hgm hMm hD ht
  have hx := tn_dual_X hK hR₀ hgm hMm hgn hMp ht
  exact tn_package (N := N) (a := a) (U := U) (θ := θ) rfl
    hK hL hR₀ hA hB hdist hx he hf hl

/-- **Lemma 7.6.** There are `R₀` and for every `N` a number `C_N` such that for `R ≥ R₀` and all normal `g` with `𝔇(g) ≤ R^{-16}`
there is exactly one Maxwellian near `M^♮` with (7.8), and it satisfies (7.9) to (7.12). The constant `C` is absolute. For
every `η > 0` the parameters of this Maxwellian differ from the ones of `M^♮` at most by `η`, if `R` is large. -/
theorem near_equilibrium (H : CitedInputs) :
    ∃ η₀ > (0 : ℝ), η₀ ≤ 1 / 2 ∧ η₀ ≤ natTemp / 2 ∧
      (∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g →
        entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
        ∃ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η₀ ∧ SameMoments R g (maxwellian a U θ) ∧
          (∀ (a' : ℝ) (U' : Vec3) (θ' : ℝ), natDist a' U' θ' ≤ η₀ → SameMoments R g (maxwellian a' U' θ') →
            a' = a ∧ U' = U ∧ θ' = θ) ∧
          NearBounds C R (CN * (R ^ N)⁻¹) g a U θ) ∧
      ∀ η > (0 : ℝ), ∃ R₁ ≥ (2 : ℝ), ∀ R ≥ R₁, ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ →
        ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η₀ → SameMoments R g (maxwellian a U θ) → natDist a U θ ≤ η := by
  obtain ⟨η₀, hη₀, hhalf, htemp, hex, hclose⟩ := near_exists H
  obtain ⟨R₀, hR₀, hex⟩ := hex
  obtain ⟨η₁, hη₁, R₂, hR₂, C, hC, hb⟩ := near_bounds H
  obtain ⟨R₁, hR₁, hc⟩ := hclose η₁ hη₁
  refine ⟨η₀, hη₀, hhalf, htemp, ?_, hclose⟩
  refine ⟨max R₀ (max R₁ R₂), le_max_of_le_left hR₀, C, hC, ?_⟩
  intro N
  obtain ⟨CN, hCN, hbounds⟩ := hb N
  refine ⟨CN, hCN, ?_⟩
  intro R hR g hg hD
  have hr₀ : R₀ ≤ R := (le_max_left _ _).trans hR
  have hr₁ : R₁ ≤ R := (le_max_of_le_right (le_max_left _ _)).trans hR
  have hr₂ : R₂ ≤ R := (le_max_of_le_right (le_max_right _ _)).trans hR
  obtain ⟨a, U, θ, ha, hm, hu⟩ := hex R hr₀ g hg hD
  have ha₁ := hc R hr₁ g hg hD a U θ ha hm
  exact ⟨a, U, θ, ha, hm, hu, hbounds R hr₂ g hg hD a U θ ha₁ hm⟩

end GasFollowsEuler

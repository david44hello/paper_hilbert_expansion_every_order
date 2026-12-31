-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Close

public import GasFollowsEuler.Steps.HellingerAux

public import BoltzmannRelaxation.Proofs.PartB_NearBase

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

set_option maxHeartbeats 1600000

private abbrev HColl := (Vec3 × Vec3) × Sphere2

private def hRoot (v : Vec3) : ℝ := Real.sqrt (stdGas v)

private def hDiff (f : (Vec3 → ℝ)) (v : Vec3) : ℝ :=
  Real.sqrt (f v) - hRoot v

private def hEnergy (h : (Vec3 → ℝ)) : ℝ :=
  ∫ v, ang v * h v ^ 2

private def hMoment (ψ h : (Vec3 → ℝ)) : ℝ :=
  ∫ v, ψ v * (hRoot v * h v)

private def hTests : List (Vec3 → ℝ) :=
  [fun _ => 1, fun v => ‖v‖ ^ 2, fun v => v 0, fun v => v 1, fun v => v 2]

private def hLinear (h : (Vec3 → ℝ)) (z : HColl) : ℝ :=
  let v := z.1.1
  let w := z.1.2
  let v' := vPost v w z.2.1
  let w' := wPost v w z.2.1
  h v' * hRoot w' + hRoot v' * h w' -
    (h v * hRoot w + hRoot v * h w)

private def hWeight (z : HColl) : ℝ :=
  ‖z.1.1 - z.1.2‖

private def hForm (h : (Vec3 → ℝ)) : ℝ :=
  ∫ z, hWeight z * hLinear h z ^ 2 ∂collMeasure

private def hNice (h : (Vec3 → ℝ)) : Prop :=
  Measurable h ∧
  Integrable (fun v => ang v * h v ^ 2) ∧
  Integrable (fun z => hWeight z * hLinear h z ^ 2) collMeasure ∧
  ∀ ψ ∈ hTests, Integrable (fun v => ψ v * (hRoot v * h v))

private def hBalanced (f : (Vec3 → ℝ)) : Prop :=
  ∀ ψ ∈ hTests, (∫ v, ψ v * (f v - stdGas v)) = 0

private def hDistance (f : (Vec3 → ℝ)) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (f v) - Real.sqrt (locMax f v)) ^ 2)

private lemma hStd_pos (v : Vec3) : 0 < stdGas v := by
  exact maxwellian_pos (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) 0 v

private lemma hStd_meas : Measurable stdGas := by
  unfold stdGas maxwellian
  fun_prop

private lemma hAng_meas : Measurable ang := HellingerAux.measurable_ang

private lemma hRoot_meas : Measurable hRoot := by
  exact hStd_meas.sqrt

private lemma hRoot_sq (v : Vec3) : hRoot v ^ 2 = stdGas v := by
  exact Real.sq_sqrt (hStd_pos v).le

private lemma hDiff_meas {f : (Vec3 → ℝ)} (hf : Measurable f) :
    Measurable (hDiff f) := by
  exact hf.sqrt.sub hRoot_meas

private lemma hWeight_nonneg (z : HColl) : 0 ≤ hWeight z :=
  norm_nonneg _

private lemma hWeight_meas : Measurable hWeight := by
  unfold hWeight
  fun_prop

private lemma hLinear_meas {h : (Vec3 → ℝ)} (hm : Measurable h) :
    Measurable (hLinear h) := by
  have hs := hRoot_meas
  unfold hLinear vPost wPost
  fun_prop

private lemma hEnergy_nonneg (h : (Vec3 → ℝ)) : 0 ≤ hEnergy h := by
  apply integral_nonneg
  intro v
  exact mul_nonneg (ang_pos v).le (sq_nonneg _)

private lemma hForm_nonneg (h : (Vec3 → ℝ)) : 0 ≤ hForm h := by
  apply integral_nonneg
  intro z
  exact mul_nonneg (hWeight_nonneg z) (sq_nonneg _)

private lemma h_sqrt_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have h := Real.sqrt_le_sqrt hab
    have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg a)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have h := Real.sqrt_le_sqrt hab
    have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg b)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma hDiff_sq_le {f : (Vec3 → ℝ)} (hf : ∀ v, 0 ≤ f v) (v : Vec3) :
    hDiff f v ^ 2 ≤ |f v - stdGas v| :=
  h_sqrt_sub_sq (hf v) (hStd_pos v).le

private lemma hDiff_identity {f : (Vec3 → ℝ)} (hf : ∀ v, 0 ≤ f v) (v : Vec3) :
    f v - stdGas v = 2 * (hRoot v * hDiff f v) + hDiff f v ^ 2 := by
  have ha := Real.sq_sqrt (hf v)
  have hb := hRoot_sq v
  unfold hDiff
  nlinarith

private lemma h_test_bound (ψ : (Vec3 → ℝ)) (hψ : ψ ∈ hTests) (v : Vec3) :
    |ψ v| ≤ ang v ^ 2 := by
  have ha := one_le_ang v
  have hav : ‖v‖ ≤ ang v := norm_le_ang v
  have hc : ∀ i : Fin 3, |v i| ≤ ang v ^ 2 := by
    intro i
    have hi : |v i| ≤ ‖v‖ := by
      rw [← inner_stdBasis_left i v]
      simpa [stdBasis_norm] using abs_real_inner_le_norm (stdBasis i) v
    nlinarith
  simp only [hTests, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl
  · simp only [abs_one]
    nlinarith
  · rw [abs_of_nonneg (sq_nonneg _), ang_sq]
    linarith
  · exact hc 0
  · exact hc 1
  · exact hc 2

private lemma h_test_meas (ψ : (Vec3 → ℝ)) (hψ : ψ ∈ hTests) : Measurable ψ := by
  simp only [hTests, List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl <;> fun_prop

private lemma h_integrable_of_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hm : Measurable f) (hi : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    Integrable f μ := by
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [hb] with x hx
  simpa [Real.norm_eq_abs] using hx

private lemma h_int_ang_neg {a : ℝ} (ha : 3 < a) :
    Integrable (fun v : Vec3 => ang v ^ (-a)) := by
  apply integrable_ang_rpow_neg <;> linarith

private lemma h_ae_bound {p W : ℝ} (hW : 0 ≤ W)
    {f : (Vec3 → ℝ)} (hf : VelAdm p W f) :
    ∀ᵐ v ∂volume, ang v ^ p * |f v| ≤ W := by
  have hb := hf.bound
  unfold weightedSupENNVel at hb
  have he := ENNReal.ae_le_essSup (μ := (volume : Measure Vec3))
    (fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |f v|))
  filter_upwards [he] with v hv
  exact (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hb)

private lemma h_envelope_integral {p a B : ℝ} (ha : 3 < p - a)
    {f : (Vec3 → ℝ)} (hm : Measurable f)
    (hb : ∀ᵐ v ∂volume, ang v ^ p * |f v| ≤ B) :
    Integrable (fun v => ang v ^ a * |f v|) ∧
    (∫ v, ang v ^ a * |f v|) ≤ B * ∫ v : Vec3, ang v ^ (-(p - a)) := by
  have hi := (h_int_ang_neg ha).const_mul B
  have hle : ∀ᵐ v ∂volume,
      ang v ^ a * |f v| ≤ B * ang v ^ (-(p - a)) := by
    filter_upwards [hb] with v hv
    have hx := ang_pos v
    calc
      ang v ^ a * |f v| =
          (ang v ^ p * |f v|) * ang v ^ (-(p - a)) := by
            rw [show -(p - a) = a - p by ring, Real.rpow_sub hx]
            have hh := Real.rpow_pos_of_pos hx p
            field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hx.le _)
  have hh : Integrable (fun v => ang v ^ a * |f v|) := by
    refine h_integrable_of_bound (g := fun v => B * ang v ^ (-(p - a)))
      ((hAng_meas.pow_const a).mul (continuous_abs.measurable.comp hm)) hi ?_
    filter_upwards [hle] with v hv
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _))]
    exact hv
  refine ⟨hh, ?_⟩
  simpa only [integral_const_mul] using integral_mono_ae hh hi hle

private lemma h_uniform_envelope {p A : ℝ} (hp : 6 < p) (hA : 1 ≤ A) :
    ∃ δ B : ℝ, 0 < δ ∧ 1 ≤ B ∧
      ∀ f : (Vec3 → ℝ), VelAdm p A f →
        Integrable (fun v => ang v ^ (3 + δ) * |f v - stdGas v|) ∧
        (∫ v, ang v ^ (3 + δ) * |f v - stdGas v|) ≤ B := by
  let δ := (p - 6) / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨K, hK, hKbd⟩ := unitMaxwellian_weighted_bound p (by linarith)
  let B := (A + K) * ∫ v : Vec3, ang v ^ (-(p - (3 + δ)))
  refine ⟨δ, max 1 B, hd, le_max_left _ _, ?_⟩
  intro f hf
  have hb : ∀ᵐ v ∂volume, ang v ^ p * |f v - stdGas v| ≤ A + K := by
    filter_upwards [h_ae_bound (by linarith : 0 ≤ A) hf] with v hv
    have hs : ang v ^ p * |stdGas v| ≤ K := hKbd v
    calc
      ang v ^ p * |f v - stdGas v| ≤ ang v ^ p * (|f v| + |stdGas v|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _)
          (Real.rpow_nonneg (ang_pos v).le _)
      _ ≤ A + K := by rw [mul_add]; exact add_le_add hv hs
  have hh := h_envelope_integral (p := p) (a := 3 + δ)
    (B := A + K) (by dsimp [δ]; linarith)
    (hf.meas.sub hStd_meas) hb
  exact ⟨hh.1, hh.2.trans (le_max_right _ _)⟩

private lemma h_power_three (v : Vec3) {δ : ℝ} (hd : 0 < δ) :
    ang v ^ 3 ≤ ang v ^ (3 + δ) := by
  have h := Real.rpow_le_rpow_of_exponent_le (one_le_ang v)
    (show (3 : ℝ) ≤ 3 + δ by linarith)
  simpa using h

private lemma h_low_moments {δ : ℝ} (hd : 0 < δ)
    {f : (Vec3 → ℝ)} (hm : Measurable f) (hf : ∀ v, 0 ≤ f v)
    (hi : Integrable (fun v => ang v ^ (3 + δ) * |f v - stdGas v|)) :
    Integrable (fun v => ang v * hDiff f v ^ 2) ∧
    Integrable (fun v => ang v ^ 2 * hDiff f v ^ 2) ∧
    Integrable (fun v => ang v ^ 3 * hDiff f v ^ 2) ∧
    Integrable (fun v => ang v ^ 2 * |f v - stdGas v|) := by
  have hm' := hDiff_meas hm
  have h2 (v : Vec3) : ang v ^ 2 ≤ ang v ^ (3 + δ) := by
    calc
      ang v ^ 2 ≤ ang v ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left (one_le_ang v) (sq_nonneg (ang v))]
      _ ≤ _ := h_power_three v hd
  have h1 (v : Vec3) : ang v ≤ ang v ^ (3 + δ) := by
    have hh := one_le_ang v
    exact le_trans (by nlinarith : ang v ≤ ang v ^ 2) (h2 v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine h_integrable_of_bound (hAng_meas.mul (hm'.pow_const 2)) hi ?_
    filter_upwards with v
    rw [abs_of_nonneg (mul_nonneg (ang_pos v).le (sq_nonneg _))]
    exact mul_le_mul (h1 v) (hDiff_sq_le hf v) (sq_nonneg _)
      (Real.rpow_nonneg (ang_pos v).le _)
  · refine h_integrable_of_bound
      ((hAng_meas.pow_const 2).mul (hm'.pow_const 2)) hi ?_
    filter_upwards with v
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul (h2 v) (hDiff_sq_le hf v) (sq_nonneg _)
      (Real.rpow_nonneg (ang_pos v).le _)
  · refine h_integrable_of_bound
      ((hAng_meas.pow_const 3).mul (hm'.pow_const 2)) hi ?_
    filter_upwards with v
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le _) (sq_nonneg _))]
    exact mul_le_mul (h_power_three v hd) (hDiff_sq_le hf v) (sq_nonneg _)
      (Real.rpow_nonneg (ang_pos v).le _)
  · refine h_integrable_of_bound
      ((hAng_meas.pow_const 2).mul (continuous_abs.measurable.comp (hm.sub hStd_meas))) hi ?_
    filter_upwards with v
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (h2 v) (abs_nonneg _)

private lemma h_moment_integrable {f : (Vec3 → ℝ)} (hm : Measurable f)
    (hf : ∀ v, 0 ≤ f v)
    (hi : Integrable (fun v => ang v ^ 2 * |f v - stdGas v|))
    (ψ : (Vec3 → ℝ)) (hψ : ψ ∈ hTests) :
    Integrable (fun v => ψ v * (hRoot v * hDiff f v)) := by
  have hs := hRoot_meas
  have hg := hDiff_meas hm
  refine h_integrable_of_bound
    ((h_test_meas ψ hψ).mul (hs.mul hg)) hi ?_
  filter_upwards with v
  rw [abs_mul]
  have hh : |hRoot v * hDiff f v| ≤ |f v - stdGas v| := by
    have he := hDiff_identity hf v
    have hb := hDiff_sq_le hf v
    have ha := neg_abs_le (f v - stdGas v)
    have hc := le_abs_self (f v - stdGas v)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (hDiff f v)]
  exact mul_le_mul (h_test_bound ψ hψ v) hh (abs_nonneg _) (sq_nonneg _)

private lemma h_moment_estimate {f : (Vec3 → ℝ)} (hm : Measurable f)
    (hf : ∀ v, 0 ≤ f v) (hbal : hBalanced f)
    (hi : Integrable (fun v => ang v ^ 2 * |f v - stdGas v|))
    (hj : Integrable (fun v => ang v ^ 2 * hDiff f v ^ 2))
    (ψ : (Vec3 → ℝ)) (hψ : ψ ∈ hTests) :
    |hMoment ψ (hDiff f)| ≤ ∫ v, ang v ^ 2 * hDiff f v ^ 2 := by
  have hmom := h_moment_integrable hm hf hi ψ hψ
  have hg := hDiff_meas hm
  have hq : Integrable (fun v => ψ v * hDiff f v ^ 2) := by
    refine h_integrable_of_bound ((h_test_meas ψ hψ).mul (hg.pow_const 2)) hj ?_
    filter_upwards with v
    rw [abs_mul, abs_of_nonneg (sq_nonneg (hDiff f v))]
    exact mul_le_mul_of_nonneg_right (h_test_bound ψ hψ v) (sq_nonneg _)
  have he : 2 * hMoment ψ (hDiff f) + (∫ v, ψ v * hDiff f v ^ 2) = 0 := by
    unfold hMoment
    rw [← integral_const_mul, ← integral_add (hmom.const_mul 2) hq]
    refine Eq.trans (integral_congr_ae ?_) (hbal ψ hψ)
    filter_upwards with v
    rw [hDiff_identity hf v]
    ring
  have hb : |∫ v, ψ v * hDiff f v ^ 2| ≤ ∫ v, ang v ^ 2 * hDiff f v ^ 2 := by
    calc
      |∫ v, ψ v * hDiff f v ^ 2| ≤ ∫ v, |ψ v * hDiff f v ^ 2| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun v => ψ v * hDiff f v ^ 2))
      _ ≤ _ := by
        apply integral_mono hq.abs hj
        intro v
        beta_reduce
        rw [abs_mul, abs_of_nonneg (sq_nonneg (hDiff f v))]
        exact mul_le_mul_of_nonneg_right (h_test_bound ψ hψ v) (sq_nonneg _)
  have hn : 0 ≤ ∫ v, ang v ^ 2 * hDiff f v ^ 2 :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [abs_le] at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

private lemma h_sq_sub (x y t : ℝ) :
    (x - t * y) ^ 2 ≤ 2 * x ^ 2 + 2 * t ^ 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x + t * y)]

private lemma h_sq_reverse (x y t : ℝ) :
    x ^ 2 ≤ 2 * (x - t * y) ^ 2 + 2 * t ^ 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - 2 * t * y)]

private lemma h_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w x y : α → ℝ} (hw : Measurable w) (hx : Measurable x) (hy : Measurable y)
    (hwn : ∀ a, 0 ≤ w a)
    (hi : Integrable (fun a => w a * x a ^ 2) μ)
    (hj : Integrable (fun a => w a * y a ^ 2) μ) (t : ℝ) :
    Integrable (fun a => w a * (x a - t * y a) ^ 2) μ ∧
    (∫ a, w a * (x a - t * y a) ^ 2 ∂μ) ≤
      2 * (∫ a, w a * x a ^ 2 ∂μ) + 2 * t ^ 2 * (∫ a, w a * y a ^ 2 ∂μ) ∧
    (∫ a, w a * x a ^ 2 ∂μ) ≤
      2 * (∫ a, w a * (x a - t * y a) ^ 2 ∂μ) +
        2 * t ^ 2 * (∫ a, w a * y a ^ 2 ∂μ) := by
  have hb (a : α) :
      w a * (x a - t * y a) ^ 2 ≤
        2 * (w a * x a ^ 2) + 2 * t ^ 2 * (w a * y a ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left (h_sq_sub (x a) (y a) t) (hwn a)
    nlinarith
  have hk := (hi.const_mul 2).add (hj.const_mul (2 * t ^ 2))
  have hd : Integrable (fun a => w a * (x a - t * y a) ^ 2) μ := by
    refine h_integrable_of_bound
      (hw.mul ((hx.sub (measurable_const.mul hy)).pow_const 2)) hk ?_
    filter_upwards with a
    rw [abs_of_nonneg (mul_nonneg (hwn a) (sq_nonneg _))]
    exact hb a
  refine ⟨hd, ?_, ?_⟩
  · rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi.const_mul 2) (hj.const_mul (2 * t ^ 2))]
    exact integral_mono hd hk hb
  · rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hd.const_mul 2) (hj.const_mul (2 * t ^ 2))]
    apply integral_mono hi ((hd.const_mul 2).add (hj.const_mul (2 * t ^ 2)))
    intro a
    have hh := mul_le_mul_of_nonneg_left (h_sq_reverse (x a) (y a) t) (hwn a)
    simp only [Pi.add_apply]
    linarith

private def hSub (h k : (Vec3 → ℝ)) (t : ℝ) : (Vec3 → ℝ) := fun v => h v - t * k v

private lemma hLinear_sub (h k : (Vec3 → ℝ)) (t : ℝ) :
    hLinear (hSub h k t) = fun z => hLinear h z - t * hLinear k z := by
  funext z
  unfold hLinear hSub
  ring

private lemma hNice_sub {h k : (Vec3 → ℝ)} (hh : hNice h) (hk : hNice k) (t : ℝ) :
    hNice (hSub h k t) ∧
    hEnergy h ≤ 2 * hEnergy (hSub h k t) + 2 * t ^ 2 * hEnergy k ∧
    hForm (hSub h k t) ≤ 2 * hForm h + 2 * t ^ 2 * hForm k := by
  obtain ⟨hm, hi, hf, hp⟩ := hh
  obtain ⟨km, ki, kf, kp⟩ := hk
  have he := h_sq_integral hAng_meas hm km (fun v => (ang_pos v).le) hi ki t
  have hd := h_sq_integral hWeight_meas (hLinear_meas hm) (hLinear_meas km)
    hWeight_nonneg hf kf t
  refine ⟨⟨hm.sub (measurable_const.mul km), he.1, ?_, ?_⟩, he.2.2, ?_⟩
  · rw [hLinear_sub]
    exact hd.1
  · intro ψ hψ
    have heq : (fun v => ψ v * (hRoot v * hSub h k t v)) =
        fun v => ψ v * (hRoot v * h v) - t * (ψ v * (hRoot v * k v)) := by
      funext v
      unfold hSub
      ring
    rw [heq]
    exact (hp ψ hψ).sub ((kp ψ hψ).const_mul t)
  · unfold hForm
    rw [hLinear_sub]
    exact hd.2.1

private lemma hMoment_sub {h k : (Vec3 → ℝ)} (hh : hNice h) (hk : hNice k)
    (t : ℝ) (ψ : (Vec3 → ℝ)) (hψ : ψ ∈ hTests) :
    hMoment ψ (hSub h k t) = hMoment ψ h - t * hMoment ψ k := by
  have hi := hh.2.2.2 ψ hψ
  have hj := hk.2.2.2 ψ hψ
  unfold hMoment
  rw [← integral_const_mul, ← integral_sub hi (hj.const_mul t)]
  apply integral_congr_ae
  filter_upwards with v
  unfold hSub
  ring

private def hQuadratic (Q : (Vec3 → ℝ) → ℝ) : Prop :=
  (∀ h, hNice h → 0 ≤ Q h) ∧
  ∀ h k, hNice h → hNice k → ∀ t : ℝ,
    Q (hSub h k t) ≤ 2 * Q h + 2 * t ^ 2 * Q k

private def hVanish (S : List (Vec3 → ℝ)) (h : (Vec3 → ℝ)) : Prop :=
  ∀ ψ ∈ S, hMoment ψ h = 0

private lemma h_add_penalty {Q : (Vec3 → ℝ) → ℝ} (hQ : hQuadratic Q)
    {ψ : (Vec3 → ℝ)} (hψ : ψ ∈ hTests) :
    hQuadratic (fun h => Q h + hMoment ψ h ^ 2) := by
  constructor
  · intro h hh
    exact add_nonneg (hQ.1 h hh) (sq_nonneg _)
  · intro h k hh hk t
    dsimp only
    rw [hMoment_sub hh hk t ψ hψ]
    have hq := hQ.2 h k hh hk t
    have hm := h_sq_sub (hMoment ψ h) (hMoment ψ k) t
    linarith

private lemma h_drop_one {S : List (Vec3 → ℝ)} {ψ : (Vec3 → ℝ)}
    (hS : ∀ φ ∈ S, φ ∈ hTests) (hψ : ψ ∈ hTests)
    {Q : (Vec3 → ℝ) → ℝ} (hQ : hQuadratic Q)
    {C : ℝ} (hC : 1 ≤ C)
    (hgap : ∀ h, hNice h → hVanish (ψ :: S) h → hEnergy h ≤ C * Q h) :
    ∃ B ≥ (1 : ℝ), ∀ h, hNice h → hVanish S h →
      hEnergy h ≤ B * (Q h + hMoment ψ h ^ 2) := by
  have hc : 0 ≤ C := by linarith
  by_cases hex : ∃ k, hNice k ∧ hVanish S k ∧ hMoment ψ k ≠ 0
  · obtain ⟨k, hk, hkS, hkn⟩ := hex
    let D := (4 * C * Q k + 2 * hEnergy k) * (hMoment ψ k)⁻¹ ^ 2
    let B := max (4 * C) D
    have hB : 4 * C ≤ B := le_max_left _ _
    have hD : D ≤ B := le_max_right _ _
    refine ⟨B, by linarith, ?_⟩
    intro h hh hhS
    let t := hMoment ψ h * (hMoment ψ k)⁻¹
    have hs := hNice_sub hh hk t
    have hz : hVanish (ψ :: S) (hSub h k t) := by
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · rw [hMoment_sub hh hk t _ hψ]
        dsimp [t]
        field_simp
        <;> ring
      · rw [hMoment_sub hh hk t φ (hS φ hφ), hhS φ hφ, hkS φ hφ]
        ring
    have hg := hgap _ hs.1 hz
    have hq := mul_le_mul_of_nonneg_left (hQ.2 h k hh hk t) hc
    have hmain :
        hEnergy h ≤ 4 * C * Q h + D * hMoment ψ h ^ 2 := by
      calc
        hEnergy h ≤ 2 * hEnergy (hSub h k t) + 2 * t ^ 2 * hEnergy k := hs.2.1
        _ ≤ 2 * (C * (2 * Q h + 2 * t ^ 2 * Q k)) +
              2 * t ^ 2 * hEnergy k := by linarith
        _ = _ := by dsimp [D, t]; ring
    calc
      hEnergy h ≤ 4 * C * Q h + D * hMoment ψ h ^ 2 := hmain
      _ ≤ B * Q h + B * hMoment ψ h ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hB (hQ.1 h hh))
          (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
      _ = _ := by ring
  · refine ⟨C, hC, ?_⟩
    intro h hh hhS
    have hz : hMoment ψ h = 0 := by
      by_contra hn
      exact hex ⟨h, hh, hhS, hn⟩
    have hz' : hVanish (ψ :: S) h := by
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · exact hz
      · exact hhS φ hφ
    simpa only [hz, zero_pow (by decide : 2 ≠ 0), add_zero] using hgap h hh hz'

private lemma h_remove_constraints (S : List (Vec3 → ℝ))
    (hS : ∀ ψ ∈ S, ψ ∈ hTests)
    (Q : (Vec3 → ℝ) → ℝ) (hQ : hQuadratic Q)
    (hgap : ∃ C ≥ (1 : ℝ), ∀ h, hNice h → hVanish S h → hEnergy h ≤ C * Q h) :
    ∃ K ≥ (1 : ℝ), ∀ h, hNice h → ∀ r : ℝ,
      (∀ ψ ∈ S, |hMoment ψ h| ≤ r) →
      hEnergy h ≤ K * (Q h + r ^ 2) := by
  induction S generalizing Q with
  | nil =>
      obtain ⟨C, hC, hg⟩ := hgap
      refine ⟨C, hC, ?_⟩
      intro h hh r _
      have hv : hVanish [] h := by simp [hVanish]
      exact (hg h hh hv).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg r))
          (by linarith))
  | cons ψ S ih =>
      have hψ : ψ ∈ hTests := hS ψ (by simp)
      have ht : ∀ φ ∈ S, φ ∈ hTests := fun φ hφ => hS φ (List.mem_cons_of_mem _ hφ)
      obtain ⟨C, hC, hg⟩ := hgap
      have hnew := h_drop_one ht hψ hQ hC hg
      obtain ⟨K, hK, hk⟩ := ih ht _ (h_add_penalty hQ hψ) hnew
      refine ⟨2 * K, by linarith, ?_⟩
      intro h hh r hr
      have htail := hk h hh r (fun φ hφ => hr φ (List.mem_cons_of_mem _ hφ))
      have hm := hr ψ (by simp)
      have hm2 : hMoment ψ h ^ 2 ≤ r ^ 2 := by
        have h0 := abs_nonneg (hMoment ψ h)
        nlinarith [sq_abs (hMoment ψ h)]
      have hle : Q h + hMoment ψ h ^ 2 + r ^ 2 ≤ 2 * (Q h + r ^ 2) := by
        linarith [hQ.1 h hh]
      calc
        hEnergy h ≤ K * (Q h + hMoment ψ h ^ 2 + r ^ 2) := htail
        _ ≤ K * (2 * (Q h + r ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
        _ = _ := by ring

private lemma h_grad_frequency :
    ∃ b > (0 : ℝ), ∀ h : (Vec3 → ℝ), hNice h →
      Integrable (fun v => nu stdGas v * (hRoot v * h v) ^ 2 / stdGas v) ∧
      b * hEnergy h ≤
        ∫ v, nu stdGas v * (hRoot v * h v) ^ 2 / stdGas v := by
  obtain ⟨b, hb, hlow⟩ := HellingerAux.std_nu_lower
  obtain ⟨B, _, hup⟩ := HellingerAux.std_nu_upper
  refine ⟨b, hb, fun h hh => ?_⟩
  obtain ⟨hm, hi, -, -⟩ := hh
  have e : (fun v => nu stdGas v * (hRoot v * h v) ^ 2 / stdGas v) = fun v => nu stdGas v * h v ^ 2 := by
    funext v
    have hv := (hStd_pos v).ne'
    rw [mul_pow, hRoot_sq]
    field_simp
  rw [e]
  have hnm : Measurable (nu stdGas) := by
    have hs := hStd_meas
    have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * stdGas q.2) := by fun_prop
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
  have hi2 : Integrable (fun v => nu stdGas v * h v ^ 2) := by
    refine h_integrable_of_bound (hnm.mul (hm.pow_const 2)) (hi.const_mul B) ?_
    filter_upwards with v
    rw [abs_of_nonneg (mul_nonneg ((mul_nonneg hb.le (ang_pos v).le).trans (hlow v)) (sq_nonneg _)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hup v) (sq_nonneg _)
  refine ⟨hi2, ?_⟩
  unfold hEnergy
  rw [← integral_const_mul]
  refine integral_mono (hi.const_mul b) hi2 fun v => ?_
  beta_reduce
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hlow v) (sq_nonneg _)

private lemma h_grad_vector {h : (Vec3 → ℝ)} (hh : hNice h)
    (hz : hVanish hTests h) :
    (∫ v, (hRoot v * h v) • v) = 0 := by
  have hi : Integrable (fun v => (hRoot v * h v) • v) := by
    have h0 := hh.2.2.2 (fun _ => 1) (by simp [hTests])
    have h2 := hh.2.2.2 (fun v => ‖v‖ ^ 2) (by simp [hTests])
    have hs := hRoot_meas
    have hm := hh.1
    have hmm : Measurable (fun v => (hRoot v * h v) • v) := (hs.mul hm).smul measurable_id
    refine (h0.abs.add h2.abs).mono' hmm.aestronglyMeasurable ?_
    filter_upwards with v
    simp only [Pi.add_apply, norm_smul, Real.norm_eq_abs, one_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (‖v‖))]
    have hn : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
    have hb := mul_le_mul_of_nonneg_left hn (mul_nonneg (abs_nonneg (hRoot v))
      (abs_nonneg (h v)))
    nlinarith
  ext i
  have htest : (fun v : Vec3 => v i) ∈ hTests := by
    fin_cases i <;> simp [hTests]
  have hmi := hz _ htest
  have hinner :
      inner ℝ (stdBasis i) (∫ v, (hRoot v * h v) • v) = 0 := by
    rw [← integral_inner hi]
    refine Eq.trans (integral_congr_ae ?_) hmi
    filter_upwards with v
    change inner ℝ (stdBasis i) ((hRoot v * h v) • v) =
      v i * (hRoot v * h v)
    rw [real_inner_smul_right, inner_stdBasis_left, mul_comm]
  rw [inner_stdBasis_left] at hinner
  simpa using hinner

private lemma h_root_product (v w : Vec3) (σ : Sphere2) :
    hRoot (vPost v w σ.1) * hRoot (wPost v w σ.1) = hRoot v * hRoot w := by
  unfold hRoot
  rw [← Real.sqrt_mul (hStd_pos _).le, ← Real.sqrt_mul (hStd_pos _).le]
  unfold stdGas
  rw [maxwellian_mul_post]

private lemma hRoot_pos (v : Vec3) : 0 < hRoot v := Real.sqrt_pos.mpr (hStd_pos v)

private lemma h_root_alg {r a b c d p q x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : c * d = a * b) :
    r * a ^ 2 * b ^ 2 * (c * p / c ^ 2 + d * q / d ^ 2 - (a * x / a ^ 2 + b * y / b ^ 2)) ^ 2 / 4 =
      1 / 4 * (r * (p * d + c * q - (x * b + a * y)) ^ 2) := by
  have e1 : a * b * (c * p / c ^ 2) = p * d := by rw [← h]; field_simp
  have e2 : a * b * (d * q / d ^ 2) = c * q := by rw [← h]; field_simp
  have e3 : a * b * (a * x / a ^ 2) = x * b := by field_simp
  have e4 : a * b * (b * y / b ^ 2) = a * y := by field_simp
  have e : a * b * (c * p / c ^ 2 + d * q / d ^ 2 - (a * x / a ^ 2 + b * y / b ^ 2)) =
      p * d + c * q - (x * b + a * y) := by
    linear_combination e1 + e2 - e3 - e4
  rw [← e]
  ring

private lemma h_grad_form {h : (Vec3 → ℝ)} (hh : hNice h)
    (hi : Integrable (fun v => nu stdGas v * (hRoot v * h v) ^ 2 / stdGas v)) :
    -(∫ v, linOpL stdGas (fun w => hRoot w * h w) v *
      (hRoot v * h v) / stdGas v) ≤ hForm h := by
  have hg := HellingerAux.linOp_form (g := fun w => hRoot w * h w) (hRoot_meas.mul hh.1) hi
  have e : HellingerAux.gradDefect stdGas (fun w => hRoot w * h w) =
      fun z => 1 / 4 * (hWeight z * hLinear h z ^ 2) := by
    funext z
    rcases z with ⟨⟨v, w⟩, σ⟩
    simp only [HellingerAux.gradDefect, hWeight, hLinear, ← hRoot_sq]
    exact h_root_alg (hRoot_pos _) (hRoot_pos _) (hRoot_pos _) (hRoot_pos _) (h_root_product v w σ)
  rw [hg, e, integral_const_mul]
  have h0 := hForm_nonneg h
  change 1 / 4 * hForm h ≤ hForm h
  linarith

private lemma h_gap (H : CitedInputs) :
    ∃ C ≥ (1 : ℝ), ∀ h, hNice h → hVanish hTests h →
      hEnergy h ≤ C * hForm h := by
  obtain ⟨b, hb, hfreq⟩ := h_grad_frequency
  obtain ⟨c, hc, hgrad⟩ :=
    (lem_grad H.carleman H.maxwellians 1 1 0
      (by norm_num) (by norm_num)).2
  have hcb : 0 < c * b := mul_pos hc hb
  refine ⟨max 1 (c * b)⁻¹, le_max_left _ _, ?_⟩
  intro h hh hz
  obtain ⟨hi, he⟩ := hfreq h hh
  have h0 : (∫ v, hRoot v * h v) = 0 := by
    simpa only [hMoment, one_mul] using
      (hz (fun _ => 1) (by simp [hTests]))
  have h2 : (∫ v, ‖v‖ ^ 2 * (hRoot v * h v)) = 0 :=
    hz (fun v => ‖v‖ ^ 2) (by simp [hTests])
  have h1 := h_grad_vector hh hz
  have hg := hgrad (fun v => hRoot v * h v)
    (hRoot_meas.mul hh.1) hi h0 h1 h2
  have hbnd : c * b * hEnergy h ≤ hForm h := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he hc.le).trans
      (hg.trans (h_grad_form hh hi))
  calc
    hEnergy h ≤ (c * b)⁻¹ * hForm h := by
      rw [inv_mul_eq_div, le_div_iff₀ hcb, mul_comm]
      exact hbnd
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hForm_nonneg _)

private lemma h_gap_with_moments (H : CitedInputs) :
    ∃ K ≥ (1 : ℝ), ∀ h, hNice h → ∀ r : ℝ,
      (∀ ψ ∈ hTests, |hMoment ψ h| ≤ r) →
      hEnergy h ≤ K * (hForm h + r ^ 2) := by
  have hq : hQuadratic hForm := by
    refine ⟨fun h _ => hForm_nonneg h, ?_⟩
    intro h k hh hk t
    exact (hNice_sub hh hk t).2.2
  exact h_remove_constraints hTests (fun _ h => h) hForm hq (h_gap H)

private lemma h_sqrt_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      (a - b) * (Real.log a - Real.log b) := by
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have hh := two_mul_sub_sq_le_entropy_prod hsa hsb
  rw [Real.log_div hsa.ne' hsb.ne', Real.log_sqrt ha.le, Real.log_sqrt hb.le] at hh
  have he :
      (a - b) * (Real.log a - Real.log b) =
        2 * ((Real.sqrt a + Real.sqrt b) *
          ((Real.sqrt a - Real.sqrt b) * (Real.log a / 2 - Real.log b / 2))) := by
    calc
      (a - b) * (Real.log a - Real.log b) =
          (Real.sqrt a ^ 2 - Real.sqrt b ^ 2) * (Real.log a - Real.log b) := by
            rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
      _ = _ := by ring
  rw [he]
  linarith

private lemma h_dissip_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (4 * (Real.sqrt a - Real.sqrt b) ^ 2) ≤ dissipTerm a b := by
  unfold dissipTerm
  split_ifs with h0 h1
  · simp [h0.1, h0.2]
  · exact le_top
  · rw [not_or, not_le, not_le] at h1
    apply ENNReal.ofReal_le_ofReal
    rw [Real.log_div h1.1.ne' h1.2.ne']
    exact h_sqrt_entropy h1.1 h1.2

private def hPre (h : (Vec3 → ℝ)) (z : HColl) : ℝ :=
  hWeight z * (h z.1.1 * h z.1.2) ^ 2

private def hPost (h : (Vec3 → ℝ)) (z : HColl) : ℝ :=
  hWeight z * (h (vPost z.1.1 z.1.2 z.2.1) *
    h (wPost z.1.1 z.1.2 z.2.1)) ^ 2

private def hRootJump (f : (Vec3 → ℝ)) (z : HColl) : ℝ :=
  Real.sqrt (f (vPost z.1.1 z.1.2 z.2.1) * f (wPost z.1.1 z.1.2 z.2.1)) -
    Real.sqrt (f z.1.1 * f z.1.2)

private lemma h_jump_expansion {f : (Vec3 → ℝ)} (hf : ∀ v, 0 ≤ f v) (z : HColl) :
    hRootJump f z =
      hLinear (hDiff f) z +
        hDiff f (vPost z.1.1 z.1.2 z.2.1) * hDiff f (wPost z.1.1 z.1.2 z.2.1) -
        hDiff f z.1.1 * hDiff f z.1.2 := by
  rcases z with ⟨⟨v, w⟩, σ⟩
  simp only [hRootJump, hLinear, hDiff, Real.sqrt_mul (hf _)]
  have he := h_root_product v w σ
  nlinarith

private lemma h_jump_bound {f : (Vec3 → ℝ)} (hf : ∀ v, 0 ≤ f v) (z : HColl) :
    hWeight z * hLinear (hDiff f) z ^ 2 ≤
      2 * (hWeight z * hRootJump f z ^ 2) +
        4 * hPost (hDiff f) z + 4 * hPre (hDiff f) z := by
  let x := hLinear (hDiff f) z
  let a := hDiff f (vPost z.1.1 z.1.2 z.2.1) *
    hDiff f (wPost z.1.1 z.1.2 z.2.1)
  let b := hDiff f z.1.1 * hDiff f z.1.2
  have he : hRootJump f z = x + a - b := h_jump_expansion hf z
  have hh : x ^ 2 ≤ 2 * hRootJump f z ^ 2 + 4 * a ^ 2 + 4 * b ^ 2 := by
    rw [he]
    nlinarith [sq_nonneg (x + 2 * (a - b)), sq_nonneg (a + b)]
  have hw := mul_le_mul_of_nonneg_left hh (hWeight_nonneg z)
  change hWeight z * x ^ 2 ≤
    2 * (hWeight z * hRootJump f z ^ 2) +
      4 * (hWeight z * a ^ 2) + 4 * (hWeight z * b ^ 2)
  linarith

private lemma h_pre_bound {h : (Vec3 → ℝ)} (hm : Measurable h)
    (hi : Integrable (fun v => ang v * h v ^ 2)) :
    Integrable (hPre h) collMeasure ∧
      (∫ z, hPre h z ∂collMeasure) ≤ 2 * hEnergy h ^ 2 := by
  have hpm : Measurable (hPre h) := by
    unfold hPre hWeight
    fun_prop
  have hj : Integrable (fun q : Vec3 × Vec3 => (ang q.1 * h q.1 ^ 2) * (ang q.2 * h q.2 ^ 2))
      (volume.prod volume) := hi.mul_prod hi
  have hj' : Integrable (fun z : HColl => 2 * ((ang z.1.1 * h z.1.1 ^ 2) * (ang z.1.2 * h z.1.2 ^ 2)))
      collMeasure := (hj.comp_fst sphereProb).const_mul 2
  have hb (z : HColl) : hPre h z ≤ 2 * ((ang z.1.1 * h z.1.1 ^ 2) * (ang z.1.2 * h z.1.2 ^ 2)) := by
    unfold hPre hWeight
    calc _ ≤ (2 * ang z.1.1 * ang z.1.2) * (h z.1.1 * h z.1.2) ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul _ _) (sq_nonneg _)
      _ = _ := by ring
  have hint : Integrable (hPre h) collMeasure := by
    refine h_integrable_of_bound hpm hj' ?_
    filter_upwards with z
    have h0 : 0 ≤ hPre h z := mul_nonneg (hWeight_nonneg z) (sq_nonneg _)
    rw [abs_of_nonneg h0]
    exact hb z
  refine ⟨hint, (integral_mono hint hj' hb).trans (le_of_eq ?_)⟩
  rw [integral_const_mul,
    integral_fun_fst (fun q : Vec3 × Vec3 => (ang q.1 * h q.1 ^ 2) * (ang q.2 * h q.2 ^ 2)),
    integral_prod_mul (fun v => ang v * h v ^ 2) (fun v => ang v * h v ^ 2)]
  unfold hEnergy
  rw [probReal_univ, one_smul]
  ring

private lemma h_post_exchange {h : (Vec3 → ℝ)} (hm : Measurable h)
    (hi : Integrable (hPre h) collMeasure) :
    Integrable (hPost h) collMeasure ∧
      (∫ z, hPost h z ∂collMeasure) = ∫ z, hPre h z ∂collMeasure := by
  have hw : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) =>
      ENNReal.ofReal ((h p.1.1 * h p.1.2) ^ 2)) := by fun_prop
  have hx := collision_exchange_lintegral (fun v w _ _ => ENNReal.ofReal ((h v * h w) ^ 2)) hw
  have h1 : Measurable (hPre h) := by
    unfold hPre hWeight
    fun_prop
  have h2 : Measurable (hPost h) := by
    unfold hPost hWeight vPost wPost
    fun_prop
  have n1 (z : HColl) : 0 ≤ hPre h z := mul_nonneg (hWeight_nonneg z) (sq_nonneg _)
  have n2 (z : HColl) : 0 ≤ hPost h z := mul_nonneg (hWeight_nonneg z) (sq_nonneg _)
  have e : (∫⁻ z, ENNReal.ofReal (hPre h z) ∂collMeasure) =
      ∫⁻ z, ENNReal.ofReal (hPost h z) ∂collMeasure := by
    rw [HellingerAux.lintegral_coll h1.ennreal_ofReal, HellingerAux.lintegral_coll h2.ennreal_ofReal]
    simp only [hPre, hPost, hWeight, ENNReal.ofReal_mul (norm_nonneg _)]
    exact hx
  have hfin : (∫⁻ z, ENNReal.ofReal (hPost h z) ∂collMeasure) < ⊤ := e ▸ hi.lintegral_lt_top
  have hi2 : Integrable (hPost h) collMeasure :=
    ⟨h2.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall n2)).mpr hfin⟩
  refine ⟨hi2, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall n2) h2.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall n1) h1.aestronglyMeasurable, e]

private lemma h_jump_integral {f : (Vec3 → ℝ)} (hm : Measurable f)
    (hf : ∀ v, 0 ≤ f v) (hfin : entProd f ≠ ⊤) :
    Integrable (fun z => hWeight z * hRootJump f z ^ 2) collMeasure ∧
      (∫ z, hWeight z * hRootJump f z ^ 2 ∂collMeasure) ≤ (entProd f).toReal := by
  have hJm : Measurable (fun z => hWeight z * hRootJump f z ^ 2) := by
    unfold hRootJump hWeight vPost wPost
    fun_prop
  have n1 (z : HColl) : 0 ≤ hWeight z * hRootJump f z ^ 2 := mul_nonneg (hWeight_nonneg z) (sq_nonneg _)
  have h4 : (1 / 4 : ℝ≥0∞) * 4 = 1 := by
    rw [one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hle : (∫⁻ z, ENNReal.ofReal (hWeight z * hRootJump f z ^ 2) ∂collMeasure) ≤ entProd f := by
    rw [HellingerAux.entProd_eq hm, ← lintegral_const_mul _ (HellingerAux.measurable_prodInt hm)]
    apply lintegral_mono
    intro z
    have hd := h_dissip_sqrt (mul_nonneg (hf z.1.1) (hf z.1.2))
      (mul_nonneg (hf (vPost z.1.1 z.1.2 z.2.1)) (hf (wPost z.1.1 z.1.2 z.2.1)))
    rw [sub_sq_comm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      show ENNReal.ofReal 4 = 4 by norm_num] at hd
    calc ENNReal.ofReal (hWeight z * hRootJump f z ^ 2) =
          (1 / 4 * 4) * (ENNReal.ofReal (hWeight z) * ENNReal.ofReal (hRootJump f z ^ 2)) := by
          rw [ENNReal.ofReal_mul (hWeight_nonneg z), h4, one_mul]
      _ = 1 / 4 * (ENNReal.ofReal (hWeight z) * (4 * ENNReal.ofReal (hRootJump f z ^ 2))) := by ring
      _ ≤ 1 / 4 * HellingerAux.prodInt f z :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hd)
  have hint : Integrable (fun z => hWeight z * hRootJump f z ^ 2) collMeasure :=
    ⟨hJm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall n1)).mpr
      (hle.trans_lt hfin.lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall n1) hJm.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin hle

private lemma h_nonlinear {f : (Vec3 → ℝ)} (hm : Measurable f)
    (hf : ∀ v, 0 ≤ f v) (hfin : entProd f ≠ ⊤)
    (hi : Integrable (fun v => ang v * hDiff f v ^ 2)) :
    Integrable (fun z => hWeight z * hLinear (hDiff f) z ^ 2) collMeasure ∧
    hForm (hDiff f) ≤ 2 * (entProd f).toReal + 16 * hEnergy (hDiff f) ^ 2 := by
  have hg := hDiff_meas hm
  obtain ⟨hi₁, hb₁⟩ := h_pre_bound hg hi
  obtain ⟨hi₂, hb₂⟩ := h_post_exchange hg hi₁
  obtain ⟨hi₃, hb₃⟩ := h_jump_integral hm hf hfin
  have hd₂ : Integrable (fun z => 2 * (hWeight z * hRootJump f z ^ 2) + 4 * hPost (hDiff f) z) collMeasure :=
    (hi₃.const_mul 2).add (hi₂.const_mul 4)
  have hdom : Integrable (fun z => 2 * (hWeight z * hRootJump f z ^ 2) + 4 * hPost (hDiff f) z +
      4 * hPre (hDiff f) z) collMeasure := hd₂.add (hi₁.const_mul 4)
  have hi₄ : Integrable (fun z => hWeight z * hLinear (hDiff f) z ^ 2)
      collMeasure := by
    refine h_integrable_of_bound
      (hWeight_meas.mul ((hLinear_meas hg).pow_const 2)) hdom ?_
    filter_upwards with z
    rw [abs_of_nonneg (mul_nonneg (hWeight_nonneg _) (sq_nonneg _))]
    exact h_jump_bound hf z
  refine ⟨hi₄, ?_⟩
  have hle := integral_mono hi₄ hdom (h_jump_bound hf)
  rw [integral_add hd₂ (hi₁.const_mul 4),
    integral_add (hi₃.const_mul 2) (hi₂.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  unfold hForm
  linarith

private lemma h_energy_le_second {h : (Vec3 → ℝ)}
    (hi : Integrable (fun v => ang v * h v ^ 2))
    (hj : Integrable (fun v => ang v ^ 2 * h v ^ 2)) :
    hEnergy h ≤ ∫ v, ang v ^ 2 * h v ^ 2 := by
  apply integral_mono hi hj
  intro v
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [one_le_ang v]

private lemma h_energy_bound {δ B : ℝ} (hd : 0 < δ)
    {f : (Vec3 → ℝ)} (hf : ∀ v, 0 ≤ f v)
    (hi : Integrable (fun v => ang v * hDiff f v ^ 2))
    (hj : Integrable (fun v => ang v ^ (3 + δ) * |f v - stdGas v|))
    (hb : (∫ v, ang v ^ (3 + δ) * |f v - stdGas v|) ≤ B) :
    hEnergy (hDiff f) ≤ B := by
  apply le_trans _ hb
  apply integral_mono hi hj
  intro v
  have ha := one_le_ang v
  have hh : ang v ≤ ang v ^ 3 := by
    have h2 : ang v ≤ ang v ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 (ang_pos v).le]
  exact mul_le_mul (hh.trans (h_power_three v hd)) (hDiff_sq_le hf v)
    (sq_nonneg _) (Real.rpow_nonneg (ang_pos v).le _)

private lemma h_tail_point {δ L η B : ℝ} (hd : 0 < δ) (hL : 0 < L)
    (he : 0 < η) (hB : 0 < B) (hpow : L ^ δ = 2 * B / η)
    {f : (Vec3 → ℝ)} (hf : ∀ v, 0 ≤ f v) (v : Vec3) :
    ang v ^ 3 * hDiff f v ^ 2 ≤
      L * (ang v ^ 2 * |f v - stdGas v|) +
      η / (2 * B) * (ang v ^ (3 + δ) * |f v - stdGas v|) := by
  have ha := ang_pos v
  have hdif := hDiff_sq_le hf v
  have habs := abs_nonneg (f v - stdGas v)
  have hc : 0 ≤ η / (2 * B) := by positivity
  have hfirst : 0 ≤ L * (ang v ^ 2 * |f v - stdGas v|) := by positivity
  have hsecond :
      0 ≤ η / (2 * B) * (ang v ^ (3 + δ) * |f v - stdGas v|) := by
    exact mul_nonneg hc (mul_nonneg (Real.rpow_nonneg ha.le _) habs)
  rcases le_total (ang v) L with hv | hv
  · have hh := mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg (ang v)) habs)
    have ht := mul_le_mul_of_nonneg_left hdif (pow_nonneg ha.le 3)
    calc
      ang v ^ 3 * hDiff f v ^ 2 ≤ ang v ^ 3 * |f v - stdGas v| := ht
      _ ≤ L * (ang v ^ 2 * |f v - stdGas v|) := by nlinarith
      _ ≤ _ := le_add_of_nonneg_right hsecond
  · have hm := Real.rpow_le_rpow hL.le hv hd.le
    rw [hpow] at hm
    have hh : 1 ≤ η / (2 * B) * ang v ^ δ := by
      calc
        (1 : ℝ) = η / (2 * B) * (2 * B / η) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hm hc
    have hh' := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (pow_nonneg ha.le 3) habs)
    have hp : ang v ^ (3 + δ) = ang v ^ 3 * ang v ^ δ := by
      rw [Real.rpow_add ha]
      norm_num
    calc
      ang v ^ 3 * hDiff f v ^ 2 ≤ ang v ^ 3 * |f v - stdGas v| :=
        mul_le_mul_of_nonneg_left hdif (pow_nonneg ha.le _)
      _ ≤ η / (2 * B) * (ang v ^ (3 + δ) * |f v - stdGas v|) := by
        rw [hp]
        nlinarith
      _ ≤ _ := le_add_of_nonneg_left hfirst

private lemma h_small_third {δ B η : ℝ} (hd : 0 < δ) (hB : 1 ≤ B)
    (he : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ f : (Vec3 → ℝ), (∀ v, 0 ≤ f v) →
      Integrable (fun v => ang v ^ 3 * hDiff f v ^ 2) →
      Integrable (fun v => ang v ^ 2 * |f v - stdGas v|) →
      Integrable (fun v => ang v ^ (3 + δ) * |f v - stdGas v|) →
      (∫ v, ang v ^ (3 + δ) * |f v - stdGas v|) ≤ B →
      wInt 2 (fun v => f v - stdGas v) ≤ ε →
      (∫ v, ang v ^ 3 * hDiff f v ^ 2) ≤ η := by
  have hb : 0 < B := by linarith
  let L := (2 * B / η) ^ (δ⁻¹)
  have hbase : 0 < 2 * B / η := by positivity
  have hL : 0 < L := Real.rpow_pos_of_pos hbase _
  have hpow : L ^ δ = 2 * B / η := by
    unfold L
    rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  refine ⟨η / (2 * L), by positivity, ?_⟩
  intro f hf hi₃ hi₂ hi hbnd hsmall
  have hh : (∫ v, ang v ^ 2 * |f v - stdGas v|) ≤ η / (2 * L) := by
    simpa [wInt] using hsmall
  have hdom : Integrable (fun v => L * (ang v ^ 2 * |f v - stdGas v|) +
      η / (2 * B) * (ang v ^ (3 + δ) * |f v - stdGas v|)) :=
    (hi₂.const_mul L).add (hi.const_mul (η / (2 * B)))
  have hle := integral_mono hi₃ hdom (h_tail_point hd hL he hb hpow hf)
  rw [integral_add (hi₂.const_mul L) (hi.const_mul (η / (2 * B))),
    integral_const_mul, integral_const_mul] at hle
  apply hle.trans
  calc
    L * (∫ v, ang v ^ 2 * |f v - stdGas v|) +
        η / (2 * B) * (∫ v, ang v ^ (3 + δ) * |f v - stdGas v|) ≤
        L * (η / (2 * L)) + η / (2 * B) * B :=
      add_le_add (mul_le_mul_of_nonneg_left hh hL.le)
        (mul_le_mul_of_nonneg_left hbnd (by positivity))
    _ = η := by field_simp; ring

private lemma h_moment_young {h : (Vec3 → ℝ)}
    (hi₁ : Integrable (fun v => ang v * h v ^ 2))
    (hi₂ : Integrable (fun v => ang v ^ 2 * h v ^ 2))
    (hi₃ : Integrable (fun v => ang v ^ 3 * h v ^ 2))
    (t : ℝ) :
    2 * t * (∫ v, ang v ^ 2 * h v ^ 2) ≤
      hEnergy h + t ^ 2 * (∫ v, ang v ^ 3 * h v ^ 2) := by
  unfold hEnergy
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add hi₁ (hi₃.const_mul (t ^ 2))]
  apply integral_mono (hi₂.const_mul (2 * t)) (hi₁.add (hi₃.const_mul (t ^ 2)))
  intro v
  have hh := mul_nonneg (mul_nonneg (ang_pos v).le (sq_nonneg (h v)))
    (sq_nonneg (1 - t * ang v))
  simp only [Pi.add_apply]
  linear_combination hh

private lemma h_moment_small {h : (Vec3 → ℝ)} {K : ℝ} (hK : 1 ≤ K)
    (hi₁ : Integrable (fun v => ang v * h v ^ 2))
    (hi₂ : Integrable (fun v => ang v ^ 2 * h v ^ 2))
    (hi₃ : Integrable (fun v => ang v ^ 3 * h v ^ 2))
    (hsmall : (∫ v, ang v ^ 3 * h v ^ 2) ≤ 1 / (34 * K)) :
    34 * K * (∫ v, ang v ^ 2 * h v ^ 2) ^ 2 ≤ hEnergy h := by
  let r := ∫ v, ang v ^ 2 * h v ^ 2
  have hk : 0 < K := by linarith
  have hy := h_moment_young hi₁ hi₂ hi₃ (34 * K * r)
  have hb := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (34 * K * r))
  have he : (34 * K * r) ^ 2 * (1 / (34 * K)) = 34 * K * r ^ 2 := by
    field_simp
    <;> ring
  rw [he] at hb
  change 2 * (34 * K * r) * r ≤ _ at hy
  change 34 * K * r ^ 2 ≤ hEnergy h
  linarith

private lemma h_absorption {E F r D K : ℝ} (hK : 1 ≤ K)
    (hE : 0 ≤ E) (hr : E ≤ r)
    (hg : E ≤ K * (F + r ^ 2))
    (hf : F ≤ 2 * D + 16 * E ^ 2)
    (hs : 34 * K * r ^ 2 ≤ E) :
    E ≤ 4 * K * D := by
  have hk : 0 ≤ K := by linarith
  have hr2 : E ^ 2 ≤ r ^ 2 := by nlinarith
  have hb : F + r ^ 2 ≤ 2 * D + 17 * r ^ 2 := by linarith
  have hh := hg.trans (mul_le_mul_of_nonneg_left hb hk)
  linarith

private lemma h_standard_small (H : CitedInputs)
    {p A : ℝ} (hp : 6 < p) (hA : 1 ≤ A) :
    ∃ K κ : ℝ, 1 ≤ K ∧ 0 < κ ∧
      ∀ f : (Vec3 → ℝ), VelAdm p A f → dens f = 1 → locMax f = stdGas →
        hBalanced f → entProd f ≤ ENNReal.ofReal κ →
        hEnergy (hDiff f) ≤ 4 * K * (entProd f).toReal := by
  obtain ⟨δ, B, hd, hB, henv⟩ := h_uniform_envelope hp hA
  obtain ⟨K, hK, hgap⟩ := h_gap_with_moments H
  have hk : 0 < K := by linarith
  obtain ⟨ε, he, htail⟩ := h_small_third hd hB
    (by positivity : 0 < 1 / (34 * K))
  obtain ⟨κ, hκ, hclose⟩ :=
    close_of_entProd H hp hA (show (0 : ℝ) < 1 by norm_num) he
  refine ⟨K, κ, hK, hκ, ?_⟩
  intro f hf hmass hmax hbal hprod
  obtain ⟨hi, hb⟩ := henv f hf
  obtain ⟨hi₁, hi₂, hi₃, hiabs⟩ :=
    h_low_moments hd hf.meas hf.nonneg hi
  have hfin : entProd f ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hprod
  obtain ⟨hform, hfb⟩ := h_nonlinear hf.meas hf.nonneg hfin hi₁
  have hn : hNice (hDiff f) :=
    ⟨hDiff_meas hf.meas, hi₁, hform, h_moment_integrable hf.meas hf.nonneg hiabs⟩
  have hcl := hclose f hf (le_of_eq hmass.symm) hprod
  rw [hmax] at hcl
  have hthird := htail f hf.nonneg hi₃ hiabs hi hb hcl
  have hs := h_moment_small hK hi₁ hi₂ hi₃ hthird
  have hg := hgap _ hn _ (h_moment_estimate hf.meas hf.nonneg hbal hiabs hi₂)
  exact h_absorption hK (hEnergy_nonneg _) (h_energy_le_second hi₁ hi₂) hg hfb hs

private lemma h_distance_eq {f : (Vec3 → ℝ)} (hmax : locMax f = stdGas)
    (hi : Integrable (fun v => ang v * hDiff f v ^ 2)) :
    hDistance f = ENNReal.ofReal (hEnergy (hDiff f)) := by
  unfold hDistance
  rw [hmax]
  symm
  apply ofReal_integral_eq_lintegral_ofReal hi
  filter_upwards with v
  exact mul_nonneg (ang_pos v).le (sq_nonneg _)

private lemma h_large_production {B κ E : ℝ} {D : ℝ≥0∞}
    (hb : 0 ≤ B) (hk : 0 < κ) (he : E ≤ B)
    (hd : ENNReal.ofReal κ ≤ D) :
    ENNReal.ofReal E ≤ ENNReal.ofReal (B / κ) * D := by
  calc
    ENNReal.ofReal E ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal he
    _ = ENNReal.ofReal (B / κ) * ENNReal.ofReal κ := by
      rw [← ENNReal.ofReal_mul (div_nonneg hb hk.le), div_mul_cancel₀ _ hk.ne']
    _ ≤ _ := mul_le_mul' le_rfl hd

private lemma h_standard (H : CitedInputs)
    {p A : ℝ} (hp : 6 < p) (hA : 1 ≤ A) :
    ∃ C ≥ (1 : ℝ), ∀ f : (Vec3 → ℝ), VelAdm p A f → dens f = 1 →
      locMax f = stdGas → hBalanced f →
      hDistance f ≤ ENNReal.ofReal C * entProd f := by
  obtain ⟨K, κ, hK, hκ, hsmall⟩ := h_standard_small H hp hA
  obtain ⟨δ, B, hd, hB, henv⟩ := h_uniform_envelope hp hA
  let C := max (4 * K) (B / κ)
  have hc₁ : 4 * K ≤ C := le_max_left _ _
  have hc₂ : B / κ ≤ C := le_max_right _ _
  have hc : 1 ≤ C := by linarith
  refine ⟨C, hc, ?_⟩
  intro f hf hmass hmax hbal
  obtain ⟨hi, hb⟩ := henv f hf
  have hi₁ := (h_low_moments hd hf.meas hf.nonneg hi).1
  rw [h_distance_eq hmax hi₁]
  rcases le_total (entProd f) (ENNReal.ofReal κ) with hprod | hprod
  · have hs := hsmall f hf hmass hmax hbal hprod
    have hfin : entProd f ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hprod
    calc
      ENNReal.ofReal (hEnergy (hDiff f)) ≤
          ENNReal.ofReal (4 * K * (entProd f).toReal) :=
        ENNReal.ofReal_le_ofReal hs
      _ = ENNReal.ofReal (4 * K) * entProd f := by
        rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 4 * K),
          ENNReal.ofReal_toReal hfin]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hc₁) le_rfl
  · have he := h_energy_bound hd hf.nonneg hi₁ hi hb
    exact (h_large_production (by linarith : 0 ≤ B) hκ he hprod).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hc₂) le_rfl)

private lemma h_integral_apply {g : Vec3 → ℝ} (hg : Integrable (fun v : Vec3 => g v • v)) (i : Fin 3) :
    (∫ v : Vec3, v i * g v) = (∫ v : Vec3, g v • v) i := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hg
  simpa [EuclideanSpace.proj, smul_eq_mul, mul_comm] using hproj

private lemma h_balanced {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {f : Vec3 → ℝ} (hf : VelAdm p A f)
    (h0 : dens f = 1) (h1 : (∫ v : Vec3, f v • v) = 0) (h2 : (∫ v : Vec3, ‖v‖ ^ 2 * f v) = 3) :
    hBalanced f := by
  intro ψ hψ
  have hb := HellingerAux.PBd.of_adm hA hf
  obtain ⟨K, _, hs⟩ := HellingerAux.std_bound p (by linarith)
  have hbψ (v : Vec3) : |ψ v| ≤ 1 * ang v ^ (2 : ℝ) := by
    rw [one_mul, Real.rpow_two]
    exact h_test_bound ψ hψ v
  have hmψ := h_test_meas ψ hψ
  have i1 : Integrable (fun v => ψ v * f v) :=
    (hb.integrable_mul (k := 2) (by linarith) hmψ hbψ).congr (Eventually.of_forall fun v => mul_comm _ _)
  have i2 : Integrable (fun v => ψ v * stdGas v) :=
    (hs.integrable_mul (k := 2) (by linarith) hmψ hbψ).congr (Eventually.of_forall fun v => mul_comm _ _)
  have j1 := hb.integrable_smul hp
  have j2 := hs.integrable_smul hp
  have s0 : (∫ v, stdGas v) = 1 := integral_maxwellian one_pos 0
  have s1 : (∫ v : Vec3, stdGas v • v) = 0 := by
    unfold stdGas
    rw [integral_maxwellian_smul one_pos, smul_zero]
  have s2 : (∫ v : Vec3, ‖v‖ ^ 2 * stdGas v) = 3 := by
    have h := integral_maxwellian_norm_sub_sq (ρ := 1) (temp := 1) one_pos (0 : Vec3)
    simp only [sub_zero] at h
    unfold stdGas
    rw [h]
    norm_num
  have f0 : (∫ v, f v) = 1 := h0
  have hc (i : Fin 3) : (∫ v : Vec3, v i * f v) = ∫ v : Vec3, v i * stdGas v := by
    rw [h_integral_apply j1, h_integral_apply j2, h1, s1]
  have key : (∫ v, ψ v * f v) = ∫ v, ψ v * stdGas v := by
    simp only [hTests, List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl
    · simp only [one_mul]
      rw [f0, s0]
    · rw [h2, s2]
    · exact hc 0
    · exact hc 1
    · exact hc 2
  simp only [mul_sub]
  rw [integral_sub i1 i2, key, sub_self]

private lemma h_normalize {p W ρ₀ : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ A ≥ (1 : ℝ), ∀ g : (Vec3 → ℝ), VelAdm p W g → ρ₀ ≤ dens g →
      ∃ f : (Vec3 → ℝ), VelAdm p A f ∧ dens f = 1 ∧ locMax f = stdGas ∧
        hBalanced f ∧
        hDistance g ≤ ENNReal.ofReal A * hDistance f ∧
        entProd f ≤ ENNReal.ofReal A * entProd g := by
  obtain ⟨A, hA, hn⟩ := HellingerAux.exists_normed hp hW hρ
  refine ⟨A, hA, fun g hg hd => ?_⟩
  obtain ⟨f, hf, h0, hmax, h1, h2, h3, h4⟩ := hn g hg hd
  refine ⟨f, hf, h0, hmax, h_balanced hp (by linarith) hf h0 h1 h2, ?_, h4⟩
  unfold hDistance
  rw [hmax]
  exact h3

private lemma h_transfer {A C : ℝ} (ha : 1 ≤ A) (hc : 1 ≤ C)
    {g f : (Vec3 → ℝ)}
    (hd : hDistance g ≤ ENNReal.ofReal A * hDistance f)
    (hp : entProd f ≤ ENNReal.ofReal A * entProd g)
    (hf : hDistance f ≤ ENNReal.ofReal C * entProd f) :
    hDistance g ≤ ENNReal.ofReal (A * C * A) * entProd g := by
  have ha' : 0 ≤ A := by linarith
  have hc' : 0 ≤ C := by linarith
  calc
    hDistance g ≤ ENNReal.ofReal A * hDistance f := hd
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal C * entProd f) :=
      mul_le_mul' le_rfl hf
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal C *
          (ENNReal.ofReal A * entProd g)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)
    _ = ENNReal.ofReal (A * C * A) * entProd g := by
      rw [ENNReal.ofReal_mul (mul_nonneg ha' hc'), ENNReal.ofReal_mul ha']
      simp only [mul_assoc]

end

/-- **Lemma 3.4, the first inequality:** the entropy production bounds the distance to equilibrium, without a pointwise lower bound. -/
theorem hellinger_le_entProd (H : CitedInputs) {p W ρ₀ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ρ₀ ≤ dens g →
      (∫⁻ v, ENNReal.ofReal (ang v * (Real.sqrt (g v) - Real.sqrt (locMax g v)) ^ 2)) ≤
        ENNReal.ofReal C * entProd g := by
  obtain ⟨A, hA, hnorm⟩ := h_normalize hp hW hρ
  obtain ⟨C, hC, hstd⟩ := h_standard H hp hA
  have hac : 1 ≤ A * C := one_le_mul_of_one_le_of_one_le hA hC
  refine ⟨A * C * A, one_le_mul_of_one_le_of_one_le hac hA, ?_⟩
  intro g hg hmass
  obtain ⟨f, hf, hf₁, hf₂, hf₃, hd, he⟩ := hnorm g hg hmass
  exact h_transfer hA hC hd he (hstd f hf hf₁ hf₂ hf₃)

end GasFollowsEuler

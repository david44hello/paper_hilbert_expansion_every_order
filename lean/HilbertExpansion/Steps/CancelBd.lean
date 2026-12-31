-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelAux

public import HilbertExpansion.Steps.LocalAux

public import GasFollowsEuler.Steps.TwoNearAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: bounds of the moments at a point of `𝒢`, and the distance `𝗆`
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The distance `𝗆(a, b) = min {(a - b)²/b, |a - b|}` -/

private lemma bd_scale {z p x : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (h : |z| ≤ 3 * p) : min (z ^ 2 / x) |z| ≤ 9 * min (p ^ 2 / x) p := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9)]
  refine min_le_min ?_ (by linarith)
  have h1 : z ^ 2 ≤ 9 * p ^ 2 := by
    have := mul_le_mul h h (abs_nonneg z) (by positivity)
    rw [← sq_abs]
    linarith only [this]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 hx.le

private lemma bd_mul {c a b : ℝ} (hc : 0 < c) (hb : 0 < b) : c * mDist a b = min ((c * |a - b|) ^ 2 / (b * c)) (c * |a - b|) := by
  unfold mDist
  rw [mul_min_of_nonneg _ _ hc.le]
  congr 1
  rw [mul_pow, sq_abs]
  field_simp

/-- `𝗆` of two products. -/
theorem bd_dist_mul {x y f h : ℝ} (hf : 0 < f) (hh : 0 < h) :
    mDist (x * y) (f * h) ≤ 9 * (h * mDist x f + f * mDist y h + |x - f| * |y - h|) := by
  have hfh := mul_pos hf hh
  have m1 := mul_nonneg hh.le (mDist_nonneg (a := x) hf.le)
  have m2 := mul_nonneg hf.le (mDist_nonneg (a := y) hh.le)
  have m3 := mul_nonneg (abs_nonneg (x - f)) (abs_nonneg (y - h))
  obtain ⟨p, hp⟩ : ∃ p, p = h * |x - f| := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = f * |y - h| := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = |x - f| * |y - h| := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have hz : |x * y - f * h| ≤ p + r + s := by
    have e : x * y - f * h = h * (x - f) + f * (y - h) + (x - f) * (y - h) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos hf, hp, hr, hs]
  have e1 := bd_mul (a := x) hh hf
  have e2 := bd_mul (a := y) hf hh
  rw [← hp] at e1
  rw [← hr, mul_comm h f] at e2
  rw [← hs] at m3 ⊢
  have key : mDist (x * y) (f * h) = min ((x * y - f * h) ^ 2 / (f * h)) |x * y - f * h| := rfl
  rw [key]
  by_cases c1 : r ≤ p ∧ s ≤ p
  · have := bd_scale hfh p0 (hz.trans (by linarith [c1.1, c1.2]))
    rw [← e1] at this
    linarith
  by_cases c2 : p ≤ r ∧ s ≤ r
  · have := bd_scale hfh r0 (hz.trans (by linarith [c2.1, c2.2]))
    rw [← e2] at this
    linarith
  have c3 : p ≤ s ∧ r ≤ s := by
    rw [not_and_or, not_le, not_le] at c1 c2
    constructor <;> rcases c1 with c | c <;> rcases c2 with d | d <;> linarith
  refine (min_le_right _ _).trans (hz.trans ?_)
  linarith [c3.1, c3.2]

/-- `𝗆(a, b) ≤ 4 𝗁[a|b]`. -/
theorem bd_dist_rel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : mDist a b ≤ 4 * relDensity a b := by
  have hexp : ∀ s ∈ Icc (0 : ℝ) 1, Real.exp s - 1 - s ≤ s ^ 2 := fun s hs =>
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith [hs.1], hs.2⟩))
  have h0 := lb_rel_nonneg ha hb
  rcases le_total |a - b| (2 * b) with h | h
  · refine (min_le_left _ _).trans ?_
    obtain ⟨s, hs⟩ : ∃ s, s = |a - b| / (2 * b) := ⟨_, rfl⟩
    have h2 : |a - b| = 2 * b * s := by
      rw [hs]
      field_simp
    have s0 : 0 ≤ s := by rw [hs]; positivity
    have s1 : s ≤ 1 := by
      rw [hs]
      exact (div_le_one (by positivity)).2 h
    have h3 := young_rel ha hb s0
    have h4 := mul_le_mul_of_nonneg_left (hexp s ⟨s0, s1⟩) hb.le
    have h5 : (a - b) ^ 2 / b = 4 * (b * s ^ 2) := by
      rw [← sq_abs, h2]
      field_simp
      ring
    rw [h5]
    rw [h2] at h3
    linarith only [h3, h4]
  · refine (min_le_right _ _).trans ?_
    have h3 := young_rel ha hb zero_le_one
    have h4 := mul_le_mul_of_nonneg_left (hexp 1 ⟨zero_le_one, le_rfl⟩) hb.le
    linarith only [h3, h4, h, h0]

/-! ### The moments -/

/-- All moments of the local family are bounded. -/
theorem bd_F {Cb : ℝ} (hCb : 1 ≤ Cb) (k : ℕ) :
    ∃ L ≥ (1 : ℝ), ∀ (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ), ErrDenseAux.ParBox Cb a V ϑ → Measurable P.ψ → (∀ v, |P.ψ v| ≤ 1 / 2) →
      Integrable (fun v => ang v ^ k * P.locGas a V ϑ v) ∧ (∫ v, ang v ^ k * P.locGas a V ϑ v) ≤ L := by
  obtain ⟨C, hC, h⟩ := NearDual.max_moments hCb k
  refine ⟨2 * C, by linarith, fun P a V ϑ hp hψ hb => ?_⟩
  obtain ⟨i1, h1⟩ := h a V ϑ hp
  have hpos := fun v => NearDual.box_max_pos hCb hp v
  have he : ∀ v, Real.exp (P.ψ v) ≤ 2 := fun v => by
    have h2 := abs_le.1 (Real.abs_exp_sub_one_le (x := P.ψ v) ((hb v).trans (by norm_num)))
    linarith [h2.2, hb v]
  have h4 : ∀ v, 0 ≤ ang v ^ k * maxwellian a V ϑ v := fun v => mul_nonneg (pow_nonneg (ang_pos v).le k) (hpos v).le
  have h3 : ∀ v, ang v ^ k * P.locGas a V ϑ v = ang v ^ k * maxwellian a V ϑ v * Real.exp (P.ψ v) := fun v => (mul_assoc _ _ _).symm
  have hle : ∀ v, ang v ^ k * P.locGas a V ϑ v ≤ 2 * (ang v ^ k * maxwellian a V ϑ v) := fun v => by
    have h5 := mul_le_mul_of_nonneg_left (he v) (h4 v)
    rw [h3]
    linarith only [h5]
  have hm : Measurable (fun v => ang v ^ k * P.locGas a V ϑ v) :=
    (ErrDenseAux.measurable_ang.pow_const k).mul ((ErrDenseAux.measurable_maxwellian a V ϑ).mul (Real.measurable_exp.comp hψ))
  have i2 : Integrable (fun v => ang v ^ k * P.locGas a V ϑ v) :=
    (i1.const_mul 2).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [h3]; exact mul_nonneg (h4 v) (Real.exp_pos _).le)]
      exact hle v)
  refine ⟨i2, (integral_mono i2 (i1.const_mul 2) hle).trans ?_⟩
  rw [integral_const_mul]
  linarith

/-- Outside of the ball the velocity is large. -/
theorem bd_out {Kn R : ℝ} (hKn : 1 ≤ Kn) (hR : 0 < R) {g : Vec3 → ℝ} (h1 : Kn⁻¹ ≤ bulkRadius g) (h2 : ‖bulkCenter g‖ ≤ Kn) {v : Vec3}
    (hv : v ∉ ballB R g) : Kn⁻¹ * R ≤ ‖v - bulkCenter g‖ ∧ R ≤ Kn * (1 + Kn) * ang v := by
  have hK : 0 < Kn := by linarith
  have a1 : R * bulkRadius g < ‖v - bulkCenter g‖ := by
    rw [ballB, Metric.mem_closedBall, dist_eq_norm, not_le] at hv
    exact hv
  have a2 := mul_le_mul_of_nonneg_left h1 hR.le
  have a3 : Kn⁻¹ * R ≤ ‖v - bulkCenter g‖ := by linarith
  refine ⟨a3, ?_⟩
  have a4 := norm_sub_le v (bulkCenter g)
  have a5 := lb_norm_le v
  have a6 := mul_le_mul_of_nonneg_left (one_le_ang v) hK.le
  have a7 : Kn⁻¹ * R ≤ (1 + Kn) * ang v := by linarith
  have a8 := mul_le_mul_of_nonneg_left a7 hK.le
  rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at a8
  linarith only [a8]

/-- A bilinear collision integral with a bounded weight. -/
theorem bd_bilin {a b : Vec3 → ℝ} {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {S : ℝ} (ha : Measurable a) (hb : Measurable b)
    (hΨ : Measurable Ψ) (h : ∀ q, |Ψ q| ≤ S) (ia : Integrable fun v => ang v * |a v|) (ib : Integrable fun v => ang v * |b v|) :
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * Ψ q) collMeasure ∧
      |∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * Ψ q ∂collMeasure| ≤
        4 * S * ((∫ v, ang v * |a v|) * ∫ v, ang v * |b v|) := by
  haveI : Nonempty Sphere2 := nonempty_of_isProbabilityMeasure sphereProb
  have hS : 0 ≤ S := (abs_nonneg _).trans (h ((0, 0), Classical.arbitrary _))
  have ia' : Integrable (fun v => ang v * (1 : ℝ) * |a v|) := by simpa using ia
  have ib' : Integrable (fun v => ang v * (1 : ℝ) * |b v|) := by simpa using ib
  obtain ⟨h1, h2⟩ := ErrAux.bilin_bound (a := a) (b := b) (μ := fun _ => (1 : ℝ)) (Ψ := Ψ) (S := S) hS ha hb hΨ (fun _ => zero_le_one)
    (fun q => (h q).trans (by linarith)) ia ia' ib ib'
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  simp only [mul_one]
  ring

/-- The integral of a sum of three functions. -/
theorem cn_split_three {α : Type*} [MeasurableSpace α] {μ : Measure α} {f a b c : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (h : ∀ x, f x = a x + b x + c x) :
    (∫ x, f x ∂μ) = (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + (∫ x, c x ∂μ) := by
  have e1 : (∫ x, f x ∂μ) = (∫ x, (a x + b x + c x) ∂μ) := integral_congr_ae (Filter.Eventually.of_forall h)
  have e2 : (∫ x, (a x + b x + c x) ∂μ) = (∫ x, (a x + b x) ∂μ) + (∫ x, c x ∂μ) := integral_add (ha.add hb) hc
  have e3 : (∫ x, (a x + b x) ∂μ) = (∫ x, a x ∂μ) + (∫ x, b x ∂μ) := integral_add ha hb
  linarith only [e1, e2, e3]

/-- The moments at a point of `𝒢`: for `G = g - F_b` on the whole space and outside of the ball. -/
theorem bd_main {Cb Kn : ℝ} (hCb : 1 ≤ Cb) (hKn : 1 ≤ Kn) (q : ℕ) (C2 C4 : ℝ) {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∃ L ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), Measurable P.ψ → (∀ v, 0 ≤ P.gas v) →
      CnData Cb Kn C2 C4 q b ε N P g a V ϑ →
        Integrable (fun v => ang v * |P.locGas a V ϑ v|) ∧ Integrable (fun v => ang v * |g v - P.locGas a V ϑ v|) ∧
        Integrable (fun v => ang v * |(ballB (ε ^ (-b)) g)ᶜ.indicator (fun v => g v - P.locGas a V ϑ v) v|) ∧
        (∫ v, ang v * |P.locGas a V ϑ v|) ≤ L ∧
        (∫ v, ang v * |(ballB (ε ^ (-b)) g)ᶜ.indicator (fun v => g v - P.locGas a V ϑ v) v|) ≤ L * P.tt ε N g ∧
        (∫ v, ang v * |g v - P.locGas a V ϑ v|) ≤ L * Real.sqrt (P.tt ε N g) := by
  obtain ⟨L1, hL1, h1⟩ := bd_F hCb 1
  obtain ⟨k, hk⟩ := exists_nat_ge ((N : ℝ) / b)
  obtain ⟨L2, hL2, h2⟩ := bd_F hCb (k + 1)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (Kn * (1 + Kn)) ^ k := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκL := mul_nonneg hκ0 (by linarith : 0 ≤ L2)
  refine ⟨L1 + |C4| + κ * L2 + |C2|, by linarith [abs_nonneg C4, abs_nonneg C2], fun ε hε P g a V ϑ hψ hgas D => ?_⟩
  have hp : ErrDenseAux.ParBox Cb a V ϑ := ⟨D.a_lo, D.a_hi, D.V_le, D.t_lo, D.t_hi⟩
  obtain ⟨i1, l1⟩ := h1 P a V ϑ hp hψ D.psi
  obtain ⟨i2, l2⟩ := h2 P a V ϑ hp hψ D.psi
  have hCb0 : 0 < Cb⁻¹ := by positivity
  have hF0 := cn_loc_pos P V (hCb0.trans_le D.a_lo) (hCb0.trans_le D.t_lo)
  have hFm := (cn_fine_loc (P := P) V (hCb0.trans_le D.a_lo) (hCb0.trans_le D.t_lo) hψ D.psi).meas
  have hR1 := one_le_R hb.le hε
  have hN : 1 ≤ ε ^ N * (ε ^ (-b)) ^ k := by
    rw [eps_R_pow hε.1]
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2 ?_
    have := (div_le_iff₀ hb).1 hk
    linarith
  have htN : ε ^ N ≤ P.tt ε N g := by
    unfold Loc.tt
    linarith [(ENNReal.toReal_nonneg : 0 ≤ (prodψ P.ψ g).toReal)]
  have hmom := D.mom
  have htail := D.tail
  have ht1 := D.tt_le
  have ht0 : 0 ≤ P.tt ε N g := (pow_nonneg hε.1.le N).trans htN
  have ig := (cn_fine_of_fin D.fin).int
  have hgm := D.fin.meas
  have hg0 := D.fin.nonneg
  have hS : MeasurableSet (ballB (ε ^ (-b)) g) := lb_ball_meas _ _
  have hout := fun v (hv : v ∉ ballB (ε ^ (-b)) g) => bd_out hKn (by linarith : 0 < ε ^ (-b)) D.rad_lo D.cen hv
  have hball : ∀ v ∈ ballB (ε ^ (-b)) g, ang v ≤ 1 + ‖bulkCenter g‖ + ε ^ (-b) * bulkRadius g := fun v hv => by
    have b1 : ‖v - bulkCenter g‖ ≤ ε ^ (-b) * bulkRadius g := by
      rw [ballB, Metric.mem_closedBall, dist_eq_norm] at hv
      exact hv
    have b2 := norm_le_norm_sub_add v (bulkCenter g)
    linarith [lb_ang_le v]
  obtain ⟨F, hF⟩ : ∃ F, F = P.locGas a V ϑ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = P.tt ε N g := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = ballB R g := ⟨_, rfl⟩
  rw [← hF, ← hR, ← hSd, ← ht] at hmom
  rw [← hR, ← ht] at htail
  rw [← hF] at i1 l1 i2 l2 hF0 hFm
  rw [← hR] at hR1 hN
  rw [← ht] at htN ht0 ht1
  rw [← hR, ← hSd] at hS hout hball
  rw [← hF, ← hR, ← hSd, ← ht]
  clear hF hR ht hSd
  have iF : Integrable fun v => ang v * |F v| := i1.congr (Filter.Eventually.of_forall fun v => by
    show ang v ^ 1 * F v = ang v * |F v|
    rw [pow_one, abs_of_pos (hF0 v)])
  have eF : (∫ v, ang v * |F v|) ≤ L1 := by
    refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)) l1
    show ang v * |F v| = ang v ^ 1 * F v
    rw [pow_one, abs_of_pos (hF0 v)]
  have mG : Measurable fun v => g v - F v := hgm.sub hFm
  have mabs : ∀ {u : Vec3 → ℝ}, Measurable u → Measurable fun v => ang v * |u v| := fun hu =>
    ErrDenseAux.measurable_ang.mul (continuous_abs.measurable.comp hu)
  have nn : ∀ (u : Vec3 → ℝ) (v : Vec3), 0 ≤ ang v * |u v| := fun u v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have iG : Integrable fun v => ang v * |g v - F v| := by
    refine (ig.add iF).mono' (mabs mG).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    have := mul_le_mul_of_nonneg_left (abs_sub (g v) (F v)) (ang_pos v).le
    show ‖ang v * |g v - F v|‖ ≤ ang v * |g v| + ang v * |F v|
    rw [Real.norm_eq_abs, abs_of_nonneg (nn (fun v => g v - F v) v)]
    linarith only [this]
  have iG1 : Integrable fun v => ang v * |Sᶜ.indicator (fun v => g v - F v) v| := by
    refine iG.mono' (mabs (mG.indicator hS.compl)).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nn _ v)]
    refine mul_le_mul_of_nonneg_left ?_ (ang_pos v).le
    by_cases hv : v ∈ Sᶜ
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, abs_zero]
      exact abs_nonneg _
  -- the tail of the gas
  have tg : (∫ v, Sᶜ.indicator (fun v => ang v * |g v|) v) ≤ |C4| * t := by
    rw [integral_indicator hS.compl]
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (abs_nonneg _) ht0)).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal ig.integrableOn (Filter.Eventually.of_forall fun v => nn g v)]
    calc (∫⁻ v in Sᶜ, ENNReal.ofReal (ang v * |g v|)) ≤ ∫⁻ v in {v : Vec3 | Kn⁻¹ * R ≤ ‖v - bulkCenter g‖}, ENNReal.ofReal (ang v * |g v|) :=
          lintegral_mono_set fun v hv => (hout v hv).1
      _ ≤ ∫⁻ v in {v : Vec3 | Kn⁻¹ * R ≤ ‖v - bulkCenter g‖}, ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v + P.gas v)) := by
          refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (ang_pos v).le)
          have := mul_nonneg (abs_nonneg (Real.log (g v))) (hg0 v)
          rw [abs_of_nonneg (hg0 v)]
          linarith [hgas v]
      _ ≤ ENNReal.ofReal (C4 * t) := htail
      _ ≤ ENNReal.ofReal (|C4| * t) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) ht0)
  have eG1 : (∫ v, ang v * |Sᶜ.indicator (fun v => g v - F v) v|) ≤ |C4| * t + κ * ε ^ N * L2 := by
    have i3 : Integrable (Sᶜ.indicator fun v => ang v * |g v|) := ig.indicator hS.compl
    have i4 := i2.const_mul (κ * ε ^ N)
    have hκε : 0 ≤ κ * ε ^ N := mul_nonneg hκ0 (pow_nonneg hε.1.le N)
    refine (integral_mono iG1 (i3.add i4) fun v => ?_).trans ?_
    · show ang v * |Sᶜ.indicator (fun v => g v - F v) v| ≤ Sᶜ.indicator (fun v => ang v * |g v|) v + κ * ε ^ N * (ang v ^ (k + 1) * F v)
      have h5 : 0 ≤ ang v ^ (k + 1) * F v := mul_nonneg (pow_nonneg (ang_pos v).le _) (hF0 v).le
      by_cases hv : v ∈ Sᶜ
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
        have h6 : R ^ k ≤ κ * ang v ^ k := by
          rw [hκ, ← mul_pow]
          exact pow_le_pow_left₀ (by linarith) (hout v hv).2 k
        have h7 : 1 ≤ κ * ε ^ N * ang v ^ k := by
          have := mul_le_mul_of_nonneg_left h6 (pow_nonneg hε.1.le N)
          linarith only [this, hN]
        have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (ang_pos v).le (hF0 v).le)
        have h9 := mul_le_mul_of_nonneg_left (abs_sub (g v) (F v)) (ang_pos v).le
        rw [abs_of_pos (hF0 v)] at h9
        have h10 : κ * ε ^ N * (ang v ^ (k + 1) * F v) = ang v * F v * (κ * ε ^ N * ang v ^ k) := by ring
        rw [h10]
        linarith only [h8, h9]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, abs_zero, mul_zero, zero_add]
        exact mul_nonneg hκε h5
    · have e := integral_add i3 i4
      have e' : (∫ v, κ * ε ^ N * (ang v ^ (k + 1) * F v)) = κ * ε ^ N * ∫ v, ang v ^ (k + 1) * F v := integral_const_mul _ _
      have h11 := mul_le_mul_of_nonneg_left l2 hκε
      refine le_of_eq_of_le e ?_
      rw [e']
      linarith only [tg, h11]
  have eG1' : (∫ v, ang v * |Sᶜ.indicator (fun v => g v - F v) v|) ≤ (|C4| + κ * L2) * t := by
    have := mul_le_mul_of_nonneg_left htN hκL
    linarith only [eG1, this]
  have hst : t ≤ Real.sqrt t := by
    have s1 := Real.mul_self_sqrt ht0
    have s2 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    have s3 := mul_le_mul_of_nonneg_left s2 (Real.sqrt_nonneg t)
    linarith only [s1, s3]
  have hs0 := Real.sqrt_nonneg t
  have a2 := abs_nonneg C2
  have a4 := abs_nonneg C4
  refine ⟨iF, iG, iG1, by linarith only [eF, a2, a4, hκL], ?_, ?_⟩
  · have h12 := mul_nonneg (by linarith : 0 ≤ L1 + |C2|) ht0
    linarith only [eG1', h12]
  · obtain ⟨X, hX⟩ : ∃ X, X = 1 + ‖bulkCenter g‖ + R * bulkRadius g := ⟨_, rfl⟩
    rw [← hX] at hball
    have i5 : Integrable (S.indicator fun v => ang v ^ (q + 4) * |g v - F v|) := by
      refine (iG.const_mul (|X| ^ (q + 4))).mono'
        (((ErrDenseAux.measurable_ang.pow_const (q + 4)).mul (continuous_abs.measurable.comp mG)).indicator hS).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      have h13 : 0 ≤ |X| ^ (q + 4) * (ang v * |g v - F v|) := mul_nonneg (by positivity) (nn (fun v => g v - F v) v)
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le _) (abs_nonneg _))]
        have h14 : ang v ^ (q + 4) ≤ |X| ^ (q + 4) := pow_le_pow_left₀ (ang_pos v).le ((hball v hv).trans (le_abs_self _)) _
        have h15 : |g v - F v| ≤ ang v * |g v - F v| := le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)
        exact mul_le_mul h14 h15 (abs_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hv, norm_zero]
        exact h13
    have h16 : (∫ v, ang v * |g v - F v|) ≤ (∫ v, S.indicator (fun v => ang v ^ (q + 4) * |g v - F v|) v) +
        ∫ v, ang v * |Sᶜ.indicator (fun v => g v - F v) v| := by
      rw [← integral_add i5 iG1]
      refine integral_mono iG (i5.add iG1) fun v => ?_
      show ang v * |g v - F v| ≤ S.indicator (fun v => ang v ^ (q + 4) * |g v - F v|) v + ang v * |Sᶜ.indicator (fun v => g v - F v) v|
      by_cases hv : v ∈ S
      · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hv), abs_zero, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_ang v) (by omega)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_mem (Set.mem_compl hv), zero_add]
    rw [integral_indicator hS] at h16
    have h17 := mul_le_mul_of_nonneg_right (le_abs_self C2) hs0
    have h18 := mul_le_mul_of_nonneg_left hst (by linarith : 0 ≤ |C4| + κ * L2)
    have h19 := mul_nonneg (by linarith : 0 ≤ L1) hs0
    linarith only [h16, hmom, h17, eG1', h18, h19]

end HilbertExpansion

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Hellinger

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 2400000

private noncomputable def pbWeight (s : ℝ) (v : Vec3) : ℝ :=
  ang v ^ (-s)

private noncomputable def pbJ (s : ℝ) : ℝ :=
  ∫ v : Vec3, pbWeight s v

private lemma pb_ang_one (v : Vec3) : 1 ≤ ang v := by
  unfold ang angR
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖v‖])

private lemma pb_ang_pos (v : Vec3) : 0 < ang v :=
  lt_of_lt_of_le zero_lt_one (pb_ang_one v)

private lemma pb_ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
  unfold ang angR
  exact Real.sq_sqrt (by positivity)

private lemma pb_norm_le (v : Vec3) : ‖v‖ ≤ ang v := by
  nlinarith [pb_ang_sq v, pb_ang_pos v, norm_nonneg v]

private lemma pb_ang_le (v : Vec3) : ang v ≤ 1 + ‖v‖ := by
  nlinarith [pb_ang_sq v, pb_ang_pos v, norm_nonneg v]

private lemma pb_weight_pos (s : ℝ) (v : Vec3) : 0 < pbWeight s v :=
  Real.rpow_pos_of_pos (pb_ang_pos v) _

private lemma pb_weight_int {s : ℝ} (hs : 3 < s) :
    Integrable (pbWeight s) := by
  exact integrable_ang_rpow_neg hs

private lemma pb_J_nonneg (s : ℝ) : 0 ≤ pbJ s :=
  integral_nonneg fun v => (pb_weight_pos s v).le

private lemma pb_ae_bound {p W : ℝ} {g : Vec3 → ℝ}
    (hg : VelAdm p W g) (hW : 0 ≤ W) :
    ∀ᵐ v ∂volume, ang v ^ p * g v ≤ W := by
  have hle :
      ∀ᵐ v : Vec3 ∂volume,
        ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g := by
    unfold weightedSupENNVel
    apply ae_le_essSup
    exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [hle] with v hv
  have h := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)
  rwa [abs_of_nonneg (hg.nonneg v)] at h

private lemma pb_weight_bound {p W a : ℝ} (s : ℝ) (v : Vec3)
    (h : ang v ^ p * a ≤ W) :
    ang v ^ s * a ≤ W * pbWeight (p - s) v := by
  have hx := pb_ang_pos v
  calc
    ang v ^ s * a = pbWeight (p - s) v * (ang v ^ p * a) := by
      unfold pbWeight
      rw [← mul_assoc, ← Real.rpow_add hx]
      congr 2
      ring
    _ ≤ pbWeight (p - s) v * W :=
      mul_le_mul_of_nonneg_left h (pb_weight_pos _ _).le
    _ = W * pbWeight (p - s) v := mul_comm _ _

private lemma pb_ae_plain {p W : ℝ} {g : Vec3 → ℝ}
    (hp : 0 ≤ p) (hW : 0 ≤ W) (hg : VelAdm p W g) :
    ∀ᵐ v ∂volume, g v ≤ W := by
  filter_upwards [pb_ae_bound hg hW] with v hv
  exact le_trans
    (le_mul_of_one_le_left (hg.nonneg v)
      (Real.one_le_rpow (pb_ang_one v) hp)) hv

private lemma pb_cmp {f F : Vec3 → ℝ}
    (hf : Measurable f) (hn : ∀ v, 0 ≤ f v)
    (hi : Integrable F) (hb : ∀ᵐ v ∂volume, f v ≤ F v) :
    Integrable f ∧ (∫ v, f v) ≤ ∫ v, F v := by
  have hfi : Integrable f := by
    apply hi.mono' hf.aestronglyMeasurable
    filter_upwards [hb] with v hv
    rwa [Real.norm_eq_abs, abs_of_nonneg (hn v)]
  exact ⟨hfi, integral_mono_ae hfi hi hb⟩

private lemma pb_integral_bound {f F : Vec3 → ℝ}
    (hF : Integrable F) (hn : ∀ v, 0 ≤ F v)
    (hb : ∀ᵐ v ∂volume, f v ≤ F v) :
    (∫ v, f v) ≤ ∫ v, F v := by
  by_cases hi : Integrable f
  · exact integral_mono_ae hi hF hb
  · rw [integral_undef hi]
    exact integral_nonneg hn

private lemma pb_dilate (f : Vec3 → ℝ) (u : Vec3)
    {r A s : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hs : 3 < s)
    (hb : ∀ v : Vec3, f (r • v + u) ≤ A * pbWeight s v) :
    (∫ v, f v) ≤ r ^ 3 * (A * pbJ s) := by
  have hscale (F : Vec3 → ℝ) :
      (∫ v : Vec3, F (r • v)) = (r ^ 3)⁻¹ * ∫ v, F v := by
    rw [Measure.integral_comp_smul]
    simp [Vec3, abs_of_pos hr, abs_of_pos (pow_pos hr 3),
      abs_pow, smul_eq_mul, inv_pow]
  have h := pb_integral_bound
    (f := fun v : Vec3 => f (r • v + u))
    ((pb_weight_int hs).const_mul A)
    (fun v => mul_nonneg hA (pb_weight_pos _ v).le)
    (ae_of_all _ hb)
  change (∫ v : Vec3, (fun x => f (x + u)) (r • v)) ≤
    ∫ v, A * pbWeight s v at h
  rw [hscale (fun x => f (x + u)), integral_add_right_eq_self,
    integral_const_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 3)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'), one_mul] at h'
  exact h'

private lemma pb_variance_lower {W ρ₀ : ℝ} (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : Vec3 → ℝ) (u : Vec3),
      (∀ v, 0 ≤ g v) → (∀ᵐ v ∂volume, g v ≤ W) →
      Integrable g → ρ₀ ≤ dens g →
      Integrable (fun v => ‖v - u‖ ^ 2 * g v) →
      δ ≤ ∫ v, ‖v - u‖ ^ 2 * g v := by
  have hW0 : 0 < W := by linarith
  have hJ := pb_J_nonneg 4
  let r := min 1 (ρ₀ / (8 * (W * pbJ 4 + 1)))
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r * (8 * (W * pbJ 4 + 1)) ≤ ρ₀ := by
    exact (le_div_iff₀ (by positivity : 0 < 8 * (W * pbJ 4 + 1))).mp
      (min_le_right _ _)
  have hr3 : r ^ 3 ≤ r := by
    have hrr : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hrr hr.le]
  have hr4 : r ^ 3 * (4 * W * pbJ 4) ≤ ρ₀ / 2 := by
    have hh := mul_le_mul_of_nonneg_right hr3
      (show 0 ≤ 4 * W * pbJ 4 by positivity)
    nlinarith
  refine ⟨r ^ 2 * (ρ₀ / 2), by positivity, ?_⟩
  intro g u hgn hgb hgi hgd hvi
  let F := fun v : Vec3 =>
    r ^ 2 * min (g v) W - ‖v - u‖ ^ 2 * min (g v) W
  have hF : ∀ v : Vec3, F (r • v + u) ≤
      (4 * W * r ^ 2) * pbWeight 4 v := by
    intro v
    have hn : 0 ≤ min (g (r • v + u)) W := le_min (hgn _) hW0.le
    have hm : min (g (r • v + u)) W ≤ W := min_le_right _ _
    dsimp [F]
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    by_cases hv : ‖v‖ ≤ 1
    · have ha : ang v ^ 2 ≤ 2 := by
        rw [pb_ang_sq]
        nlinarith [norm_nonneg v]
      have ha4 : ang v ^ (4 : ℝ) ≤ 4 := by
        have he : ang v ^ (4 : ℝ) = ang v ^ 4 := by
          exact_mod_cast Real.rpow_natCast (ang v) 4
        rw [he]
        nlinarith [pow_le_pow_left₀ (sq_nonneg (ang v)) ha 2]
      have hw : 1 ≤ 4 * pbWeight 4 v := by
        unfold pbWeight
        rw [Real.rpow_neg (pb_ang_pos v).le, ← div_eq_mul_inv]
        exact (one_le_div (Real.rpow_pos_of_pos (pb_ang_pos v) _)).mpr ha4
      calc
        _ ≤ r ^ 2 * W := by
          exact (sub_le_self _ (by positivity)).trans
            (mul_le_mul_of_nonneg_left hm (sq_nonneg r))
        _ ≤ r ^ 2 * W * (4 * pbWeight 4 v) :=
          le_mul_of_one_le_right (by positivity) hw
        _ = _ := by ring
    · have hv1 : 1 ≤ ‖v‖ := (lt_of_not_ge hv).le
      have hrv : r ^ 2 ≤ (r * ‖v‖) ^ 2 := by
        have hrv' := le_mul_of_one_le_right hr.le hv1
        nlinarith
      exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hrv hn))
        (mul_nonneg (by positivity) (pb_weight_pos _ _).le)
  have hb := pb_dilate F u hr (by positivity : 0 ≤ 4 * W * r ^ 2)
    (by norm_num : (3 : ℝ) < 4) hF
  have he : (∫ v, F v) =
      r ^ 2 * dens g - ∫ v, ‖v - u‖ ^ 2 * g v := by
    calc
      (∫ v, F v) = ∫ v, r ^ 2 * g v - ‖v - u‖ ^ 2 * g v := by
        apply integral_congr_ae
        filter_upwards [hgb] with v hv
        simp [F, min_eq_left hv]
      _ = _ := by
        rw [integral_sub (hgi.const_mul _) hvi, integral_const_mul]
        rfl
  rw [he] at hb
  have hh := mul_le_mul_of_nonneg_left hr4 (sq_nonneg r)
  have hd := mul_le_mul_of_nonneg_left hgd (sq_nonneg r)
  linarith

private lemma pb_box {p W ρ₀ : ℝ} (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ b B : ℝ, 0 < b ∧ 1 ≤ B ∧ ∀ g : Vec3 → ℝ,
      VelAdm p W g → ρ₀ ≤ dens g →
      b ≤ dens g ∧ dens g ≤ B ∧ ‖meanV g‖ ≤ B ∧
      b ≤ tempV g ∧ tempV g ≤ B := by
  have hW0 : 0 < W := by linarith
  have hs : 3 < p - 2 := by linarith
  let A := W * pbJ (p - 2)
  let U := ρ₀⁻¹ * A
  let V := (3 * ρ₀)⁻¹ * ((1 + U) ^ 2 * A)
  have hA : 0 ≤ A := mul_nonneg hW0.le (pb_J_nonneg _)
  have hU : 0 ≤ U := mul_nonneg (by positivity) hA
  have hV : 0 ≤ V := by
    dsimp [V]
    positivity
  obtain ⟨δ, hδ, hlow⟩ := pb_variance_lower hW hρ
  let B := 1 + A + U + V
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB0 : 0 < B := by linarith
  refine ⟨min ρ₀ ((3 * B)⁻¹ * δ), B, by positivity, hB, ?_⟩
  intro g hg hd
  have hd0 : 0 < dens g := hρ.trans_le hd
  have hbase : ∀ᵐ v ∂volume, ang v ^ 2 * g v ≤ W * pbWeight (p - 2) v := by
    filter_upwards [pb_ae_bound hg hW0.le] with v hv
    have h := pb_weight_bound 2 v hv
    rwa [Real.rpow_two] at h
  have hmi := (pb_weight_int hs).const_mul W
  have hmeas : Measurable (fun v : Vec3 => ang v ^ 2 * g v) := by
    have hgm := hg.meas
    unfold ang angR
    fun_prop
  obtain ⟨hi, hmb⟩ := pb_cmp hmeas
    (fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)) hmi hbase
  rw [integral_const_mul] at hmb
  have hm : (∫ v, ang v ^ 2 * g v) ≤ A := hmb
  have hgb : ∀ v, g v ≤ ang v ^ 2 * g v := by
    intro v
    apply le_mul_of_one_le_left (hg.nonneg v)
    rw [pb_ang_sq]
    nlinarith [sq_nonneg ‖v‖]
  obtain ⟨hgi, hgd⟩ := pb_cmp hg.meas hg.nonneg hi (ae_of_all _ hgb)
  have hda : dens g ≤ A := hgd.trans hm
  have hdB : dens g ≤ B := by dsimp [B]; linarith
  have hmu : ‖meanV g‖ ≤ U := by
    have hnorm : ‖∫ v : Vec3, g v • v‖ ≤ A := by
      calc
        _ ≤ ∫ v : Vec3, ‖g v • v‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v, ang v ^ 2 * g v := by
          apply pb_integral_bound hi
            (fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v))
          apply ae_of_all
          intro v
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg v), mul_comm]
          apply mul_le_mul_of_nonneg_right _ (hg.nonneg v)
          rw [pb_ang_sq]
          nlinarith [sq_nonneg (‖v‖ - 1)]
        _ ≤ A := hm
    unfold meanV
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd0)]
    exact mul_le_mul (one_div_le_one_div_of_le hρ hd |>.trans_eq
      (one_div ρ₀) |>.trans' (one_div (dens g)).symm.le)
      hnorm (norm_nonneg _) (by positivity)
  have hmuB : ‖meanV g‖ ≤ B := by dsimp [B]; linarith
  have hvar : ∀ v : Vec3,
      ‖v - meanV g‖ ^ 2 * g v ≤
        (1 + U) ^ 2 * (ang v ^ 2 * g v) := by
    intro v
    have hn : ‖v - meanV g‖ ≤ (1 + U) * ang v := by
      have ha := pb_ang_one v
      have h1 := pb_norm_le v
      have h2 := norm_sub_le v (meanV g)
      nlinarith [mul_le_mul_of_nonneg_left ha hU]
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow] at hn2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn2 (hg.nonneg v)
  have hvm : Measurable (fun v : Vec3 => ‖v - meanV g‖ ^ 2 * g v) := by
    have hgm := hg.meas
    fun_prop
  obtain ⟨hvi, hvb⟩ := pb_cmp hvm
    (fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v))
    (hi.const_mul ((1 + U) ^ 2)) (ae_of_all _ hvar)
  rw [integral_const_mul] at hvb
  have hvu : (∫ v, ‖v - meanV g‖ ^ 2 * g v) ≤ (1 + U) ^ 2 * A :=
    hvb.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hvl := hlow g (meanV g) hg.nonneg
    (pb_ae_plain (by linarith) hW0.le hg) hgi hd hvi
  have htl : (3 * B)⁻¹ * δ ≤ tempV g := by
    unfold tempV
    apply mul_le_mul _ hvl hδ.le (by positivity)
    exact (inv_le_inv₀ (by positivity : 0 < 3 * B)
      (by positivity : 0 < 3 * dens g)).mpr (by linarith)
  have htu : tempV g ≤ V := by
    unfold tempV
    apply mul_le_mul _ hvu (hδ.le.trans hvl) (by positivity)
    exact (inv_le_inv₀ (by positivity : 0 < 3 * dens g)
      (by positivity : 0 < 3 * ρ₀)).mpr (by linarith)
  exact ⟨(min_le_left _ _).trans hd, hdB, hmuB,
    (min_le_right _ _).trans htl, htu.trans (by dsimp [B]; linarith)⟩

private lemma pb_maxwellian_box {q b B : ℝ}
    (hq : 0 ≤ q) (hb : 0 < b) (hB : 1 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ (m T : ℝ) (u v : Vec3),
      b ≤ m → m ≤ B → ‖u‖ ≤ B → b ≤ T → T ≤ B →
      0 < maxwellian m u T v ∧
      ang v ^ q * maxwellian m u T v ≤ K ∧
      -Real.log (maxwellian m u T v) ≤ K * ang v ^ 2 := by
  have hB0 : 0 < B := by linarith
  let P := B * (2 * Real.pi * b) ^ (-(3 : ℝ) / 2)
  let P₀ := b * (2 * Real.pi * B) ^ (-(3 : ℝ) / 2)
  let E := P * Real.exp (q * B + q ^ 2 * B / 2)
  let L := |Real.log P₀| + (1 + B) ^ 2 / (2 * b)
  have hP : 0 < P := by dsimp [P]; positivity
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨1 + E + L, by linarith, ?_⟩
  intro m T u v hm hmB hu hT hTB
  have hm0 : 0 < m := hb.trans_le hm
  have hT0 : 0 < T := hb.trans_le hT
  let P' := m * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2)
  have hP' : 0 < P' := by dsimp [P']; positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpl : P₀ ≤ P' := by
    apply mul_le_mul hm _ (by positivity) hm0.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left hTB hpi.le) (by norm_num)
  have hpu : P' ≤ P := by
    apply mul_le_mul hmB _ (by positivity) hB0.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left hT hpi.le) (by norm_num)
  let d := ‖v - u‖
  have hd : 0 ≤ d := norm_nonneg _
  have hv := pb_ang_pos v
  have hlog : Real.log (ang v) ≤ d + B := by
    have h1 := Real.log_le_sub_one_of_pos hv
    have h2 := pb_ang_le v
    have h3 : ‖v‖ ≤ d + ‖u‖ := by
      simpa [d] using norm_add_le (v - u) u
    linarith
  have hs : q * d - d ^ 2 / (2 * T) ≤ q ^ 2 * T / 2 := by
    field_simp
    nlinarith [sq_nonneg (d - q * T)]
  have hexp : q * Real.log (ang v) + -d ^ 2 / (2 * T) ≤
      q * B + q ^ 2 * B / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlog hq
    have h2 := mul_le_mul_of_nonneg_left hTB (sq_nonneg q)
    rw [neg_div]
    linarith
  have he : ang v ^ q * maxwellian m u T v ≤ E := by
    change ang v ^ q * (P' * Real.exp (-d ^ 2 / (2 * T))) ≤
      P * Real.exp (q * B + q ^ 2 * B / 2)
    rw [Real.rpow_def_of_pos hv, mul_comm (Real.log (ang v)) q,
      mul_left_comm, ← Real.exp_add]
    exact mul_le_mul hpu (Real.exp_le_exp.mpr hexp) (by positivity) hP.le
  have hdv : d ≤ (1 + B) * ang v := by
    have h1 := norm_sub_le v u
    have h2 := pb_norm_le v
    have h3 := mul_le_mul_of_nonneg_left (pb_ang_one v) hB0.le
    dsimp [d]
    nlinarith
  have hd2 : d ^ 2 / (2 * T) ≤
      ((1 + B) ^ 2 / (2 * b)) * ang v ^ 2 := by
    calc
      _ ≤ ((1 + B) * ang v) ^ 2 / (2 * T) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hd hdv 2) (by positivity)
      _ ≤ ((1 + B) * ang v) ^ 2 / (2 * b) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ = _ := by ring
  have hneg : -Real.log P' ≤ |Real.log P₀| * ang v ^ 2 := by
    have h1 := Real.log_le_log hP₀ hpl
    have h2 : 1 ≤ ang v ^ 2 := by
      rw [pb_ang_sq]
      nlinarith [sq_nonneg ‖v‖]
    exact le_trans (neg_le_neg h1)
      ((neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) h2))
  have hl : -Real.log (maxwellian m u T v) ≤ L * ang v ^ 2 := by
    change -Real.log (P' * Real.exp (-d ^ 2 / (2 * T))) ≤
      (|Real.log P₀| + (1 + B) ^ 2 / (2 * b)) * ang v ^ 2
    rw [Real.log_mul hP'.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div]
    linarith
  exact ⟨by unfold maxwellian; positivity, he.trans (by linarith),
    hl.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

private lemma pb_local_max {p q W ρ₀ : ℝ}
    (hp : 6 < p) (hq : p ≤ q) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ K ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ρ₀ ≤ dens g →
      ∀ v, 0 < locMax g v ∧ ang v ^ q * locMax g v ≤ K ∧
        -Real.log (locMax g v) ≤ K * ang v ^ 2 := by
  obtain ⟨b, B, hb, hB, hbox⟩ := pb_box hp hW hρ
  obtain ⟨K, hK, hmax⟩ := pb_maxwellian_box (q := q) (by linarith) hb hB
  refine ⟨K, hK, ?_⟩
  intro g hg hd v
  obtain ⟨hm, hmB, hu, ht, htB⟩ := hbox g hg hd
  exact hmax (dens g) (tempV g) (meanV g) v hm hmB hu ht htB

private noncomputable def pbZ (g : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ang v * (Real.sqrt (g v) - Real.sqrt (locMax g v)) ^ 2

private lemma pb_Z_nonneg (g : Vec3 → ℝ) (v : Vec3) : 0 ≤ pbZ g v :=
  mul_nonneg (pb_ang_pos v).le (sq_nonneg _)

private lemma pb_Z_meas {g : Vec3 → ℝ} (hg : Measurable g) :
    Measurable (pbZ g) := by
  unfold pbZ ang angR locMax maxwellian
  fun_prop

private lemma pb_hellinger (H : CitedInputs) {p W ρ₀ : ℝ}
    (hp : 6 < p) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → ρ₀ ≤ dens g →
      entProd g ≠ ⊤ → Integrable (pbZ g) ∧
        (∫ v, pbZ g v) ≤ C * (entProd g).toReal := by
  obtain ⟨C, hC, hhell⟩ := hellinger_le_entProd H hp hW hρ
  refine ⟨C, hC, ?_⟩
  intro g hg hd hfin
  have hb : (∫⁻ v, ENNReal.ofReal (pbZ g v)) ≤
      ENNReal.ofReal C * entProd g := hhell g hg hd
  have hf : (∫⁻ v, ENNReal.ofReal (pbZ g v)) < ⊤ :=
    lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr hfin))
  have hi : Integrable (pbZ g) := by
    refine ⟨(pb_Z_meas hg.meas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have he (v : Vec3) : ‖pbZ g v‖ₑ = ENNReal.ofReal (pbZ g v) := by
      change (‖pbZ g v‖₊ : ℝ≥0∞) = _
      rw [← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal ‖pbZ g v‖ = _
      rw [Real.norm_eq_abs, abs_of_nonneg (pb_Z_nonneg g v)]
    simpa only [he] using hf
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (pb_Z_nonneg g)) hi.aestronglyMeasurable]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ C by linarith)] at h

private lemma pb_extend {x a : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousAt f a) (h : ∀ d : ℝ, a < d → x ≤ f d) :
    x ≤ f a := by
  have ht : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    hc.continuousWithinAt
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (eventually_mem_nhdsWithin.mono fun d hd => h d hd)

private lemma pb_sqrt_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
  calc
    _ = (Real.sqrt a) ^ 2 - (Real.sqrt b) ^ 2 := by ring
    _ = a - b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma pb_sqrt_diff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| = |Real.sqrt a - Real.sqrt b| *
      (Real.sqrt a + Real.sqrt b) := by
  rw [← abs_of_nonneg (show 0 ≤ Real.sqrt a + Real.sqrt b by positivity),
    ← abs_mul, pb_sqrt_product ha hb]

private lemma pb_sqrt_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a + b := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma pb_dist_scalar {a b c d t : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : a = c + d) (ht : 0 ≤ t) :
    t * |a - b| ≤ (Real.sqrt a - Real.sqrt b) ^ 2 +
      t ^ 2 * (d + b) + 2 * t * c := by
  have ha : 0 ≤ a := by linarith
  by_cases h : c ≤ d + b
  · have h1 : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 4 * (d + b) := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
        sq_nonneg (Real.sqrt a - Real.sqrt b)]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    have h3 := sq_nonneg (2 * |Real.sqrt a - Real.sqrt b| -
      t * (Real.sqrt a + Real.sqrt b))
    rw [pb_sqrt_diff ha hb]
    nlinarith [sq_abs (Real.sqrt a - Real.sqrt b), mul_nonneg ht hc]
  · have hab : |a - b| ≤ 2 * c := by
      rw [abs_le]
      constructor <;> linarith
    have h1 := mul_le_mul_of_nonneg_left hab ht
    have h2 : 0 ≤ t ^ 2 * (d + b) := by positivity
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

private lemma pb_dist_point {a b c d t m : ℝ} (v : Vec3)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : a = c + d) (ht : 0 ≤ t) :
    t * (ang v ^ (m + 1) * |a - b|) ≤
      ang v * (Real.sqrt a - Real.sqrt b) ^ 2 +
      t ^ 2 * (ang v ^ (2 * m + 1) * (d + b)) +
      2 * t * (ang v ^ (m + 1) * c) := by
  have hx := pb_ang_pos v
  have h := pb_dist_scalar hb hc hd he
    (show 0 ≤ t * ang v ^ m by positivity)
  have h' := mul_le_mul_of_nonneg_left h hx.le
  have e1 : ang v ^ (m + 1) = ang v ^ m * ang v := by
    rw [Real.rpow_add hx, Real.rpow_one]
  have e2 : ang v ^ (2 * m + 1) = (ang v ^ m) ^ 2 * ang v := by
    rw [Real.rpow_add hx, Real.rpow_one, mul_comm (2 : ℝ) m,
      Real.rpow_mul hx.le, Real.rpow_two]
  rw [e1, e2]
  linarith

private lemma pb_sum_bound {q W K a b : ℝ} (s : ℝ) (v : Vec3)
    (ha : ang v ^ q * a ≤ W) (hb : ang v ^ q * b ≤ K) :
    ang v ^ s * (a + b) ≤ (W + K) * pbWeight (q - s) v := by
  apply pb_weight_bound
  rw [mul_add]
  exact add_le_add ha hb

private lemma pb_dist_integral {p q W K μ m t : ℝ}
    {g g₁ g₂ : Vec3 → ℝ}
    (hm1 : m < p - 4) (hm2 : 2 * m + 4 < q)
    (hW : 1 ≤ W) (hK : 1 ≤ K) (hμ : 0 ≤ μ)
    (h₁ : VelAdm p μ g₁) (h₂ : VelAdm q W g₂)
    (he : g =ᵐ[volume] fun v => g₁ v + g₂ v)
    (hM : ∀ v, 0 < locMax g v ∧ ang v ^ q * locMax g v ≤ K ∧
      -Real.log (locMax g v) ≤ K * ang v ^ 2)
    (hi : Integrable (pbZ g)) (ht : 0 ≤ t) :
    t * wInt (m + 1) (fun v => g v - locMax g v) ≤
      (∫ v, pbZ g v) +
      t ^ 2 * ((W + K) * pbJ (q - (2 * m + 1))) +
      2 * t * (μ * pbJ (p - (m + 1))) := by
  have hW0 : 0 ≤ W := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hs : 3 < q - (2 * m + 1) := by linarith
  have hs' : 3 < p - (m + 1) := by linarith
  let F := fun v : Vec3 =>
    t ^ 2 * ((W + K) * pbWeight (q - (2 * m + 1)) v)
  let G := fun v : Vec3 =>
    2 * t * (μ * pbWeight (p - (m + 1)) v)
  have hFi : Integrable F :=
    ((pb_weight_int hs).const_mul (W + K)).const_mul (t ^ 2)
  have hGi : Integrable G :=
    ((pb_weight_int hs').const_mul μ).const_mul (2 * t)
  have hFn : ∀ v, 0 ≤ F v := by
    intro v
    dsimp [F]
    have := pb_weight_pos (q - (2 * m + 1)) v
    positivity
  have hGn : ∀ v, 0 ≤ G v := by
    intro v
    dsimp [G]
    have := pb_weight_pos (p - (m + 1)) v
    positivity
  have hbound :
      ∀ᵐ v ∂volume, t * (ang v ^ (m + 1) * |g v - locMax g v|) ≤
        pbZ g v + F v + G v := by
    filter_upwards [he, pb_ae_bound h₁ hμ, pb_ae_bound h₂ hW0] with v hv hv₁ hv₂
    have hm := hM v
    have h1 := pb_dist_point (m := m) v hm.1.le (h₁.nonneg v)
      (h₂.nonneg v) hv ht
    have h2 := pb_sum_bound (2 * m + 1) v hv₂ hm.2.1
    have h3 := pb_weight_bound (m + 1) v hv₁
    exact h1.trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (sq_nonneg t)))
      (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have h := pb_integral_bound ((hi.add hFi).add hGi)
    (fun v => add_nonneg (add_nonneg (pb_Z_nonneg g v) (hFn v)) (hGn v))
    hbound
  change (∫ v, t * (ang v ^ (m + 1) * |g v - locMax g v|)) ≤
    ∫ v, pbZ g v + F v + G v at h
  have hiF : Integrable (fun v => pbZ g v + F v) := hi.add hFi
  rw [integral_const_mul, integral_add hiF hGi,
    integral_add hi hFi] at h
  have hF : (∫ v, F v) = t ^ 2 * ((W + K) * pbJ (q - (2 * m + 1))) := by
    unfold F pbJ
    rw [integral_const_mul, integral_const_mul]
  have hG : (∫ v, G v) = 2 * t * (μ * pbJ (p - (m + 1))) := by
    unfold G pbJ
    rw [integral_const_mul, integral_const_mul]
  rw [hF, hG] at h
  exact h

private lemma pb_mu_power {μ W b : ℝ} (hμ : 0 ≤ μ) (hμW : μ ≤ W)
    (hW : 1 ≤ W) (hb : 0 < b) (hb1 : b ≤ 1) :
    μ ≤ W * μ ^ b := by
  by_cases hz : μ = 0
  · simp [hz, Real.zero_rpow hb.ne']
  have hp : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hz)
  by_cases h : μ ≤ 1
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hp h hb1
    rw [Real.rpow_one] at h1
    exact h1.trans (le_mul_of_one_le_left (by positivity) hW)
  · exact hμW.trans (le_mul_of_one_le_right (by linarith)
      (Real.one_le_rpow (le_of_not_ge h) hb.le))

private lemma pb_opt_dist {X D A B C : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t → t * X ≤ C * D + t ^ 2 * A + 2 * t * B) :
    X ≤ (C + A) * D ^ (1 / 2 : ℝ) + 2 * B := by
  rw [← Real.sqrt_eq_rpow]
  apply pb_extend (a := D)
    (f := fun d => (C + A) * Real.sqrt d + 2 * B)
    (by fun_prop)
  intro d hd
  have hd0 : 0 < d := hD.trans_lt hd
  have hs := Real.sqrt_pos.mpr hd0
  have h1 := h (Real.sqrt d) hs.le
  have h2 := mul_le_mul_of_nonneg_left hd.le hC
  apply (mul_le_mul_iff_right₀ hs).mp
  have he := Real.sq_sqrt hd0.le
  have he' : C * (Real.sqrt d) ^ 2 = C * d := by rw [he]
  nlinarith

/-- **Lemma 3.4, (i).** -/
theorem dist_le_entProd (H : CitedInputs) {p q W ρ₀ m : ℝ} (hp : 6 < p) (hq : p ≤ q) (hW : 1 ≤ W) (hρ : 0 < ρ₀)
    (hm : 0 ≤ m) (hm1 : m < p - 4) (hm2 : 2 * m + 4 < q) :
    ∃ C ≥ (1 : ℝ), ∀ (μ : ℝ) (g g₁ g₂ : Vec3 → ℝ), 0 ≤ μ → μ ≤ W → VelAdm p W g → ρ₀ ≤ dens g →
      VelAdm p μ g₁ → VelAdm q W g₂ → (g =ᵐ[volume] fun v => g₁ v + g₂ v) → entProd g ≠ ⊤ →
        wInt (m + 1) (fun v => g v - locMax g v) ≤
          C * ((entProd g).toReal ^ (1 / 2 : ℝ) + μ ^ (1 - (m + 4) / q)) := by
  obtain ⟨C, hC, hhell⟩ := pb_hellinger H hp hW hρ
  obtain ⟨K, hK, hmax⟩ := pb_local_max hp hq hW hρ
  let A := (W + K) * pbJ (q - (2 * m + 1))
  let J := pbJ (p - (m + 1))
  let b := 1 - (m + 4) / q
  have hq0 : 0 < q := by linarith
  have hb : 0 < b := by
    dsimp [b]
    exact sub_pos.mpr ((div_lt_one hq0).mpr (by linarith))
  have hb1 : b ≤ 1 := by
    dsimp [b]
    exact sub_le_self _ (by positivity)
  have hJ : 0 ≤ J := pb_J_nonneg _
  have hA : 0 ≤ A := mul_nonneg (by linarith) (pb_J_nonneg _)
  have hC0 : 0 ≤ C := by linarith
  have hW0 : 0 ≤ W := by linarith
  let C' := C + A + 2 * W * J
  have hC' : 1 ≤ C' := by
    dsimp [C']
    linarith [show 0 ≤ 2 * W * J by positivity]
  refine ⟨C', hC', ?_⟩
  intro μ g g₁ g₂ hμ hμW hg hd h₁ h₂ he hf
  obtain ⟨hi, hz⟩ := hhell g hg hd hf
  have hopt := pb_opt_dist (X := wInt (m + 1) (fun v => g v - locMax g v))
    (D := (entProd g).toReal) (A := A) (B := μ * J)
    ENNReal.toReal_nonneg hC0 (by
      intro t ht
      have h := pb_dist_integral hm1 hm2 hW hK hμ h₁ h₂ he
        (hmax g hg hd) hi ht
      exact h.trans (add_le_add (add_le_add hz le_rfl) le_rfl))
  have hμb := pb_mu_power hμ hμW hW hb hb1
  have h1 : C + A ≤ C' := by
    dsimp [C']
    linarith [show 0 ≤ 2 * W * J by positivity]
  have h2 : 2 * W * J ≤ C' := by
    dsimp [C']
    linarith
  calc
    _ ≤ (C + A) * (entProd g).toReal ^ (1 / 2 : ℝ) + 2 * (μ * J) := hopt
    _ ≤ C' * (entProd g).toReal ^ (1 / 2 : ℝ) + C' * μ ^ b := by
      apply add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
      calc
        2 * (μ * J) ≤ 2 * ((W * μ ^ b) * J) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμb hJ)
            (by norm_num)
        _ = (2 * W * J) * μ ^ b := by ring
        _ ≤ C' * μ ^ b := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [← mul_add]

private lemma pb_rel_near {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : Real.sqrt a ≤ 2 * Real.sqrt b) :
    relDensity a b ≤ 9 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp only [relDensity, zero_div, zero_mul, sub_zero, zero_add,
      Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hb.le]
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h1 := mul_le_mul_of_nonneg_left hlog ha.le
  have h2 : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 9 * b := by
    have h3 : Real.sqrt a + Real.sqrt b ≤ 3 * Real.sqrt b := by linarith
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b) h3 2
    nlinarith [Real.sq_sqrt hb.le]
  have h3 : (a - b) ^ 2 ≤ 9 * b * (Real.sqrt a - Real.sqrt b) ^ 2 := by
    have he : a - b =
        (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) :=
      (pb_sqrt_product ha.le hb.le).symm
    rw [he, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  calc
    relDensity a b ≤ a * (a / b - 1) - a + b := by
      unfold relDensity
      linarith
    _ = (a - b) ^ 2 / b := by
      field_simp
      ring
    _ ≤ 9 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
      apply (div_le_iff₀ hb).mpr
      linarith

private lemma pb_rel_point {a b W K x : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (haW : a ≤ W)
    (hW : 1 ≤ W) (hK : 1 ≤ K) (hx : 1 ≤ x)
    (hlog : -Real.log b ≤ K * x ^ 2) :
    relDensity a b ≤ (9 + 4 * (W + K)) * x ^ 2 *
      (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hW0 : 0 ≤ W := by linarith
  have hK0 : 0 ≤ K := by linarith
  by_cases h : Real.sqrt a ≤ 2 * Real.sqrt b
  · apply (pb_rel_near ha hb h).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact le_trans (by linarith : 9 ≤ 9 + 4 * (W + K))
      (le_mul_of_one_le_right (by positivity) hx2)
  · have hlt : 2 * Real.sqrt b < Real.sqrt a := lt_of_not_ge h
    have ha0 : 0 < a := by
      by_contra hna
      have hae : a = 0 := le_antisymm (le_of_not_gt hna) ha
      rw [hae, Real.sqrt_zero] at hlt
      linarith [Real.sqrt_nonneg b]
    have hba : b ≤ a := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le,
        Real.sqrt_nonneg b, Real.sqrt_nonneg a]
    have hgap : a ≤ 4 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
      have h1 : Real.sqrt a ≤ 2 * (Real.sqrt a - Real.sqrt b) := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg a) h1 2
      nlinarith [Real.sq_sqrt ha]
    have hl : Real.log (a / b) ≤ (W + K) * x ^ 2 := by
      rw [Real.log_div ha0.ne' hb.ne']
      have h1 := Real.log_le_sub_one_of_pos ha0
      have h2 := mul_le_mul_of_nonneg_left hx2 hW0
      linarith
    calc
      relDensity a b ≤ a * Real.log (a / b) := by
        unfold relDensity
        linarith
      _ ≤ a * ((W + K) * x ^ 2) := mul_le_mul_of_nonneg_left hl ha
      _ ≤ (4 * (Real.sqrt a - Real.sqrt b) ^ 2) * ((W + K) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hgap (by positivity)
      _ ≤ (9 + 4 * (W + K)) * x ^ 2 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg x)
          (sq_nonneg (Real.sqrt a - Real.sqrt b))]

private noncomputable def pbTail (s L : ℝ) (v : Vec3) : ℝ :=
  if L ≤ ang v then pbWeight s v else 0

private lemma pb_tail_nonneg (s L : ℝ) (v : Vec3) :
    0 ≤ pbTail s L v := by
  unfold pbTail
  split
  · exact (pb_weight_pos _ _).le
  · exact le_rfl

private lemma pb_tail_int {s : ℝ} (hs : 3 < s) (L : ℝ) :
    Integrable (pbTail s L) := by
  have hm : MeasurableSet {v : Vec3 | L ≤ ang v} := by
    apply measurableSet_le measurable_const
    unfold ang angR
    fun_prop
  have he : pbTail s L =
      Set.indicator {v : Vec3 | L ≤ ang v} (pbWeight s) := by
    funext v
    by_cases hv : L ≤ ang v <;> simp [pbTail, Set.indicator, hv]
  rw [he]
  exact (pb_weight_int hs).indicator hm

private lemma pb_tail_scale {s L : ℝ} (hs : 3 < s) (hL : 0 < L)
    (v : Vec3) :
    pbTail s L (L • v) ≤
      (L ^ (-s) * 2 ^ s) * pbWeight s v := by
  have hs0 : 0 < s := by linarith
  have hx := pb_ang_pos v
  have hw := pb_weight_pos s v
  unfold pbTail
  split
  next hv =>
    have h1 : L * ‖v‖ ≤ ang (L • v) := by
      have h := pb_norm_le (L • v)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hL] at h
    have h2 : L / 2 * ang v ≤ ang (L • v) := by
      have h3 := mul_le_mul_of_nonneg_left (pb_ang_le v) hL.le
      linarith
    have h3 := Real.rpow_le_rpow_of_nonpos
      (show 0 < L / 2 * ang v by positivity) h2
      (show -s ≤ 0 by linarith)
    unfold pbWeight
    rw [Real.mul_rpow (by positivity) hx.le,
      Real.div_rpow hL.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h3
    exact h3
  next =>
    positivity

private lemma pb_tail_estimate {s L : ℝ} (hs : 3 < s) (hL : 0 < L) :
    (∫ v, pbTail s L v) ≤ L ^ (3 - s) * (2 ^ s * pbJ s) := by
  have h := pb_dilate (pbTail s L) 0 hL
    (by positivity : 0 ≤ L ^ (-s) * 2 ^ s) hs
    (by
      intro v
      rw [add_zero]
      exact pb_tail_scale hs hL v)
  calc
    _ ≤ L ^ 3 * (L ^ (-s) * 2 ^ s * pbJ s) := h
    _ = L ^ (3 - s) * (2 ^ s * pbJ s) := by
      rw [sub_eq_add_neg, Real.rpow_add hL,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring

private lemma pb_entropy_point {p q W K μ L a b c d : ℝ}
    (v : Vec3) (hW : 1 ≤ W) (hK : 1 ≤ K) (hμ : 0 ≤ μ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : a = c + d) (haW : a ≤ W)
    (hcμ : ang v ^ p * c ≤ μ)
    (hdW : ang v ^ q * d ≤ W)
    (hbK : ang v ^ q * b ≤ K)
    (hlog : -Real.log b ≤ K * ang v ^ 2) :
    ang v * relDensity a b ≤
      (9 + 4 * (W + K)) *
        (L ^ 2 * (ang v * (Real.sqrt a - Real.sqrt b) ^ 2) +
          μ * pbWeight (p - 3) v +
          (W + K) * pbTail (q - 3) L v) := by
  have hx := pb_ang_pos v
  have hW0 : 0 ≤ W := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hE : 0 ≤ 9 + 4 * (W + K) := by positivity
  have hrel := pb_rel_point ha hb haW hW hK (pb_ang_one v) hlog
  have h1 := mul_le_mul_of_nonneg_left hrel hx.le
  have h2 :
      ang v ^ 3 * (Real.sqrt a - Real.sqrt b) ^ 2 ≤
        L ^ 2 * (ang v * (Real.sqrt a - Real.sqrt b) ^ 2) +
          μ * pbWeight (p - 3) v +
          (W + K) * pbTail (q - 3) L v := by
    by_cases h : L ≤ ang v
    · have h3 := pb_weight_bound 3 v hcμ
      have h4 := pb_sum_bound 3 v hdW hbK
      have hpow : ang v ^ (3 : ℝ) = ang v ^ 3 := by
        exact_mod_cast Real.rpow_natCast (ang v) 3
      rw [hpow] at h3 h4
      have h5 := mul_le_mul_of_nonneg_left (pb_sqrt_sq ha hb.le)
        (pow_nonneg hx.le 3)
      have h6 : 0 ≤ L ^ 2 * (ang v * (Real.sqrt a - Real.sqrt b) ^ 2) :=
        by positivity
      rw [pbTail, if_pos h]
      have h7 : ang v ^ 3 * a = ang v ^ 3 * (c + d) := by rw [he]
      linarith
    · have hL : ang v ≤ L := (lt_of_not_ge h).le
      have h3 := pow_le_pow_left₀ hx.le hL 2
      have h4 := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ ang v * (Real.sqrt a - Real.sqrt b) ^ 2 by positivity)
      have h5 := mul_nonneg hμ (pb_weight_pos (p - 3) v).le
      have h6 := mul_nonneg (add_nonneg hW0 hK0) (pb_tail_nonneg (q - 3) L v)
      linarith
  calc
    _ ≤ ang v * ((9 + 4 * (W + K)) * ang v ^ 2 *
        (Real.sqrt a - Real.sqrt b) ^ 2) := h1
    _ = (9 + 4 * (W + K)) * (ang v ^ 3 *
        (Real.sqrt a - Real.sqrt b) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE

private lemma pb_entropy_integral {p q W K μ L : ℝ}
    {g g₁ g₂ : Vec3 → ℝ}
    (hp : 6 < p) (hq : p ≤ q) (hW : 1 ≤ W) (hK : 1 ≤ K)
    (hμ : 0 ≤ μ) (hL : 0 < L)
    (hg : VelAdm p W g) (h₁ : VelAdm p μ g₁) (h₂ : VelAdm q W g₂)
    (he : g =ᵐ[volume] fun v => g₁ v + g₂ v)
    (hM : ∀ v, 0 < locMax g v ∧ ang v ^ q * locMax g v ≤ K ∧
      -Real.log (locMax g v) ≤ K * ang v ^ 2)
    (hi : Integrable (pbZ g)) :
    Integrable (fun v => ang v * relDensity (g v) (locMax g v)) ∧
    (∫ v, ang v * relDensity (g v) (locMax g v)) ≤
      (9 + 4 * (W + K)) *
        (L ^ 2 * (∫ v, pbZ g v) + μ * pbJ (p - 3) +
          (W + K) * (L ^ (6 - q) * (2 ^ (q - 3) * pbJ (q - 3)))) := by
  have hW0 : 0 ≤ W := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hs : 3 < p - 3 := by linarith
  have hs' : 3 < q - 3 := by linarith
  let E := 9 + 4 * (W + K)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hFi := hi.const_mul (L ^ 2)
  have hGi := (pb_weight_int hs).const_mul μ
  have hTi := (pb_tail_int hs' L).const_mul (W + K)
  have hdom :
      ∀ᵐ v ∂volume, ang v * relDensity (g v) (locMax g v) ≤
        E * (L ^ 2 * pbZ g v + μ * pbWeight (p - 3) v +
          (W + K) * pbTail (q - 3) L v) := by
    filter_upwards [he, pb_ae_plain (by linarith) hW0 hg,
      pb_ae_bound h₁ hμ, pb_ae_bound h₂ hW0] with v hv hvW hv₁ hv₂
    exact pb_entropy_point v hW hK hμ (hg.nonneg v) (hM v).1
      (h₁.nonneg v) (h₂.nonneg v) hv hvW hv₁ hv₂ (hM v).2.1 (hM v).2.2
  have hmeas : Measurable (fun v => ang v * relDensity (g v) (locMax g v)) := by
    have hgm := hg.meas
    unfold ang angR relDensity locMax maxwellian
    fun_prop
  have hn : ∀ v, 0 ≤ ang v * relDensity (g v) (locMax g v) := by
    intro v
    exact mul_nonneg (pb_ang_pos v).le
      (relEntropy_integrand_nonneg (hg.nonneg v) (hM v).1)
  obtain ⟨hint, hb⟩ := pb_cmp hmeas hn
    (((hFi.add hGi).add hTi).const_mul E) hdom
  refine ⟨hint, ?_⟩
  change (∫ v, ang v * relDensity (g v) (locMax g v)) ≤
    ∫ v, E * (L ^ 2 * pbZ g v + μ * pbWeight (p - 3) v +
      (W + K) * pbTail (q - 3) L v) at hb
  have hFG : Integrable (fun v =>
      L ^ 2 * pbZ g v + μ * pbWeight (p - 3) v) := hFi.add hGi
  rw [integral_const_mul, integral_add hFG hTi,
    integral_add hFi hGi, integral_const_mul, integral_const_mul,
    integral_const_mul] at hb
  have ht := pb_tail_estimate hs' hL
  rw [show 3 - (q - 3) = 6 - q by ring] at ht
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (add_nonneg hW0 hK0))) hE)

private lemma pb_opt_radius {q d : ℝ} (hq : 6 < q) (hd : 0 < d) :
    ∃ L : ℝ, 0 < L ∧
      L ^ 2 * d = d ^ (1 - 2 / (q - 4)) ∧
      L ^ (6 - q) = d ^ (1 - 2 / (q - 4)) := by
  let r := -(1 / (q - 4))
  have hq4 : 0 < q - 4 := by linarith
  have he1 : r * 2 + 1 = 1 - 2 / (q - 4) := by
    dsimp [r]
    ring
  have he2 : r * (6 - q) = 1 - 2 / (q - 4) := by
    dsimp [r]
    field_simp
    ring
  refine ⟨d ^ r, Real.rpow_pos_of_pos hd _, ?_, ?_⟩
  · rw [← Real.rpow_two, ← Real.rpow_mul hd.le, ← he1,
      Real.rpow_add hd, Real.rpow_one]
  · rw [← Real.rpow_mul hd.le, he2]

private lemma pb_opt_entropy {q X D C A B E μ : ℝ}
    (hq : 6 < q) (hD : 0 ≤ D) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h : ∀ L : ℝ, 0 < L →
      X ≤ E * (L ^ 2 * (C * D) + μ * B + A * L ^ (6 - q))) :
    X ≤ E * ((C + A) * D ^ (1 - 2 / (q - 4)) + μ * B) := by
  have hq4 : 0 < q - 4 := by linarith
  have he : 0 < 1 - 2 / (q - 4) :=
    sub_pos.mpr ((div_lt_one hq4).mpr (by linarith))
  have hc : ContinuousAt (fun d : ℝ => d ^ (1 - 2 / (q - 4))) D := by
    exact continuousAt_id.rpow_const (Or.inr he.le)
  apply pb_extend (a := D)
    (f := fun d => E * ((C + A) * d ^ (1 - 2 / (q - 4)) + μ * B))
    (continuousAt_const.mul ((continuousAt_const.mul hc).add continuousAt_const))
  intro d hd
  obtain ⟨L, hL, hLd, hLq⟩ := pb_opt_radius hq (hD.trans_lt hd)
  have h1 := mul_le_mul_of_nonneg_left hd.le hC
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
  calc
    X ≤ E * (L ^ 2 * (C * D) + μ * B + A * L ^ (6 - q)) := h L hL
    _ ≤ E * (L ^ 2 * (C * d) + μ * B + A * L ^ (6 - q)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 le_rfl) le_rfl) hE
    _ = E * ((C + A) * d ^ (1 - 2 / (q - 4)) + μ * B) := by
      rw [show L ^ 2 * (C * d) = C * (L ^ 2 * d) by ring, hLd, hLq]
      ring

/-- **Lemma 3.4, (ii).** -/
theorem relEnt_le_entProd (H : CitedInputs) {p q W ρ₀ : ℝ} (hp : 6 < p) (hq : p ≤ q) (hW : 1 ≤ W) (hρ : 0 < ρ₀) :
    ∃ C ≥ (1 : ℝ), ∀ (μ : ℝ) (g g₁ g₂ : Vec3 → ℝ), 0 ≤ μ → μ ≤ W → VelAdm p W g → ρ₀ ≤ dens g →
      VelAdm p μ g₁ → VelAdm q W g₂ → (g =ᵐ[volume] fun v => g₁ v + g₂ v) → entProd g ≠ ⊤ →
        Integrable (fun v => ang v * relDensity (g v) (locMax g v)) ∧
        (∫ v, ang v * relDensity (g v) (locMax g v)) ≤
          C * ((entProd g).toReal ^ (1 - 2 / (q - 4)) + (entProd g).toReal + μ) := by
  obtain ⟨C, hC, hhell⟩ := pb_hellinger H hp hW hρ
  obtain ⟨K, hK, hmax⟩ := pb_local_max hp hq hW hρ
  let E := 9 + 4 * (W + K)
  let A := (W + K) * (2 ^ (q - 3) * pbJ (q - 3))
  let B := pbJ (p - 3)
  let C' := 1 + E * (C + A) + E * B
  have hW0 : 0 ≤ W := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA : 0 ≤ A := by
    have := pb_J_nonneg (q - 3)
    dsimp [A]
    positivity
  have hB : 0 ≤ B := pb_J_nonneg _
  have hC' : 1 ≤ C' := by
    dsimp [C']
    linarith [mul_nonneg hE (add_nonneg hC0 hA), mul_nonneg hE hB]
  have hC'0 : 0 ≤ C' := by linarith
  refine ⟨C', hC', ?_⟩
  intro μ g g₁ g₂ hμ _hμW hg hd h₁ h₂ he hf
  obtain ⟨hi, hz⟩ := hhell g hg hd hf
  have hbound := fun (L : ℝ) (hL : 0 < L) =>
    pb_entropy_integral hp hq hW hK hμ hL hg h₁ h₂ he (hmax g hg hd) hi
  refine ⟨(hbound 1 zero_lt_one).1, ?_⟩
  have hopt := pb_opt_entropy
    (X := ∫ v, ang v * relDensity (g v) (locMax g v))
    (D := (entProd g).toReal) (C := C) (A := A) (B := B) (E := E) (μ := μ)
    (by linarith : 6 < q) ENNReal.toReal_nonneg hC0 hE (by
      intro L hL
      have hb := (hbound L hL).2
      have h1 := mul_le_mul_of_nonneg_left hz (sq_nonneg L)
      apply hb.trans
      apply mul_le_mul_of_nonneg_left _ hE
      apply add_le_add (add_le_add h1 le_rfl)
      dsimp [A]
      exact le_of_eq (by ring))
  have h1 : E * (C + A) ≤ C' := by
    dsimp [C']
    linarith [mul_nonneg hE hB]
  have h2 : E * B ≤ C' := by
    dsimp [C']
    linarith [mul_nonneg hE (add_nonneg hC0 hA)]
  let D := (entProd g).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  let α := 1 - 2 / (q - 4)
  calc
    _ ≤ E * ((C + A) * D ^ α + μ * B) := hopt
    _ = E * (C + A) * D ^ α + E * B * μ := by ring
    _ ≤ C' * D ^ α + C' * μ :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_le_mul_of_nonneg_right h2 hμ)
    _ ≤ C' * (D ^ α + D + μ) := by
      rw [mul_add, mul_add]
      linarith [mul_nonneg hC'0 hD]

end GasFollowsEuler

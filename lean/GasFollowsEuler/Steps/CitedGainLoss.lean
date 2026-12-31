-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Proofs.PartA_H_K

public import BoltzmannRelaxation.Witness

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Rays and pairs of orthogonal directions -/

/-- `∫₀^∞ s G(v + s e) ds`. -/
private noncomputable def glRay (v : Vec3) (G : Vec3 → ℝ≥0∞) (e : Vec3) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * G (v + s • e)

/-- `∫₀^∞ s³ G(v + s e) ds`. -/
private noncomputable def glRay3 (v : Vec3) (G : Vec3 → ℝ≥0∞) (e : Vec3) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 3) * G (v + s • e)

/-- `∫_{𝕊²} ∫_{𝕊² ∩ ω^⊥} A(ω) B(e) de dω`. -/
private noncomputable def glPair (A B : Vec3 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), A ω.1 * B (orthoDir ω θ)) ∂sphereArea

private lemma gl_meas_ang : Measurable ang := by unfold ang angR; fun_prop

private lemma gl_ray_meas (v : Vec3) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) : Measurable (glRay v G) := by
  have hm : Measurable (fun z : Vec3 × ℝ => ENNReal.ofReal z.2 * G (v + z.2 • z.1)) := by
    fun_prop
  exact hm.lintegral_prod_right'

private lemma gl_ray3_meas (v : Vec3) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) : Measurable (glRay3 v G) := by
  have hm : Measurable (fun z : Vec3 × ℝ => ENNReal.ofReal (z.2 ^ 3) * G (v + z.2 • z.1)) := by
    fun_prop
  exact hm.lintegral_prod_right'

private lemma gl_ortho_meas (ω : Sphere2) : Measurable (fun θ : ℝ => orthoDir ω θ) := by
  unfold orthoDir; fun_prop

private lemma gl_pair_symm {A B : Vec3 → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) :
    glPair A B = glPair B A := by
  unfold glPair
  have hm : Measurable (Function.uncurry (fun a b : Vec3 => A a * B b)) :=
    (hA.comp measurable_fst).mul (hB.comp measurable_snd)
  rw [sphere_ortho_swap (fun a b => A a * B b) hm]
  refine lintegral_congr fun ω => lintegral_congr fun θ => mul_comm _ _

private lemma gl_carleman (hC : ZhuCarlemanZ5) {F : Vec3 → ℝ} (hF : Measurable F) (hn : ∀ w, 0 ≤ F w) (v : Vec3) :
    QplusENN F F v = ENNReal.ofReal (1 / Real.pi) *
      glPair (glRay v (fun w => ENNReal.ofReal (F w))) (glRay v (fun w => ENNReal.ofReal (F w))) := by
  rw [hC F F hF hF hn hn v]
  unfold glPair
  congr 1
  refine lintegral_congr fun ω => lintegral_congr fun θ => ?_
  have hm : ∀ e : Vec3, Measurable (fun s : ℝ => ENNReal.ofReal s * ENNReal.ofReal (F (v + s • e))) := by
    intro e; fun_prop
  unfold glRay
  rw [← lintegral_mul_const _ (hm ω.1)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 ≤ s := le_of_lt hs
  dsimp only
  rw [← lintegral_const_mul _ (hm _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : 0 ≤ r := le_of_lt hr
  rw [ENNReal.ofReal_mul (mul_nonneg hs' (hn _)), ENNReal.ofReal_mul hs', ENNReal.ofReal_mul hr']

private lemma gl_ray_congr_ae (v : Vec3) {G G' : Vec3 → ℝ≥0∞} (hG : Measurable G) (hG' : Measurable G')
    (h : ∀ᵐ w : Vec3 ∂volume, G w = G' w) :
    ∀ᵐ ω : Sphere2 ∂sphereArea, glRay v G ω.1 = glRay v G' ω.1 := by
  let Z : Set Vec3 := {w | G w ≠ G' w}
  have hZ : MeasurableSet Z := (measurableSet_eq_fun hG hG').compl
  let D : Vec3 → ℝ≥0∞ := Z.indicator (fun _ => 1)
  have hD : Measurable D := measurable_const.indicator hZ
  have hzero : (∫⁻ ω : Sphere2, glRay v D ω.1 ∂sphereArea) = 0 := by
    refine (lintegral_div_norm_eq_sphere_radial v D hD).symm.trans ?_
    calc (∫⁻ w : Vec3, D w / ENNReal.ofReal ‖v - w‖) = ∫⁻ _w : Vec3, (0 : ℝ≥0∞) := by
          refine lintegral_congr_ae ?_
          filter_upwards [h] with w hw
          have : w ∉ Z := fun hz => hz hw
          simp [D, this]
      _ = 0 := by simp
  have hae := (lintegral_eq_zero_iff ((gl_ray_meas v hD).comp measurable_subtypeVal)).mp hzero
  filter_upwards [hae] with ω hω
  have hω' : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * D (v + s • ω.1)) = 0 := hω
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal s * D (v + s • ω.1)) := by fun_prop
  have h2 := (lintegral_eq_zero_iff hm).mp hω'
  unfold glRay
  refine lintegral_congr_ae ?_
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with s hs hs0
  have hs0' : 0 < s := hs0
  have hDz : D (v + s • ω.1) = 0 := by
    rcases mul_eq_zero.mp hs with h3 | h3
    · exact absurd (ENNReal.ofReal_eq_zero.mp h3) (not_le.mpr hs0')
    · exact h3
  have hnot : v + s • ω.1 ∉ Z := by
    intro hz
    simp [D, hz] at hDz
  have heq : G (v + s • ω.1) = G' (v + s • ω.1) := not_not.mp hnot
  rw [heq]

private lemma gl_pair_congr_left {A A' B : Vec3 → ℝ≥0∞}
    (h : ∀ᵐ ω : Sphere2 ∂sphereArea, A ω.1 = A' ω.1) : glPair A B = glPair A' B := by
  unfold glPair
  refine lintegral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

private lemma gl_carleman_ae (hC : ZhuCarlemanZ5) {F U : Vec3 → ℝ} (hF : Measurable F) (hU : Measurable U)
    (hn : ∀ w, 0 ≤ F w) (hnU : ∀ w, 0 ≤ U w) (h : ∀ᵐ w : Vec3 ∂volume, F w = U w) (v : Vec3) :
    QplusENN F F v = QplusENN U U v := by
  rw [gl_carleman hC hF hn, gl_carleman hC hU hnU]
  congr 1
  have hmF := gl_ray_meas v hF.ennreal_ofReal
  have hmU := gl_ray_meas v hU.ennreal_ofReal
  have hae := gl_ray_congr_ae v hF.ennreal_ofReal hU.ennreal_ofReal
    (by filter_upwards [h] with w hw; rw [hw])
  rw [gl_pair_congr_left hae, gl_pair_symm hmU hmF, gl_pair_congr_left hae]

private lemma gl_ray3_int (v : Vec3) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω : Sphere2, glRay3 v G ω.1 ∂sphereArea) = ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * G w := by
  have hH : Measurable (fun w : Vec3 => ENNReal.ofReal (‖v - w‖ ^ 2) * G w) := by fun_prop
  have h := lintegral_div_norm_eq_sphere_radial v _ hH
  have hl : (∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ ^ 2) * G w / ENNReal.ofReal ‖v - w‖) =
      ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * G w := by
    refine lintegral_congr fun w => ?_
    rcases eq_or_lt_of_le (norm_nonneg (v - w)) with h0 | h0
    · rw [← h0]; simp
    · rw [sq, ENNReal.ofReal_mul h0.le, mul_assoc, mul_comm, mul_div_assoc,
        ENNReal.div_self (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top, mul_one]
  rw [← hl, h]
  refine lintegral_congr fun ω => ?_
  unfold glRay3
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 ≤ s := le_of_lt hs
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  have hnorm : ‖v - (v + s • ω.1)‖ = s := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hω, mul_one, Real.norm_of_nonneg hs']
  rw [hnorm, ← mul_assoc, ← ENNReal.ofReal_mul hs']
  congr 2; ring

private lemma gl_ray3_w (v : Vec3) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω : Sphere2, ENNReal.ofReal |ω.1 0| * glRay3 v G ω.1 ∂sphereArea) =
      ∫⁻ w : Vec3, ENNReal.ofReal |w 0 - v 0| * G w := by
  have hH : Measurable (fun w : Vec3 => ENNReal.ofReal (‖v - w‖ * |w 0 - v 0|) * G w) := by fun_prop
  have h := lintegral_div_norm_eq_sphere_radial v _ hH
  have hl : (∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * |w 0 - v 0|) * G w / ENNReal.ofReal ‖v - w‖) =
      ∫⁻ w : Vec3, ENNReal.ofReal |w 0 - v 0| * G w := by
    refine lintegral_congr fun w => ?_
    rcases eq_or_lt_of_le (norm_nonneg (v - w)) with h0 | h0
    · have hvw : v = w := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      subst hvw; simp
    · rw [ENNReal.ofReal_mul h0.le, mul_assoc, mul_comm, mul_div_assoc,
        ENNReal.div_self (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top, mul_one]
  rw [← hl, h]
  refine lintegral_congr fun ω => ?_
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ 3) * G (v + s • ω.1)) := by fun_prop
  unfold glRay3
  rw [← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 ≤ s := le_of_lt hs
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  have hnorm : ‖v - (v + s • ω.1)‖ = s := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, hω, mul_one, Real.norm_of_nonneg hs']
  have hcoord : |(v + s • ω.1) 0 - v 0| = s * |ω.1 0| := by
    simp [abs_mul, abs_of_nonneg hs']
  dsimp only
  rw [hnorm, hcoord, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hs']
  congr 2; ring

/-! ### The arcs `|e₁| ≤ |ω₁|` -/

private lemma gl_cos_set {φ c : ℝ} (h1 : -Real.pi < φ) (h2 : φ ≤ Real.pi) :
    volume {θ : ℝ | θ ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ |Real.cos (θ - φ)| ≤ c} ≤ ENNReal.ofReal (6 * (Real.pi * c)) := by
  have hpi := Real.pi_pos
  have hsub : {θ : ℝ | θ ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ |Real.cos (θ - φ)| ≤ c} ⊆
      ⋃ k ∈ Finset.Icc (-2 : ℤ) 3, Metric.closedBall (φ + Real.pi / 2 + k * Real.pi) (Real.pi / 2 * c) := by
    rintro θ ⟨⟨h3, h4⟩, h5⟩
    set q : ℝ := (θ - φ - Real.pi / 2) / Real.pi
    set k : ℤ := round q
    have hk : |q - k| ≤ 1 / 2 := abs_sub_round q
    have hq : q * Real.pi = θ - φ - Real.pi / 2 := by simp only [q]; field_simp
    set y : ℝ := θ - φ - Real.pi / 2 - k * Real.pi
    have hy : y = (q - k) * Real.pi := by simp only [y]; rw [sub_mul, hq]
    have hyabs : |y| ≤ Real.pi / 2 := by
      rw [hy, abs_mul, abs_of_pos hpi]; nlinarith
    have hcos : |Real.cos (θ - φ)| = |Real.sin y| := by
      have : θ - φ = (y + k * Real.pi) + Real.pi / 2 := by simp only [y]; ring
      rw [this, Real.cos_add_pi_div_two, abs_neg, Real.sin_add_int_mul_pi, abs_mul]
      simp
    have hsin := Real.mul_abs_le_abs_sin hyabs
    rw [← hcos] at hsin
    have hyc : |y| ≤ Real.pi / 2 * c := by
      have h6 : 2 / Real.pi * |y| ≤ c := hsin.trans h5
      have h7 : |y| = Real.pi / 2 * (2 / Real.pi * |y|) := by field_simp
      rw [h7]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
    have hq1 : -(3 / 2) < q := by
      by_contra hcon; push Not at hcon; nlinarith
    have hq2 : q < 5 / 2 := by
      by_contra hcon; push Not at hcon; nlinarith
    have hk' := abs_le.mp hk
    have hk1 : (-3 : ℝ) < k := by linarith [hk'.2]
    have hk2 : (k : ℝ) < 4 := by linarith [hk'.1]
    have hk1' : (-3 : ℤ) < k := by exact_mod_cast hk1
    have hk2' : k < (4 : ℤ) := by exact_mod_cast hk2
    simp only [mem_iUnion]
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have : θ - (φ + Real.pi / 2 + k * Real.pi) = y := by simp only [y]; ring
    rw [this]; exact hyc
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_closedBall, Finset.sum_const, Int.card_Icc]
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
  refine le_of_eq ?_
  congr 1
  · norm_num
  · congr 1; ring

private lemma gl_arc (ω : Sphere2) :
    volume {θ : ℝ | θ ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ |orthoDir ω θ 0| ≤ |ω.1 0|} ≤
      ENNReal.ofReal (12 * Real.pi) * ENNReal.ofReal |ω.1 0| := by
  have hpi := Real.pi_pos
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  rw [← ENNReal.ofReal_mul (by positivity)]
  set x : ℝ := ω.1 0 with hxdef
  set a : ℝ := orthoE1 ω.1 0 with hadef
  set b : ℝ := orthoE2 ω.1 0 with hbdef
  have hsum : a ^ 2 + b ^ 2 + x ^ 2 = 1 := by
    have h1 := norm_sq_vec3 ω.1
    have h2 := norm_sq_vec3 (orthoE1 ω.1)
    have h3 := orthoE1_inner_eq_zero hω
    rw [inner_vec3] at h3
    rw [hω] at h1
    rw [orthoE1_norm hω] at h2
    have hb : b = ω.1 1 * orthoE1 ω.1 2 - ω.1 2 * orthoE1 ω.1 1 := cross3_apply_0 _ _
    rw [hb, hadef, hxdef]
    generalize ω.1 0 = x0 at *
    generalize ω.1 1 = x1 at *
    generalize ω.1 2 = x2 at *
    generalize orthoE1 ω.1 0 = y0 at *
    generalize orthoE1 ω.1 1 = y1 at *
    generalize orthoE1 ω.1 2 = y2 at *
    have e1 : x1 ^ 2 + x2 ^ 2 = 1 - x0 ^ 2 := by linarith
    have e2 : y1 ^ 2 + y2 ^ 2 = 1 - y0 ^ 2 := by linarith
    have e3 : x1 * y1 + x2 * y2 = -(x0 * y0) := by linarith
    have e4 : (x1 * y2 - x2 * y1) ^ 2 = (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) - (x1 * y1 + x2 * y2) ^ 2 := by ring
    rw [e4, e1, e2, e3]; ring
  rcases le_or_gt |x| (1 / 2) with hx | hx
  · set z : ℂ := ⟨a, b⟩ with hzdef
    set φ : ℝ := Complex.arg z
    have hzsq : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [hzdef]; ring
    have hz : 1 / 2 ≤ ‖z‖ := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      nlinarith [norm_nonneg z]
    have ha : ‖z‖ * Real.cos φ = a := Complex.norm_mul_cos_arg z
    have hb : ‖z‖ * Real.sin φ = b := Complex.norm_mul_sin_arg z
    have hsub : {θ : ℝ | θ ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ |orthoDir ω θ 0| ≤ |x|} ⊆
        {θ : ℝ | θ ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ |Real.cos (θ - φ)| ≤ 2 * |x|} := by
      rintro θ ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have he : orthoDir ω θ 0 = ‖z‖ * Real.cos (θ - φ) := by
        have : orthoDir ω θ 0 = Real.cos θ * a + Real.sin θ * b := by simp [orthoDir, a, b]
        rw [this, Real.cos_sub, ← ha, ← hb]; ring
      rw [he, abs_mul, abs_of_nonneg (norm_nonneg z)] at h2
      nlinarith [abs_nonneg (Real.cos (θ - φ))]
    refine (measure_mono hsub).trans ((gl_cos_set (Complex.neg_pi_lt_arg z)
      (Complex.arg_le_pi z)).trans (le_of_eq ?_))
    congr 1; ring
  · have hsub : {θ : ℝ | θ ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧ |orthoDir ω θ 0| ≤ |x|} ⊆ Ioc (0 : ℝ) (2 * Real.pi) :=
      fun θ h => h.1
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ioc]
    apply ENNReal.ofReal_le_ofReal
    nlinarith

/-! ### Bounds on one ray -/

private lemma gl_ray_sq (v e : Vec3) {G : Vec3 → ℝ≥0∞} (hG : Measurable G) {S : ℝ≥0∞} (hS : ∀ w, G w ≤ S) :
    glRay v G e * glRay v G e ≤ 2 * S * glRay3 v G e := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal s * G (v + s • e)
  have hf : Measurable f := by
    change Measurable (fun s : ℝ => ENNReal.ofReal s * G (v + s • e))
    fun_prop
  let K : ℝ → ℝ → ℝ≥0∞ := fun s t => if t ≤ s then f s * f t else 0
  have hK : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((hf.comp measurable_fst).mul (hf.comp measurable_snd)) measurable_const
  have hK' : Measurable (Function.uncurry fun s t => K t s) := hK.comp measurable_swap
  have hin : ∀ᵐ s ∂μ, (∫⁻ t, K s t ∂μ) ≤ S * (ENNReal.ofReal (s ^ 3) * G (v + s • e)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 ≤ s := le_of_lt hs
    have hle : ∀ t, K s t ≤ (Iic s).indicator (fun _ => f s * (ENNReal.ofReal s * S)) t := by
      intro t
      by_cases hts : t ≤ s
      · rw [indicator_of_mem (show t ∈ Iic s from hts)]
        simp only [K, ite_eq_left hts]
        exact mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hts) (hS _)) _
      · simp only [K, ite_eq_right hts]; exact bot_le
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_indicator_const measurableSet_Iic]
    have hμ : μ (Iic s) = ENNReal.ofReal s := by
      simp only [μ]
      rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
    rw [hμ, show s ^ 3 = s * s * s by ring, ENNReal.ofReal_mul (mul_nonneg hs' hs'), ENNReal.ofReal_mul hs']
    refine le_of_eq ?_
    simp only [f]; ring
  have hsq : glRay v G e * glRay v G e = ∫⁻ s, ∫⁻ t, f s * f t ∂μ ∂μ := by
    change (∫⁻ s, f s ∂μ) * (∫⁻ s, f s ∂μ) = _
    rw [← lintegral_mul_const _ hf]
    refine lintegral_congr fun s => ?_
    rw [lintegral_const_mul _ hf]
  have hm1 : Measurable (fun s => ∫⁻ t, K s t ∂μ) := hK.lintegral_prod_right'
  rw [hsq]
  calc (∫⁻ s, ∫⁻ t, f s * f t ∂μ ∂μ) ≤ ∫⁻ s, ∫⁻ t, (K s t + K t s) ∂μ ∂μ := by
        refine lintegral_mono fun s => lintegral_mono fun t => ?_
        dsimp only [K]
        rcases le_total t s with h | h
        · rw [ite_eq_left h]; exact le_self_add
        · rw [ite_eq_left h, mul_comm]; exact le_add_self
    _ = (∫⁻ s, ∫⁻ t, K s t ∂μ ∂μ) + ∫⁻ s, ∫⁻ t, K t s ∂μ ∂μ := by
        rw [← lintegral_add_left hm1]
        refine lintegral_congr fun s => ?_
        have hm2 : Measurable (fun t => K s t) := hK.comp measurable_prodMk_left
        rw [lintegral_add_left hm2]
    _ = 2 * ∫⁻ s, ∫⁻ t, K s t ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hK'.aemeasurable, two_mul]
    _ ≤ 2 * ∫⁻ s, S * (ENNReal.ofReal (s ^ 3) * G (v + s • e)) ∂μ :=
        mul_le_mul_right (lintegral_mono_ae hin) _
    _ = 2 * S * glRay3 v G e := by
        have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ 3) * G (v + s • e)) := by fun_prop
        rw [lintegral_const_mul _ hm, mul_assoc]
        rfl

private lemma gl_radial {p V : ℝ} (hp : 6 < p) (hV : 0 < V) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * (V ^ 2 + r ^ 2) ^ (-p / 2))) = ENNReal.ofReal (V ^ (2 - p) / (p - 2)) := by
  let g : ℝ → ℝ := fun r => (V ^ 2 + r ^ 2) ^ (1 - p / 2) / (2 - p)
  have hbase : ∀ r : ℝ, 0 < V ^ 2 + r ^ 2 := fun r => by positivity
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (r * (V ^ 2 + r ^ 2) ^ (-p / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => V ^ 2 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (V ^ 2)
    have h2 := (h1.rpow_const (p := 1 - p / 2) (Or.inl (hbase r).ne')).div_const (2 - p)
    refine h2.congr_deriv ?_
    have h3 : 1 - p / 2 - 1 = -p / 2 := by ring
    rw [h3]
    have h4 : (2 - p) ≠ 0 := by linarith
    field_simp
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r * (V ^ 2 + r ^ 2) ^ (-p / 2) := fun r hr =>
    mul_nonneg (le_of_lt hr) (Real.rpow_nonneg (hbase r).le _)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => V ^ 2 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 := (tendsto_rpow_neg_atTop (y := p / 2 - 1) (by linarith)).comp h1
    have h3 := h2.div_const (2 - p)
    rw [zero_div] at h3
    refine h3.congr fun r => ?_
    simp only [g, Function.comp_apply]
    congr 2; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hpos r hr), hval]
  congr 1
  simp only [g]
  have h5 : (V ^ 2 + (0 : ℝ) ^ 2) ^ (1 - p / 2) = V ^ (2 - p) := by
    rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast, ← Real.rpow_mul hV.le]
    congr 1; push_cast; ring
  rw [h5, zero_sub, ← div_neg]
  congr 1; ring

private lemma gl_ang_le (v u : Vec3) {s : ℝ} (hs : 0 ≤ s) (h : ‖v‖ ≤ ‖u‖ + s) : ang v ≤ ang u + s := by
  have h1 := ang_sq v
  have h2 := ang_sq u
  have h3 := norm_le_ang u
  have h4 := ang_pos u
  have h5 := ang_pos v
  have h6 : ‖v‖ ^ 2 ≤ (‖u‖ + s) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) h 2
  have h7 : ang v ^ 2 ≤ (ang u + s) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h3 hs]
  exact (sq_le_sq₀ h5.le (by linarith)).mp h7

private lemma gl_ang_ray {η : ℝ} (hη0 : 0 < η) (v e : Vec3) (he : ‖e‖ = 1)
    (hve : |inner ℝ v e| ≤ η * ang v) {r : ℝ} (hr : 0 ≤ r) :
    (1 - η) * (ang v ^ 2 + r ^ 2) ≤ ang (v + r • e) ^ 2 := by
  have h1 : ‖v + r • e‖ ^ 2 = ‖v‖ ^ 2 + 2 * (r * inner ℝ v e) + r ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  have h2 := (abs_le.mp hve).1
  have h3 := mul_le_mul_of_nonneg_left h2 hr
  have h4 : 0 ≤ η * (ang v - r) ^ 2 := by positivity
  rw [ang_sq (v + r • e), h1]
  have h5 := ang_sq v
  nlinarith

private lemma gl_low {p η N : ℝ} (hp : 6 < p) (hη0 : 0 < η) (hη1 : η < 1 / 2) (hN : 0 ≤ N) {G : Vec3 → ℝ≥0∞}
    (hG : ∀ w, G w ≤ ENNReal.ofReal (N * ang w ^ (-p))) (v : Vec3) (ω : Sphere2) (θ : ℝ) {s : ℝ} (hs : 0 < s)
    (hlow : ang (v + s • ω.1) < η * ang v) :
    glRay v G (orthoDir ω θ) ≤
      ENNReal.ofReal (1 / ((p - 2) * (1 - η) ^ (p / 2 + 2)) * N * ang v ^ (-p) * s ^ 2) := by
  set e : Vec3 := orthoDir ω θ with hedef
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  have he : ‖e‖ = 1 := orthoDir_norm ω θ
  have hV : 0 < ang v := ang_pos v
  have hη : 0 < 1 - η := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hsω : ‖s • ω.1‖ = s := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hs.le]
  have hs1 : (1 - η) * ang v ≤ s := by
    have h1 : ‖v‖ ≤ ‖v + s • ω.1‖ + s := by
      have h2 := norm_sub_le (v + s • ω.1) (s • ω.1)
      rwa [add_sub_cancel_right, hsω] at h2
    have h3 := gl_ang_le v (v + s • ω.1) hs.le h1
    linarith
  have hve : |inner ℝ v e| ≤ η * ang v := by
    have h1 : inner ℝ v e = inner ℝ (v + s • ω.1) e := by
      rw [inner_add_left, inner_smul_left, real_inner_comm, real_inner_comm e ω.1, hedef, orthoDir_inner_eq_zero]
      simp
    rw [h1]
    have h2 := abs_real_inner_le_norm (v + s • ω.1) e
    rw [he, mul_one] at h2
    exact (h2.trans (norm_le_ang _)).trans hlow.le
  have hpt : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * G (v + r • e) ≤
      ENNReal.ofReal (N * (1 - η) ^ (-p / 2)) * ENNReal.ofReal (r * (ang v ^ 2 + r ^ 2) ^ (-p / 2)) := by
    intro r hr
    have hr' : 0 < r := hr
    have hb : 0 < ang v ^ 2 + r ^ 2 := by positivity
    have h1 := gl_ang_ray hη0 v e he hve hr'.le
    have h2 : ang (v + r • e) ^ (-p) ≤ (1 - η) ^ (-p / 2) * (ang v ^ 2 + r ^ 2) ^ (-p / 2) := by
      have h3 : ang (v + r • e) ^ (-p) = (ang (v + r • e) ^ 2) ^ (-p / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (ang_pos _).le]
        congr 1; push_cast; ring
      rw [h3, ← Real.mul_rpow hη.le hb.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hη hb) h1 (by linarith)
    refine (mul_le_mul_right (hG _) _).trans ?_
    rw [← ENNReal.ofReal_mul hr'.le, ← ENNReal.ofReal_mul (mul_nonneg hN (Real.rpow_nonneg hη.le _))]
    apply ENNReal.ofReal_le_ofReal
    calc r * (N * ang (v + r • e) ^ (-p)) ≤
          r * (N * ((1 - η) ^ (-p / 2) * (ang v ^ 2 + r ^ 2) ^ (-p / 2))) := by gcongr
      _ = _ := by ring
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r * (ang v ^ 2 + r ^ 2) ^ (-p / 2))) := by fun_prop
  unfold glRay
  refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
  rw [lintegral_const_mul _ hm, gl_radial hp hV, ← ENNReal.ofReal_mul (mul_nonneg hN (Real.rpow_nonneg hη.le _))]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ang v ^ (2 - p) = ang v ^ 2 * ang v ^ (-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hV, Real.rpow_two]
  have h2 : (1 - η) ^ (p / 2 + 2) = (1 - η) ^ (p / 2) * (1 - η) ^ 2 := by
    rw [Real.rpow_add hη, Real.rpow_two]
  have h3 : (1 - η) ^ (-p / 2) = ((1 - η) ^ (p / 2))⁻¹ := by
    rw [← Real.rpow_neg hη.le]; congr 1; ring
  have h4 : ((1 - η) * ang v) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (mul_nonneg hη.le hV.le) hs1 2
  have h5 : 0 < (1 - η) ^ (p / 2) := Real.rpow_pos_of_pos hη _
  have h6 : 0 ≤ ang v ^ (-p) := Real.rpow_nonneg hV.le _
  rw [h1, h2, h3]
  generalize (1 - η) ^ (p / 2) = X at h5 ⊢
  generalize ang v ^ (-p) = Y at h6 ⊢
  calc N * X⁻¹ * (ang v ^ 2 * Y / (p - 2)) =
        N * X⁻¹ * Y / ((p - 2) * (1 - η) ^ 2) * ((1 - η) * ang v) ^ 2 := by field_simp
    _ ≤ N * X⁻¹ * Y / ((p - 2) * (1 - η) ^ 2) * s ^ 2 := by gcongr
    _ = _ := by field_simp

/-! ### The two parts of the gain term -/

private lemma gl_pair_low {p η N : ℝ} (hp : 6 < p) (hη0 : 0 < η) (hη1 : η < 1 / 2) (hN : 0 ≤ N) {G : Vec3 → ℝ≥0∞}
    (hGm : Measurable G) (hG : ∀ w, G w ≤ ENNReal.ofReal (N * ang w ^ (-p))) (v : Vec3) :
    glPair (glRay v ({w | ang w < η * ang v}.indicator G)) (glRay v G) ≤
      ENNReal.ofReal (1 / ((p - 2) * (1 - η) ^ (p / 2 + 2)) * N * ang v ^ (-p)) * ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * {w | ang w < η * ang v}.indicator G w := by
  have hset : MeasurableSet {w : Vec3 | ang w < η * ang v} := measurableSet_lt gl_meas_ang measurable_const
  set gL : Vec3 → ℝ≥0∞ := {w | ang w < η * ang v}.indicator G with hgL
  have hgLm : Measurable gL := hGm.indicator hset
  set c : ℝ := 1 / ((p - 2) * (1 - η) ^ (p / 2 + 2)) * N * ang v ^ (-p) with hc
  have hc0 : 0 ≤ c := by
    have h1 : 0 < 1 - η := by linarith
    have h2 : 0 < p - 2 := by linarith
    have h3 := ang_pos v
    positivity
  have hpt : ∀ (ω : Sphere2) (θ : ℝ), glRay v gL ω.1 * glRay v G (orthoDir ω θ) ≤
      ENNReal.ofReal c * glRay3 v gL ω.1 := by
    intro ω θ
    have hm1 : Measurable (fun s : ℝ => ENNReal.ofReal s * gL (v + s • ω.1)) := by fun_prop
    have hm3 : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ 3) * gL (v + s • ω.1)) := by fun_prop
    change (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * gL (v + s • ω.1)) * _ ≤
      _ * (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 3) * gL (v + s • ω.1))
    rw [← lintegral_mul_const _ hm1, ← lintegral_const_mul _ hm3]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    by_cases hmem : v + s • ω.1 ∈ {w : Vec3 | ang w < η * ang v}
    · refine (mul_le_mul_right (gl_low hp hη0 hη1 hN hG v ω θ hs' hmem) _).trans (le_of_eq ?_)
      rw [← hc, ENNReal.ofReal_mul hc0, show s ^ 3 = s * s ^ 2 by ring, ENNReal.ofReal_mul hs'.le]
      ring
    · have h0 : gL (v + s • ω.1) = 0 := by rw [hgL]; exact indicator_of_notMem hmem G
      rw [h0]; simp
  have hm : Measurable (fun ω : Sphere2 => glRay3 v gL ω.1) := (gl_ray3_meas v hgLm).comp measurable_subtypeVal
  calc glPair (glRay v gL) (glRay v G) ≤
        ∫⁻ ω : Sphere2, (∫⁻ _θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal c * glRay3 v gL ω.1) ∂sphereArea :=
        lintegral_mono fun ω => lintegral_mono fun θ => hpt ω θ
    _ = ∫⁻ ω : Sphere2, (ENNReal.ofReal c * ENNReal.ofReal (2 * Real.pi)) * glRay3 v gL ω.1 ∂sphereArea := by
        refine lintegral_congr fun ω => ?_
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]; ring
    _ = _ := by rw [lintegral_const_mul _ hm, gl_ray3_int v hgLm]

private lemma gl_young {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ 4 * α * β) (x y : ℝ≥0∞) :
    x * y ≤ ENNReal.ofReal α * (x * x) + ENNReal.ofReal β * (y * y) := by
  have hα' : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hβ' : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
  by_cases hx : x = ⊤
  · subst hx; simp [ENNReal.mul_top hα']
  by_cases hy : y = ⊤
  · subst hy; simp [ENNReal.mul_top hβ']
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ ENNReal.ofReal a = x := ⟨x.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ ENNReal.ofReal b = y := ⟨y.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy⟩
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hα.le,
    ← ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 0 ≤ α * (α * (a * a) + β * (b * b) - a * b) := by
    nlinarith [sq_nonneg (α * a - b / 2), mul_nonneg (sub_nonneg.mpr hαβ) (mul_self_nonneg b)]
  have h2 := nonneg_of_mul_nonneg_right h1 hα
  linarith

/-- `Φ(x, y) = α h(x)² + β h(y)²` for `|y₁| ≤ |x₁|`, zero otherwise. -/
private noncomputable def glPhi (α β : ℝ) (h : Vec3 → ℝ≥0∞) (x y : Vec3) : ℝ≥0∞ :=
  if |y 0| ≤ |x 0| then ENNReal.ofReal α * (h x * h x) + ENNReal.ofReal β * (h y * h y) else 0

private lemma gl_coord_meas : Measurable (fun x : Vec3 => |x 0|) := by fun_prop

private lemma gl_phi_meas (α β : ℝ) {h : Vec3 → ℝ≥0∞} (hh : Measurable h) :
    Measurable (Function.uncurry (glPhi α β h)) :=
  Measurable.ite (measurableSet_le (gl_coord_meas.comp measurable_snd) (gl_coord_meas.comp measurable_fst))
    ((measurable_const.mul ((hh.comp measurable_fst).mul (hh.comp measurable_fst))).add
      (measurable_const.mul ((hh.comp measurable_snd).mul (hh.comp measurable_snd)))) measurable_const

private lemma gl_phi_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ 4 * α * β) (h : Vec3 → ℝ≥0∞) (x y : Vec3) :
    h x * h y ≤ glPhi α β h x y + glPhi α β h y x := by
  unfold glPhi
  rcases le_total |y 0| |x 0| with h1 | h1
  · rw [ite_eq_left h1]
    exact (gl_young hα hβ hαβ _ _).trans le_self_add
  · rw [ite_eq_left h1, mul_comm]
    exact (gl_young hα hβ hαβ _ _).trans le_add_self

private lemma gl_phi_sum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ 4 * α * β) {h : Vec3 → ℝ≥0∞}
    (hh : Measurable h) :
    glPair h h ≤ 2 * ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), glPhi α β h ω.1 (orthoDir ω θ)) ∂sphereArea := by
  have hΦ := gl_phi_meas α β hh
  have hodir : Measurable (fun q : Sphere2 × ℝ => ((q.1.1, orthoDir q.1 q.2) : Vec3 × Vec3)) :=
    (measurable_subtypeVal.comp measurable_fst).prodMk measurable_orthoDir
  have hΦ1 : Measurable (fun q : Sphere2 × ℝ => glPhi α β h q.1.1 (orthoDir q.1 q.2)) := hΦ.comp hodir
  have hm8 : Measurable (fun ω : Sphere2 =>
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), glPhi α β h ω.1 (orthoDir ω θ)) := hΦ1.lintegral_prod_right'
  have hswap := sphere_ortho_swap (glPhi α β h) hΦ
  have h1 : glPair h h ≤ ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      (glPhi α β h ω.1 (orthoDir ω θ) + glPhi α β h (orthoDir ω θ) ω.1)) ∂sphereArea :=
    lintegral_mono fun ω => lintegral_mono fun θ => gl_phi_le hα hβ hαβ h _ _
  have h2 : (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      (glPhi α β h ω.1 (orthoDir ω θ) + glPhi α β h (orthoDir ω θ) ω.1)) ∂sphereArea) =
      (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), glPhi α β h ω.1 (orthoDir ω θ)) ∂sphereArea) +
        ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), glPhi α β h (orthoDir ω θ) ω.1) ∂sphereArea := by
    rw [← lintegral_add_left hm8]
    refine lintegral_congr fun ω => ?_
    have hc : Measurable (fun θ : ℝ => ((ω.1, orthoDir ω θ) : Vec3 × Vec3)) :=
      measurable_const.prodMk (gl_ortho_meas ω)
    have hm5 : Measurable (fun θ : ℝ => glPhi α β h ω.1 (orthoDir ω θ)) := hΦ.comp hc
    rw [lintegral_add_left hm5]
  rw [h2, ← hswap, ← two_mul] at h1
  exact h1

private lemma gl_phi_inner (α β : ℝ) {h R : Vec3 → ℝ≥0∞} {c : ℝ≥0∞} (hh : Measurable h)
    (hsq : ∀ x, h x * h x ≤ c * R x) (ω : Sphere2) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), glPhi α β h ω.1 (orthoDir ω θ)) ≤
      ENNReal.ofReal α * c * ENNReal.ofReal (12 * Real.pi) * (ENNReal.ofReal |ω.1 0| * R ω.1) +
      ENNReal.ofReal β * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), h (orthoDir ω θ) * h (orthoDir ω θ) := by
  let T : Set ℝ := {θ : ℝ | |orthoDir ω θ 0| ≤ |ω.1 0|}
  have hTm : MeasurableSet T := measurableSet_le (gl_coord_meas.comp (gl_ortho_meas ω)) measurable_const
  have hle : ∀ θ : ℝ, glPhi α β h ω.1 (orthoDir ω θ) ≤
      T.indicator (fun _ => ENNReal.ofReal α * (h ω.1 * h ω.1)) θ +
      ENNReal.ofReal β * (h (orthoDir ω θ) * h (orthoDir ω θ)) := by
    intro θ
    unfold glPhi
    by_cases hθ : |orthoDir ω θ 0| ≤ |ω.1 0|
    · rw [indicator_of_mem (show θ ∈ T from hθ), ite_eq_left hθ]
    · rw [ite_eq_right hθ]; exact bot_le
  have hm4 : Measurable (fun θ : ℝ => h (orthoDir ω θ) * h (orthoDir ω θ)) :=
    (hh.comp (gl_ortho_meas ω)).mul (hh.comp (gl_ortho_meas ω))
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hTm), lintegral_indicator_const hTm,
    lintegral_const_mul _ hm4, Measure.restrict_apply hTm]
  refine add_le_add ?_ le_rfl
  have hvol : volume (T ∩ Ioc (0 : ℝ) (2 * Real.pi)) ≤
      ENNReal.ofReal (12 * Real.pi) * ENNReal.ofReal |ω.1 0| := by
    refine le_trans (measure_mono ?_) (gl_arc ω)
    rintro θ ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  refine (mul_le_mul' (mul_le_mul_right (hsq ω.1) _) hvol).trans (le_of_eq ?_)
  ring

private lemma gl_sq_int {h R : Vec3 → ℝ≥0∞} {c : ℝ≥0∞} (hh : Measurable h) (hR : Measurable R)
    (hsq : ∀ x, h x * h x ≤ c * R x) :
    (∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), h (orthoDir ω θ) * h (orthoDir ω θ)) ∂sphereArea) ≤
      c * ENNReal.ofReal (2 * Real.pi) * ∫⁻ ω : Sphere2, R ω.1 ∂sphereArea := by
  have hm : Measurable (Function.uncurry (fun _ y : Vec3 => h y * h y)) :=
    (hh.comp measurable_snd).mul (hh.comp measurable_snd)
  have hs := sphere_ortho_swap (fun _ y => h y * h y) hm
  have hm3 : Measurable (fun ω : Sphere2 => R ω.1) := hR.comp measurable_subtypeVal
  rw [hs, ← lintegral_const_mul _ hm3]
  refine lintegral_mono fun ω => ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  refine (mul_le_mul_left (hsq ω.1) _).trans (le_of_eq ?_)
  ring

private lemma gl_pair_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ 4 * α * β) {h R : Vec3 → ℝ≥0∞} {c : ℝ≥0∞}
    (hh : Measurable h) (hR : Measurable R) (hsq : ∀ x, h x * h x ≤ c * R x) :
    glPair h h ≤
      2 * (ENNReal.ofReal α * c * ENNReal.ofReal (12 * Real.pi) *
          (∫⁻ ω : Sphere2, ENNReal.ofReal |ω.1 0| * R ω.1 ∂sphereArea) +
        ENNReal.ofReal β * c * ENNReal.ofReal (2 * Real.pi) * ∫⁻ ω : Sphere2, R ω.1 ∂sphereArea) := by
  refine (gl_phi_sum hα hβ hαβ hh).trans (mul_le_mul_right ?_ _)
  refine (lintegral_mono (gl_phi_inner α β hh hsq)).trans ?_
  have hm1 : Measurable (fun ω : Sphere2 => ENNReal.ofReal |ω.1 0| * R ω.1) :=
    ((gl_coord_meas.comp measurable_subtypeVal).ennreal_ofReal).mul (hR.comp measurable_subtypeVal)
  have hm0 : Measurable (fun q : Sphere2 × ℝ => h (orthoDir q.1 q.2) * h (orthoDir q.1 q.2)) :=
    (hh.comp measurable_orthoDir).mul (hh.comp measurable_orthoDir)
  have hm2 : Measurable (fun ω : Sphere2 =>
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), h (orthoDir ω θ) * h (orthoDir ω θ)) := hm0.lintegral_prod_right'
  rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
  refine add_le_add le_rfl ((mul_le_mul_right (gl_sq_int hh hR hsq) _).trans (le_of_eq ?_))
  ring

private lemma gl_pair_high {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ 4 * α * β) {G : Vec3 → ℝ≥0∞}
    (hGm : Measurable G) {S : ℝ≥0∞} (hS : ∀ w, G w ≤ S) (v : Vec3) :
    glPair (glRay v G) (glRay v G) ≤
      2 * (ENNReal.ofReal α * (2 * S) * ENNReal.ofReal (12 * Real.pi) *
          (∫⁻ w : Vec3, ENNReal.ofReal |w 0 - v 0| * G w) +
        ENNReal.ofReal β * (2 * S) * ENNReal.ofReal (2 * Real.pi) * ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * G w) := by
  rw [← gl_ray3_w v hGm, ← gl_ray3_int v hGm]
  exact gl_pair_sq hα hβ hαβ (gl_ray_meas v hGm) (gl_ray3_meas v hGm) (fun x => gl_ray_sq v x hGm hS)

private lemma gl_pair_split {A L H : Vec3 → ℝ≥0∞} (hL : Measurable L) (hH : Measurable H)
    (hA : ∀ e, A e = L e + H e) : glPair A A ≤ 2 * glPair L A + glPair H H := by
  have hAm : Measurable A := by
    have : A = fun e => L e + H e := funext hA
    rw [this]; exact hL.add hH
  have hm : ∀ {X Y : Vec3 → ℝ≥0∞}, Measurable X → Measurable Y →
      Measurable (fun q : Sphere2 × ℝ => X q.1.1 * Y (orthoDir q.1 q.2)) := fun hX hY =>
    (hX.comp (measurable_subtypeVal.comp measurable_fst)).mul (hY.comp measurable_orthoDir)
  have h1 : glPair A A = glPair L A + (glPair H L + glPair H H) := by
    unfold glPair
    rw [← lintegral_add_left (hm hH hL).lintegral_prod_right', ← lintegral_add_left (hm hL hAm).lintegral_prod_right']
    refine lintegral_congr fun ω => ?_
    have hm6 : Measurable (fun θ : ℝ => H ω.1 * L (orthoDir ω θ)) := (hm hH hL).comp measurable_prodMk_left
    have hm7 : Measurable (fun θ : ℝ => L ω.1 * A (orthoDir ω θ)) := (hm hL hAm).comp measurable_prodMk_left
    dsimp only
    rw [← lintegral_add_left hm6, ← lintegral_add_left hm7]
    refine lintegral_congr fun θ => ?_
    rw [hA ω.1, add_mul, hA (orthoDir ω θ)]; ring
  have h2 : glPair H L ≤ glPair L A := by
    rw [gl_pair_symm hH hL]
    refine lintegral_mono fun ω => lintegral_mono fun θ => mul_le_mul_right ?_ _
    rw [hA]; exact le_add_self
  rw [h1, two_mul, add_assoc]
  gcongr

/-! ### The bound for functions with a bound everywhere -/

private lemma gl_ray_add (v : Vec3) {G₁ G₂ G : Vec3 → ℝ≥0∞} (h1 : Measurable G₁) (h : ∀ w, G w = G₁ w + G₂ w)
    (e : Vec3) : glRay v G e = glRay v G₁ e + glRay v G₂ e := by
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal s * G₁ (v + s • e)) := by fun_prop
  unfold glRay
  rw [← lintegral_add_left hm]
  refine lintegral_congr fun s => ?_
  rw [h, mul_add]

private lemma gl_nu_int {p N : ℝ} (hp : 6 < p) {F : Vec3 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ w, 0 ≤ F w) (hF : ∀ w, F w ≤ N * ang w ^ (-p)) (v : Vec3) :
    Integrable (fun w : Vec3 => ‖v - w‖ * F w) volume := by
  have hdom : Integrable (fun w : Vec3 => 2 * ang v * N * ang w ^ (-(p - 1))) volume :=
    (integrable_ang_rpow_neg (by linarith)).const_mul _
  have hm : Measurable (fun w : Vec3 => ‖v - w‖ * F w) := by fun_prop
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hF0 w))]
  have h1 : ‖v - w‖ ≤ 2 * ang v * ang w := by
    have h2 := norm_sub_le v w
    have h3 := norm_le_ang v
    have h4 := norm_le_ang w
    nlinarith [one_le_ang v, one_le_ang w]
  have h5 : ang w ^ (-(p - 1)) = ang w * ang w ^ (-p) := by
    rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add (ang_pos w), Real.rpow_one]
  have h6 := ang_pos v
  have h7 := ang_pos w
  calc ‖v - w‖ * F w ≤ (2 * ang v * ang w) * (N * ang w ^ (-p)) :=
        mul_le_mul h1 (hF w) (hF0 w) (by positivity)
    _ = _ := by rw [h5]; ring

private lemma gl_core (hC : ZhuCarlemanZ5) {p η N : ℝ} (hp : 6 < p) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη : 4 * (1 / ((p - 2) * (1 - η) ^ (p / 2 + 2))) ≤ 1 - η) (hN : 0 ≤ N) {F : Vec3 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ w, 0 ≤ F w) (hF : ∀ w, F w ≤ N * ang w ^ (-p)) (v : Vec3) :
    QplusENN F F v ≤ ENNReal.ofReal (ang v ^ (-p) * (N * ((1 - η) * nu F v +
      192 * η ^ (-p) * η ^ (-p) * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w))) := by
  have hpi := Real.pi_pos
  have hV := ang_pos v
  have hη' : 0 < 1 - η := by linarith
  have hp2 : 0 < p - 2 := by linarith
  let G : Vec3 → ℝ≥0∞ := fun w => ENNReal.ofReal (F w)
  have hGm : Measurable G := hFm.ennreal_ofReal
  have hG : ∀ w, G w ≤ ENNReal.ofReal (N * ang w ^ (-p)) := fun w => ENNReal.ofReal_le_ofReal (hF w)
  let sL : Set Vec3 := {w | ang w < η * ang v}
  let sH : Set Vec3 := {w | η * ang v ≤ ang w}
  have hsL : MeasurableSet sL := measurableSet_lt gl_meas_ang measurable_const
  have hsH : MeasurableSet sH := measurableSet_le measurable_const gl_meas_ang
  let gL : Vec3 → ℝ≥0∞ := sL.indicator G
  let gH : Vec3 → ℝ≥0∞ := sH.indicator G
  have hgLm : Measurable gL := hGm.indicator hsL
  have hgHm : Measurable gH := hGm.indicator hsH
  have hsum : ∀ w, G w = gL w + gH w := by
    intro w
    by_cases hw : w ∈ sL
    · have hw' : w ∉ sH := fun hc => absurd (show ang w < η * ang v from hw) (not_lt.mpr hc)
      simp only [gL, gH, indicator_of_mem hw, indicator_of_notMem hw', add_zero]
    · have hw' : w ∈ sH := show η * ang v ≤ ang w from not_lt.mp (fun hc => hw hc)
      simp only [gL, gH, indicator_of_mem hw', indicator_of_notMem hw, zero_add]
  set E : ℝ := η ^ (-p) with hE
  set Y : ℝ := ang v ^ (-p) with hY
  set K : ℝ := 1 / ((p - 2) * (1 - η) ^ (p / 2 + 2)) with hK
  have hE0 : 0 < E := Real.rpow_pos_of_pos hη0 _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hV _
  have hK0 : 0 ≤ K := by positivity
  have hEp : η ^ p * E = 1 := by rw [hE, ← Real.rpow_add hη0]; simp
  have hηp : 0 < η ^ p := Real.rpow_pos_of_pos hη0 _
  have hS : ∀ w, gH w ≤ ENNReal.ofReal (N * E * Y) := by
    intro w
    by_cases hw : w ∈ sH
    · simp only [gH, indicator_of_mem hw]
      refine (hG w).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : ang w ^ (-p) ≤ (η * ang v) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hη0 hV) hw (by linarith)
      rw [Real.mul_rpow hη0.le hV.le] at h1
      calc N * ang w ^ (-p) ≤ N * (E * Y) := mul_le_mul_of_nonneg_left h1 hN
        _ = _ := by ring
    · simp only [gH, indicator_of_notMem hw]; exact bot_le
  -- the integrals are finite
  have hνi := gl_nu_int hp hFm hF0 hF v
  have hν0 : ∀ w, 0 ≤ ‖v - w‖ * F w := fun w => mul_nonneg (norm_nonneg _) (hF0 w)
  have hνeq : (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * G w) = ENNReal.ofReal (nu F v) := by
    unfold nu
    rw [ofReal_integral_eq_lintegral_ofReal hνi (Eventually.of_forall hν0)]
    refine lintegral_congr fun w => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
  have hmL : Measurable (fun w : Vec3 => ENNReal.ofReal ‖v - w‖ * gL w) := by fun_prop
  have hadd : (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * gL w) + (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * gH w) =
      ENNReal.ofReal (nu F v) := by
    rw [← hνeq, ← lintegral_add_left hmL]
    refine lintegral_congr fun w => ?_
    rw [hsum w, mul_add]
  have hLfin : (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * gL w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hadd.le)
  have hHfin : (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * gH w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hadd.le)
  have hcoord : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := by
    intro w
    have h1 := EuclideanSpace.norm_eq (v - w)
    have h2 := norm_sq_vec3 (v - w)
    have h3 : (w 0 - v 0) ^ 2 ≤ ‖v - w‖ ^ 2 := by
      rw [h2]
      have h4 : (v - w) 0 = v 0 - w 0 := by simp
      rw [h4]
      nlinarith [sq_nonneg ((v - w) 1), sq_nonneg ((v - w) 2)]
    exact abs_le_of_sq_le_sq h3 (norm_nonneg _)
  have hIi : Integrable (fun w : Vec3 => |w 0 - v 0| * F w) volume := by
    have hm : Measurable (fun w : Vec3 => |w 0 - v 0| * F w) := by fun_prop
    refine hνi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hF0 w))]
    exact mul_le_mul_of_nonneg_right (hcoord w) (hF0 w)
  set hi : ℝ := ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w with hhi
  have hi0 : 0 ≤ hi := integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF0 w)
  have hIeq : (∫⁻ w : Vec3, ENNReal.ofReal |w 0 - v 0| * gH w) = ENNReal.ofReal hi := by
    rw [hhi, ofReal_integral_eq_lintegral_ofReal hIi.integrableOn
      (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hF0 w)), ← lintegral_indicator hsH]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ sH
    · simp only [gH, indicator_of_mem hw, G]
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
    · simp only [gH, indicator_of_notMem hw, mul_zero]
  obtain ⟨lo, hlo0, hlo⟩ : ∃ a : ℝ, 0 ≤ a ∧ ENNReal.ofReal a = ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * gL w :=
    ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hLfin⟩
  obtain ⟨up, hup0, hup⟩ : ∃ a : ℝ, 0 ≤ a ∧ ENNReal.ofReal a = ∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * gH w :=
    ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hHfin⟩
  have hnu0 : 0 ≤ nu F v := integral_nonneg hν0
  have hnueq : nu F v = lo + up := by
    rw [← hlo, ← hup, ← ENNReal.ofReal_add hlo0 hup0] at hadd
    exact ((ENNReal.ofReal_eq_ofReal_iff (add_nonneg hlo0 hup0) hnu0).mp hadd).symm
  -- the two parts
  have hlow := gl_pair_low hp hη0 hη1 hN hGm hG v
  have hhigh := gl_pair_high (α := 4 * E) (β := η ^ p / 16) (by positivity) (by positivity)
    (le_of_eq (by linear_combination (-1 : ℝ) * hEp)) hgHm hS v
  have hsplit := gl_pair_split (gl_ray_meas v hgLm) (gl_ray_meas v hgHm)
    (gl_ray_add v hgLm hsum)
  rw [gl_carleman hC hFm hF0]
  change ENNReal.ofReal (1 / Real.pi) * glPair (glRay v G) (glRay v G) ≤ _
  refine (mul_le_mul_right (hsplit.trans (add_le_add (mul_le_mul_right hlow _) hhigh)) _).trans ?_
  change ENNReal.ofReal (1 / Real.pi) * (2 * (ENNReal.ofReal (K * N * Y) * ENNReal.ofReal (2 * Real.pi) *
    (∫⁻ w : Vec3, ENNReal.ofReal ‖v - w‖ * gL w)) + _) ≤ _
  rw [← hlo, ← hup, hIeq, hnueq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  have hNY : 0 ≤ N * E * Y := by positivity
  have hKNY : 0 ≤ K * N * Y := by positivity
  rw [← ENNReal.ofReal_mul hKNY, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hre : 1 / Real.pi * (2 * (K * N * Y * (2 * Real.pi) * lo) +
      2 * (4 * E * (2 * (N * E * Y)) * (12 * Real.pi) * hi + η ^ p / 16 * (2 * (N * E * Y)) * (2 * Real.pi) * up)) =
      Y * (N * (4 * K * lo + 1 / 2 * (η ^ p * E) * up + 192 * E * E * hi)) := by
    field_simp; ring
  rw [hre, hEp]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hN) hY0.le
  have h1 : 4 * K * lo ≤ (1 - η) * lo := mul_le_mul_of_nonneg_right hη hlo0
  have h2 : 1 / 2 * 1 * up ≤ (1 - η) * up := mul_le_mul_of_nonneg_right (by linarith) hup0
  linarith

private lemma gl_eta {p : ℝ} (hp : 6 < p) : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
    4 * (1 / ((p - 2) * (1 - η) ^ (p / 2 + 2))) ≤ 1 - η := by
  have hcont : ContinuousAt (fun x : ℝ => (p - 2) * (1 - x) ^ (p / 2 + 2) * (1 - x)) 0 := by
    have h1 : ContinuousAt (fun x : ℝ => 1 - x) 0 := by fun_prop
    exact (continuousAt_const.mul (h1.rpow_const (Or.inl (by norm_num)))).mul h1
  have hval : (4 : ℝ) < (fun x : ℝ => (p - 2) * (1 - x) ^ (p / 2 + 2) * (1 - x)) 0 := by
    simp only [sub_zero, Real.one_rpow, mul_one]; linarith
  have hev := hcont.eventually (lt_mem_nhds hval)
  have hev2 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 / 2 := gt_mem_nhds (by norm_num)
  have hev3 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := eventually_mem_nhdsWithin
  obtain ⟨x, h1, h2, h3⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and ((hev2.filter_mono nhdsWithin_le_nhds).and hev3)).exists
  refine ⟨x, h3, h2, ?_⟩
  have h4 : 0 < 1 - x := by linarith
  have h5 : 0 < (p - 2) * (1 - x) ^ (p / 2 + 2) := mul_pos (by linarith) (Real.rpow_pos_of_pos h4 _)
  rw [mul_one_div, div_le_iff₀ h5]
  have h6 : (4 : ℝ) < (p - 2) * (1 - x) ^ (p / 2 + 2) * (1 - x) := h1
  linarith

private lemma gl_ofReal_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf))
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

private lemma gl_Qplus_le_ENN {g : Vec3 → ℝ} (hg : ∀ w, 0 ≤ g w) (v : Vec3) :
    ENNReal.ofReal (Qplus g g v) ≤ QplusENN g g v := by
  unfold Qplus QplusENN
  apply le_trans (gl_ofReal_integral_le _ ?_)
  · apply lintegral_mono
    intro w
    apply gl_ofReal_integral_le
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hg _) (hg _))
  · intro w
    apply integral_nonneg
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (hg _) (hg _))

/-- **Zhu, Lemma 4.1**, from Carleman's representation. -/
theorem gain_loss (hC : ZhuCarlemanZ5) : ZhuGainLossZ4 := by
  intro p hp
  obtain ⟨η, hη0, hη1, hη⟩ := gl_eta hp
  refine ⟨η, 192 * η ^ (-p) * η ^ (-p), hη0, hη1, by positivity, ?_⟩
  intro F hFm hF0 hfin v
  set N : ℝ := weightedNormVel p F with hNdef
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hae : ∀ᵐ u : Vec3 ∂volume, F u ≤ N * ang u ^ (-p) := by
    filter_upwards [ae_le_essSup (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |F u|)) (μ := volume)]
      with u hu
    rw [abs_of_nonneg (hF0 u)] at hu
    have h1 : ENNReal.ofReal (ang u ^ p * F u) ≤ ENNReal.ofReal N := by
      change ENNReal.ofReal (ang u ^ p * F u) ≤ ENNReal.ofReal (weightedSupENNVel p F).toReal
      rwa [ENNReal.ofReal_toReal hfin.ne]
    have h2 := (ENNReal.ofReal_le_ofReal_iff hN).mp h1
    have h3 : 0 < ang u ^ p := Real.rpow_pos_of_pos (ang_pos u) p
    rw [Real.rpow_neg (ang_pos u).le, ← div_eq_mul_inv, le_div_iff₀ h3]
    linarith
  let U : Vec3 → ℝ := fun w => min (F w) (N * ang w ^ (-p))
  have hUm : Measurable U := hFm.min (measurable_const.mul (gl_meas_ang.pow_const _))
  have hU0 : ∀ w, 0 ≤ U w := fun w =>
    le_min (hF0 w) (mul_nonneg hN (Real.rpow_nonneg (ang_pos w).le _))
  have hUF : ∀ᵐ w : Vec3 ∂volume, F w = U w := by
    filter_upwards [hae] with w hw
    exact (min_eq_left hw).symm
  have hcore := gl_core hC hp hη0 hη1 hη hN hUm hU0 (fun w => min_le_right _ _) v
  have hnu : nu U v = nu F v := by
    unfold nu
    refine integral_congr_ae ?_
    filter_upwards [hUF] with w hw
    rw [hw]
  have hh : (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * U w) =
      ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hUF] with w hw
    rw [hw]
  rw [hnu, hh, ← gl_carleman_ae hC hFm hUm hF0 hU0 hUF v] at hcore
  have hfinal := (gl_Qplus_le_ENN hF0 v).trans hcore
  have hap : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
  have hnu0 : 0 ≤ nu F v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hF0 w)
  have hh0 : 0 ≤ ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w :=
    integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hF0 w)
  have hB : 0 ≤ N * ((1 - η) * nu F v +
      192 * η ^ (-p) * η ^ (-p) * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w) := by
    have h1 : 0 ≤ 1 - η := by linarith
    positivity
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) hB)).mp hfinal
  rw [Real.rpow_neg (ang_pos v).le] at hreal
  calc ang v ^ p * Qplus F F v ≤ ang v ^ p * ((ang v ^ p)⁻¹ * (N * ((1 - η) * nu F v +
      192 * η ^ (-p) * η ^ (-p) * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * F w))) :=
        mul_le_mul_of_nonneg_left hreal hap.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hap.ne', one_mul]

end GasFollowsEuler

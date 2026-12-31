-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBulk

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The level `G(v) = Λ e^{-β |v - u₀|²}`. -/
noncomputable def levelG (Λ β : ℝ) (u₀ v : Vec3) : ℝ := Λ * Real.exp (-(β * ‖v - u₀‖ ^ 2))

/-- The gas `F = (f - G)₊` above a level. -/
noncomputable def above (G f : Vec3 → ℝ) (v : Vec3) : ℝ := max (f v - G v) 0

/-- `∫∫ |v - w| F(v) F(w) dv dw`. -/
noncomputable def selfColl (F : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (F v * F w))

/-- `∫ |v - w| |f' f'_* - f f_*| 𝟏_{f > G} dσ dw dv`, the integrand of the number `K` in the proof. -/
noncomputable def collAbove (G f : Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ v in {v | G v < f v}, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal (‖v - w‖ * |f (vPost v w σ.1) * f (wPost v w σ.1) - f v * f w|) ∂sphereProb

private lemma d_level_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (β : ℝ) (u v : Vec3) :
    0 ≤ levelG Λ β u v :=
  mul_nonneg hΛ (Real.exp_pos _).le

private lemma d_level_meas (Λ β : ℝ) (u : Vec3) :
    Measurable (levelG Λ β u) := by
  unfold levelG
  fun_prop

private lemma d_above_nonneg (G f : Vec3 → ℝ) (v : Vec3) :
    0 ≤ above G f v :=
  le_max_right _ _

private lemma d_above_le {G f : Vec3 → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hG : ∀ v, 0 ≤ G v) (v : Vec3) : above G f v ≤ f v :=
  max_le (sub_le_self _ (hG v)) (hf v)

private lemma d_above_meas {G f : Vec3 → ℝ} (hG : Measurable G)
    (hf : Measurable f) : Measurable (above G f) :=
  (hf.sub hG).max measurable_const

private lemma d_above_add (G f : Vec3 → ℝ) (v : Vec3) :
    f v ≤ above G f v + G v := by
  unfold above
  linarith [le_max_left (f v - G v) 0]

private lemma d_level_half (Λ β : ℝ) (u v : Vec3) :
    levelG (Λ / 2) β u v = levelG Λ β u v / 2 := by
  unfold levelG
  ring

private lemma d_above_half {Λ : ℝ} (hΛ : 0 ≤ Λ) (β : ℝ) (u : Vec3)
    (g : Vec3 → ℝ) (v : Vec3) :
    above (levelG Λ β u) g v ≤ above (levelG (Λ / 2) β u) g v := by
  unfold above
  rw [d_level_half]
  exact max_le_max (by linarith [d_level_nonneg hΛ β u v]) le_rfl

private lemma d_coord_meas : Measurable (fun v : Vec3 => v 0) := by
  have h : Continuous (fun v : Vec3 => inner ℝ (stdBasis 0) v) := by
    fun_prop
  simpa only [inner_stdBasis_left] using h.measurable

private noncomputable def dPair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (k : X → Y → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, k x y ∂ν ∂μ

private lemma dPair_mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {a b : X → Y → ℝ≥0∞}
    (h : ∀ x y, a x y ≤ b x y) :
    dPair μ ν a ≤ dPair μ ν b :=
  lintegral_mono fun x => lintegral_mono (h x)

private lemma dPair_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (a b : X → Y → ℝ≥0∞) (ha : Measurable (Function.uncurry a)) :
    dPair μ ν (fun x y => a x y + b x y) = dPair μ ν a + dPair μ ν b := by
  have hx : ∀ x, Measurable (a x) := by
    intro x
    exact ha.comp (measurable_const.prodMk measurable_id)
  unfold dPair
  simp_rw [fun x => lintegral_add_left (μ := ν) (hx x) (b x)]
  exact lintegral_add_left (Measurable.lintegral_prod_right' ha) _

private lemma dPair_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (a : X → Y → ℝ≥0∞) :
    dPair μ ν (fun x y => c * a x y) = c * dPair μ ν a := by
  unfold dPair
  simp_rw [lintegral_const_mul' _ _ hc]

private lemma dPair_three {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (k a b c : X → Y → ℝ≥0∞)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (h : ∀ x y, k x y ≤ a x y + b x y + c x y) :
    dPair μ ν k ≤ dPair μ ν a + dPair μ ν b + dPair μ ν c := by
  have hab : Measurable (Function.uncurry (fun x y => a x y + b x y)) :=
    ha.add hb
  refine (dPair_mono μ ν h).trans ?_
  rw [dPair_add μ ν (fun x y => a x y + b x y) c hab, dPair_add μ ν a b ha]

private noncomputable def dKer (A B : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal (‖v - w‖ * (A v * B w))

private noncomputable def dDir (A : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal (|v 0 - w 0| * (A v * A w))

private noncomputable def dMoment (A : Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * A v)

private noncomputable def dExtra (A B : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  2 * (dKer A B v w + dKer B A v w)

private lemma dKer_meas {A B : Vec3 → ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (Function.uncurry (dKer A B)) := by
  unfold Function.uncurry dKer
  fun_prop

private lemma dDir_meas {A : Vec3 → ℝ} (hA : Measurable A) :
    Measurable (Function.uncurry (dDir A)) := by
  have h₁ : Measurable (fun p : Vec3 × Vec3 => p.1 0) := d_coord_meas.comp measurable_fst
  have h₂ : Measurable (fun p : Vec3 × Vec3 => p.2 0) := d_coord_meas.comp measurable_snd
  have habs : Measurable (fun x : ℝ => |x|) := by fun_prop
  exact ((habs.comp (h₁.sub h₂)).mul
    ((hA.comp measurable_fst).mul (hA.comp measurable_snd))).ennreal_ofReal

private lemma dExtra_meas {A B : Vec3 → ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (Function.uncurry (dExtra A B)) :=
  measurable_const.mul ((dKer_meas hA hB).add (dKer_meas hB hA))

private lemma dKer_swap {A B : Vec3 → ℝ} (hA : Measurable A) (hB : Measurable B) :
    dPair volume volume (dKer B A) = dPair volume volume (dKer A B) := by
  unfold dPair
  rw [lintegral_lintegral_swap (dKer_meas hB hA).aemeasurable]
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro w
  unfold dKer
  rw [norm_sub_rev, mul_comm (B w)]

private lemma d_gaussian_weight {β : ℝ} (hβ : 0 < β) (u : Vec3) :
    ∃ B ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ w : Vec3,
      ang w * levelG Λ β u w ≤ B * Λ * ang w ^ (-(4 : ℝ)) := by
  let θ : ℝ := 1 / (2 * β)
  let c : ℝ := (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hθ : 0 < θ := by unfold θ; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨K, hK, hbound⟩ :=
    maxwellian_weighted_bound 5 1 θ u (by norm_num) (by norm_num) hθ
  refine ⟨max 1 (K / c), le_max_left _ _, ?_⟩
  intro Λ hΛ w
  have hΛ0 : 0 ≤ Λ := by linarith
  have hw := ang_pos w
  have heq : -‖w - u‖ ^ 2 / (2 * θ) = -(β * ‖w - u‖ ^ 2) := by
    unfold θ
    field_simp
    <;> ring
  have hm : maxwellian 1 u θ w = c * Real.exp (-(β * ‖w - u‖ ^ 2)) := by
    unfold maxwellian c
    rw [one_mul, heq]
  have hk := hbound w
  rw [hm] at hk
  have hk' : ang w ^ (5 : ℝ) * Real.exp (-(β * ‖w - u‖ ^ 2)) ≤
      max 1 (K / c) := by
    refine le_trans ?_ (le_max_right _ _)
    apply (le_div_iff₀ hc).2
    linarith
  have he : ang w ^ (5 : ℝ) * ang w ^ (-(4 : ℝ)) = ang w := by
    rw [← Real.rpow_add hw]
    norm_num
  calc
    ang w * levelG Λ β u w =
        (ang w ^ (5 : ℝ) * Real.exp (-(β * ‖w - u‖ ^ 2))) *
          Λ * ang w ^ (-(4 : ℝ)) := by
            unfold levelG
            conv_lhs => lhs; rw [← he]
            ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk' hΛ0) (Real.rpow_nonneg hw.le _)

private lemma d_gaussian_moment {β : ℝ} (hβ : 0 < β) (u : Vec3) :
    ∃ B ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ),
      (∫⁻ w, ENNReal.ofReal (ang w * levelG Λ β u w)) ≤ ENNReal.ofReal (B * Λ) := by
  obtain ⟨K, hK, hk⟩ := d_gaussian_weight hβ u
  let P := ∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ (-(4 : ℝ)))
  have hp : P < ⊤ := lintegral_ang_rpow_neg_lt_top (by norm_num : (3 : ℝ) < 4)
  refine ⟨max 1 (K * P.toReal), le_max_left _ _, ?_⟩
  intro Λ hΛ
  have hK0 : 0 ≤ K := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  calc
    _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (K * Λ * ang w ^ (-(4 : ℝ))) :=
      lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hk Λ hΛ w)
    _ = ENNReal.ofReal (K * Λ) * P := by
      simp_rw [ENNReal.ofReal_mul (mul_nonneg hK0 hΛ0)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (K * P.toReal * Λ) := by
      rw [show K * P.toReal * Λ = K * Λ * P.toReal by ring,
        ENNReal.ofReal_mul (mul_nonneg hK0 hΛ0), ENNReal.ofReal_toReal hp.ne]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hΛ0)

private lemma d_mixed_bound {A B : Vec3 → ℝ} (hA : ∀ v, 0 ≤ A v)
    (hB : ∀ v, 0 ≤ B v) {L : ℝ}
    (hL : (∫⁻ w, ENNReal.ofReal (ang w * B w)) ≤ ENNReal.ofReal L) :
    dPair volume volume (dKer A B) ≤ ENNReal.ofReal L * dMoment A := by
  unfold dPair dMoment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  have hv : 0 ≤ (1 + ‖v‖) * A v :=
    mul_nonneg (by positivity) (hA v)
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ((1 + ‖v‖) * A v) * ENNReal.ofReal (ang w * B w) := by
      apply lintegral_mono
      intro w
      unfold dKer
      dsimp only
      rw [← ENNReal.ofReal_mul hv]
      apply ENNReal.ofReal_le_ofReal
      have hn : ‖v - w‖ ≤ (1 + ‖v‖) * ang w := by
        have h := mul_le_mul_of_nonneg_left (one_le_ang w) (norm_nonneg v)
        linarith [norm_sub_le v w, norm_le_ang w]
      calc
        _ ≤ ((1 + ‖v‖) * ang w) * (A v * B w) :=
          mul_le_mul_of_nonneg_right hn (mul_nonneg (hA v) (hB w))
        _ = _ := by ring
    _ = ENNReal.ofReal ((1 + ‖v‖) * A v) *
        (∫⁻ w, ENNReal.ofReal (ang w * B w)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      dsimp only
      rw [mul_comm (ENNReal.ofReal L)]
      exact mul_le_mul_right hL _

private lemma d_extra_bound {β : ℝ} (hβ : 0 < β) (u : Vec3) :
    ∃ B ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ A : Vec3 → ℝ, Measurable A →
      (∀ v, 0 ≤ A v) →
      dPair volume volume (dExtra A (levelG Λ β u)) ≤
        ENNReal.ofReal (B * Λ) * dMoment A := by
  obtain ⟨K, hK, hk⟩ := d_gaussian_moment hβ u
  refine ⟨4 * K, by linarith, ?_⟩
  intro Λ hΛ A hA hA0
  let G := levelG Λ β u
  have hG : Measurable G := d_level_meas _ _ _
  have hG0 : ∀ v, 0 ≤ G v := d_level_nonneg (by linarith) β u
  have hb := d_mixed_bound hA0 hG0 (hk Λ hΛ)
  change dPair volume volume (fun v w => 2 * (dKer A G v w + dKer G A v w)) ≤ _
  rw [dPair_mul _ _ 2 (by norm_num), dPair_add _ _ _ _ (dKer_meas hA hG),
    dKer_swap hA hG]
  calc
    _ ≤ 2 * (ENNReal.ofReal (K * Λ) * dMoment A +
        ENNReal.ofReal (K * Λ) * dMoment A) :=
      mul_le_mul_right (add_le_add hb hb) _
    _ = _ := by
      rw [show 4 * K * Λ = 4 * (K * Λ) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
      <;> ring

private noncomputable def dJump (G g : Vec3 → ℝ) (v w y z : Vec3) : ℝ≥0∞ :=
  if G v < g v then ENNReal.ofReal |g y * g z - g v * g w| else 0

private noncomputable def dK (G g : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
    dJump G g v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb

private noncomputable def dD (g : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
    dissipTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) ∂sphereProb

private lemma dK_eq {G g : Vec3 → ℝ} (hG : Measurable G) (hg : Measurable g) :
    dPair volume volume (dK G g) = collAbove G g := by
  unfold dPair collAbove
  rw [← lintegral_indicator (measurableSet_lt hG hg)]
  apply lintegral_congr
  intro v
  by_cases hv : G v < g v
  · rw [Set.indicator_of_mem hv]
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro σ
    simp only [dJump, if_pos hv, ENNReal.ofReal_mul (norm_nonneg _)]
  · rw [Set.indicator_of_notMem hv]
    simp [dK, dJump, hv]

private lemma d_nonneg_product_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  have h := two_mul_sub_sq_le_entropy_prod ha hb
  by_contra! hn
  have hneg := mul_neg_of_pos_of_neg (add_pos ha hb) hn
  nlinarith [sq_nonneg (a - b)]

private lemma d_diss_real {a b η : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 < η) (he' : η ≤ 1) :
    |b - a| ≤ η * a + (2 / η) * ((a - b) * Real.log (a / b)) := by
  let D := (a - b) * Real.log (a / b)
  let d := |b - a|
  have hD : 0 ≤ D := d_nonneg_product_diff ha hb
  have hd : 0 ≤ d := abs_nonneg _
  change d ≤ η * a + (2 / η) * D
  by_cases h : d ≤ η * a
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hD))
  have hda : η * a < d := lt_of_not_ge h
  have hd0 : 0 < d := lt_trans (mul_pos he ha) hda
  have hd₂ : 2 * d ^ 2 ≤ (a + b) * D := by
    unfold d D
    rw [sq_abs, show (b - a) ^ 2 = (a - b) ^ 2 by ring]
    exact two_mul_sub_sq_le_entropy_prod ha hb
  have hba : b - a ≤ d := le_abs_self _
  have he₁ : η * (a + b) ≤ 3 * d := by
    nlinarith [mul_le_mul_of_nonneg_left hba he.le,
      mul_le_mul_of_nonneg_right he' hd]
  have he₂ : 2 * η * d ^ 2 ≤ 3 * d * D := by
    calc
      _ = η * (2 * d ^ 2) := by ring
      _ ≤ η * ((a + b) * D) := mul_le_mul_of_nonneg_left hd₂ he.le
      _ = η * (a + b) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he₁ hD
  have hsmall : d * η ≤ 2 * D := by
    apply (mul_le_mul_iff_right₀ hd0).mp
    nlinarith [mul_nonneg hd hD]
  have hdiv : d ≤ (2 / η) * D := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ he).2 hsmall
  exact hdiv.trans (le_add_of_nonneg_left (mul_nonneg he.le ha.le))

private lemma d_diss_enn {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 < η) (he' : η ≤ 1) :
    ENNReal.ofReal |b - a| ≤ ENNReal.ofReal η * ENNReal.ofReal a +
      ENNReal.ofReal (2 / η) * dissipTerm a b := by
  by_cases hz : a = 0 ∧ b = 0
  · simp [hz.1, hz.2]
  by_cases hn : a ≤ 0 ∨ b ≤ 0
  · have hp : ENNReal.ofReal (2 / η) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 : ℝ) / η)).ne'
    simp [dissipTerm, hz, hn, ENNReal.mul_top hp]
  push Not at hn
  rw [dissipTerm, if_neg hz, if_neg (by exact not_or.mpr ⟨not_le.mpr hn.1, not_le.mpr hn.2⟩),
    ← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) / η),
    ← ENNReal.ofReal_add (mul_nonneg he.le ha)
      (mul_nonneg (by positivity) (d_nonneg_product_diff hn.1 hn.2))]
  exact ENNReal.ofReal_le_ofReal (d_diss_real hn.1 hn.2 he he')

private lemma d_above_product {G T F g : Vec3 → ℝ}
    (hG : ∀ v, 0 ≤ G v) (hg : ∀ v, 0 ≤ g v)
    (hF : F = above G g) (hT : T = above (fun v => G v / 2) g)
    {v : Vec3} (hv : G v < g v) (w : Vec3) :
    g v * g w ≤ F v * F w + 2 * (T v * G w + G v * T w) := by
  subst F
  subst T
  have ht : g v ≤ 2 * above (fun v => G v / 2) g v := by
    unfold above
    dsimp
    linarith [le_max_left (g v - G v / 2) 0]
  have htw : above G g w ≤ above (fun v => G v / 2) g w := by
    unfold above
    dsimp
    exact max_le_max (by linarith [hG w]) le_rfl
  have h₁ := mul_le_mul_of_nonneg_left (d_above_add G g w) (hg v)
  have h₂ := mul_le_mul_of_nonneg_right (d_above_add G g v) (d_above_nonneg G g w)
  have h₃ := mul_le_mul_of_nonneg_right ht (hG w)
  have h₄ := mul_le_mul_of_nonneg_left htw (hG v)
  have h₅ := mul_nonneg (hG v) (d_above_nonneg (fun v => G v / 2) g w)
  linarith

private lemma d_diss_point {G T g : Vec3 → ℝ} (hG : ∀ v, 0 ≤ G v)
    (hg : ∀ v, 0 ≤ g v) (hT : T = above (fun v => G v / 2) g)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1) (v w y z : Vec3) :
    ENNReal.ofReal ‖v - w‖ * dJump G g v w y z ≤
      ENNReal.ofReal η * dKer (above G g) (above G g) v w +
      ENNReal.ofReal η * dExtra T G v w +
      ENNReal.ofReal (2 / η) *
        (ENNReal.ofReal ‖v - w‖ * dissipTerm (g v * g w) (g y * g z)) := by
  by_cases hv : G v < g v
  · have hprod := d_above_product hG hg (F := above G g) rfl hT hv w
    have ht : ∀ x, 0 ≤ T x := by
      rw [hT]
      exact d_above_nonneg _ _
    have hF := d_above_nonneg G g
    have h₁ : ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * g w) ≤
        dKer (above G g) (above G g) v w + dExtra T G v w := by
      have hn := norm_nonneg (v - w)
      have hreal := mul_le_mul_of_nonneg_left hprod hn
      calc
        _ = ENNReal.ofReal (‖v - w‖ * (g v * g w)) :=
          (ENNReal.ofReal_mul hn).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
        _ = _ := by
          rw [mul_add, ENNReal.ofReal_add
            (mul_nonneg hn (mul_nonneg (hF v) (hF w)))
            (mul_nonneg hn (mul_nonneg (by norm_num)
              (add_nonneg (mul_nonneg (ht v) (hG w)) (mul_nonneg (hG v) (ht w)))))]
          rw [show ‖v - w‖ * (2 * (T v * G w + G v * T w)) =
              2 * (‖v - w‖ * (T v * G w) + ‖v - w‖ * (G v * T w)) by ring,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_add (mul_nonneg hn (mul_nonneg (ht v) (hG w)))
              (mul_nonneg hn (mul_nonneg (hG v) (ht w)))]
          norm_num [dKer, dExtra]
    rw [dJump, if_pos hv]
    have h₂ := d_diss_enn (mul_nonneg (hg v) (hg w)) (mul_nonneg (hg y) (hg z)) he he'
    calc
      _ ≤ ENNReal.ofReal ‖v - w‖ *
          (ENNReal.ofReal η * ENNReal.ofReal (g v * g w) +
           ENNReal.ofReal (2 / η) * dissipTerm (g v * g w) (g y * g z)) :=
        mul_le_mul_right h₂ _
      _ = ENNReal.ofReal η *
            (ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * g w)) +
          ENNReal.ofReal (2 / η) *
            (ENNReal.ofReal ‖v - w‖ * dissipTerm (g v * g w) (g y * g z)) := by ring
      _ ≤ ENNReal.ofReal η *
            (dKer (above G g) (above G g) v w + dExtra T G v w) +
          ENNReal.ofReal (2 / η) *
            (ENNReal.ofReal ‖v - w‖ * dissipTerm (g v * g w) (g y * g z)) :=
        add_le_add_left (mul_le_mul_right h₁ _) _
      _ = _ := by rw [mul_add]
  · simp [dJump, hv]

private lemma d_diss_pair {G T g : Vec3 → ℝ} (hG : ∀ v, 0 ≤ G v)
    (hg : ∀ v, 0 ≤ g v) (hT : T = above (fun v => G v / 2) g)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1) (v w : Vec3) :
    dK G g v w ≤
      ENNReal.ofReal η * dKer (above G g) (above G g) v w +
      ENNReal.ofReal η * dExtra T G v w +
      ENNReal.ofReal (2 / η) * dD g v w := by
  unfold dK dD
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let c := ENNReal.ofReal η * dKer (above G g) (above G g) v w +
    ENNReal.ofReal η * dExtra T G v w
  have hc : (∫⁻ _ : Sphere2, c ∂sphereProb) = c := by simp
  change _ ≤ c + _
  conv_rhs => lhs; rw [← hc]
  rw [← lintegral_add_left measurable_const]
  exact lintegral_mono fun σ =>
    d_diss_point hG hg hT he he' v w (vPost v w σ.1) (wPost v w σ.1)

private lemma d_diss_integral {G T g : Vec3 → ℝ} (hGm : Measurable G)
    (hgm : Measurable g) (hTm : Measurable T) (hG : ∀ v, 0 ≤ G v)
    (hg : ∀ v, 0 ≤ g v) (hT : T = above (fun v => G v / 2) g)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1) :
    collAbove G g ≤ ENNReal.ofReal (2 / η) * dPair volume volume (dD g) +
      ENNReal.ofReal η * (selfColl (above G g) + dPair volume volume (dExtra T G)) := by
  have hF := d_above_meas hGm hgm
  have h := dPair_three volume volume (dK G g)
    (fun v w => ENNReal.ofReal η * dKer (above G g) (above G g) v w)
    (fun v w => ENNReal.ofReal η * dExtra T G v w)
    (fun v w => ENNReal.ofReal (2 / η) * dD g v w)
    (measurable_const.mul (dKer_meas hF hF))
    (measurable_const.mul (dExtra_meas hTm hGm))
    (d_diss_pair hG hg hT he he')
  rw [dK_eq hGm hgm,
    dPair_mul _ _ _ ENNReal.ofReal_ne_top,
    dPair_mul _ _ _ ENNReal.ofReal_ne_top,
    dPair_mul _ _ _ ENNReal.ofReal_ne_top] at h
  refine h.trans_eq ?_
  change _ = ENNReal.ofReal (2 / η) * dPair volume volume (dD g) +
    ENNReal.ofReal η * (dPair volume volume (dKer (above G g) (above G g)) +
      dPair volume volume (dExtra T G))
  ring

private lemma d_entProd_factor (g : Vec3 → ℝ) :
    dPair volume volume (dD g) = 4 * entProd g := by
  change dPair volume volume (dD g) =
    4 * ((1 / 4 : ℝ≥0∞) * dPair volume volume (dD g))
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma d_mild_between {p t₀ s t : ℝ} {I : Set ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hI : I.OrdConnected) (h₀ : t₀ ∈ I) (hs : t₀ ≤ s) (ht : t ∈ I)
    (hst : s ≤ t) (hf : IsSolution 1 p t₀ I f f₀) :
    ∀ᵐ z : Phase ∂volume, ∀ r ∈ Icc s t,
      IntervalIntegrable
        (fun τ => Q (fun w => f τ (z.1 + (τ - t₀) * z.2 0, w)) z.2) volume s r ∧
      f r (z.1 + (r - t₀) * z.2 0, z.2) =
        f s (z.1 + (s - t₀) * z.2 0, z.2) +
          ∫ τ in s..r, Q (fun w => f τ (z.1 + (τ - t₀) * z.2 0, w)) z.2 := by
  filter_upwards [hf.mild] with z hz
  intro r hr
  have hsI : s ∈ I := hI.out h₀ ht ⟨hs, hst⟩
  have hrI : r ∈ I := hI.out hsI ht hr
  obtain ⟨his, hes⟩ := hz s hsI
  obtain ⟨hir, her⟩ := hz r hrI
  have hsr := his.symm.trans hir
  refine ⟨hsr, ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals his hsr
  rw [her, hes]
  simp only [inv_one, one_mul]
  linarith

private lemma d_weighted_slice {p W : ℝ} {g : Phase → ℝ}
    (hb : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume,
      ang v * |g (x, v)| ≤ |W| * ang v ^ (-(p - 1)) := by
  have h : ∀ᵐ z : Phase ∂volume,
      ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := by
    unfold phaseNorm
    exact ENNReal.ae_le_essSup _
  change ∀ᵐ z : Phase ∂((volume : Measure ℝ).prod (volume : Measure Vec3)),
    ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g at h
  have h' : ∀ᵐ x : ℝ ∂volume, ∀ᵐ v : Vec3 ∂volume,
      ENNReal.ofReal (ang v ^ p * |g (x, v)|) ≤ phaseNorm p g :=
    Measure.ae_ae_of_ae_prod h
  filter_upwards [h'] with x hx
  filter_upwards [hx] with v hv
  have hw : ang v ^ p * |g (x, v)| ≤ |W| := by
    apply (ENNReal.ofReal_le_ofReal_iff (abs_nonneg W)).mp
    exact hv.trans (hb.trans (ENNReal.ofReal_le_ofReal (le_abs_self W)))
  have ha := ang_pos v
  have he : ang v ^ p * ang v ^ (-(p - 1)) = ang v := by
    rw [← Real.rpow_add ha, show p + -(p - 1) = 1 by ring, Real.rpow_one]
  calc
    _ = (ang v ^ p * |g (x, v)|) * ang v ^ (-(p - 1)) := by
      rw [mul_right_comm, he]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg ha.le _)

private lemma d_slice_first_integrable {p W : ℝ} {g : Phase → ℝ}
    (hp : 5 < p) (hg : Measurable g)
    (hb : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ x : ℝ ∂volume, Integrable (fun v : Vec3 => ang v * g (x, v)) := by
  filter_upwards [d_weighted_slice hb] with x hx
  have hgm : Measurable (fun v : Vec3 => g (x, v)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have ha : Measurable ang := by
    unfold ang angR
    fun_prop
  apply ((integrable_ang_rpow_neg (show 3 < p - 1 by linarith)).const_mul |W|).mono'
    (ha.mul hgm).aestronglyMeasurable
  filter_upwards [hx] with v hv
  change ‖ang v * g (x, v)‖ ≤ |W| * ang v ^ (-(p - 1))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ang_pos v)]
  exact hv

private lemma d_integral_gap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ} (ha : Measurable a) (hb : Integrable b μ) :
    ENNReal.ofReal |(∫ x, a x ∂μ) - ∫ x, b x ∂μ| ≤
      ∫⁻ x, ENNReal.ofReal |a x - b x| ∂μ := by
  by_cases h : (∫⁻ x, ENNReal.ofReal |a x - b x| ∂μ) = ⊤
  · rw [h]
    exact le_top
  have hi : Integrable (fun x => a x - b x) μ := by
    refine ⟨ha.aestronglyMeasurable.sub hb.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖a x - b x‖ₑ ∂μ) < ⊤
    simpa only [← ofReal_norm, Real.norm_eq_abs] using
      (lt_top_iff_ne_top.mpr h)
  have hai : Integrable a μ := by
    have he : a = fun x => (a x - b x) + b x := by
      funext x
      ring
    rw [he]
    exact hi.add hb
  rw [← integral_sub hai hb,
    ← ofReal_integral_eq_lintegral_ofReal hi.abs
      (Filter.Eventually.of_forall fun x => abs_nonneg (a x - b x))]
  exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs

private lemma d_real_integral_meas {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {k : X × Y → ℝ} (hk : Measurable k) :
    Measurable (fun x => ∫ y, k (x, y) ∂ν) := by
  first
  | exact hk.stronglyMeasurable.integral_prod_right'.measurable
  | exact hk.stronglyMeasurable.integral_prod_right.measurable

private lemma d_average_gap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {a : X → Y → ℝ} {b : X → ℝ}
    (ham : Measurable (Function.uncurry a)) (hb : Integrable b μ) :
    ENNReal.ofReal |(∫ w, ∫ σ, a w σ ∂ν ∂μ) - ∫ w, b w ∂μ| ≤
      ∫⁻ w, ∫⁻ σ, ENNReal.ofReal |a w σ - b w| ∂ν ∂μ := by
  have ham' : Measurable (fun w => ∫ σ, a w σ ∂ν) :=
    d_real_integral_meas (ν := ν) ham
  refine (d_integral_gap ham' hb).trans ?_
  apply lintegral_mono
  intro w
  have ha : Measurable (a w) :=
    ham.comp (measurable_const.prodMk measurable_id)
  have h := d_integral_gap ha (integrable_const (μ := ν) (b w))
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

set_option maxHeartbeats 1600000 in
private lemma d_loss_integrable {g : Vec3 → ℝ} (hg : Measurable g)
    (hi : Integrable (fun w => ang w * g w)) (v : Vec3) :
    Integrable (fun w : Vec3 => ‖v - w‖ * g w) := by
  have hm : Measurable (fun w : Vec3 => ‖v - w‖ * g w) := by fun_prop
  apply (hi.norm.const_mul (1 + ‖v‖)).mono' hm.aestronglyMeasurable
  filter_upwards with w
  have hn : ‖v - w‖ ≤ (1 + ‖v‖) * ang w := by
    have h := mul_le_mul_of_nonneg_left (one_le_ang w) (norm_nonneg v)
    linarith [norm_sub_le v w, norm_le_ang w]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
    abs_of_pos (ang_pos w)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

set_option maxHeartbeats 4000000 in
private lemma d_Q_gap {g : Vec3 → ℝ} (hg : Measurable g)
    (hi : Integrable (fun w => ang w * g w)) (v : Vec3) :
    ENNReal.ofReal |Q g v| ≤ ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal (‖v - w‖ *
        |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|) ∂sphereProb := by
  let a := fun (w : Vec3) (σ : Sphere2) =>
    ‖v - w‖ * (g (vPost v w σ.1) * g (wPost v w σ.1))
  let b := fun w : Vec3 => g v * (‖v - w‖ * g w)
  have ham : Measurable (Function.uncurry a) := by
    unfold Function.uncurry a vPost wPost
    fun_prop
  have hb : Integrable b := (d_loss_integrable hg hi v).const_mul (g v)
  have he : Q g v = (∫ w, ∫ σ, a w σ ∂sphereProb) - ∫ w, b w := by
    unfold Q Qplus nu a b
    rw [integral_const_mul]
  rw [he]
  refine (d_average_gap (ν := sphereProb) (a := a) (b := b) ham hb).trans_eq ?_
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro σ
  unfold a b
  rw [show g v * (‖v - w‖ * g w) = ‖v - w‖ * (g v * g w) by ring,
    ← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]

private noncomputable def dRate (G g : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ :=
  if G v < g v then ENNReal.ofReal |Q g v| else 0

private lemma d_rate_bound {G g : Vec3 → ℝ} (hG : Measurable G)
    (hg : Measurable g) (hi : Integrable (fun w => ang w * g w)) :
    (∫⁻ v, dRate G g v) ≤ collAbove G g := by
  unfold collAbove
  rw [← lintegral_indicator (measurableSet_lt hG hg)]
  apply lintegral_mono
  intro v
  by_cases hv : G v < g v
  · rw [Set.indicator_of_mem hv, dRate, if_pos hv]
    exact d_Q_gap hg hi v
  · rw [Set.indicator_of_notMem hv, dRate, if_neg hv]

private noncomputable def dShift (a : ℝ) (z : Phase) : Phase :=
  (z.1 + a * z.2 0, z.2)

private lemma d_shift_meas {X : Type*} [MeasurableSpace X]
    {a : X → ℝ} {z : X → Phase} (ha : Measurable a) (hz : Measurable z) :
    Measurable (fun x => dShift (a x) (z x)) :=
  (hz.fst.add (ha.mul (d_coord_meas.comp hz.snd))).prodMk hz.snd

private lemma d_phase_rev {k : Phase → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z : Phase, k z) = ∫⁻ v : Vec3, ∫⁻ x : ℝ, k (x, v) := by
  change (∫⁻ z : Phase, k z ∂(volume.prod volume)) = _
  rw [lintegral_prod _ hk.aemeasurable]
  exact lintegral_lintegral_swap
    (f := fun x v => k (x, v)) hk.aemeasurable

private lemma d_shift_integral (a : ℝ) {k : Phase → ℝ≥0∞} (hk : Measurable k) :
    (∫⁻ z : Phase, k (dShift a z)) = ∫⁻ x : ℝ, ∫⁻ v : Vec3, k (x, v) := by
  have hm : Measurable (fun z : Phase => k (dShift a z)) :=
    hk.comp (d_shift_meas measurable_const measurable_id)
  rw [d_phase_rev hm,
    lintegral_lintegral_swap (f := fun x v => k (x, v)) hk.aemeasurable]
  apply lintegral_congr
  intro v
  exact lintegral_add_right_eq_self (fun x : ℝ => k (x, v)) (a * v 0)

private noncomputable def dAlong (t₀ : ℝ) (A : ℝ → Phase → ℝ≥0∞)
    (r : ℝ) (z : Phase) : ℝ≥0∞ :=
  A r (dShift (r - t₀) z)

private lemma d_along_meas {A : ℝ → Phase → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) (t₀ : ℝ) :
    Measurable (Function.uncurry (dAlong t₀ A)) := by
  exact hA.comp (measurable_fst.prodMk
    (d_shift_meas (measurable_fst.sub measurable_const) measurable_snd))

private lemma d_affine_measure (x t₀ b : ℝ) (hb : b ≠ 0) :
    Measure.map (fun r : ℝ => x + (r - t₀) * b)
      (ENNReal.ofReal |b| • (volume : Measure ℝ)) = volume := by
  have hmul : Measure.map (fun r : ℝ => r * b)
      (ENNReal.ofReal |b| • (volume : Measure ℝ)) = volume := by
    rw [Measure.map_smul]
    · exact Real.smul_map_volume_mul_right hb
    · exact (show Measurable (fun r : ℝ => r * b) by fun_prop).aemeasurable
  have he : (fun r : ℝ => x + (r - t₀) * b) =
      (fun y : ℝ => (x - t₀ * b) + y) ∘ (fun r : ℝ => r * b) := by
    funext r
    simp only [Function.comp_apply]
    ring
  rw [he, ← Measure.map_map
    (show Measurable (fun y : ℝ => (x - t₀ * b) + y) by fun_prop)
    (show Measurable (fun r : ℝ => r * b) by fun_prop), hmul]
  exact (measurePreserving_add_left (volume : Measure ℝ) (x - t₀ * b)).map_eq

private lemma d_affine_trace {J : Set ℝ} (hJ : MeasurableSet J)
    (x t₀ b : ℝ) {k g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ᵐ y : ℝ ∂volume, ∀ r ∈ J, x + (r - t₀) * b = y → k r ≤ g y) :
    (∫⁻ r in J, ENNReal.ofReal |b| * k r) ≤ ∫⁻ y, g y := by
  by_cases hb : b = 0
  · simp [hb]
  let T := fun r : ℝ => x + (r - t₀) * b
  let μ := ENNReal.ofReal |b| • (volume : Measure ℝ)
  have hT : Measurable T := by unfold T; fun_prop
  have he : Measure.map T μ = volume := d_affine_measure x t₀ b hb
  have hh' : ∀ᵐ y ∂Measure.map T μ, ∀ s ∈ J, x + (s - t₀) * b = y → k s ≤ g y := by
    rw [he]
    exact h
  have hh : ∀ᵐ r ∂μ, ∀ s ∈ J, x + (s - t₀) * b = T r → k s ≤ g (T r) :=
    ae_of_ae_map hT.aemeasurable hh'
  calc
    _ = ∫⁻ r, J.indicator k r ∂μ := by
      unfold μ
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator hJ,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ r, g (T r) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hh] with r hr
      by_cases hmem : r ∈ J
      · rw [Set.indicator_of_mem hmem]
        exact hr r hmem rfl
      · rw [Set.indicator_of_notMem hmem]
        exact bot_le
    _ = _ := by rw [← lintegral_map hg hT, he]

set_option maxHeartbeats 1000000 in
private lemma d_trace {J : Set ℝ} (hJ : MeasurableSet J) (t₀ : ℝ)
    (A : ℝ → Phase → ℝ≥0∞) (E : Phase → Phase → ℝ≥0∞)
    (hA : Measurable (Function.uncurry A))
    (hE : Measurable (Function.uncurry E))
    (h : ∀ᵐ z : Phase ∂volume, ∀ᵐ u : Phase ∂volume, ∀ r ∈ J,
      (dShift (r - t₀) z).1 = (dShift (r - t₀) u).1 →
      2 * (dAlong t₀ A r z * dAlong t₀ A r u) ≤ E z u) :
    2 * (∫⁻ r in J, ∫⁻ x : ℝ, ∫⁻ v : Vec3, ∫⁻ w : Vec3,
      ENNReal.ofReal |v 0 - w 0| * (A r (x, v) * A r (x, w))) ≤
        dPair volume volume E := by
  let k := fun (r : ℝ) (z : Phase) (w : Vec3) =>
    ENNReal.ofReal |z.2 0 - w 0| * (2 * (A r z * A r (z.1, w)))
  have hk : Measurable (fun p : (ℝ × Phase) × Vec3 => k p.1.1 p.1.2 p.2) := by
    have h₁ : Measurable (fun p : (ℝ × Phase) × Vec3 => A p.1.1 p.1.2) :=
      hA.comp measurable_fst
    have h₂ : Measurable (fun p : (ℝ × Phase) × Vec3 => A p.1.1 (p.1.2.1, p.2)) :=
      hA.comp (show Measurable (fun p : (ℝ × Phase) × Vec3 =>
        (p.1.1, (p.1.2.1, p.2))) by fun_prop)
    have h₃ : Measurable (fun p : (ℝ × Phase) × Vec3 => p.1.2.2 0) :=
      d_coord_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have h₄ : Measurable (fun p : (ℝ × Phase) × Vec3 => p.2 0) :=
      d_coord_meas.comp measurable_snd
    unfold k
    fun_prop
  let U := fun r z => ∫⁻ w : Vec3, k r z w
  have hU : Measurable (Function.uncurry U) :=
    Measurable.lintegral_prod_right' hk
  have hV := d_along_meas hU t₀
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  calc
    _ = ∫⁻ r in J, ∫⁻ z : Phase, dAlong t₀ U r z := by
      rw [← lintegral_const_mul' _ _ htwo]
      apply lintegral_congr
      intro r
      have hm : Measurable (U r) :=
        hU.comp (measurable_const.prodMk measurable_id)
      unfold dAlong
      rw [d_shift_integral _ hm]
      unfold U k
      simp_rw [← lintegral_const_mul' _ _ htwo]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro w
      ring
    _ = ∫⁻ z : Phase, ∫⁻ r in J, dAlong t₀ U r z :=
      lintegral_lintegral_swap hV.aemeasurable
    _ ≤ _ := by
      unfold dPair
      apply lintegral_mono_ae
      filter_upwards [h] with z hz
      have hEz : Measurable (E z) :=
        hE.comp (measurable_const.prodMk measurable_id)
      have hswap : MeasurePreserving (Prod.swap : Vec3 × ℝ → Phase)
          (volume.prod volume) volume :=
        ⟨measurable_swap, Measure.prod_swap⟩
      have hzy : ∀ᵐ w : Vec3 ∂volume, ∀ᵐ y : ℝ ∂volume, ∀ r ∈ J,
          (dShift (r - t₀) z).1 = (dShift (r - t₀) (y, w)).1 →
          2 * (dAlong t₀ A r z * dAlong t₀ A r (y, w)) ≤ E z (y, w) :=
        Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hz)
      have hshift : Measurable (fun p : ℝ × Vec3 => dShift (p.1 - t₀) z) :=
        d_shift_meas (measurable_fst.sub measurable_const) measurable_const
      have hmap : Measurable (fun p : ℝ × Vec3 =>
          ((p.1, dShift (p.1 - t₀) z), p.2)) :=
        (measurable_fst.prodMk hshift).prodMk measurable_snd
      have hm : Measurable (Function.uncurry
          (fun (r : ℝ) (w : Vec3) => k r (dShift (r - t₀) z) w)) :=
        hk.comp hmap
      change (∫⁻ r in J, ∫⁻ w : Vec3, k r (dShift (r - t₀) z) w) ≤ _
      rw [lintegral_lintegral_swap hm.aemeasurable, d_phase_rev hEz]
      apply lintegral_mono_ae
      filter_upwards [hzy] with w hw
      have hgw : Measurable (fun y : ℝ => E z (y, w)) :=
        hEz.comp (measurable_id.prodMk measurable_const)
      refine d_affine_trace hJ z.1 t₀ (z.2 0 - w 0)
        (k := fun r => 2 * (A r (dShift (r - t₀) z) *
          A r ((dShift (r - t₀) z).1, w))) hgw ?_
      filter_upwards [hw] with y hy
      intro r hr he
      have he' : (dShift (r - t₀) z).1 = (dShift (r - t₀) (y, w)).1 := by
        unfold dShift
        dsimp only
        linarith
      have hh := hy r hr he'
      unfold dAlong at hh
      rw [he']
      exact hh

private noncomputable def dVariation (P R : ℝ → Phase → ℝ≥0∞)
    (r : ℝ) (z u : Phase) : ℝ≥0∞ :=
  R r z * P r u + P r z * R r u

private lemma d_variation_meas {P R : ℝ → Phase → ℝ≥0∞}
    (hP : Measurable (Function.uncurry P)) (hR : Measurable (Function.uncurry R)) :
    Measurable (fun q : (ℝ × Phase) × Phase =>
      dVariation P R q.1.1 q.1.2 q.2) := by
  have hm : Measurable (fun q : (ℝ × Phase) × Phase => (q.1.1, q.2)) := by fun_prop
  exact ((hR.comp measurable_fst).mul (hP.comp hm)).add
    ((hP.comp measurable_fst).mul (hR.comp hm))

private lemma d_pair_time {μ : Measure ℝ} [SFinite μ]
    (H : ℝ → Phase → Phase → ℝ≥0∞)
    (hH : Measurable (fun q : (ℝ × Phase) × Phase => H q.1.1 q.1.2 q.2)) :
    dPair volume volume (fun z u => ∫⁻ r, H r z u ∂μ) =
      ∫⁻ r, dPair volume volume (H r) ∂μ := by
  have hm : Measurable (Function.uncurry
      (fun r z => ∫⁻ u : Phase, H r z u)) :=
    Measurable.lintegral_prod_right' hH
  unfold dPair
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro z
  have hz : Measurable (Function.uncurry (fun r u => H r z u)) :=
    hH.comp (show Measurable (fun q : ℝ × Phase => ((q.1, z), q.2)) by fun_prop)
  exact (lintegral_lintegral_swap hz.aemeasurable).symm

private lemma d_pair_product {A B : Phase → ℝ≥0∞}
    (hA : Measurable A) (hB : Measurable B) :
    dPair volume volume (fun z u => A z * B u) =
      (∫⁻ z, A z) * ∫⁻ u, B u := by
  unfold dPair
  calc
    _ = ∫⁻ z : Phase, A z * (∫⁻ u : Phase, B u) := by
      apply lintegral_congr
      intro z
      exact lintegral_const_mul (A z) hB
    _ = _ := lintegral_mul_const _ hA

private noncomputable def dCost (s t : ℝ) (P R : ℝ → Phase → ℝ≥0∞)
    (z u : Phase) : ℝ≥0∞ :=
  P s z * P s u + P t z * P t u +
    ∫⁻ r in Icc s t, dVariation P R r z u

private lemma d_cost_meas {P R : ℝ → Phase → ℝ≥0∞}
    (hP : Measurable (Function.uncurry P)) (hR : Measurable (Function.uncurry R))
    (s t : ℝ) : Measurable (Function.uncurry (dCost s t P R)) := by
  have hp : ∀ r, Measurable (P r) := fun r =>
    hP.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (fun q : (Phase × Phase) × ℝ =>
      dVariation P R q.2 q.1.1 q.1.2) :=
    (d_variation_meas hP hR).comp
      (show Measurable (fun q : (Phase × Phase) × ℝ =>
        ((q.2, q.1.1), q.1.2)) by fun_prop)
  exact (((hp s).comp measurable_fst).mul ((hp s).comp measurable_snd) |>.add
    (((hp t).comp measurable_fst).mul ((hp t).comp measurable_snd))).add
      (Measurable.lintegral_prod_right' hv)

private lemma d_cost_bound {P R : ℝ → Phase → ℝ≥0∞}
    (hP : Measurable (Function.uncurry P)) (hR : Measurable (Function.uncurry R))
    {s t : ℝ} (hst : s ≤ t) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hp : ∀ r ∈ Icc s t, (∫⁻ z, P r z) ≤ M) :
    dPair volume volume (dCost s t P R) ≤
      2 * (M * M + M * ∫⁻ r in Icc s t, ∫⁻ z, R r z) := by
  have hpm : ∀ r, Measurable (P r) := fun r =>
    hP.comp (measurable_const.prodMk measurable_id)
  have hrm : ∀ r, Measurable (R r) := fun r =>
    hR.comp (measurable_const.prodMk measurable_id)
  have hprod : ∀ r ∈ Icc s t,
      dPair volume volume (fun z u => P r z * P r u) ≤ M * M := by
    intro r hr
    rw [d_pair_product (hpm r) (hpm r)]
    exact (mul_le_mul_left (hp r hr) _).trans (mul_le_mul_right (hp r hr) _)
  have hv : ∀ r ∈ Icc s t, dPair volume volume (dVariation P R r) ≤
      (2 * M) * ∫⁻ z, R r z := by
    intro r hr
    have h₁ : Measurable (Function.uncurry (fun z u => R r z * P r u)) :=
      ((hrm r).comp measurable_fst).mul ((hpm r).comp measurable_snd)
    unfold dVariation
    rw [dPair_add _ _ _ _ h₁, d_pair_product (hrm r) (hpm r),
      d_pair_product (hpm r) (hrm r)]
    calc
      _ ≤ (∫⁻ z, R r z) * M + M * (∫⁻ z, R r z) :=
        add_le_add (mul_le_mul_right (hp r hr) _) (mul_le_mul_left (hp r hr) _)
      _ = _ := by ring
  have htime : dPair volume volume
      (fun z u => ∫⁻ r in Icc s t, dVariation P R r z u) ≤
      (2 * M) * ∫⁻ r in Icc s t, ∫⁻ z, R r z := by
    rw [d_pair_time _ (d_variation_meas hP hR),
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) hM)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hv r hr
  have h := dPair_three volume volume (dCost s t P R)
    (fun z u => P s z * P s u) (fun z u => P t z * P t u)
    (fun z u => ∫⁻ r in Icc s t, dVariation P R r z u)
    (((hpm s).comp measurable_fst).mul ((hpm s).comp measurable_snd))
    (((hpm t).comp measurable_fst).mul ((hpm t).comp measurable_snd))
    (fun _ _ => le_rfl)
  refine h.trans ((add_le_add
    (add_le_add (hprod s ⟨le_rfl, hst⟩) (hprod t ⟨hst, le_rfl⟩)) htime).trans_eq ?_)
  ring

private lemma d_positive_lipschitz (c : ℝ) :
    LipschitzWith 1 (fun x : ℝ => max (c + x) 0) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma d_positive_ac {s t : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume s t) (c : ℝ) :
    AbsolutelyContinuousOnInterval
      (fun x => max (c + ∫ y in s..x, q y) 0) s t := by
  have hi := hq.absolutelyContinuousOnInterval_intervalIntegral
    (c := s) (by simp)
  have hl := d_positive_lipschitz c
  first
  | exact hl.comp_absolutelyContinuousOnInterval hi
  | exact hi.comp_lipschitzWith hl
  | exact hi.comp_lipschitzOnWith hl.lipschitzOnWith
  | exact hl.lipschitzOnWith.comp_absolutelyContinuousOnInterval hi

private lemma d_positive_path {s t : ℝ} (hst : s ≤ t)
    (a q : ℝ → ℝ) (c : ℝ)
    (ha : ∀ r ∈ Icc s t, IntervalIntegrable q volume s r ∧
      a r = a s + ∫ τ in s..r, q τ) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F s t ∧
      (∀ r ∈ Icc s t, F r = max (a r - c) 0) ∧
      (∀ᵐ x : ℝ ∂volume, x ∈ Icc s t →
        ENNReal.ofReal |deriv F x| =
          if c < a x then ENNReal.ofReal |q x| else 0) := by
  let p := fun x => (a s - c) + ∫ y in s..x, q y
  let F := fun x => max (p x) 0
  have hq : IntervalIntegrable q volume s t := (ha t ⟨hst, le_rfl⟩).1
  have hp : ∀ x ∈ Icc s t, p x = a x - c := by
    intro x hx
    unfold p
    rw [(ha x hx).2]
    ring
  have hF : ∀ x ∈ Icc s t, F x = max (a x - c) 0 := by
    intro x hx
    unfold F
    rw [hp x hx]
  refine ⟨F, d_positive_ac hq (a s - c), hF, ?_⟩
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hq] with x hx
  intro hmem
  have hxu : x ∈ uIcc s t := by
    rwa [uIcc_of_le hst]
  by_cases h : c < a x
  · have hder : HasDerivAt p (q x) x := by
      unfold p
      exact (hx hxu s (by simp)).const_add _
    have hpos : 0 < p x := by
      rw [hp x hmem]
      exact sub_pos.mpr h
    have hev : ∀ᶠ y in 𝓝 x, 0 < p y :=
      hder.continuousAt.eventually (eventually_gt_nhds hpos)
    have heq : F =ᶠ[𝓝 x] p := by
      filter_upwards [hev] with y hy
      exact max_eq_left hy.le
    rw [if_pos h, (hder.congr_of_eventuallyEq heq).deriv]
  · have hzero : F x = 0 := by
      rw [hF x hmem, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    have hmin : IsLocalMin F x := by
      apply Filter.Eventually.of_forall
      intro y
      rw [hzero]
      exact le_max_right _ _
    rw [if_neg h, hmin.deriv_eq_zero]
    simp

private lemma d_ac_increment {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → ℝ} (hH : AbsolutelyContinuousOnInterval H a b) :
    |H b - H a| ≤ ∫ x in a..b, |deriv H x| := by
  rw [← hH.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact abs_integral_le_integral_abs

private lemma d_ac_variation {s t : ℝ} (hst : s ≤ t)
    {H : ℝ → ℝ} (hH : AbsolutelyContinuousOnInterval H s t)
    (hn : ∀ x ∈ Icc s t, 0 ≤ H x) {r : ℝ} (hr : r ∈ Icc s t) :
    2 * ENNReal.ofReal (H r) ≤
      ENNReal.ofReal (H s) + ENNReal.ofReal (H t) +
        ∫⁻ x in Icc s t, ENNReal.ofReal |deriv H x| := by
  have hleft : AbsolutelyContinuousOnInterval H s r := by
    apply hH.mono
    rw [uIcc_of_le hr.1, uIcc_of_le hst]
    exact Icc_subset_Icc le_rfl hr.2
  have hright : AbsolutelyContinuousOnInterval H r t := by
    apply hH.mono
    rw [uIcc_of_le hr.2, uIcc_of_le hst]
    exact Icc_subset_Icc hr.1 le_rfl
  have habs : ∀ {a b : ℝ}, AbsolutelyContinuousOnInterval H a b →
      IntervalIntegrable (fun x => |deriv H x|) volume a b := by
    intro a b h
    exact ⟨Integrable.abs h.intervalIntegrable_deriv.1,
      Integrable.abs h.intervalIntegrable_deriv.2⟩
  have hvar : |H r - H s| + |H t - H r| ≤
      ∫ x in s..t, |deriv H x| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (habs hleft) (habs hright)]
    exact add_le_add (d_ac_increment hr.1 hleft) (d_ac_increment hr.2 hright)
  have hreal : 2 * H r ≤ H s + H t + ∫ x in s..t, |deriv H x| := by
    linarith [le_abs_self (H r - H s), neg_le_abs (H t - H r)]
  rw [intervalIntegral.integral_of_le hst] at hreal
  have hns := hn s ⟨le_rfl, hst⟩
  have hnt := hn t ⟨hst, le_rfl⟩
  have hni : 0 ≤ ∫ x in Ioc s t, |deriv H x| :=
    integral_nonneg fun x => abs_nonneg _
  have hi : Integrable (fun x => |deriv H x|) (volume.restrict (Ioc s t)) :=
    (habs hH).1
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (add_nonneg hns hnt) hni,
    ENNReal.ofReal_add hns hnt,
    ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => abs_nonneg (deriv H x))] at h
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h
  exact h.trans (add_le_add_right (lintegral_mono_set Ioc_subset_Icc_self) _)

set_option maxHeartbeats 600000 in
private lemma d_product_variation {s t : ℝ} (hst : s ≤ t)
    (a b q l : ℝ → ℝ) (c d : ℝ)
    (ha : ∀ r ∈ Icc s t, IntervalIntegrable q volume s r ∧
      a r = a s + ∫ τ in s..r, q τ)
    (hb : ∀ r ∈ Icc s t, IntervalIntegrable l volume s r ∧
      b r = b s + ∫ τ in s..r, l τ) :
    let A := fun r => ENNReal.ofReal (max (a r - c) 0)
    let B := fun r => ENNReal.ofReal (max (b r - d) 0)
    let U := fun r => if c < a r then ENNReal.ofReal |q r| else 0
    let V := fun r => if d < b r then ENNReal.ofReal |l r| else 0
    ∀ r ∈ Icc s t, 2 * (A r * B r) ≤ A s * B s + A t * B t +
      ∫⁻ τ in Icc s t, U τ * B τ + A τ * V τ := by
  intro A B U V r hr
  obtain ⟨F, hFac, hF, hFd⟩ := d_positive_path hst a q c ha
  obtain ⟨G, hGac, hG, hGd⟩ := d_positive_path hst b l d hb
  let H := fun x => F x * G x
  have hH : AbsolutelyContinuousOnInterval H s t := hFac.fun_mul hGac
  have hFn : ∀ x ∈ Icc s t, 0 ≤ F x := by
    intro x hx
    rw [hF x hx]
    exact le_max_right _ _
  have hGn : ∀ x ∈ Icc s t, 0 ≤ G x := by
    intro x hx
    rw [hG x hx]
    exact le_max_right _ _
  have hn : ∀ x ∈ Icc s t, 0 ≤ H x :=
    fun x hx => mul_nonneg (hFn x hx) (hGn x hx)
  have he : ∀ x ∈ Icc s t, ENNReal.ofReal (H x) = A x * B x := by
    intro x hx
    unfold H
    rw [ENNReal.ofReal_mul (hFn x hx), hF x hx, hG x hx]
  have hv := d_ac_variation hst hH hn hr
  rw [he r hr, he s ⟨le_rfl, hst⟩, he t ⟨hst, le_rfl⟩] at hv
  refine hv.trans (add_le_add_right ?_ _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hFd, ae_restrict_of_ae hGd,
    ae_restrict_of_ae hFac.ae_differentiableAt,
    ae_restrict_of_ae hGac.ae_differentiableAt] with x hx hfx hgx hF' hG'
  have hxu : x ∈ uIcc s t := by
    rwa [uIcc_of_le hst]
  have hder : deriv H x = deriv F x * G x + F x * deriv G x :=
    ((hF' hxu).hasDerivAt.mul (hG' hxu).hasDerivAt).deriv
  rw [hder]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    abs_mul, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _),
    hfx hx, hgx hx, abs_of_nonneg (hFn x hx), abs_of_nonneg (hGn x hx),
    hF x hx, hG x hx]

set_option maxHeartbeats 800000 in
private lemma d_rate_meas {G : Vec3 → ℝ} {f : ℝ → Phase → ℝ}
    (hG : Measurable G) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase =>
      dRate G (fun v => f p.1 (p.2.1, v)) p.2.2) := by
  have h₁ : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
      f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1)) := by
    exact hf.comp (show Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
      (q.1.1.1, (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1))) by
        unfold vPost
        fun_prop)
  have h₂ : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
      f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1)) := by
    exact hf.comp (show Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
      (q.1.1.1, (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) by
        unfold wPost
        fun_prop)
  have hgain : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
      ‖q.1.1.2.2 - q.1.2‖ *
        (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
         f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
    have hn : Measurable (fun q : ((ℝ × Phase) × Vec3) × Sphere2 =>
        ‖q.1.1.2.2 - q.1.2‖) := by fun_prop
    exact hn.mul (h₁.mul h₂)
  have hν : Measurable (fun q : (ℝ × Phase) × Vec3 =>
      ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
    have h₃ : Measurable (fun q : (ℝ × Phase) × Vec3 =>
        f q.1.1 (q.1.2.1, q.2)) :=
      hf.comp (show Measurable (fun q : (ℝ × Phase) × Vec3 =>
        (q.1.1, (q.1.2.1, q.2))) by fun_prop)
    fun_prop
  have hQ : Measurable (fun p : ℝ × Phase =>
      Q (fun v => f p.1 (p.2.1, v)) p.2.2) := by
    unfold Q Qplus nu
    have hg := d_real_integral_meas (ν := sphereProb) hgain
    have hg' := d_real_integral_meas (ν := (volume : Measure Vec3)) hg
    have hn := d_real_integral_meas (ν := (volume : Measure Vec3)) hν
    exact hg'.sub (hf.mul hn)
  unfold dRate
  apply Measurable.ite
  · exact measurableSet_lt (hG.comp (measurable_snd.comp measurable_snd)) hf
  · have habs : Measurable (fun x : ℝ => |x|) := by fun_prop
    exact (habs.comp hQ).ennreal_ofReal
  · exact measurable_const

private lemma d_free_path_crossing
    {s t t₀ m : ℝ} {G : Vec3 → ℝ} {f : ℝ → Phase → ℝ}
    (hst : s ≤ t) (hm : 0 ≤ m) (hG : Measurable G) (hG0 : ∀ v, 0 ≤ G v)
    (hf : Measurable (Function.uncurry f))
    (hf0 : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z)
    (hi : ∀ r ∈ Icc s t, ∀ᵐ x : ℝ ∂volume,
      Integrable (fun w : Vec3 => ang w * f r (x, w)))
    (hpath : ∀ᵐ z : Phase ∂volume, ∀ r ∈ Icc s t,
      IntervalIntegrable
        (fun τ => Q (fun w => f τ (z.1 + (τ - t₀) * z.2 0, w)) z.2) volume s r ∧
      f r (z.1 + (r - t₀) * z.2 0, z.2) =
        f s (z.1 + (s - t₀) * z.2 0, z.2) +
          ∫ τ in s..r, Q (fun w => f τ (z.1 + (τ - t₀) * z.2 0, w)) z.2)
    (hF : ∀ r ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v,
      ENNReal.ofReal (above G (fun v => f r (x, v)) v)) ≤ ENNReal.ofReal m) :
    (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ∫⁻ v : Vec3, ∫⁻ w : Vec3,
      ENNReal.ofReal (|v 0 - w 0| *
        (above G (fun v => f r (x, v)) v * above G (fun v => f r (x, v)) w))) ≤
      ENNReal.ofReal (m ^ 2) + ENNReal.ofReal m *
        ∫⁻ r in Icc s t, ∫⁻ x : ℝ, collAbove G (fun v => f r (x, v)) := by
  let A := fun (r : ℝ) (z : Phase) =>
    ENNReal.ofReal (above G (fun v => f r (z.1, v)) z.2)
  let B := fun (r : ℝ) (z : Phase) =>
    dRate G (fun v => f r (z.1, v)) z.2
  let P := dAlong t₀ A
  let R := dAlong t₀ B
  let M := ENNReal.ofReal m
  have hA : Measurable (Function.uncurry A) :=
    ((hf.sub (hG.comp (measurable_snd.comp measurable_snd))).max
      measurable_const).ennreal_ofReal
  have hB : Measurable (Function.uncurry B) := d_rate_meas hG hf
  have hP : Measurable (Function.uncurry P) := d_along_meas hA t₀
  have hR : Measurable (Function.uncurry R) := d_along_meas hB t₀
  have hp : ∀ r ∈ Icc s t, (∫⁻ z, P r z) ≤ M := by
    intro r hr
    have hm' : Measurable (A r) :=
      hA.comp (measurable_const.prodMk measurable_id)
    unfold P dAlong
    rw [d_shift_integral _ hm']
    exact hF r hr
  have hrate : (∫⁻ r in Icc s t, ∫⁻ z, R r z) ≤
      ∫⁻ r in Icc s t, ∫⁻ x : ℝ, collAbove G (fun v => f r (x, v)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hm' : Measurable (B r) :=
      hB.comp (measurable_const.prodMk measurable_id)
    unfold R dAlong
    rw [d_shift_integral _ hm']
    apply lintegral_mono_ae
    filter_upwards [hi r hr] with x hx
    have hg : Measurable (fun v : Vec3 => f r (x, v)) :=
      hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact d_rate_bound hG hg hx
  have hcross : ∀ᵐ z : Phase ∂volume, ∀ᵐ u : Phase ∂volume,
      ∀ r ∈ Icc s t, (dShift (r - t₀) z).1 = (dShift (r - t₀) u).1 →
      2 * (P r z * P r u) ≤ dCost s t P R z u := by
    filter_upwards [hpath] with z hz
    filter_upwards [hpath] with u hu
    intro r hr _
    exact d_product_variation hst
      (fun τ => f τ (dShift (τ - t₀) z))
      (fun τ => f τ (dShift (τ - t₀) u))
      (fun τ => Q (fun w => f τ ((dShift (τ - t₀) z).1, w)) z.2)
      (fun τ => Q (fun w => f τ ((dShift (τ - t₀) u).1, w)) u.2)
      (G z.2) (G u.2) hz hu r hr
  have htrace := d_trace measurableSet_Icc t₀ A (dCost s t P R)
    hA (d_cost_meas hP hR s t) hcross
  have hcost := d_cost_bound hP hR hst (M := M) ENNReal.ofReal_ne_top hp
  have hh := htrace.trans (hcost.trans
    (mul_le_mul_right (add_le_add_right (mul_le_mul_right hrate M) (M * M)) 2))
  have hh' := mul_le_mul_right hh (2 : ℝ≥0∞)⁻¹
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul, one_mul] at hh'
  have he : ENNReal.ofReal (m ^ 2) = M * M := by
    rw [sq, ENNReal.ofReal_mul hm]
  rw [he]
  simp_rw [ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_mul (d_above_nonneg G _ _)]
  exact hh'

/-- (7.17), the bound along one direction, on a compact time interval. -/
theorem dense_one_direction {p Λ β m t₀ s t : ℝ} {u₀ : Vec3} {I : Set ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hp : 5 < p)
    (hΛ : 1 ≤ Λ) (hβ : 0 < β) (hm : 0 ≤ m) (hI : I.OrdConnected) (h₀ : t₀ ∈ I) (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ∈ I)
    (hf : IsSolution 1 p t₀ I f f₀)
    (hF : ∀ r ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (above (levelG Λ β u₀) (fun v => f r (x, v)) v)) ≤ ENNReal.ofReal m) :
    (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (|v 0 - w 0| *
      (above (levelG Λ β u₀) (fun v => f r (x, v)) v * above (levelG Λ β u₀) (fun v => f r (x, v)) w))) ≤
      ENNReal.ofReal (m ^ 2) +
        ENNReal.ofReal m * ∫⁻ r in Icc s t, ∫⁻ x : ℝ, collAbove (levelG Λ β u₀) (fun v => f r (x, v)) := by
  refine d_free_path_crossing (t₀ := t₀) hst hm (d_level_meas _ _ _)
    (d_level_nonneg (by linarith) β u₀) hf.meas ?_ ?_
    (d_mild_between hI h₀ hs ht hst hf) hF
  · intro r hr
    exact hf.nonneg r (hI.out h₀ ht ⟨hs.trans hr.1, hr.2⟩)
  · obtain ⟨W, hW⟩ := hf.bounded t ht
    intro r hr
    have hmr : Measurable (f r) :=
      hf.meas.comp (measurable_const.prodMk measurable_id)
    exact d_slice_first_integrable hp hmr (hW r ⟨hs.trans hr.1, hr.2⟩)

private lemma d_level_post {β : ℝ} (hβ : 0 < β) (Λ : ℝ) (u v w : Vec3)
    (σ : Sphere2) :
    levelG Λ β u (vPost v w σ.1) * levelG Λ β u (wPost v w σ.1) =
      levelG Λ β u v * levelG Λ β u w := by
  let θ : ℝ := 1 / (2 * β)
  let c : ℝ := (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hθ : 0 < θ := by unfold θ; positivity
  have hc : 0 < c := by unfold c; positivity
  have he : ∀ x : Vec3, levelG Λ β u x = Λ / c * maxwellian 1 u θ x := by
    intro x
    have hexp : -‖x - u‖ ^ 2 / (2 * θ) = -(β * ‖x - u‖ ^ 2) := by
      unfold θ
      field_simp
      <;> ring
    unfold levelG maxwellian
    rw [one_mul, hexp]
    change _ = Λ / c * (c * _)
    field_simp
  simp_rw [he]
  rw [mul_mul_mul_comm, maxwellian_mul_post, mul_mul_mul_comm]

private lemma d_post_above {G g : Vec3 → ℝ} (hG : ∀ v, 0 ≤ G v)
    (hg : ∀ v, 0 ≤ g v) (v w y z : Vec3) (hpost : G y * G z = G v * G w) :
    ENNReal.ofReal (above G g y * above G g z) ≤
      ENNReal.ofReal (above G g v * above G g w) +
      ENNReal.ofReal (above G g v * G w) +
      ENNReal.ofReal (G v * above G g w) + dJump G g y z v w := by
  have hF := d_above_nonneg G g
  by_cases hy : G y < g y
  · by_cases hz : G z < g z
    · have h₁ : above G g y = g y - G y :=
        max_eq_left (sub_nonneg.mpr hy.le)
      have h₂ : above G g z = g z - G z :=
        max_eq_left (sub_nonneg.mpr hz.le)
      have h₃ : above G g y * above G g z ≤ g y * g z - G y * G z := by
        rw [h₁, h₂]
        nlinarith [mul_nonneg (hG y) (sub_nonneg.mpr hz.le),
          mul_nonneg (hG z) (sub_nonneg.mpr hy.le)]
      have h₄ := mul_le_mul (d_above_add G g v) (d_above_add G g w)
        (hg w) (add_nonneg (hF v) (hG v))
      have h₅ : g y * g z - g v * g w ≤ |g v * g w - g y * g z| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have hreal : above G g y * above G g z ≤
          above G g v * above G g w + above G g v * G w +
          G v * above G g w + |g v * g w - g y * g z| := by
        linarith
      rw [dJump, if_pos hy]
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      rw [ENNReal.ofReal_add
        (add_nonneg (add_nonneg (mul_nonneg (hF v) (hF w))
          (mul_nonneg (hF v) (hG w))) (mul_nonneg (hG v) (hF w))) (abs_nonneg _),
        ENNReal.ofReal_add (add_nonneg (mul_nonneg (hF v) (hF w))
          (mul_nonneg (hF v) (hG w))) (mul_nonneg (hG v) (hF w)),
        ENNReal.ofReal_add (mul_nonneg (hF v) (hF w)) (mul_nonneg (hF v) (hG w))]
    · have hz' : above G g z = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hz))
      simp [hz']
  · have hy' : above G g y = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))
    simp [hy']

private noncomputable def dCos (v w : Vec3) : ℝ :=
  |v 0 - w 0| / ‖v - w‖

private lemma d_coord_le (v : Vec3) : |v 0| ≤ ‖v‖ := by
  have h := norm_sq_vec3 v
  have hsq : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  nlinarith [abs_nonneg (v 0), norm_nonneg v]

private lemma dCos_le (v w : Vec3) : dCos v w ≤ 1 := by
  unfold dCos
  by_cases h : v = w
  · simp [h]
  have hn : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  apply (div_le_iff₀ hn).2
  rw [one_mul]
  exact d_coord_le (v - w)

private lemma dCos_mul (v w : Vec3) :
    ‖v - w‖ * dCos v w = |v 0 - w 0| := by
  by_cases h : v = w
  · simp [h]
  have hn : ‖v - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  unfold dCos
  field_simp

private lemma dCos_post (v w : Vec3) (σ : Sphere2) (h : v ≠ w) :
    dCos (vPost v w σ.1) (wPost v w σ.1) = |σ.1 0| := by
  have hn : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hs : ‖σ.1‖ = 1 := by simpa [Sphere2] using σ.2
  have he : vPost v w σ.1 - wPost v w σ.1 = ‖v - w‖ • σ.1 := by
    unfold vPost wPost
    rw [add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
    congr 1
    ring
  have hc : vPost v w σ.1 0 - wPost v w σ.1 0 = ‖v - w‖ * σ.1 0 := by
    exact congrArg (fun x : Vec3 => x 0) he
  unfold dCos
  rw [hc, he, norm_smul, Real.norm_eq_abs, abs_of_pos hn, hs, mul_one,
    abs_mul, abs_of_pos hn]
  field_simp

private lemma d_abs_interval :
    (∫ x in (-1 : ℝ)..1, |x|) = 1 := by
  have hc : Continuous (fun x : ℝ => |x|) := by fun_prop
  have hneg : (∫ x in (-1 : ℝ)..0, |x|) = ∫ x in (-1 : ℝ)..0, -x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    exact abs_of_nonpos hx.2
  have hpos : (∫ x in (0 : ℝ)..1, |x|) = ∫ x in (0 : ℝ)..1, x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact abs_of_nonneg hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1),
    hneg, hpos, intervalIntegral.integral_neg]
  norm_num [integral_id]

private lemma d_abs_lintegral :
    (∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal |x|) = 1 := by
  have hc : Continuous (fun x : ℝ => |x|) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => |x|) (Ioo (-1) 1) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => abs_nonneg x)]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    d_abs_interval, ENNReal.ofReal_one]

private lemma d_sphere_mean :
    (∫⁻ σ : Sphere2, ENNReal.ofReal |σ.1 0| ∂sphereProb) = 1 / 2 := by
  have hn : stdBasis 0 ≠ 0 := by
    intro h
    have he := stdBasis_norm 0
    rw [h, norm_zero] at he
    norm_num at he
  have h := sphere_dot_uniform (stdBasis 0) hn
    (fun x : ℝ => ENNReal.ofReal |x|) (by fun_prop)
  simp only [inner_stdBasis_left, stdBasis_norm, div_one, d_abs_lintegral, mul_one] at h
  unfold sphereProb
  rw [lintegral_smul_measure, smul_eq_mul, sphereArea_univ_eq, h]
  have hπ := Real.pi_pos
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 4 * Real.pi),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4 * Real.pi)⁻¹)]
  have he : (4 * Real.pi)⁻¹ * (2 * Real.pi) = (2 : ℝ)⁻¹ := by
    field_simp
    <;> ring
  rw [he, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), one_div]
  norm_num

private lemma d_angular_average (F : Vec3 → ℝ) (v w : Vec3) :
    dKer F F v w = 2 * ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        (ENNReal.ofReal (dCos (vPost v w σ.1) (wPost v w σ.1)) *
          ENNReal.ofReal (F v * F w)) ∂sphereProb := by
  by_cases h : v = w
  · simp [h, dKer]
  simp_rw [fun σ : Sphere2 => dCos_post v w σ h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, d_sphere_mean]
  unfold dKer
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
  have h₂ : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc
    _ = (2 * (1 / 2) : ℝ≥0∞) *
        (ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (F v * F w)) := by rw [h₂, one_mul]
    _ = _ := by ring

private lemma d_exchange_direction {F : Vec3 → ℝ} (hF : Measurable F) :
    selfColl F = 2 * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        (ENNReal.ofReal (dCos v w) *
          ENNReal.ofReal (F (vPost v w σ.1) * F (wPost v w σ.1))) ∂sphereProb := by
  let H := fun v w y z : Vec3 => ENNReal.ofReal (dCos v w) * ENNReal.ofReal (F y * F z)
  have hH : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) =>
      H p.1.1 p.1.2 p.2.1 p.2.2) := by
    have h₁ := d_coord_meas.comp (measurable_fst.comp
      (measurable_fst : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => p.1)))
    have h₂ := d_coord_meas.comp (measurable_snd.comp
      (measurable_fst : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => p.1)))
    have habs : Measurable (fun x : ℝ => |x|) := by fun_prop
    unfold H dCos
    exact (((habs.comp (h₁.sub h₂)).div
      ((measurable_fst.comp measurable_fst).sub
        (measurable_snd.comp measurable_fst)).norm).ennreal_ofReal).mul
          (((hF.comp (measurable_fst.comp measurable_snd)).mul
            (hF.comp (measurable_snd.comp measurable_snd))).ennreal_ofReal)
  change selfColl F = 2 * ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ *
      H v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb
  rw [collision_exchange_lintegral H hH]
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  apply lintegral_congr
  intro v
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  apply lintegral_congr
  intro w
  exact d_angular_average F v w

private lemma d_exchange_jump {G g : Vec3 → ℝ} (hG : Measurable G) (hg : Measurable g) :
    (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ *
        dJump G g (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb) =
        collAbove G g := by
  have hH : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) =>
      dJump G g p.1.1 p.1.2 p.2.1 p.2.2) := by
    unfold dJump
    apply Measurable.ite
    · exact measurableSet_lt (hG.comp (measurable_fst.comp measurable_fst))
        (hg.comp (measurable_fst.comp measurable_fst))
    · fun_prop
    · exact measurable_const
  rw [← collision_exchange_lintegral (dJump G g) hH]
  exact dK_eq hG hg

private lemma d_direction_point {G g : Vec3 → ℝ} (hG : ∀ v, 0 ≤ G v)
    (hg : ∀ v, 0 ≤ g v) (v w y z : Vec3) (hpost : G y * G z = G v * G w) :
    ENNReal.ofReal ‖v - w‖ *
      (ENNReal.ofReal (dCos v w) * ENNReal.ofReal (above G g y * above G g z)) ≤
    dDir (above G g) v w + dExtra (above G g) G v w +
      ENNReal.ofReal ‖v - w‖ * dJump G g y z v w := by
  let F := above G g
  let R := ENNReal.ofReal ‖v - w‖
  let c := ENNReal.ofReal (dCos v w)
  have hc : c ≤ 1 := by
    simpa [c] using ENNReal.ofReal_le_ofReal (dCos_le v w)
  have hdir : R * (c * ENNReal.ofReal (F v * F w)) = dDir F v w := by
    unfold R c dDir
    rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), dCos_mul,
      ENNReal.ofReal_mul (abs_nonneg _)]
  have hker : R * ENNReal.ofReal (F v * G w) = dKer F G v w := by
    unfold R dKer
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
  have hker' : R * ENNReal.ofReal (G v * F w) = dKer G F v w := by
    unfold R dKer
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
  have h₁ := d_post_above hG hg v w y z hpost
  have hdrop : ∀ a : ℝ≥0∞, c * a ≤ a := by
    intro a
    simpa using mul_le_mul_left hc a
  change R * (c * ENNReal.ofReal (F y * F z)) ≤
    dDir F v w + dExtra F G v w + R * dJump G g y z v w
  calc
    _ ≤ R * (c * (ENNReal.ofReal (F v * F w) +
        ENNReal.ofReal (F v * G w) + ENNReal.ofReal (G v * F w) +
        dJump G g y z v w)) :=
      mul_le_mul_right (mul_le_mul_right h₁ c) R
    _ = R * (c * ENNReal.ofReal (F v * F w)) +
        R * (c * ENNReal.ofReal (F v * G w)) +
        R * (c * ENNReal.ofReal (G v * F w)) +
        R * (c * dJump G g y z v w) := by ring
    _ ≤ R * (c * ENNReal.ofReal (F v * F w)) +
        R * ENNReal.ofReal (F v * G w) +
        R * ENNReal.ofReal (G v * F w) + R * dJump G g y z v w :=
      add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right (hdrop _) R))
        (mul_le_mul_right (hdrop _) R)) (mul_le_mul_right (hdrop _) R)
    _ ≤ _ := by
      rw [hdir, hker, hker', add_assoc (dDir F v w)]
      apply add_le_add_left
      apply add_le_add_right
      unfold dExtra
      rw [two_mul]
      exact le_add_self

private lemma d_direction_integral {β Λ : ℝ} (hβ : 0 < β) (hΛ : 1 ≤ Λ)
    (u : Vec3) {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) :
    let G := levelG Λ β u
    let F := above G g
    selfColl F ≤ 2 * dPair volume volume (dDir F) +
      2 * collAbove G g + 2 * dPair volume volume (dExtra F G) := by
  intro G F
  have hG : Measurable G := d_level_meas _ _ _
  have hG0 : ∀ v, 0 ≤ G v := d_level_nonneg (by linarith) β u
  have hF : Measurable F := d_above_meas hG hg
  let A := fun v w : Vec3 => ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ * (ENNReal.ofReal (dCos v w) *
      ENNReal.ofReal (F (vPost v w σ.1) * F (wPost v w σ.1))) ∂sphereProb
  let B := fun v w : Vec3 => ∫⁻ σ : Sphere2,
    ENNReal.ofReal ‖v - w‖ *
      dJump G g (vPost v w σ.1) (wPost v w σ.1) v w ∂sphereProb
  have ha : selfColl F = 2 * dPair volume volume A := d_exchange_direction hF
  have hb : dPair volume volume B = collAbove G g := d_exchange_jump hG hg
  have hp : ∀ v w, A v w ≤ dDir F v w + dExtra F G v w + B v w := by
    intro v w
    let c := dDir F v w + dExtra F G v w
    have hc : (∫⁻ _ : Sphere2, c ∂sphereProb) = c := by simp
    change A v w ≤ c + B v w
    conv_rhs => lhs; rw [← hc]
    unfold A B
    rw [← lintegral_add_left measurable_const]
    apply lintegral_mono
    intro σ
    exact d_direction_point hG0 hg0 v w _ _ (d_level_post hβ Λ u v w σ)
  have h := dPair_three volume volume A (dDir F) (dExtra F G) B
    (dDir_meas hF) (dExtra_meas hF hG) hp
  rw [hb] at h
  rw [ha]
  refine (mul_le_mul_right h 2).trans_eq ?_
  ring

/-- (7.18) at one point `x`: all directions. The constant depends only on `β` and `u₀`. -/
theorem dense_all_directions {β : ℝ} (hβ : 0 < β) (u₀ : Vec3) :
    ∃ C ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      selfColl (above (levelG Λ β u₀) g) ≤
        2 * (∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (|v 0 - w 0| *
          (above (levelG Λ β u₀) g v * above (levelG Λ β u₀) g w))) +
        2 * collAbove (levelG Λ β u₀) g +
        ENNReal.ofReal (C * Λ) * ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG Λ β u₀) g v) := by
  obtain ⟨B, hB, hb⟩ := d_extra_bound hβ u₀
  refine ⟨2 * B, by linarith, ?_⟩
  intro Λ hΛ g hg hg0
  let G := levelG Λ β u₀
  let F := above G g
  have hF : Measurable F := d_above_meas (d_level_meas _ _ _) hg
  have hextra := hb Λ hΛ F hF (d_above_nonneg _ _)
  have h := d_direction_integral hβ hΛ u₀ hg hg0
  refine h.trans ?_
  apply add_le_add_right
  refine (mul_le_mul_right hextra 2).trans_eq ?_
  rw [show 2 * B * Λ = 2 * (B * Λ) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [dMoment]
  <;> ring

/-- The bound for `K` by the entropy production at one point `x`, with a free number `η > 0` in place of the Cauchy-Schwarz
inequality. The constant depends only on `β` and `u₀`. -/
theorem dense_dissipation {β : ℝ} (hβ : 0 < β) (u₀ : Vec3) :
    ∃ C ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) → ∀ η ∈ Ioc (0 : ℝ) 1,
      collAbove (levelG Λ β u₀) g ≤ ENNReal.ofReal (C / η) * entProd g +
        ENNReal.ofReal η * (selfColl (above (levelG Λ β u₀) g) +
          ENNReal.ofReal (C * Λ) * ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β u₀) g v)) := by
  obtain ⟨B, hB, hb⟩ := d_extra_bound hβ u₀
  refine ⟨max 8 B, by linarith [le_max_left (8 : ℝ) B], ?_⟩
  intro Λ hΛ g hg hg0 η hη
  let G := levelG Λ β u₀
  let T := above (levelG (Λ / 2) β u₀) g
  have hG : Measurable G := d_level_meas _ _ _
  have hTm : Measurable T := d_above_meas (d_level_meas _ _ _) hg
  have hG0 : ∀ v, 0 ≤ G v := d_level_nonneg (by linarith) β u₀
  have hT : T = above (fun v => G v / 2) g := by
    have he : levelG (Λ / 2) β u₀ = fun v => G v / 2 :=
      funext (d_level_half Λ β u₀)
    unfold T
    rw [he]
  have h := d_diss_integral hG hg hTm hG0 hg0 hT hη.1 hη.2
  rw [d_entProd_factor] at h
  refine h.trans (add_le_add ?_ ?_)
  · rw [← mul_assoc]
    apply mul_le_mul_left
    have he : 0 < η := hη.1
    have hf : ENNReal.ofReal (2 / η) * 4 = ENNReal.ofReal (8 / η) := by
      rw [show (8 : ℝ) / η = (2 / η) * 4 by ring,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) / η)]
      norm_num
    rw [hf]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left _ _) he.le)
  · apply mul_le_mul_right
    apply add_le_add_right
    refine (hb Λ hΛ T hTm (d_above_nonneg _ _)).trans ?_
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))) _

private lemma d_slice_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (t x : ℝ) : Measurable (fun v : Vec3 => f t (x, v)) :=
  hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma d_self_meas {G : Vec3 → ℝ} {f : ℝ → Phase → ℝ}
    (hG : Measurable G) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => selfColl (above G (fun v => f q.1 (q.2, v)))) := by
  have h : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
      ENNReal.ofReal (‖q.1.2 - q.2‖ *
        (above G (fun v => f q.1.1.1 (q.1.1.2, v)) q.1.2 *
         above G (fun v => f q.1.1.1 (q.1.1.2, v)) q.2))) := by
    have h₁ : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        f q.1.1.1 (q.1.1.2, q.1.2)) :=
      hf.comp (show Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        (q.1.1.1, (q.1.1.2, q.1.2))) by fun_prop)
    have h₂ : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        f q.1.1.1 (q.1.1.2, q.2)) :=
      hf.comp (show Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        (q.1.1.1, (q.1.1.2, q.2))) by fun_prop)
    unfold above
    fun_prop
  unfold selfColl
  exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' h)

private lemma d_dir_meas_param {G : Vec3 → ℝ} {f : ℝ → Phase → ℝ}
    (hG : Measurable G) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ =>
      dPair volume volume (dDir (above G (fun v => f q.1 (q.2, v))))) := by
  have h : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
      dDir (above G (fun v => f q.1.1.1 (q.1.1.2, v))) q.1.2 q.2) := by
    have h₁ : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        f q.1.1.1 (q.1.1.2, q.1.2)) :=
      hf.comp (show Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        (q.1.1.1, (q.1.1.2, q.1.2))) by fun_prop)
    have h₂ : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        f q.1.1.1 (q.1.1.2, q.2)) :=
      hf.comp (show Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 =>
        (q.1.1.1, (q.1.1.2, q.2))) by fun_prop)
    have h₃ : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 => q.1.2 0) :=
      d_coord_meas.comp (measurable_snd.comp measurable_fst)
    have h₄ : Measurable (fun q : ((ℝ × ℝ) × Vec3) × Vec3 => q.2 0) :=
      d_coord_meas.comp measurable_snd
    unfold dDir above
    fun_prop
  unfold dPair
  exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' h)

private lemma d_moment_meas_param {G : Vec3 → ℝ} {f : ℝ → Phase → ℝ}
    (hG : Measurable G) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => dMoment (above G (fun v => f q.1 (q.2, v)))) := by
  have h : Measurable (fun q : (ℝ × ℝ) × Vec3 =>
      ENNReal.ofReal ((1 + ‖q.2‖) *
        above G (fun v => f q.1.1 (q.1.2, v)) q.2)) := by
    have h₁ : Measurable (fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2)) :=
      hf.comp (show Measurable (fun q : (ℝ × ℝ) × Vec3 =>
        (q.1.1, (q.1.2, q.2))) by fun_prop)
    unfold above
    fun_prop
  unfold dMoment
  exact Measurable.lintegral_prod_right' h

private lemma dPair_three_on {J : Set ℝ} (hJ : MeasurableSet J)
    (k a b c : ℝ → ℝ → ℝ≥0∞)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (h : ∀ t ∈ J, ∀ x, k t x ≤ a t x + b t x + c t x) :
    dPair (volume.restrict J) volume k ≤
      dPair (volume.restrict J) volume a + dPair (volume.restrict J) volume b +
        dPair (volume.restrict J) volume c := by
  have h₁ : dPair (volume.restrict J) volume k ≤
      dPair (volume.restrict J) volume (fun t x => a t x + b t x + c t x) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hJ] with t ht
    exact lintegral_mono (h t ht)
  refine h₁.trans_eq ?_
  rw [dPair_add _ _ (fun t x => a t x + b t x) c (ha.add hb),
    dPair_add _ _ a b ha]

private lemma d_absorption {A B m Λ : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hm : 0 ≤ m) (hΛ : 1 ≤ Λ)
    {N K D W : ℝ≥0∞} (hN : N ≠ ⊤)
    (h₁ : N ≤ 2 * (ENNReal.ofReal (m ^ 2) + ENNReal.ofReal m * K) +
      ENNReal.ofReal (A * Λ) * W + 2 * K)
    (h₂ : K ≤ ENNReal.ofReal (B / (1 / (4 * (1 + m)))) * D +
      ENNReal.ofReal (1 / (4 * (1 + m))) *
        (N + ENNReal.ofReal (B * Λ) * W)) :
    N ≤ ENNReal.ofReal (4 + 16 * B + (2 * A + B)) *
      (ENNReal.ofReal (m ^ 2) + ENNReal.ofReal ((1 + m) ^ 2) * D +
        ENNReal.ofReal Λ * W) := by
  let C := 4 + 16 * B + (2 * A + B)
  let η := 1 / (4 * (1 + m))
  let S := 2 * (1 + m)
  have he : 0 < η := by unfold η; positivity
  have hs : 0 < S := by unfold S; positivity
  have hB0 : 0 ≤ B := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hC : 0 ≤ C := by unfold C; linarith
  have hsE : ENNReal.ofReal S = 2 * (1 + ENNReal.ofReal m) := by
    unfold S
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_add zero_le_one hm]
    norm_num
  have hse : 2 * ENNReal.ofReal S * ENNReal.ofReal η = 1 := by
    have hreal : 2 * S * η = 1 := by
      unfold S η
      field_simp
      <;> ring
    have h := congrArg ENNReal.ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * S),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    norm_num at h
    exact h
  have hd : 2 * ENNReal.ofReal S * ENNReal.ofReal (B / η) ≤
      ENNReal.ofReal C * ENNReal.ofReal ((1 + m) ^ 2) := by
    have hreal : 2 * S * (B / η) = 16 * B * (1 + m) ^ 2 := by
      unfold S η
      field_simp
      <;> ring
    have hh : 2 * S * (B / η) ≤ C * (1 + m) ^ 2 := by
      rw [hreal]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)
    have hh' := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * S),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul hC] at hh'
    norm_num at hh'
    exact hh'
  have hw : 2 * ENNReal.ofReal (A * Λ) + ENNReal.ofReal (B * Λ) ≤
      ENNReal.ofReal C * ENNReal.ofReal Λ := by
    have hreal : 2 * (A * Λ) + B * Λ ≤ C * Λ := by
      rw [show 2 * (A * Λ) + B * Λ = (2 * A + B) * Λ by ring]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hΛ0
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul hC] at hh
    norm_num at hh
    exact hh
  have h4 : (4 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
    have hh := ENNReal.ofReal_le_ofReal (show (4 : ℝ) ≤ C by unfold C; linarith)
    rw [show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] at hh
    exact hh
  have h₃ : N ≤ 2 * ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (A * Λ) * W +
      ENNReal.ofReal S * K := by
    refine h₁.trans_eq ?_
    rw [hsE]
    ring
  have h₄ : N ≤ 2 * ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (A * Λ) * W +
      ENNReal.ofReal S * (ENNReal.ofReal (B / η) * D +
        ENNReal.ofReal η * (N + ENNReal.ofReal (B * Λ) * W)) :=
    h₃.trans (add_le_add_right (mul_le_mul_right h₂ _) _)
  apply (ENNReal.add_le_add_iff_left hN).mp
  calc
    N + N = 2 * N := (two_mul _).symm
    _ ≤ 2 * (2 * ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (A * Λ) * W +
        ENNReal.ofReal S * (ENNReal.ofReal (B / η) * D +
          ENNReal.ofReal η * (N + ENNReal.ofReal (B * Λ) * W))) :=
      mul_le_mul_right h₄ _
    _ = (2 * ENNReal.ofReal S * ENNReal.ofReal η) * N +
        (4 * ENNReal.ofReal (m ^ 2) +
          (2 * ENNReal.ofReal S * ENNReal.ofReal (B / η)) * D +
          (2 * ENNReal.ofReal (A * Λ) +
            (2 * ENNReal.ofReal S * ENNReal.ofReal η) * ENNReal.ofReal (B * Λ)) * W) := by
      ring
    _ = N + (4 * ENNReal.ofReal (m ^ 2) +
          (2 * ENNReal.ofReal S * ENNReal.ofReal (B / η)) * D +
          (2 * ENNReal.ofReal (A * Λ) + ENNReal.ofReal (B * Λ)) * W) := by
      rw [hse, one_mul, one_mul]
    _ ≤ N + (ENNReal.ofReal C * ENNReal.ofReal (m ^ 2) +
          (ENNReal.ofReal C * ENNReal.ofReal ((1 + m) ^ 2)) * D +
          (ENNReal.ofReal C * ENNReal.ofReal Λ) * W) :=
      add_le_add_right
        (add_le_add (add_le_add (mul_le_mul_left h4 _) (mul_le_mul_left hd _))
          (mul_le_mul_left hw _)) _
    _ = _ := by
      unfold C
      ring

private lemma d_self_mass_bound {F : Vec3 → ℝ} (hF : Measurable F)
    (hF0 : ∀ v, 0 ≤ F v) {P : ℝ≥0∞} (hP : P ≠ ⊤)
    (h : (∫⁻ v, ENNReal.ofReal (ang v * F v)) ≤ P) :
    selfColl F ≤ (2 * P) * ∫⁻ v, ENNReal.ofReal (F v) := by
  let k := fun v w : Vec3 =>
    ENNReal.ofReal (F v) * ENNReal.ofReal (ang w * F w)
  have ha : Measurable ang := by
    unfold ang angR
    fun_prop
  have hk : Measurable (Function.uncurry k) := by
    unfold Function.uncurry k
    fun_prop
  have hpoint : ∀ v w, dKer F F v w ≤ k v w + k w v := by
    intro v w
    have hn : ‖v - w‖ ≤ ang w + ang v := by
      linarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]
    have hp := mul_le_mul_of_nonneg_right hn (mul_nonneg (hF0 v) (hF0 w))
    have hr : ‖v - w‖ * (F v * F w) ≤
        F v * (ang w * F w) + F w * (ang v * F v) := by
      linarith
    unfold dKer k
    refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
    rw [ENNReal.ofReal_add
      (mul_nonneg (hF0 v) (mul_nonneg (ang_pos w).le (hF0 w)))
      (mul_nonneg (hF0 w) (mul_nonneg (ang_pos v).le (hF0 v))),
      ENNReal.ofReal_mul (hF0 v), ENNReal.ofReal_mul (hF0 w)]
  have he : dPair volume volume (fun v w => k w v) =
      dPair volume volume k := by
    unfold dPair
    exact (lintegral_lintegral_swap hk.aemeasurable).symm
  have hbound : dPair volume volume k ≤ P * ∫⁻ v, ENNReal.ofReal (F v) := by
    unfold dPair k
    rw [← lintegral_const_mul' _ _ hP]
    apply lintegral_mono
    intro v
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm P]
    exact mul_le_mul_right h _
  change dPair volume volume (dKer F F) ≤ _
  refine (dPair_mono volume volume hpoint).trans ?_
  rw [dPair_add _ _ k (fun v w => k w v) hk, he]
  refine (add_le_add hbound hbound).trans_eq ?_
  ring

private lemma d_compact_finite {p Λ β m t₀ s t : ℝ} {u : Vec3} {I : Set ℝ}
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hp : 5 < p) (hΛ : 1 ≤ Λ) (hI : I.OrdConnected) (h₀ : t₀ ∈ I)
    (hs : t₀ ≤ s) (ht : t ∈ I) (hf : IsSolution 1 p t₀ I f f₀)
    (hF : ∀ r ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v,
      ENNReal.ofReal (above (levelG Λ β u) (fun v => f r (x, v)) v)) ≤ ENNReal.ofReal m) :
    (∫⁻ r in Icc s t, ∫⁻ x : ℝ,
      selfColl (above (levelG Λ β u) (fun v => f r (x, v)))) ≠ ⊤ := by
  obtain ⟨W, hW⟩ := hf.bounded t ht
  let G := levelG Λ β u
  let F := fun (r x : ℝ) => above G (fun v => f r (x, v))
  let P := ENNReal.ofReal |W| *
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))
  have hP : P ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lintegral_ang_rpow_neg_lt_top (show 3 < p - 1 by linarith)).ne
  have hG : Measurable G := d_level_meas _ _ _
  have hG0 : ∀ v, 0 ≤ G v := d_level_nonneg (by linarith) β u
  have h2P : 2 * P ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hP
  have hslice : ∀ r ∈ Icc s t, (∫⁻ x : ℝ, selfColl (F r x)) ≤
      (2 * P) * ENNReal.ofReal m := by
    intro r hr
    have hr' : r ∈ Icc t₀ t := ⟨hs.trans hr.1, hr.2⟩
    have hnn := hf.nonneg r (hI.out h₀ ht hr')
    refine le_trans ?_ (mul_le_mul_right (hF r hr) (2 * P))
    rw [← lintegral_const_mul' _ _ h2P]
    apply lintegral_mono_ae
    filter_upwards [d_weighted_slice (hW r hr')] with x hx
    have hm : Measurable (F r x) :=
      d_above_meas hG (d_slice_meas hf.meas r x)
    refine d_self_mass_bound hm (d_above_nonneg _ _) hP ?_
    unfold P
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hx] with v hv
    rw [← ENNReal.ofReal_mul (abs_nonneg W)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (ang_pos v).le) hv
    exact (d_above_le (fun w => hnn (x, w)) hG0 v).trans (le_abs_self _)
  have hb : (∫⁻ r in Icc s t, ∫⁻ x : ℝ, selfColl (F r x)) ≤
      ∫⁻ _ in Icc s t, (2 * P) * ENNReal.ofReal m := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hslice r hr
  apply ne_top_of_le_ne_top _ hb
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top h2P ENNReal.ofReal_ne_top)
    isCompact_Icc.measure_lt_top.ne

open TopologicalSpace in
private lemma d_cofinal_seq (α : Type*) [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [TopologicalSpace.SeparableSpace α] (c : α) :
    ∃ u : ℕ → α, Monotone u ∧ (∀ n, c ≤ u n) ∧ ∀ x, ∃ n, x ≤ u n := by
  letI : Nonempty α := ⟨c⟩
  by_cases h : ∃ a : α, ∀ x, x ≤ a
  · obtain ⟨a, ha⟩ := h
    exact ⟨fun _ => a, monotone_const, fun _ => ha c, fun x => ⟨0, ha x⟩⟩
  push Not at h
  obtain ⟨u, hu⟩ := exists_dense_seq α
  let v : ℕ → α := Nat.rec c (fun n a => max a (u n))
  have he : ∀ n, v (n + 1) = max (v n) (u n) := fun _ => rfl
  have hv : Monotone v := by
    apply monotone_nat_of_le_succ
    intro n
    rw [he]
    exact le_max_left _ _
  refine ⟨v, hv, fun n => hv (Nat.zero_le n), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := h x
  have hy' : y ∈ closure (Set.range u) := hu y
  obtain ⟨z, hz, n, rfl⟩ :=
    mem_closure_iff.mp hy' (Ioi x) isOpen_Ioi hy
  refine ⟨n + 1, ?_⟩
  rw [he]
  exact (le_of_lt hz).trans (le_max_right _ _)

private lemma d_exhaust_interval {J : Set ℝ} (hJ : J.OrdConnected)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) {L : ℝ≥0∞}
    (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → (∫⁻ r in Icc s t, k r) ≤ L) :
    (∫⁻ r in J, k r) ≤ L := by
  rcases J.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  let c : J := ⟨x, hx⟩
  obtain ⟨b, hb, hcb, htop⟩ := d_cofinal_seq J c
  obtain ⟨a, ha, hac, hbot⟩ := d_cofinal_seq (OrderDual J) c
  let l : ℕ → J := fun n => OrderDual.ofDual (a n)
  let S := fun n : ℕ => Icc (l n).val (b n).val
  have hl : Antitone l := by
    intro i j hij
    exact ha hij
  have hS : Monotone S := by
    intro i j hij
    exact Icc_subset_Icc (show (l j).val ≤ (l i).val from hl hij)
      (show (b i).val ≤ (b j).val from hb hij)
  have hsub : ∀ n, S n ⊆ J := fun n => hJ.out (l n).property (b n).property
  have he : J = ⋃ n, S n := by
    ext y
    constructor
    · intro hy
      let q : J := ⟨y, hy⟩
      obtain ⟨i, hi⟩ := hbot (OrderDual.toDual q)
      obtain ⟨j, hj⟩ := htop q
      refine mem_iUnion.mpr ⟨max i j, ?_, ?_⟩
      · exact (show (l (max i j)).val ≤ (l i).val from
          hl (le_max_left _ _)).trans (show (l i).val ≤ y from hi)
      · exact (show y ≤ (b j).val from hj).trans
          (show (b j).val ≤ (b (max i j)).val from hb (le_max_right _ _))
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact hsub n hn
  have hm : MeasurableSet J := by
    rw [he]
    exact MeasurableSet.iUnion fun _ => measurableSet_Icc
  let f := fun n => (S n).indicator k
  have hf : ∀ n, Measurable (f n) := fun _ => hk.indicator measurableSet_Icc
  have hmono : Monotone f := by
    intro i j hij y
    by_cases hi : y ∈ S i
    · exact le_of_eq (by
        unfold f
        rw [Set.indicator_of_mem hi, Set.indicator_of_mem (hS hij hi)])
    · unfold f
      rw [Set.indicator_of_notMem hi]
      exact bot_le
  have he' : J.indicator k = fun y => ⨆ n, f n y := by
    funext y
    apply le_antisymm
    · by_cases hy : y ∈ J
      · have hy' := hy
        rw [he] at hy'
        obtain ⟨n, hn⟩ := mem_iUnion.mp hy'
        refine le_trans ?_ (le_iSup (fun n => f n y) n)
        unfold f
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hy]
        exact bot_le
    · apply iSup_le
      intro n
      unfold f
      by_cases hn : y ∈ S n
      · rw [Set.indicator_of_mem hn, Set.indicator_of_mem (hsub n hn)]
      · rw [Set.indicator_of_notMem hn]
        exact bot_le
  rw [← lintegral_indicator hm, he', lintegral_iSup hf hmono]
  apply iSup_le
  intro n
  unfold f
  rw [lintegral_indicator measurableSet_Icc]
  exact h _ (l n).property _ (b n).property
    ((show (l n).val ≤ x from hac n).trans
      (show x ≤ (b n).val from hcb n))

private lemma d_compact_estimate {β A B : ℝ} {u : Vec3}
    (hβ : 0 < β) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (ha : ∀ Λ ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      selfColl (above (levelG Λ β u) g) ≤
        2 * dPair volume volume (dDir (above (levelG Λ β u) g)) +
        2 * collAbove (levelG Λ β u) g +
        ENNReal.ofReal (A * Λ) * dMoment (above (levelG Λ β u) g))
    (hb : ∀ Λ ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      ∀ η ∈ Ioc (0 : ℝ) 1, collAbove (levelG Λ β u) g ≤
        ENNReal.ofReal (B / η) * entProd g +
        ENNReal.ofReal η * (selfColl (above (levelG Λ β u) g) +
          ENNReal.ofReal (B * Λ) * dMoment (above (levelG (Λ / 2) β u) g)))
    {p Λ m t₀ s t : ℝ} {I : Set ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hp : 5 < p) (hΛ : 1 ≤ Λ) (hm : 0 ≤ m) (hI : I.OrdConnected) (h₀ : t₀ ∈ I)
    (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ∈ I) (hf : IsSolution 1 p t₀ I f f₀)
    (hF : ∀ r ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v,
      ENNReal.ofReal (above (levelG Λ β u) (fun v => f r (x, v)) v)) ≤ ENNReal.ofReal m) :
    (∫⁻ r in Icc s t, ∫⁻ x : ℝ,
      selfColl (above (levelG Λ β u) (fun v => f r (x, v)))) ≤
      ENNReal.ofReal (4 + 16 * B + (2 * A + B)) *
        (ENNReal.ofReal (m ^ 2) +
          ENNReal.ofReal ((1 + m) ^ 2) *
            (∫⁻ r in Icc s t, ∫⁻ x : ℝ, entProd (fun v => f r (x, v))) +
          ENNReal.ofReal Λ * ∫⁻ r in Icc s t, ∫⁻ x : ℝ,
            dMoment (above (levelG (Λ / 2) β u) (fun v => f r (x, v)))) := by
  let μ := volume.restrict (Icc s t)
  let G := levelG Λ β u
  let H := levelG (Λ / 2) β u
  let g := fun (r x : ℝ) (v : Vec3) => f r (x, v)
  let F := fun r x => above G (g r x)
  let T := fun r x => above H (g r x)
  let n := fun r x => selfColl (F r x)
  let l := fun r x => dPair volume volume (dDir (F r x))
  let k := fun r x => collAbove G (g r x)
  let d := fun r x => entProd (g r x)
  let w := fun r x => dMoment (T r x)
  let η := 1 / (4 * (1 + m))
  have he : η ∈ Ioc (0 : ℝ) 1 := by
    constructor
    · unfold η
      positivity
    · unfold η
      rw [div_le_iff₀ (by positivity : 0 < 4 * (1 + m))]
      linarith
  have hG : Measurable G := d_level_meas _ _ _
  have hH : Measurable H := d_level_meas _ _ _
  have hn : Measurable (Function.uncurry n) := d_self_meas hG hf.meas
  have hl : Measurable (Function.uncurry l) := d_dir_meas_param hG hf.meas
  have hw : Measurable (Function.uncurry w) := d_moment_meas_param hH hf.meas
  have hgm : ∀ r x, Measurable (g r x) := d_slice_meas hf.meas
  have hg0 : ∀ r ∈ Icc s t, ∀ x v, 0 ≤ g r x v := by
    intro r hr x v
    exact hf.nonneg r (hI.out h₀ ht ⟨hs.trans hr.1, hr.2⟩) (x, v)
  have hmom : ∀ r x, dMoment (F r x) ≤ w r x := by
    intro r x
    apply lintegral_mono
    intro v
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (d_above_half (by linarith : 0 ≤ Λ) β u (g r x) v) (by positivity)
  have hdir : dPair μ volume l ≤
      ENNReal.ofReal (m ^ 2) + ENNReal.ofReal m * dPair μ volume k :=
    dense_one_direction hp hΛ hβ hm hI h₀ hs hst ht hf hF
  have h₁ : dPair μ volume n ≤
      2 * (ENNReal.ofReal (m ^ 2) + ENNReal.ofReal m * dPair μ volume k) +
        ENNReal.ofReal (A * Λ) * dPair μ volume w + 2 * dPair μ volume k := by
    have h := dPair_three_on measurableSet_Icc n
      (fun r x => 2 * l r x)
      (fun r x => ENNReal.ofReal (A * Λ) * w r x)
      (fun r x => 2 * k r x)
      (measurable_const.mul hl) (measurable_const.mul hw) (by
        intro r hr x
        have hh := ha Λ hΛ (g r x) (hgm r x) (hg0 r hr x)
        refine hh.trans ?_
        change 2 * l r x + 2 * k r x + ENNReal.ofReal (A * Λ) * dMoment (F r x) ≤ _
        rw [add_right_comm]
        exact add_le_add_left (add_le_add_right (mul_le_mul_right (hmom r x) _) _) _)
    rw [dPair_mul _ _ 2 (by norm_num), dPair_mul _ _ _ ENNReal.ofReal_ne_top,
      dPair_mul _ _ 2 (by norm_num)] at h
    exact h.trans (add_le_add_left (add_le_add_left (mul_le_mul_right hdir _) _) _)
  have h₂ : dPair μ volume k ≤
      ENNReal.ofReal (B / η) * dPair μ volume d +
        ENNReal.ofReal η * (dPair μ volume n + ENNReal.ofReal (B * Λ) * dPair μ volume w) := by
    have h := dPair_three_on measurableSet_Icc k
      (fun r x => ENNReal.ofReal η * n r x)
      (fun r x => (ENNReal.ofReal η * ENNReal.ofReal (B * Λ)) * w r x)
      (fun r x => ENNReal.ofReal (B / η) * d r x)
      (measurable_const.mul hn) (measurable_const.mul hw) (by
        intro r hr x
        have hh := hb Λ hΛ (g r x) (hgm r x) (hg0 r hr x) η he
        refine hh.trans_eq ?_
        change ENNReal.ofReal (B / η) * d r x +
          ENNReal.ofReal η * (n r x + ENNReal.ofReal (B * Λ) * w r x) = _
        ring)
    rw [dPair_mul _ _ _ ENNReal.ofReal_ne_top,
      dPair_mul _ _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      dPair_mul _ _ _ ENNReal.ofReal_ne_top] at h
    refine h.trans_eq ?_
    unfold μ
    ring
  have hfinite : dPair μ volume n ≠ ⊤ :=
    d_compact_finite hp hΛ hI h₀ hs ht hf hF
  exact d_absorption hA hB hm hΛ hfinite h₁ h₂

/-- **Lemma 7.7.** Let `f` be a solution on a time interval `I` that is bounded in `‖·‖_p` for some `p > 5`, and let `J` be a part of `I`
that is an interval. Let `m` be a bound for the mass of `F = (f - G)₊` at the times in `J`, and `F̃ = (f - G/2)₊`. Then the
collisions in `F` during `J` are at most `C (m² + (1 + m)² 𝖣 + Λ ∫_J ∫∫ (1 + |v|) F̃)`, where `𝖣` is the total entropy production in
`J` and `C` depends only on `β` and `u₀`. -/
theorem dense_gas {β : ℝ} (hβ : 0 < β) (u₀ : Vec3) :
    ∃ C ≥ (1 : ℝ), ∀ (p Λ m t₀ : ℝ) (I J : Set ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 5 < p → 1 ≤ Λ → 0 ≤ m →
      I.OrdConnected → t₀ ∈ I → J.OrdConnected → J ⊆ I ∩ Ici t₀ → IsSolution 1 p t₀ I f f₀ →
      (∀ t ∈ J, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (above (levelG Λ β u₀) (fun v => f t (x, v)) v)) ≤ ENNReal.ofReal m) →
      (∫⁻ t in J, ∫⁻ x : ℝ, selfColl (above (levelG Λ β u₀) (fun v => f t (x, v)))) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (m ^ 2) +
          ENNReal.ofReal ((1 + m) ^ 2) * (∫⁻ t in J, ∫⁻ x : ℝ, entProd (fun v => f t (x, v))) +
          ENNReal.ofReal Λ * ∫⁻ t in J, ∫⁻ x : ℝ, ∫⁻ v,
            ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β u₀) (fun v => f t (x, v)) v)) := by
  obtain ⟨A, hA, ha⟩ := dense_all_directions hβ u₀
  obtain ⟨B, hB, hb⟩ := dense_dissipation hβ u₀
  refine ⟨4 + 16 * B + (2 * A + B), by linarith, ?_⟩
  intro p Λ m t₀ I J f f₀ hp hΛ hm hI h₀ hJ hJI hf hF
  have hmeas : Measurable (fun t => ∫⁻ x : ℝ,
      selfColl (above (levelG Λ β u₀) (fun v => f t (x, v)))) :=
    Measurable.lintegral_prod_right' (d_self_meas (d_level_meas _ _ _) hf.meas)
  apply d_exhaust_interval hJ hmeas
  intro s hs t ht hst
  have hsub : Icc s t ⊆ J := hJ.out hs ht
  have hc := d_compact_estimate (u := u₀) hβ hA hB ha hb hp hΛ hm hI h₀
    (hJI hs).2 hst (hJI ht).1 hf (fun r hr => hF r (hsub hr))
  refine hc.trans ?_
  apply mul_le_mul_right
  apply add_le_add
  · apply add_le_add_right
    apply mul_le_mul_right
    exact lintegral_mono_set hsub
  · apply mul_le_mul_right
    exact lintegral_mono_set hsub

private lemma d_above_integrable {G f : Vec3 → ℝ} (hf : VelFin f)
    (hG : Measurable G) (hG0 : ∀ v, 0 ≤ G v) :
    Integrable (above G f) := by
  apply hf.integrable.mono' (d_above_meas hG hf.meas).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (d_above_nonneg G f v)]
  exact d_above_le hf.nonneg hG0 v

private lemma d_above_mass {G f : Vec3 → ℝ} (hf : VelFin f)
    (hG : Measurable G) (hG0 : ∀ v, 0 ≤ G v)
    (h : ∫ v, min (f v) (G v) ≤ dens f / 8) :
    7 / 8 * dens f ≤ ∫ v, above G f v := by
  have hi := d_above_integrable hf hG hG0
  have he : (fun v => min (f v) (G v)) = fun v => f v - above G f v := by
    funext v
    unfold above
    rcases le_total (f v) (G v) with hv | hv
    · rw [min_eq_left hv, max_eq_right (sub_nonpos.mpr hv), sub_zero]
    · rw [min_eq_right hv, max_eq_left (sub_nonneg.mpr hv)]
      ring
  rw [he, integral_sub hf.integrable hi] at h
  unfold dens at h ⊢
  linarith

private lemma d_outside_mass {G f : Vec3 → ℝ} (hf : VelFin f)
    (hG : Measurable G) (hG0 : ∀ v, 0 ≤ G v)
    (hρ : 0 < dens f) (hF : 7 / 8 * dens f ≤ ∫ v, above G f v)
    (v : Vec3) :
    dens f / 8 ≤ ∫ w in (Metric.closedBall v (bulkRadius f / 2))ᶜ, above G f w := by
  let S := Metric.closedBall v (bulkRadius f / 2)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hr := bulkRadius_pos hf.nonneg hρ
  have hn := not_isFull_of_lt hρ (show bulkRadius f / 2 < bulkRadius f by linarith) v
  have hsmall : (∫ w in S, f w) < 3 / 4 * dens f := lt_of_not_ge hn
  have hi := d_above_integrable hf hG hG0
  have hle : (∫ w in S, above G f w) ≤ ∫ w in S, f w := by
    exact integral_mono hi.integrableOn hf.integrable.integrableOn
      (d_above_le hf.nonneg hG0)
  have he : (∫ w in S, above G f w) + (∫ w in Sᶜ, above G f w) =
      ∫ w, above G f w := integral_add_compl hS hi
  change dens f / 8 ≤ ∫ w in Sᶜ, above G f w
  linarith

private lemma d_lower_inner {G f : Vec3 → ℝ} (hf : VelFin f)
    (hG : Measurable G) (hG0 : ∀ v, 0 ≤ G v)
    (hρ : 0 < dens f) (hF : 7 / 8 * dens f ≤ ∫ v, above G f v)
    (v : Vec3) :
    ENNReal.ofReal ((bulkRadius f / 2 * (dens f / 8)) * above G f v) ≤
      ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (above G f v * above G f w)) := by
  let S := (Metric.closedBall v (bulkRadius f / 2))ᶜ
  let F := above G f
  have hr := bulkRadius_pos hf.nonneg hρ
  have hF0 : ∀ w, 0 ≤ F w := d_above_nonneg _ _
  have hi : Integrable F := d_above_integrable hf hG hG0
  have hout : dens f / 8 ≤ ∫ w in S, F w := d_outside_mass hf hG hG0 hρ hF v
  have hc : 0 ≤ bulkRadius f / 2 * F v :=
    mul_nonneg (by positivity) (hF0 v)
  calc
    _ ≤ ENNReal.ofReal ((bulkRadius f / 2 * F v) * ∫ w in S, F w) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (bulkRadius f / 2 * F v) * (dens f / 8) := by unfold F; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hout hc
    _ = ∫⁻ w in S, ENNReal.ofReal ((bulkRadius f / 2 * F v) * F w) := by
      rw [← integral_const_mul]
      exact ofReal_integral_eq_lintegral_ofReal
        (hi.integrableOn.const_mul _) (Filter.Eventually.of_forall fun w => mul_nonneg hc (hF0 w))
    _ ≤ ∫⁻ w in S, ENNReal.ofReal (‖v - w‖ * (F v * F w)) := by
      apply lintegral_mono_ae
      have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
      filter_upwards [ae_restrict_mem hS] with w hw
      have hn : bulkRadius f / 2 < dist w v :=
        lt_of_not_ge (fun hh => hw (Metric.mem_closedBall.mpr hh))
      rw [dist_eq_norm, norm_sub_rev] at hn
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hn.le (mul_nonneg (hF0 v) (hF0 w))
    _ ≤ _ := lintegral_mono_set (subset_univ S) |>.trans_eq (by simp [F])

/-- (7.19): gas with a high density is counted in the left side of Lemma 7.7. If the part of `f` below the level has at most an
eighth of the mass, then `∫∫ |v - w| F F_* ≥ (7/128) ρ² r_b`. -/
theorem dense_lower {G f : Vec3 → ℝ} (hf : VelFin f) (hG : Measurable G) (hG0 : ∀ v, 0 ≤ G v)
    (h : ∫ v, min (f v) (G v) ≤ dens f / 8) :
    ENNReal.ofReal (7 / 128 * (dens f ^ 2 * bulkRadius f)) ≤ selfColl (above G f) := by
  have hρ0 : 0 ≤ dens f := integral_nonneg hf.nonneg
  rcases hρ0.eq_or_lt with hρ | hρ
  · rw [← hρ]
    simp
  have hF := d_above_mass hf hG hG0 h
  have hi := d_above_integrable hf hG hG0
  have hr := bulkRadius_pos hf.nonneg hρ
  have hc : 0 ≤ bulkRadius f / 2 * (dens f / 8) := by positivity
  calc
    _ ≤ ENNReal.ofReal ((bulkRadius f / 2 * (dens f / 8)) * ∫ v, above G f v) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (bulkRadius f / 2 * (dens f / 8)) * (7 / 8 * dens f) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hF hc
    _ = ∫⁻ v, ENNReal.ofReal ((bulkRadius f / 2 * (dens f / 8)) * above G f v) := by
      rw [← integral_const_mul]
      exact ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (Filter.Eventually.of_forall fun v => mul_nonneg hc (d_above_nonneg G f v))
    _ ≤ _ := lintegral_mono (d_lower_inner hf hG hG0 hρ hF)

private lemma d_log_level {β C₀ Λ a b : ℝ} (hC₀ : 0 < C₀)
    (hΛ : 0 < Λ) (hΛ' : (2 * C₀) ^ 2 ≤ Λ)
    (u v : Vec3) (hb : 0 < b)
    (hb' : b ≤ C₀ * Real.exp (-(2 * β * ‖v - u‖ ^ 2)))
    (ha : levelG (Λ / 2) β u v ≤ a) :
    0 < a ∧ Real.log Λ / 2 + β * ‖v - u‖ ^ 2 ≤ Real.log (a / b) := by
  have hlevel : 0 < levelG (Λ / 2) β u v := by
    unfold levelG
    positivity
  have ha0 := hlevel.trans_le ha
  have h₁ := Real.log_le_log hlevel ha
  have h₂ := Real.log_le_log hb hb'
  have h₃ := Real.log_le_log (by positivity : 0 < (2 * C₀) ^ 2) hΛ'
  unfold levelG at h₁
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_div hΛ.ne' (by norm_num), Real.log_exp] at h₁
  rw [Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp] at h₂
  rw [sq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hC₀.ne'] at h₃
  refine ⟨ha0, ?_⟩
  rw [Real.log_div ha0.ne' hb.ne']
  linarith

private lemma d_entropy_coercive {β L a b r : ℝ}
    (hβ : 0 < β) (hL : 4 ≤ L) (ha : 0 < a) (hb : 0 < b)
    (hlog : L / 2 + β * r ^ 2 ≤ Real.log (a / b)) :
    (L + β * r ^ 2) * a ≤ 4 * relDensity a b := by
  have h₁ := mul_le_mul_of_nonneg_right hlog ha.le
  have h₂ := mul_le_mul_of_nonneg_right hL ha.le
  have h₃ := mul_nonneg (mul_nonneg hβ.le (sq_nonneg r)) ha.le
  unfold relDensity
  linarith

private lemma d_sqrt_weight {β L : ℝ} (hβ : 0 < β) (hL : 4 ≤ L) (u v : Vec3) :
    Real.sqrt L * (1 + ‖v‖) ≤
      (2 + ‖u‖ + β⁻¹) * (L + β * ‖v - u‖ ^ 2) := by
  have hL0 : 0 ≤ L := by linarith
  have hs := Real.sqrt_nonneg L
  have hs₂ := Real.sq_sqrt hL0
  have hsL : Real.sqrt L ≤ L := by
    nlinarith [sq_nonneg (Real.sqrt L - 1)]
  have hnorm : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - u) u
  have hcross : Real.sqrt L * ‖v - u‖ ≤ β⁻¹ * L + β * ‖v - u‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ hβ).mp
    rw [mul_add, ← mul_assoc β β⁻¹, mul_inv_cancel₀ hβ.ne', one_mul]
    nlinarith [sq_nonneg (Real.sqrt L - β * ‖v - u‖),
      mul_nonneg (mul_nonneg hβ.le hs) (norm_nonneg (v - u))]
  have hweight : 0 ≤ β * ‖v - u‖ ^ 2 := mul_nonneg hβ.le (sq_nonneg _)
  have hi : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.le
  calc
    _ ≤ Real.sqrt L * (1 + (‖v - u‖ + ‖u‖)) :=
      mul_le_mul_of_nonneg_left (by linarith) hs
    _ = Real.sqrt L * (1 + ‖u‖) + Real.sqrt L * ‖v - u‖ := by ring
    _ ≤ L * (1 + ‖u‖) + (β⁻¹ * L + β * ‖v - u‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hsL (by positivity)) hcross
    _ ≤ _ := by
      nlinarith [mul_nonneg (norm_nonneg u) hweight, mul_nonneg hi hweight]

/-- The bounds for `m` and `m₁` in the text after Lemma 7.7, at one point: let `b ≤ C₀ e^{-2β |v - u₀|²}` be the value of a
Maxwellian. Where `a ≥ ½ G(v)` and `Λ` is large, `a` is at most `C (log Λ)⁻¹ h[a|b]` and `(1 + |v|) a` is at most
`C (log Λ)^{-1/2} h[a|b]`. -/
theorem level_entropy {β C₀ : ℝ} (hβ : 0 < β) (hC₀ : 0 < C₀) (u₀ : Vec3) :
    ∃ C ≥ (1 : ℝ), ∃ Λ₀ ≥ (2 : ℝ), ∀ Λ ≥ Λ₀, ∀ (v : Vec3) (a b : ℝ), 0 < b → b ≤ C₀ * Real.exp (-(2 * β * ‖v - u₀‖ ^ 2)) →
      levelG (Λ / 2) β u₀ v ≤ a →
        Real.log Λ * a ≤ C * relDensity a b ∧ Real.sqrt (Real.log Λ) * ((1 + ‖v‖) * a) ≤ C * relDensity a b := by
  let K := 2 + ‖u₀‖ + β⁻¹
  have hK : 1 ≤ K := by
    unfold K
    linarith [norm_nonneg u₀, inv_nonneg.mpr hβ.le]
  have hK0 : 0 ≤ K := by linarith
  refine ⟨4 * K, by linarith, max 2 (max (Real.exp 4) ((2 * C₀) ^ 2)),
    le_max_left _ _, ?_⟩
  intro Λ hΛ v a b hb hb' ha
  have hΛ₂ : 2 ≤ Λ := (le_max_left _ _).trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hΛexp : Real.exp 4 ≤ Λ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have hΛsq : (2 * C₀) ^ 2 ≤ Λ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hΛ)
  have hlog : 4 ≤ Real.log Λ := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hΛexp
  obtain ⟨ha0, hratio⟩ := d_log_level hC₀ hΛ0 hΛsq u₀ v hb hb' ha
  have hc := d_entropy_coercive hβ hlog ha0 hb hratio
  have hrel : 0 ≤ relDensity a b := relEntropy_integrand_nonneg ha0.le hb
  constructor
  · calc
      _ ≤ (Real.log Λ + β * ‖v - u₀‖ ^ 2) * a :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha0.le
      _ ≤ 4 * relDensity a b := hc
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hrel
  · calc
      _ = (Real.sqrt (Real.log Λ) * (1 + ‖v‖)) * a := by ring
      _ ≤ (K * (Real.log Λ + β * ‖v - u₀‖ ^ 2)) * a :=
        mul_le_mul_of_nonneg_right (d_sqrt_weight hβ hlog u₀ v) ha0.le
      _ = K * ((Real.log Λ + β * ‖v - u₀‖ ^ 2) * a) := by ring
      _ ≤ K * (4 * relDensity a b) := mul_le_mul_of_nonneg_left hc hK0
      _ = _ := by ring

end GasFollowsEuler

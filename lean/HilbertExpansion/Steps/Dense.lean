-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

public import GasFollowsEuler.Steps.TwoFlowDense

import Mathlib.Tactic

@[expose] public section

/-!
# Dense gas (Lemma 5.1)

The proof is the one of Lemma 7.7 of our earlier paper (TwoDense.lean). Only the bound of the collisions by the entropy production is new: it uses the
modified production `𝔇_ψ`. The private lemmas on measurability and on Gaussian weights are copies.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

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

private noncomputable def dD (ψ g : Vec3 → ℝ) (v w : Vec3) : ℝ≥0∞ :=
  ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
    sqTerm (g v * g w) (g (vPost v w σ.1) * g (wPost v w σ.1)) (collDiff ψ v w σ.1 / 1) ∂sphereProb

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

/-- The logarithmic mean is positive and at most the arithmetic mean. -/
private lemma d_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b ∧ logMean a b ≤ (a + b) / 2 := by
  by_cases h : a = b
  · subst h
    have : logMean a a = a := by simp [logMean]
    rw [this]
    exact ⟨ha, by linarith⟩
  have hm : logMean a b = (b - a) / (Real.log b - Real.log a) := by
    unfold logMean
    simp [h, ha.not_ge, hb.not_ge]
  have hl : 0 < logMean a b := by
    rw [hm]
    rcases lt_or_gt_of_ne h with h1 | h1
    · exact div_pos (sub_pos.mpr h1) (sub_pos.mpr (Real.log_lt_log ha h1))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (Real.log_lt_log hb h1))
  refine ⟨hl, ?_⟩
  have h2 := two_mul_sub_sq_le_entropy_prod ha hb
  have hn : Real.log b - Real.log a ≠ 0 := by
    intro h0
    rw [hm, h0, div_zero] at hl
    exact lt_irrefl _ hl
  have h3 : (a - b) * Real.log (a / b) * logMean a b = (b - a) ^ 2 := by
    rw [Real.log_div ha.ne' hb.ne', hm]; field_simp; ring
  have h4 : 0 < (b - a) ^ 2 := by
    have : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    positivity
  have h5 : 0 < (a - b) * Real.log (a / b) := by
    by_contra h6
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h6) hl.le
    linarith
  refine le_of_mul_le_mul_left ?_ h5
  rw [h3]
  nlinarith only [h2]

/-- `|b - a|` is bounded by a small part of `a` and the square in `𝔇_ψ`, if `|δ|` is small. -/
private lemma d_diss_real {a b η δ : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < η) (he' : η ≤ 1) (hδ : |δ| ≤ η / 4) :
    |b - a| ≤ η * a + (2 / η) * ((b - a - logMean a b * δ) ^ 2 / logMean a b) := by
  obtain ⟨hl, hl'⟩ := d_logMean ha hb
  obtain ⟨m, hm⟩ : ∃ m, m = logMean a b := ⟨_, rfl⟩
  rw [← hm] at hl hl' ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = b - a - m * δ := ⟨_, rfl⟩
  rw [← hz]
  have h1 : |b - a| ≤ |z| + m * (η / 4) := by
    have e : b - a = z + m * δ := by rw [hz]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left hδ hl.le
  have h2 : |z| ≤ z ^ 2 / m / η + m * (η / 4) := by
    have e : 0 ≤ (|z| - m * η / 2) ^ 2 / (m * η) := by positivity
    have e2 : (|z| - m * η / 2) ^ 2 / (m * η) = z ^ 2 / m / η - |z| + m * (η / 4) := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  have h3 : m ≤ a + |b - a| / 2 := by
    have := le_abs_self (b - a)
    linarith
  have h4 : m * (η / 2) ≤ (a + |b - a| / 2) * (η / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : |b - a| / 2 * (η / 2) ≤ |b - a| / 4 := by
    have := mul_le_mul_of_nonneg_left he' (abs_nonneg (b - a))
    linarith
  have h6 : 0 ≤ z ^ 2 / m / η := by positivity
  have h7 : 0 ≤ η * a := by positivity
  have e8 : 2 / η * (z ^ 2 / m) = 2 * (z ^ 2 / m / η) := by field_simp
  rw [e8]
  linarith

private lemma d_diss_enn {a b η δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 < η) (he' : η ≤ 1) (hδ : |δ| ≤ η / 4) :
    ENNReal.ofReal |b - a| ≤ ENNReal.ofReal η * ENNReal.ofReal a +
      ENNReal.ofReal (2 / η) * sqTerm a b δ := by
  by_cases hz : a = 0 ∧ b = 0
  · simp [hz.1, hz.2]
  by_cases hn : a ≤ 0 ∨ b ≤ 0
  · have hp : ENNReal.ofReal (2 / η) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2 : ℝ) / η)).ne'
    simp [sqTerm, hz, hn, ENNReal.mul_top hp]
  push Not at hn
  have hl := (d_logMean hn.1 hn.2).1
  rw [sqTerm, if_neg hz, if_neg (by exact not_or.mpr ⟨not_le.mpr hn.1, not_le.mpr hn.2⟩),
    ← ENNReal.ofReal_mul he.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) / η),
    ← ENNReal.ofReal_add (mul_nonneg he.le ha) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (d_diss_real hn.1 hn.2 he he' hδ)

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
    {η δ : ℝ} (he : 0 < η) (he' : η ≤ 1) (hδ : |δ| ≤ η / 4) (v w y z : Vec3) :
    ENNReal.ofReal ‖v - w‖ * dJump G g v w y z ≤
      ENNReal.ofReal η * dKer (above G g) (above G g) v w +
      ENNReal.ofReal η * dExtra T G v w +
      ENNReal.ofReal (2 / η) *
        (ENNReal.ofReal ‖v - w‖ * sqTerm (g v * g w) (g y * g z) δ) := by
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
    have h₂ := d_diss_enn (mul_nonneg (hg v) (hg w)) (mul_nonneg (hg y) (hg z)) he he' hδ
    calc
      _ ≤ ENNReal.ofReal ‖v - w‖ *
          (ENNReal.ofReal η * ENNReal.ofReal (g v * g w) +
           ENNReal.ofReal (2 / η) * sqTerm (g v * g w) (g y * g z) δ) :=
        mul_le_mul_right h₂ _
      _ = ENNReal.ofReal η *
            (ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal (g v * g w)) +
          ENNReal.ofReal (2 / η) *
            (ENNReal.ofReal ‖v - w‖ * sqTerm (g v * g w) (g y * g z) δ) := by ring
      _ ≤ ENNReal.ofReal η *
            (dKer (above G g) (above G g) v w + dExtra T G v w) +
          ENNReal.ofReal (2 / η) *
            (ENNReal.ofReal ‖v - w‖ * sqTerm (g v * g w) (g y * g z) δ) :=
        add_le_add_left (mul_le_mul_right h₁ _) _
      _ = _ := by rw [mul_add]
  · simp [dJump, hv]

private lemma d_diss_pair {G T g ψ : Vec3 → ℝ} (hG : ∀ v, 0 ≤ G v)
    (hg : ∀ v, 0 ≤ g v) (hT : T = above (fun v => G v / 2) g)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1) (v w : Vec3) (hψ : ∀ σ : Sphere2, |collDiff ψ v w σ.1| ≤ η / 4) :
    dK G g v w ≤
      ENNReal.ofReal η * dKer (above G g) (above G g) v w +
      ENNReal.ofReal η * dExtra T G v w +
      ENNReal.ofReal (2 / η) * dD ψ g v w := by
  unfold dK dD
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let c := ENNReal.ofReal η * dKer (above G g) (above G g) v w +
    ENNReal.ofReal η * dExtra T G v w
  have hc : (∫⁻ _ : Sphere2, c ∂sphereProb) = c := by simp
  change _ ≤ c + _
  conv_rhs => lhs; rw [← hc]
  rw [← lintegral_add_left measurable_const]
  exact lintegral_mono fun σ =>
    d_diss_point hG hg hT he he' (by rw [div_one]; exact hψ σ) v w (vPost v w σ.1) (wPost v w σ.1)

private lemma d_diss_integral {G T g ψ : Vec3 → ℝ} (hGm : Measurable G)
    (hgm : Measurable g) (hTm : Measurable T) (hG : ∀ v, 0 ≤ G v)
    (hg : ∀ v, 0 ≤ g v) (hT : T = above (fun v => G v / 2) g)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1) (hψ : ∀ (v w : Vec3) (σ : Sphere2), |collDiff ψ v w σ.1| ≤ η / 4) :
    collAbove G g ≤ ENNReal.ofReal (2 / η) * dPair volume volume (dD ψ g) +
      ENNReal.ofReal η * (selfColl (above G g) + dPair volume volume (dExtra T G)) := by
  have hF := d_above_meas hGm hgm
  have h := dPair_three volume volume (dK G g)
    (fun v w => ENNReal.ofReal η * dKer (above G g) (above G g) v w)
    (fun v w => ENNReal.ofReal η * dExtra T G v w)
    (fun v w => ENNReal.ofReal (2 / η) * dD ψ g v w)
    (measurable_const.mul (dKer_meas hF hF))
    (measurable_const.mul (dExtra_meas hTm hGm))
    (fun v w => d_diss_pair hG hg hT he he' v w (hψ v w))
  rw [dK_eq hGm hgm,
    dPair_mul _ _ _ ENNReal.ofReal_ne_top,
    dPair_mul _ _ _ ENNReal.ofReal_ne_top,
    dPair_mul _ _ _ ENNReal.ofReal_ne_top] at h
  refine h.trans_eq ?_
  change _ = ENNReal.ofReal (2 / η) * dPair volume volume (dD ψ g) +
    ENNReal.ofReal η * (dPair volume volume (dKer (above G g) (above G g)) +
      dPair volume volume (dExtra T G))
  ring

private lemma d_entProd_factor (ψ g : Vec3 → ℝ) :
    dPair volume volume (dD ψ g) = 4 * prodψ ψ g := by
  change dPair volume volume (dD ψ g) =
    4 * ((1 / 4 : ℝ≥0∞) * dPair volume volume (dD ψ g))
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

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

private lemma dense_dissipation_corr {β : ℝ} (hβ : 0 < β) (u₀ : Vec3) :
    ∃ C ≥ (1 : ℝ), ∀ Λ ≥ (1 : ℝ), ∀ g ψ : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) → ∀ η ∈ Ioc (0 : ℝ) 1,
      (∀ (v w : Vec3) (σ : Sphere2), |collDiff ψ v w σ.1| ≤ η / 4) →
      collAbove (levelG Λ β u₀) g ≤ ENNReal.ofReal (C / η) * prodψ ψ g +
        ENNReal.ofReal η * (selfColl (above (levelG Λ β u₀) g) +
          ENNReal.ofReal (C * Λ) * ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β u₀) g v)) := by
  obtain ⟨B, hB, hb⟩ := d_extra_bound hβ u₀
  refine ⟨max 8 B, by linarith [le_max_left (8 : ℝ) B], ?_⟩
  intro Λ hΛ g ψ hg hg0 η hη hψ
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
  have h := d_diss_integral hG hg hTm hG0 hg0 hT hη.1 hη.2 hψ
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

private lemma d_compact_estimate {β A B : ℝ} {u : Vec3}
    (hβ : 0 < β) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (ha : ∀ Λ ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      selfColl (above (levelG Λ β u) g) ≤
        2 * dPair volume volume (dDir (above (levelG Λ β u) g)) +
        2 * collAbove (levelG Λ β u) g +
        ENNReal.ofReal (A * Λ) * dMoment (above (levelG Λ β u) g))
    (hb : ∀ Λ ≥ (1 : ℝ), ∀ g ψ : Vec3 → ℝ, Measurable g → (∀ v, 0 ≤ g v) →
      ∀ η ∈ Ioc (0 : ℝ) 1, (∀ (v w : Vec3) (σ : Sphere2), |collDiff ψ v w σ.1| ≤ η / 4) → collAbove (levelG Λ β u) g ≤
        ENNReal.ofReal (B / η) * prodψ ψ g +
        ENNReal.ofReal η * (selfColl (above (levelG Λ β u) g) +
          ENNReal.ofReal (B * Λ) * dMoment (above (levelG (Λ / 2) β u) g)))
    {p Λ m t₀ s t : ℝ} {I : Set ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {ψ : ℝ → ℝ → Vec3 → ℝ}
    (hp : 5 < p) (hΛ : 1 ≤ Λ) (hm : 0 ≤ m) (hI : I.OrdConnected) (h₀ : t₀ ∈ I)
    (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ∈ I) (hf : IsSolution 1 p t₀ I f f₀)
    (hF : ∀ r ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v,
      ENNReal.ofReal (above (levelG Λ β u) (fun v => f r (x, v)) v)) ≤ ENNReal.ofReal m)
    (hψ : ∀ r ∈ Icc s t, ∀ (x : ℝ) (v w : Vec3) (σ : Sphere2), |collDiff (ψ r x) v w σ.1| ≤ 1 / (4 * (1 + m)) / 4) :
    (∫⁻ r in Icc s t, ∫⁻ x : ℝ,
      selfColl (above (levelG Λ β u) (fun v => f r (x, v)))) ≤
      ENNReal.ofReal (4 + 16 * B + (2 * A + B)) *
        (ENNReal.ofReal (m ^ 2) +
          ENNReal.ofReal ((1 + m) ^ 2) *
            (∫⁻ r in Icc s t, ∫⁻ x : ℝ, prodψ (ψ r x) (fun v => f r (x, v))) +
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
  let d := fun r x => prodψ (ψ r x) (g r x)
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
        have hh := hb Λ hΛ (g r x) (ψ r x) (hgm r x) (hg0 r hr x) η he (hψ r hr x)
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

/-- **Lemma 5.1.** The number `m` bounds the mass above the level `Λ e^{-β|v|²}`, and `η` bounds `|Δψ|`. The interval is `[t₀, T]`. -/
theorem lemma_5_1 {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ (1 : ℝ), ∃ c₀ > (0 : ℝ), ∀ (p Λ m η t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (ψ : ℝ → ℝ → Vec3 → ℝ), 6 < p → 1 ≤ Λ → 0 ≤ m →
      0 ≤ η → (1 + m) * η ≤ c₀ → t₀ ≤ T → IsSolution 1 p t₀ (Icc t₀ T) f f₀ → Measurable (fun q : (ℝ × ℝ) × Vec3 => ψ q.1.1 q.1.2 q.2) →
      (∃ b, ∀ t x v, |ψ t x v| ≤ b) → (∀ t ∈ Icc t₀ T, ∀ (x : ℝ) (v w : Vec3) (σ : Sphere2), |collDiff (ψ t x) v w σ.1| ≤ η) →
      (∀ t ∈ Icc t₀ T, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (above (levelG Λ β 0) (fun v => f t (x, v)) v)) ≤ ENNReal.ofReal m) →
      (∫⁻ t in Icc t₀ T, ∫⁻ x : ℝ, selfColl (above (levelG Λ β 0) (fun v => f t (x, v)))) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (m ^ 2) +
          ENNReal.ofReal ((1 + m) ^ 2) * (∫⁻ t in Icc t₀ T, ∫⁻ x : ℝ, prodψ (ψ t x) (fun v => f t (x, v))) +
          ENNReal.ofReal ((1 + m) * Λ) * ∫⁻ t in Icc t₀ T, ∫⁻ x : ℝ, ∫⁻ v,
            ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) (fun v => f t (x, v)) v)) := by
  obtain ⟨A, hA, ha⟩ := dense_all_directions hβ 0
  obtain ⟨B, hB, hb⟩ := dense_dissipation_corr hβ 0
  refine ⟨4 + 16 * B + (2 * A + B), by linarith, 1 / 16, by norm_num, ?_⟩
  intro p Λ m η t₀ T f f₀ ψ hp hΛ hm hη hsmall ht hf _ _ hψ hF
  have hm1 : 0 < 1 + m := by linarith
  have hψ' : ∀ r ∈ Icc t₀ T, ∀ (x : ℝ) (v w : Vec3) (σ : Sphere2), |collDiff (ψ r x) v w σ.1| ≤ 1 / (4 * (1 + m)) / 4 := by
    intro r hr x v w σ
    refine (hψ r hr x v w σ).trans ?_
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have hc := d_compact_estimate (u := 0) hβ hA hB ha hb (show 5 < p by linarith) hΛ hm ordConnected_Icc ⟨le_rfl, ht⟩ le_rfl ht ⟨ht, le_rfl⟩ hf hF hψ'
  refine hc.trans (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) _)
  exact le_mul_of_one_le_left (by linarith) (by linarith)

end HilbertExpansion

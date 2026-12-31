-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBulk

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Tactic

@[expose] public section

/-!
# The gain term is less singular than the gas (Step 3 in the proof of Lemma 7.2)

The operator `𝖳_w` with `Q⁺(g, k) = ∫ g(w) 𝖳_w k dw`, and the formula (7.7): the norm of `𝖳_w k` in `L²` does not depend
on `w`, and it is the Coulomb energy of `k`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

set_option maxHeartbeats 1600000

set_option maxRecDepth 4096

/-- `cos θ e₁(ω) + sin θ e₂(ω)`, a unit vector in the plane `ω^⊥` for a unit vector `ω`. For `ω : Sphere2` it is
`orthoDir ω θ`. -/
noncomputable def planeDir (ω : Vec3) (θ : ℝ) : Vec3 := Real.cos θ • orthoE1 ω + Real.sin θ • orthoE2 ω

/-- The integral of `k` over the plane through `z` that is orthogonal to the unit vector `ω`, in polar coordinates. -/
noncomputable def planeInt (ω : Vec3) (k : Vec3 → ℝ) (z : Vec3) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * k (z + r • planeDir ω θ))

/-- `𝖳_w k(z) = (π |z - w|)⁻¹ ∫_{(z - w)^⊥} k(z + y) dy`. -/
noncomputable def gainT (w : Vec3) (k : Vec3 → ℝ) (z : Vec3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi * ‖z - w‖)⁻¹ * planeInt (‖z - w‖⁻¹ • (z - w)) k z

private lemma measurable_planeDir_aux {X : Type*} [MeasurableSpace X]
    {u : X → Vec3} {t : X → ℝ} (hu : Measurable u) (ht : Measurable t) :
    Measurable fun x => planeDir (u x) (t x) := by
  unfold planeDir
  exact ((Real.continuous_cos.measurable.comp ht).smul
    (measurable_orthoE1.comp hu)).add
    ((Real.continuous_sin.measurable.comp ht).smul (measurable_orthoE2.comp hu))

private lemma measurable_planeInt_aux {X : Type*} [MeasurableSpace X]
    {u z : X → Vec3} {k : Vec3 → ℝ} (hu : Measurable u) (hz : Measurable z)
    (hk : Measurable k) :
    Measurable fun x => planeInt (u x) k (z x) := by
  have hd : Measurable (fun p : (X × ℝ) × ℝ => planeDir (u p.1.1) p.1.2) :=
    measurable_planeDir_aux (by fun_prop) (by fun_prop)
  have hm : Measurable (fun p : (X × ℝ) × ℝ =>
      ENNReal.ofReal (p.2 * k (z p.1.1 + p.2 • planeDir (u p.1.1) p.1.2))) :=
    (measurable_snd.mul
      (hk.comp ((hz.comp (measurable_fst.comp measurable_fst)).add
        (measurable_snd.smul hd)))).ennreal_ofReal
  have ht : Measurable (fun p : X × ℝ =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * k (z p.1 + r • planeDir (u p.1) p.2))) :=
    Measurable.lintegral_prod_right hm
  unfold planeInt
  exact Measurable.lintegral_prod_right ht

private lemma measurable_gainT_comp_aux {X : Type*} [MeasurableSpace X]
    {k : Vec3 → ℝ} (hk : Measurable k) {w z : X → Vec3}
    (hw : Measurable w) (hz : Measurable z) :
    Measurable (fun x => gainT (w x) k (z x)) := by
  unfold gainT
  apply Measurable.mul
  · fun_prop
  · exact measurable_planeInt_aux (by fun_prop) hz hk

theorem measurable_gainT {k : Vec3 → ℝ} (hk : Measurable k) : Measurable fun q : Vec3 × Vec3 => gainT q.1 k q.2 := by
  unfold gainT
  apply Measurable.mul
  · fun_prop
  · exact measurable_planeInt_aux (by fun_prop) measurable_snd hk

private lemma orthoE1_neg_aux (u : Vec3) : orthoE1 (-u) = orthoE1 u := by
  simp [orthoE1, inner_neg_right, neg_smul, smul_neg]

private lemma orthoE2_neg_aux (u : Vec3) : orthoE2 (-u) = -orthoE2 u := by
  unfold orthoE2
  rw [orthoE1_neg_aux]
  ext i
  fin_cases i <;>
    simp [cross3_apply_0, cross3_apply_1, cross3_apply_2] <;> ring

private lemma planeDir_neg_aux (u : Vec3) (t : ℝ) :
    planeDir (-u) t = planeDir u (2 * Real.pi - t) := by
  simp [planeDir, orthoE1_neg_aux, orthoE2_neg_aux, Real.cos_sub, Real.sin_sub,
    Real.cos_two_pi, Real.sin_two_pi, neg_smul, smul_neg]

private lemma lintegral_preserving_aux {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (hT : MeasurePreserving T μ ν)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (T x) ∂μ) = ∫⁻ y, f y ∂ν := by
  rw [← lintegral_map hf hT.measurable, hT.map_eq]

private lemma reflect_lintegral_aux (a : ℝ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hst : ∀ x : ℝ, a - x ∈ S ↔ x ∈ T)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in T, f (a - x)) = ∫⁻ y in S, f y := by
  let R : ℝ ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := by intro x y; simp [add_comm]
      map_smul' := by intro c x; simp
      norm_map' := norm_neg }
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    R.measurePreserving
  have hm : MeasurePreserving (fun x : ℝ => a - x) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) a).comp hneg
  rw [← lintegral_indicator hT, ← lintegral_indicator hS,
    ← lintegral_preserving_aux hm (hf.indicator hS)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx, indicator_of_mem ((hst x).mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hst x).mp hx)]

private lemma planeInt_neg_aux (u : Vec3) {k : Vec3 → ℝ} (hk : Measurable k) (z : Vec3) :
    planeInt (-u) k z = planeInt u k z := by
  let f : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * k (z + r • planeDir u t))
  have hf : Measurable f := by
    have hd : Measurable (fun p : ℝ × ℝ => planeDir u p.1) :=
      measurable_planeDir_aux measurable_const measurable_fst
    have hm : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.2 * k (z + p.2 • planeDir u p.1))) :=
      (measurable_snd.mul
        (hk.comp (measurable_const.add (measurable_snd.smul hd)))).ennreal_ofReal
    unfold f
    exact Measurable.lintegral_prod_right hm
  have he : ∀ x : ℝ, 2 * Real.pi - x ∈ Ioo (0 : ℝ) (2 * Real.pi) ↔
      x ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro x
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  unfold planeInt
  simp_rw [planeDir_neg_aux]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact reflect_lintegral_aux (2 * Real.pi) measurableSet_Ioo measurableSet_Ioo he f hf

private noncomputable def collisionPair (v : Vec3) (p : Vec3 × Sphere2) : Vec3 × Vec3 :=
  (vPost v p.1 p.2.1, wPost v p.1 p.2.1)

private noncomputable def collisionPush (v : Vec3) : Measure (Vec3 × Vec3) :=
  (((volume : Measure Vec3).prod sphereProb).withDensity
    (fun p : Vec3 × Sphere2 => ENNReal.ofReal ‖v - p.1‖)).map (collisionPair v)

private noncomputable def radialPair (v : Vec3) (p : Sphere2 × ℝ × ℝ × ℝ) : Vec3 × Vec3 :=
  (v + p.2.2.1 • p.1.1, v + p.2.2.2 • orthoDir p.1 p.2.1)

private noncomputable def radialBase : Measure (Sphere2 × ℝ × ℝ × ℝ) :=
  sphereArea.prod ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))

private noncomputable def radialPush (v : Vec3) : Measure (Vec3 × Vec3) :=
  ENNReal.ofReal (1 / Real.pi) •
    ((radialBase.withDensity
      (fun p : Sphere2 × ℝ × ℝ × ℝ => ENNReal.ofReal (p.2.2.1 * p.2.2.2))).map (radialPair v))

private lemma measurable_collisionPair (v : Vec3) : Measurable (collisionPair v) := by
  unfold collisionPair vPost wPost
  fun_prop

private lemma measurable_radialPair (v : Vec3) : Measurable (radialPair v) := by
  have hd : Measurable (fun p : Sphere2 × ℝ × ℝ × ℝ => orthoDir p.1 p.2.1) :=
    measurable_planeDir_aux
      (u := fun p : Sphere2 × ℝ × ℝ × ℝ => p.1.1)
      (t := fun p : Sphere2 × ℝ × ℝ × ℝ => p.2.1)
      (by fun_prop) (by fun_prop)
  unfold radialPair
  fun_prop

private lemma lintegral_four_aux {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (τ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ]
    (F : A × B × C × D → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂μ.prod (ν.prod (ρ.prod τ))) =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ d, F (a, b, c, d) ∂τ ∂ρ ∂ν ∂μ := by
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro a
  have hb : Measurable (fun p : B × C × D => F (a, p)) := by fun_prop
  rw [lintegral_prod _ hb.aemeasurable]
  apply lintegral_congr
  intro b
  have hc : Measurable (fun p : C × D => F (a, b, p)) := by fun_prop
  rw [lintegral_prod _ hc.aemeasurable]

private lemma collisionPush_eval (v : Vec3) (F : Vec3 × Vec3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂collisionPush v) =
      ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1, wPost v w σ.1) ∂sphereProb := by
  have hm := measurable_collisionPair v
  have hd : Measurable (fun p : Vec3 × Sphere2 => ENNReal.ofReal ‖v - p.1‖) := by fun_prop
  have hc : Measurable (fun a : Vec3 × Sphere2 => F (collisionPair v a)) :=
    hF.comp hm
  unfold collisionPush
  rw [lintegral_map hF hm, lintegral_withDensity_eq_lintegral_mul _ hd hc]
  exact lintegral_prod _ (hd.mul hc).aemeasurable

private lemma radialPush_eval (v : Vec3) (F : Vec3 × Vec3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂radialPush v) =
      ENNReal.ofReal (1 / Real.pi) * ∫⁻ ω : Sphere2,
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Ioi (0 : ℝ),
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (s * r) *
            F (v + s • ω.1, v + r • orthoDir ω θ)) ∂sphereArea := by
  have hm := measurable_radialPair v
  have hd : Measurable (fun p : Sphere2 × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (p.2.2.1 * p.2.2.2)) := by fun_prop
  have hc : Measurable (fun a : Sphere2 × ℝ × ℝ × ℝ => F (radialPair v a)) :=
    hF.comp hm
  unfold radialPush
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hF hm,
    lintegral_withDensity_eq_lintegral_mul _ hd hc]
  unfold radialBase
  rw [lintegral_four_aux _ _ _ _ _ (hd.mul hc)] <;> rfl

private lemma collision_radial_rect (H : CitedInputs) (v : Vec3)
    (S T : Set Vec3) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    collisionPush v (S ×ˢ T) = radialPush v (S ×ˢ T) := by
  let g : Vec3 → ℝ := S.indicator (fun _ => 1)
  let k : Vec3 → ℝ := T.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  have hk : Measurable k := measurable_const.indicator hT
  have hg0 (x : Vec3) : 0 ≤ g x := by
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hk0 (x : Vec3) : 0 ≤ k x := by
    by_cases hx : x ∈ T <;> simp [k, hx]
  let F : Vec3 × Vec3 → ℝ≥0∞ := fun p => ENNReal.ofReal (g p.1 * k p.2)
  have hF : Measurable F :=
    ((hg.comp measurable_fst).mul (hk.comp measurable_snd)).ennreal_ofReal
  have hrect (μ : Measure (Vec3 × Vec3)) :
      μ (S ×ˢ T) = ∫⁻ p, F p ∂μ := by
    have he : F = (S ×ˢ T).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext p
      by_cases hs : p.1 ∈ S <;> by_cases ht : p.2 ∈ T <;>
        simp [F, g, k, mem_prod, hs, ht]
    rw [he, lintegral_indicator (hS.prod hT), setLIntegral_const, one_mul]
  rw [hrect, hrect (radialPush v), collisionPush_eval _ _ hF, radialPush_eval _ _ hF]
  calc
    _ = QplusENN g k v := by
      unfold QplusENN F
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
    _ = _ := by
      rw [H.carleman g k hg hk hg0 hk0 v]
      congr 1
      apply lintegral_congr
      intro ω
      apply lintegral_congr
      intro θ
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hs0 : 0 ≤ s := le_of_lt hs
      have hr0 : 0 ≤ r := le_of_lt hr
      unfold F
      rw [show s * g (v + s • ω.1) * (r * k (v + r • orthoDir ω θ)) =
        s * r * (g (v + s • ω.1) * k (v + r • orthoDir ω θ)) by ring,
        ENNReal.ofReal_mul (mul_nonneg hs0 hr0)]

private lemma collisionPush_ball_lt_top (v : Vec3) (R : ℝ) :
    collisionPush v (Metric.ball v R ×ˢ Metric.ball v R) < ⊤ := by
  let B := Metric.ball v R
  let D := Metric.ball v (2 * R)
  let F : Vec3 × Vec3 → ℝ≥0∞ := (B ×ˢ B).indicator (fun _ => 1)
  have hB : MeasurableSet B := measurableSet_ball
  have hD : MeasurableSet D := measurableSet_ball
  have hF : Measurable F := measurable_const.indicator (hB.prod hB)
  have he : collisionPush v (B ×ˢ B) = ∫⁻ p, F p ∂collisionPush v := by
    unfold F
    rw [lintegral_indicator (hB.prod hB), setLIntegral_const, one_mul]
  change collisionPush v (B ×ˢ B) < ⊤
  rw [he, collisionPush_eval _ _ hF]
  calc
    _ ≤ ∫⁻ w : Vec3, D.indicator (fun _ => ENNReal.ofReal (2 * R)) w := by
      apply lintegral_mono
      intro w
      calc
        _ ≤ ∫⁻ _σ : Sphere2, D.indicator (fun _ => ENNReal.ofReal (2 * R)) w ∂sphereProb := by
          apply lintegral_mono
          intro σ
          change ENNReal.ofReal ‖v - w‖ * F (vPost v w σ.1, wPost v w σ.1) ≤
            D.indicator (fun _ => ENNReal.ofReal (2 * R)) w
          by_cases hp : (vPost v w σ.1, wPost v w σ.1) ∈ B ×ˢ B
          · have ha : ‖vPost v w σ.1 - v‖ < R := by
              simpa only [B, Metric.mem_ball, dist_eq_norm] using hp.1
            have hb : ‖wPost v w σ.1 - v‖ < R := by
              simpa only [B, Metric.mem_ball, dist_eq_norm] using hp.2
            have hw : ‖w - v‖ < 2 * R := by
              have hid : w - v = (vPost v w σ.1 - v) + (wPost v w σ.1 - v) := by
                rw [show (vPost v w σ.1 - v) + (wPost v w σ.1 - v) =
                  vPost v w σ.1 + wPost v w σ.1 - v - v by abel,
                  vPost_add_wPost]
                abel
              rw [hid]
              exact (norm_add_le _ _).trans_lt (by linarith)
            have hwD : w ∈ D := by
              simpa only [D, Metric.mem_ball, dist_eq_norm] using hw
            unfold F
            rw [indicator_of_mem hp, mul_one, indicator_of_mem hwD, norm_sub_rev]
            exact ENNReal.ofReal_le_ofReal hw.le
          · unfold F
            rw [indicator_of_notMem hp, mul_zero]
            exact zero_le
        _ = _ := by simp
    _ < ⊤ := by
      rw [lintegral_indicator hD, setLIntegral_const]
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall v (2 * R)).measure_lt_top

private lemma measure_rect_ext_aux (μ ν : Measure (Vec3 × Vec3)) (v : Vec3)
    (hrect : ∀ S T : Set Vec3, MeasurableSet S → MeasurableSet T →
      μ (S ×ˢ T) = ν (S ×ˢ T))
    (hfin : ∀ n : ℕ, μ (Metric.ball v (n : ℝ) ×ˢ Metric.ball v (n : ℝ)) < ⊤) :
    μ = ν := by
  let B : ℕ → Set Vec3 := fun n => Metric.ball v (n : ℝ)
  let E : ℕ → Set (Vec3 × Vec3) := fun n => B n ×ˢ B n
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_ball
  have hmono : Monotone E := by
    intro m n hmn p hp
    exact ⟨Metric.ball_subset_ball (by exact_mod_cast hmn) hp.1,
      Metric.ball_subset_ball (by exact_mod_cast hmn) hp.2⟩
  have hcover : (⋃ n, E n) = univ := by
    ext p
    constructor
    · intro _
      exact mem_univ _
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt (max (dist p.1 v) (dist p.2 v))
      exact mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr ((le_max_left _ _).trans_lt hn),
        Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hn)⟩
  have hres (n : ℕ) : μ.restrict (E n) = ν.restrict (E n) := by
    haveI : IsFiniteMeasure (μ.restrict (E n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin n⟩
    haveI : IsFiniteMeasure (ν.restrict (E n)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      change ν (B n ×ˢ B n) < ⊤
      rw [← hrect _ _ (hB n) (hB n)]
      exact hfin n
    have hr (S T : Set Vec3) (hS : MeasurableSet S) (hT : MeasurableSet T) :
        μ.restrict (E n) (S ×ˢ T) = ν.restrict (E n) (S ×ˢ T) := by
      rw [Measure.restrict_apply (hS.prod hT), Measure.restrict_apply (hS.prod hT)]
      have hi : (S ×ˢ T) ∩ E n = (S ∩ B n) ×ˢ (T ∩ B n) := by
        ext p
        simp only [E, mem_prod, mem_inter_iff]
        tauto
      rw [hi]
      exact hrect _ _ (hS.inter (hB n)) (hT.inter (hB n))
    apply Measure.ext_prod
    intros
    apply hr <;> assumption
  apply Measure.ext
  intro S hS
  have hm : Monotone (fun n => S ∩ E n) := by
    intro m n hmn p hp
    exact ⟨hp.1, hmono hmn hp.2⟩
  have hu : (⋃ n, S ∩ E n) = S := by
    rw [← inter_iUnion, hcover, inter_univ]
  have he (n : ℕ) : μ (S ∩ E n) = ν (S ∩ E n) := by
    rw [← Measure.restrict_apply hS, ← Measure.restrict_apply hS, hres n]
  have hμ := tendsto_measure_iUnion_atTop (μ := μ) hm
  have hν := tendsto_measure_iUnion_atTop (μ := ν) hm
  simp only [Function.comp_def, hu, he] at hμ hν
  exact tendsto_nhds_unique hμ hν

private lemma collisionPush_eq_radialPush (H : CitedInputs) (v : Vec3) :
    collisionPush v = radialPush v :=
  measure_rect_ext_aux _ _ v (collision_radial_rect H v)
    (fun n => collisionPush_ball_lt_top v (n : ℝ))

/-- Carleman's representation for a general function of `v'` and `w'`, not only for products. -/
theorem carleman_general (H : CitedInputs) {Φ : Vec3 → Vec3 → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) (v : Vec3) :
    (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * Φ (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) =
      ENNReal.ofReal (1 / Real.pi) * ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (s * r) * Φ (v + s • ω.1) (v + r • orthoDir ω θ)) ∂sphereArea := by
  exact (collisionPush_eval v (Function.uncurry Φ) hΦ).symm.trans
    ((congrArg (fun μ : Measure (Vec3 × Vec3) =>
      ∫⁻ p, Function.uncurry Φ p ∂μ) (collisionPush_eq_radialPush H v)).trans
      (radialPush_eval v (Function.uncurry Φ) hΦ))

private lemma ray_norm_aux (w : Vec3) (ω : Sphere2) {s : ℝ} (hs : 0 < s) :
    ‖w + s • ω.1 - w‖ = s ∧
      ‖w + s • ω.1 - w‖⁻¹ • (w + s • ω.1 - w) = ω.1 := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  rw [add_sub_cancel_left]
  have hn : ‖s • ω.1‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hω, mul_one]
  rw [hn, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  exact ⟨rfl, rfl⟩

private lemma polar_volume_aux (w : Vec3) (F : Vec3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : Vec3, F z) =
      ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal s * (ENNReal.ofReal s * F (w + s • ω.1))) ∂sphereArea := by
  let G : Vec3 → ℝ≥0∞ := fun z => F z * ENNReal.ofReal ‖w - z‖
  have hG : Measurable G := by unfold G; fun_prop
  calc
    _ = ∫⁻ z : Vec3, G z / ENNReal.ofReal ‖w - z‖ := by
      apply lintegral_congr_ae
      have hae : ∀ᵐ z : Vec3 ∂volume, z ≠ w := by simp [ae_iff]
      filter_upwards [hae] with z hz
      have hp : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
      have hn : ENNReal.ofReal ‖w - z‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
      unfold G
      rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top, mul_one]
    _ = _ := by
      rw [lintegral_div_norm_eq_sphere_radial w G hG]
      apply lintegral_congr
      intro ω
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      unfold G
      rw [norm_sub_rev, (ray_norm_aux w ω hs').1]
      ac_rfl

private lemma ray_weight_aux {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal s * ENNReal.ofReal (Real.pi * s)⁻¹ =
      ENNReal.ofReal (1 / Real.pi) := by
  rw [← ENNReal.ofReal_mul hs.le]
  congr 1
  have hp := Real.pi_pos
  field_simp

private lemma gainT_ray_aux (w : Vec3) (ω : Sphere2) {s : ℝ} (hs : 0 < s)
    (k : Vec3 → ℝ) :
    gainT w k (w + s • ω.1) =
      ENNReal.ofReal (Real.pi * s)⁻¹ * planeInt ω.1 k (w + s • ω.1) := by
  unfold gainT
  rw [(ray_norm_aux w ω hs).2, (ray_norm_aux w ω hs).1]

private lemma gainT_reverse_ray_aux (w : Vec3) (ω : Sphere2) {s : ℝ} (hs : 0 < s)
    {k : Vec3 → ℝ} (hk : Measurable k) :
    gainT (w + s • ω.1) k w =
      ENNReal.ofReal (Real.pi * s)⁻¹ * planeInt ω.1 k w := by
  have hn : ‖w - (w + s • ω.1)‖ = s := by
    rw [norm_sub_rev]
    exact (ray_norm_aux w ω hs).1
  have hd : ‖w - (w + s • ω.1)‖⁻¹ • (w - (w + s • ω.1)) = -ω.1 := by
    rw [norm_sub_rev, ← neg_sub (w + s • ω.1) w, smul_neg,
      (ray_norm_aux w ω hs).2]
  unfold gainT
  rw [hd, hn, planeInt_neg_aux _ hk]

private lemma polar_gain_aux (w : Vec3) (F : Vec3 → ℝ≥0∞) (hF : Measurable F)
    (G : Sphere2 → ℝ → ℝ≥0∞)
    (h : ∀ ω : Sphere2, ∀ s : ℝ, 0 < s →
      ENNReal.ofReal s * F (w + s • ω.1) = ENNReal.ofReal (1 / Real.pi) * G ω s) :
    (∫⁻ z, F z) = ENNReal.ofReal (1 / Real.pi) *
      ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * G ω s) ∂sphereArea := by
  rw [polar_volume_aux w F hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ω
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [h ω s hs]
  ac_rfl

private lemma polar_mul_gainT_aux {k : Vec3 → ℝ} (hk : Measurable k)
    {ζ : Vec3 → ℝ≥0∞} (hζ : Measurable ζ) (w : Vec3) :
    (∫⁻ z, ζ z * gainT w k z) =
      ENNReal.ofReal (1 / Real.pi) * ∫⁻ ω : Sphere2,
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
          (ζ (w + s • ω.1) * planeInt ω.1 k (w + s • ω.1))) ∂sphereArea := by
  have hm : Measurable (fun z => gainT w k z) :=
    measurable_gainT_comp_aux hk (w := fun _ : Vec3 => w) (z := fun z => z)
      measurable_const measurable_id
  refine polar_gain_aux w (fun z => ζ z * gainT w k z) (hζ.mul hm)
    (fun ω s => ζ (w + s • ω.1) * planeInt ω.1 k (w + s • ω.1)) ?_
  intro ω s hs
  rw [gainT_ray_aux w ω hs, ← ray_weight_aux hs]
  ac_rfl

private lemma plane_factor_aux (ω : Sphere2) (v : Vec3) {f : Vec3 → ℝ} (hf : Measurable f)
    (c : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (s * r) * (c * ENNReal.ofReal (f (v + r • orthoDir ω θ)))) =
      ENNReal.ofReal s * (c * planeInt ω.1 f v) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.2 * f (v + p.2 • planeDir ω.1 p.1))) := by
    have hd : Measurable (fun p : ℝ × ℝ => planeDir ω.1 p.1) :=
      measurable_planeDir_aux measurable_const measurable_fst
    exact (measurable_snd.mul
      (hf.comp (measurable_const.add (measurable_snd.smul hd)))).ennreal_ofReal
  have hθ : Measurable (fun θ : ℝ =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * f (v + r • planeDir ω.1 θ))) :=
    Measurable.lintegral_prod_right hm
  rw [← mul_assoc, planeInt, ← lintegral_const_mul _ hθ]
  apply lintegral_congr
  intro θ
  have hr : Measurable (fun r : ℝ =>
      ENNReal.ofReal (r * f (v + r • planeDir ω.1 θ))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hr]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
  have hr0 : 0 ≤ r := le_of_lt hr'
  rw [ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul hr0]
  simp only [orthoDir, planeDir]
  ac_rfl

private lemma carleman_planes_aux (H : CitedInputs) (ζ : Vec3 → ℝ≥0∞)
    (K : Vec3 × Vec3 → ℝ) (hζ : Measurable ζ) (hK : Measurable K) (v : Vec3) :
    (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
      (ζ (vPost v w σ.1) * ENNReal.ofReal (K (vPost v w σ.1, wPost v w σ.1))) ∂sphereProb) =
      ENNReal.ofReal (1 / Real.pi) * ∫⁻ ω : Sphere2,
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
          (ζ (v + s • ω.1) * planeInt ω.1 (fun b => K (v + s • ω.1, b)) v)) ∂sphereArea := by
  let Φ : Vec3 → Vec3 → ℝ≥0∞ := fun a b => ζ a * ENNReal.ofReal (K (a, b))
  have hΦ : Measurable (Function.uncurry Φ) :=
    (hζ.comp measurable_fst).mul hK.ennreal_ofReal
  refine (carleman_general H hΦ v).trans ?_
  congr 1
  apply lintegral_congr
  intro ω
  have hd : Measurable (fun p : (ℝ × ℝ) × ℝ => orthoDir ω p.1.1) :=
    measurable_planeDir_aux
      (u := fun _ : (ℝ × ℝ) × ℝ => ω.1)
      (t := fun p : (ℝ × ℝ) × ℝ => p.1.1)
      measurable_const (by fun_prop)
  have hm : Measurable (fun p : ℝ × ℝ =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (p.2 * r) *
        Φ (v + p.2 • ω.1) (v + r • orthoDir ω p.1)) := by
    apply Measurable.lintegral_prod_right
    simp only [Function.uncurry, Φ]
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact plane_factor_aux ω v
    (f := fun b => K (v + s • ω.1, b))
    (hK.comp (measurable_const.prodMk measurable_id)) (ζ (v + s • ω.1)) hs

/-- `Q⁺(g, k)(z) = ∫ g(w) 𝖳_w k(z) dw`. -/
theorem qplus_eq_gainT (H : CitedInputs) {g k : Vec3 → ℝ} (hg : Measurable g) (hk : Measurable k) (hg0 : ∀ v, 0 ≤ g v)
    (hk0 : ∀ v, 0 ≤ k v) (z : Vec3) : QplusENN g k z = ∫⁻ w, ENNReal.ofReal (g w) * gainT w k z := by
  have hm : Measurable (fun w => gainT w k z) :=
    measurable_gainT_comp_aux hk (w := fun w : Vec3 => w) (z := fun _ => z)
      measurable_id measurable_const
  have hc := carleman_planes_aux H (fun a => ENNReal.ofReal (g a))
    (fun p => k p.2) hg.ennreal_ofReal (hk.comp measurable_snd) z
  calc
    QplusENN g k z =
        ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖z - w‖ *
          (ENNReal.ofReal (g (vPost z w σ.1)) *
            ENNReal.ofReal (k (wPost z w σ.1))) ∂sphereProb := by
      unfold QplusENN
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hg0 _)]
    _ = ENNReal.ofReal (1 / Real.pi) * ∫⁻ ω : Sphere2,
        (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
          (ENNReal.ofReal (g (z + s • ω.1)) * planeInt ω.1 k z)) ∂sphereArea := hc
    _ = _ := by
      symm
      refine polar_gain_aux z (fun w => ENNReal.ofReal (g w) * gainT w k z)
        (hg.ennreal_ofReal.mul hm)
        (fun ω s => ENNReal.ofReal (g (z + s • ω.1)) * planeInt ω.1 k z) ?_
      intro ω s hs
      rw [gainT_reverse_ray_aux z ω hs hk, ← ray_weight_aux hs]
      ac_rfl

private lemma planeInt_translate_aux (u a w : Vec3) (k : Vec3 → ℝ) :
    planeInt u (fun b => k (a + b - w)) w = planeInt u k a := by
  have he (x : Vec3) : a + (w + x) - w = a + x := by abel
  unfold planeInt
  simp_rw [he]

private lemma vPost_comm_aux (v w σ : Vec3) : vPost w v σ = vPost v w σ := by
  unfold vPost
  rw [add_comm w v, norm_sub_rev]

/-- The weak form of the definition: `∫ ζ 𝖳_w k dz = ∫∫ |v - w| ζ(v') k(v) dσ dv` for every `w`. -/
theorem lintegral_mul_gainT (H : CitedInputs) {k : Vec3 → ℝ} (hk : Measurable k) (hk0 : ∀ v, 0 ≤ k v) {ζ : Vec3 → ℝ≥0∞}
    (hζ : Measurable ζ) (w : Vec3) :
    (∫⁻ z, ζ z * gainT w k z) =
      ∫⁻ v : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal (‖v - w‖ * k v) * ζ (vPost v w σ.1) ∂sphereProb := by
  let K : Vec3 × Vec3 → ℝ := fun p => k (p.1 + p.2 - w)
  have hK : Measurable K := hk.comp (by fun_prop :
    Measurable (fun p : Vec3 × Vec3 => p.1 + p.2 - w))
  have hc := carleman_planes_aux H ζ K hζ hK w
  unfold K at hc
  simp_rw [planeInt_translate_aux, vPost_add_wPost, add_sub_cancel_left] at hc
  rw [polar_mul_gainT_aux hk hζ w, ← hc]
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro σ
  rw [vPost_comm_aux v w, norm_sub_rev w v, ENNReal.ofReal_mul (norm_nonneg _)]
  ac_rfl

private noncomputable def planeProduct (k h : Vec3 → ℝ) (w u : Vec3) (s : ℝ) : ℝ≥0∞ :=
  planeInt u k (w + s • u) * planeInt u h (w + s • u)

private lemma measurable_planeProduct_aux {X : Type*} [MeasurableSpace X]
    {k h : Vec3 → ℝ} (hk : Measurable k) (hh : Measurable h) (w : Vec3)
    {u : X → Vec3} {s : X → ℝ} (hu : Measurable u) (hs : Measurable s) :
    Measurable fun x => planeProduct k h w (u x) (s x) := by
  have hz : Measurable (fun x => w + s x • u x) := measurable_const.add (hs.smul hu)
  exact (measurable_planeInt_aux hu hz hk).mul (measurable_planeInt_aux hu hz hh)

private lemma gainT_product_polar_aux {k h : Vec3 → ℝ} (hk : Measurable k) (hh : Measurable h)
    (w : Vec3) :
    (∫⁻ z, gainT w k z * gainT w h z) =
      (ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (1 / Real.pi)) *
        ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), planeProduct k h w ω.1 s) ∂sphereArea := by
  have hm : Measurable (fun z => gainT w k z) :=
    measurable_gainT_comp_aux hk (w := fun _ : Vec3 => w) (z := fun z => z)
      measurable_const measurable_id
  rw [polar_mul_gainT_aux hh hm w, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro ω
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [gainT_ray_aux w ω hs, ← ray_weight_aux hs]
  unfold planeProduct
  ac_rfl

private noncomputable def negIsometryAux : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := by intro x y; simp [add_comm]
  map_smul' := by intro c x; simp
  norm_map' := norm_neg

private lemma sphere_neg_aux (F : Vec3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω : Sphere2, F (-ω.1) ∂sphereArea) =
      ∫⁻ ω : Sphere2, F ω.1 ∂sphereArea := by
  exact lintegral_preserving_aux (sphereArea_isometry_invariant negIsometryAux)
    (f := fun ω : Sphere2 => F ω.1) (hF.comp measurable_subtype_coe)

private lemma planeProduct_full_line_aux {k h : Vec3 → ℝ} (hk : Measurable k) (hh : Measurable h)
    (w : Vec3) :
    (∫⁻ ω : Sphere2, (∫⁻ s : ℝ, planeProduct k h w ω.1 s) ∂sphereArea) =
      2 * ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), planeProduct k h w ω.1 s) ∂sphereArea := by
  let F : Vec3 → ℝ≥0∞ := fun u => ∫⁻ s in Ioi (0 : ℝ), planeProduct k h w u s
  have hF : Measurable F := by
    unfold F
    apply Measurable.lintegral_prod_right
    exact measurable_planeProduct_aux hk hh w measurable_fst measurable_snd
  have hneg (u : Vec3) :
      (∫⁻ s in Iic (0 : ℝ), planeProduct k h w u s) = F (-u) := by
    have hmeas : Measurable (fun s : ℝ => planeProduct k h w u s) :=
      measurable_planeProduct_aux hk hh w measurable_const measurable_id
    have he : ∀ x : ℝ, 0 - x ∈ Iio (0 : ℝ) ↔ x ∈ Ioi (0 : ℝ) := by
      intro x
      simp
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic,
      ← reflect_lintegral_aux 0 measurableSet_Iio measurableSet_Ioi he _ hmeas]
    unfold F planeProduct
    simp_rw [zero_sub, neg_smul, smul_neg, planeInt_neg_aux u hk, planeInt_neg_aux u hh]
  have hline (u : Vec3) : (∫⁻ s : ℝ, planeProduct k h w u s) = F u + F (-u) := by
    calc
      _ = ∫⁻ s : ℝ, planeProduct k h w u s
          ∂(volume.restrict (Ioi (0 : ℝ)) + volume.restrict (Ioi (0 : ℝ))ᶜ) := by
        rw [Measure.restrict_add_restrict_compl measurableSet_Ioi]
      _ = _ := by
        rw [lintegral_add_measure, compl_Ioi, hneg]
  have hFm : Measurable (fun ω : Sphere2 => F ω.1) :=
    hF.comp measurable_subtype_coe
  simp_rw [hline]
  rw [lintegral_add_left hFm, sphere_neg_aux F hF, two_mul] <;> rfl

private noncomputable def planeMapAux (ω : Sphere2) : (ℝ × ℝ) →ₗ[ℝ] Vec3 where
  toFun p := p.2 • orthoE2 ω.1 - p.1 • orthoE1 ω.1
  map_add' := by
    intro p q
    change (p.2 + q.2) • orthoE2 ω.1 - (p.1 + q.1) • orthoE1 ω.1 =
      (p.2 • orthoE2 ω.1 - p.1 • orthoE1 ω.1) +
        (q.2 • orthoE2 ω.1 - q.1 • orthoE1 ω.1)
    rw [add_smul, add_smul]
    abel
  map_smul' := by
    intro c p
    change (c * p.2) • orthoE2 ω.1 - (c * p.1) • orthoE1 ω.1 =
      c • (p.2 • orthoE2 ω.1 - p.1 • orthoE1 ω.1)
    rw [smul_sub, smul_smul, smul_smul]

private lemma plane_polar_aux (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p : ℝ × ℝ, G p) =
      ∫⁻ t in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r * G (r * Real.cos t, r * Real.sin t) := by
  let Ψ : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal p.1 * G (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hΨ : Measurable Ψ := by
    unfold Ψ
    fun_prop
  have he : (∫⁻ p : ℝ × ℝ, G p) =
      ∫⁻ p, Ψ p ∂((volume : Measure ℝ).prod volume).restrict
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    exact (lintegral_comp_polarCoord_symm G).symm
  rw [he, ← Measure.prod_restrict]
  exact lintegral_prod_symm _ hΨ.aemeasurable

private lemma planeMap_polar_aux (ω : Sphere2) (r t : ℝ) :
    r • planeDir ω.1 (Real.pi - t) =
      planeMapAux ω (r * Real.cos t, r * Real.sin t) := by
  change r • planeDir ω.1 (Real.pi - t) =
    (r * Real.sin t) • orthoE2 ω.1 - (r * Real.cos t) • orthoE1 ω.1
  simp only [planeDir, Real.cos_sub, Real.sin_sub, Real.cos_pi, Real.sin_pi,
    neg_one_mul, zero_mul, add_zero, zero_sub, neg_neg, smul_add,
    smul_smul, mul_neg, neg_smul, smul_neg]
  abel

private lemma planeMap_integral_aux (ω : Sphere2) (f : Vec3 → ℝ)
    (hf : Measurable f) (z : Vec3) :
    planeInt ω.1 f z =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f (z + planeMapAux ω p)) := by
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (f (z + planeMapAux ω p))
  have hA : Measurable (planeMapAux ω) :=
    (planeMapAux ω).continuous_of_finiteDimensional.measurable
  have hG : Measurable G :=
    (hf.comp (measurable_const.add hA)).ennreal_ofReal
  let g : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * f (z + r • planeDir ω.1 t))
  have hg : Measurable g := by
    have hd : Measurable (fun p : ℝ × ℝ => planeDir ω.1 p.1) :=
      measurable_planeDir_aux measurable_const measurable_fst
    have hm : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.2 * f (z + p.2 • planeDir ω.1 p.1))) :=
      (measurable_snd.mul
        (hf.comp (measurable_const.add (measurable_snd.smul hd)))).ennreal_ofReal
    unfold g
    exact Measurable.lintegral_prod_right hm
  have he (x : ℝ) : Real.pi - x ∈ Ioo (0 : ℝ) (2 * Real.pi) ↔
      x ∈ Ioo (-Real.pi) Real.pi := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  change (∫⁻ t in Ioc (0 : ℝ) (2 * Real.pi), g t) = ∫⁻ p, G p
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← reflect_lintegral_aux Real.pi measurableSet_Ioo measurableSet_Ioo he g hg,
    plane_polar_aux G hG]
  apply lintegral_congr
  intro t
  unfold g
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := le_of_lt hr
  unfold G
  rw [planeMap_polar_aux, ENNReal.ofReal_mul hr0]

private lemma frame_norm_sq_aux (ω : Sphere2) (p : ℝ × ℝ) (s : ℝ) :
    ‖planeMapAux ω p + s • ω.1‖ ^ 2 = s ^ 2 + (p.1 ^ 2 + p.2 ^ 2) := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  change ‖(p.2 • orthoE2 ω.1 - p.1 • orthoE1 ω.1) + s • ω.1‖ ^ 2 = _
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp [norm_smul, Real.norm_eq_abs, sq_abs, inner_sub_left, inner_smul_left,
    inner_smul_right, orthoE1_norm hω, orthoE2_norm hω, hω,
    orthoE1_inner_eq_zero hω, orthoE2_inner_ω_eq_zero,
    orthoE2_inner_e1_eq_zero] <;> ring

private noncomputable abbrev PlaneLpAux := WithLp 2 (ℝ × ℝ)

private noncomputable abbrev FrameLpAux := WithLp 2 (ℝ × PlaneLpAux)

private noncomputable def frameMapAux (ω : Sphere2) : FrameLpAux →ₗ[ℝ] Vec3 where
  toFun q := planeMapAux ω q.ofLp.2.ofLp + q.ofLp.1 • ω.1
  map_add' := by
    intro x y
    change planeMapAux ω (x.ofLp.2.ofLp + y.ofLp.2.ofLp) +
        (x.ofLp.1 + y.ofLp.1) • ω.1 =
      (planeMapAux ω x.ofLp.2.ofLp + x.ofLp.1 • ω.1) +
        (planeMapAux ω y.ofLp.2.ofLp + y.ofLp.1 • ω.1)
    rw [map_add, add_smul]
    abel
  map_smul' := by
    intro c x
    change planeMapAux ω (c • x.ofLp.2.ofLp) + (c * x.ofLp.1) • ω.1 =
      c • (planeMapAux ω x.ofLp.2.ofLp + x.ofLp.1 • ω.1)
    rw [map_smul, smul_add, smul_smul]

private lemma frameMap_norm_aux (ω : Sphere2) (q : FrameLpAux) :
    ‖frameMapAux ω q‖ = ‖q‖ := by
  have he : ‖frameMapAux ω q‖ ^ 2 = ‖q‖ ^ 2 := by
    calc
      _ = q.ofLp.1 ^ 2 + (q.ofLp.2.ofLp.1 ^ 2 + q.ofLp.2.ofLp.2 ^ 2) :=
        frame_norm_sq_aux ω q.ofLp.2.ofLp q.ofLp.1
      _ = inner ℝ q q := by
        change _ = inner ℝ q.ofLp.1 q.ofLp.1 +
          (inner ℝ q.ofLp.2.ofLp.1 q.ofLp.2.ofLp.1 +
            inner ℝ q.ofLp.2.ofLp.2 q.ofLp.2.ofLp.2)
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = _ := by rw [real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (frameMapAux ω q), norm_nonneg q]

private lemma frameMap_preserving_aux (ω : Sphere2) :
    MeasurePreserving (frameMapAux ω) volume volume := by
  let I : FrameLpAux →ₗᵢ[ℝ] Vec3 :=
    { toLinearMap := frameMapAux ω
      norm_map' := frameMap_norm_aux ω }
  have hdim : Module.finrank ℝ FrameLpAux = Module.finrank ℝ Vec3 := by
    let e₁ : FrameLpAux ≃ₗ[ℝ] (ℝ × PlaneLpAux) := by
      apply WithLp.linearEquiv
    let e₂ : PlaneLpAux ≃ₗ[ℝ] (ℝ × ℝ) := by
      apply WithLp.linearEquiv
    rw [e₁.finrank_eq, Module.finrank_prod, e₂.finrank_eq, Module.finrank_prod]
    simp [Vec3]
  have hsurj : Function.Surjective (frameMapAux ω) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    exact I.injective
  let R : FrameLpAux ≃ₗᵢ[ℝ] Vec3 :=
    LinearIsometryEquiv.ofSurjective I hsurj
  exact R.measurePreserving

private lemma frameMap_volume_aux (ω : Sphere2) (w : Vec3)
    (F : Vec3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s : ℝ, ∫⁻ p : ℝ × ℝ, F (w + s • ω.1 + planeMapAux ω p)) =
      ∫⁻ v : Vec3, F v := by
  have h₂ : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → PlaneLpAux) volume volume := by
    apply WithLp.volume_preserving_toLp
  have h₃ : MeasurePreserving (WithLp.toLp 2 : ℝ × PlaneLpAux → FrameLpAux)
      volume volume := by
    apply WithLp.volume_preserving_toLp
  have hmp := ((measurePreserving_add_left (volume : Measure Vec3) w).comp
    (frameMap_preserving_aux ω)).comp h₃
  let G : ℝ × PlaneLpAux → ℝ≥0∞ := fun q =>
    F (w + (planeMapAux ω q.2.ofLp + q.1 • ω.1))
  have hG : Measurable G := hF.comp hmp.measurable
  calc
    _ = ∫⁻ s : ℝ, ∫⁻ p : PlaneLpAux, G (s, p) := by
      apply lintegral_congr
      intro s
      have hm : Measurable (fun p : PlaneLpAux => G (s, p)) := by fun_prop
      rw [← lintegral_preserving_aux h₂ hm]
      apply lintegral_congr
      intro p
      change F (w + s • ω.1 + planeMapAux ω p) =
        F (w + (planeMapAux ω p + s • ω.1))
      rw [add_assoc, add_comm (planeMapAux ω p)]
    _ = ∫⁻ q : ℝ × PlaneLpAux, G q :=
      (lintegral_prod _ hG.aemeasurable).symm
    _ = _ := lintegral_preserving_aux hmp hF

private lemma plane_coordinates_aux (ω : Sphere2) :
    ∃ A : (ℝ × ℝ) →ₗ[ℝ] Vec3,
      (∀ (f : Vec3 → ℝ), Measurable f → (∀ v, 0 ≤ f v) → ∀ z : Vec3,
        planeInt ω.1 f z = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f (z + A p))) ∧
      (∀ (w : Vec3) (F : Vec3 → ℝ≥0∞), Measurable F →
        (∫⁻ s : ℝ, ∫⁻ p : ℝ × ℝ, F (w + s • ω.1 + A p)) = ∫⁻ v : Vec3, F v) := by
  refine ⟨planeMapAux ω, ?_, ?_⟩
  · intro f hf _ z
    exact planeMap_integral_aux ω f hf z
  · intro w F hF
    exact frameMap_volume_aux ω w F hF

private lemma planeProduct_disintegrate_aux {k h : Vec3 → ℝ} (hk : Measurable k) (hh : Measurable h)
    (hk0 : ∀ v, 0 ≤ k v) (hh0 : ∀ v, 0 ≤ h v) (w : Vec3) (ω : Sphere2) :
    (∫⁻ s : ℝ, planeProduct k h w ω.1 s) =
      ∫⁻ v : Vec3, ENNReal.ofReal (k v) * planeInt ω.1 h v := by
  obtain ⟨A, hA, hvol⟩ := plane_coordinates_aux ω
  have hAm : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hshift (z : Vec3) (p : ℝ × ℝ) :
      planeInt ω.1 h (z + A p) = planeInt ω.1 h z := by
    rw [hA h hh hh0, hA h hh hh0]
    have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (h (z + A q))) :=
      (hh.comp (measurable_const.add hAm)).ennreal_ofReal
    have he := lintegral_preserving_aux
      (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) p) hm
    simpa only [map_add, add_assoc] using he
  have hF : Measurable (fun v : Vec3 => ENNReal.ofReal (k v) * planeInt ω.1 h v) :=
    hk.ennreal_ofReal.mul (measurable_planeInt_aux measurable_const measurable_id hh)
  rw [← hvol w _ hF]
  apply lintegral_congr
  intro s
  unfold planeProduct
  rw [hA k hk hk0]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (k (w + s • ω.1 + A p))) :=
    (hk.comp (measurable_const.add hAm)).ennreal_ofReal
  rw [← lintegral_mul_const _ hm]
  apply lintegral_congr
  intro p
  rw [hshift]

private lemma sphere_plane_average_aux {h : Vec3 → ℝ} (hh : Measurable h) (v : Vec3) :
    (∫⁻ ω : Sphere2, planeInt ω.1 h v ∂sphereArea) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ v' : Vec3, ENNReal.ofReal (h v') / ENNReal.ofReal ‖v - v'‖ := by
  let F : Vec3 → Vec3 → ℝ≥0∞ := fun _ e =>
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * h (v + r • e))
  have hF : Measurable (Function.uncurry F) := by
    have hm : Measurable (fun p : (Vec3 × Vec3) × ℝ =>
        ENNReal.ofReal (p.2 * h (v + p.2 • p.1.2))) := by
      fun_prop
    simp only [Function.uncurry, F]
    exact Measurable.lintegral_prod_right hm
  have hswap := sphere_ortho_swap F hF
  calc
    _ = ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          F (orthoDir ω θ) ω.1) ∂sphereArea := hswap
    _ = ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ω : Sphere2, (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r * ENNReal.ofReal (h (v + r • ω.1))) ∂sphereArea := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro ω
      unfold F
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ENNReal.ofReal_mul (le_of_lt hr)
    _ = _ := by
      rw [lintegral_div_norm_eq_sphere_radial v _ hh.ennreal_ofReal]

private lemma coulomb_factor_aux {k h : Vec3 → ℝ} (hk0 : ∀ v, 0 ≤ k v)
    (hh0 : ∀ v, 0 ≤ h v) (v : Vec3) :
    (∫⁻ v' : Vec3, ENNReal.ofReal (k v * h v' / ‖v - v'‖)) =
      ENNReal.ofReal (k v) *
        ∫⁻ v' : Vec3, ENNReal.ofReal (h v') / ENNReal.ofReal ‖v - v'‖ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  have hae : ∀ᵐ v' : Vec3 ∂volume, v' ≠ v := by simp [ae_iff]
  filter_upwards [hae] with v' hv'
  have hp : 0 < ‖v - v'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hv'))
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg (hk0 v) (hh0 v')),
    ENNReal.ofReal_mul (hk0 v), ENNReal.ofReal_inv_of_pos hp, div_eq_mul_inv, mul_assoc]

private lemma planeProduct_average_aux {k h : Vec3 → ℝ} (hk : Measurable k) (hh : Measurable h)
    (hk0 : ∀ v, 0 ≤ k v) (hh0 : ∀ v, 0 ≤ h v) (w : Vec3) :
    2 * (∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), planeProduct k h w ω.1 s) ∂sphereArea) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ v : Vec3, ∫⁻ v' : Vec3, ENNReal.ofReal (k v * h v' / ‖v - v'‖) := by
  have hm : Measurable (fun p : Sphere2 × Vec3 =>
      ENNReal.ofReal (k p.2) * planeInt p.1.1 h p.2) :=
    (hk.comp measurable_snd).ennreal_ofReal.mul
      (measurable_planeInt_aux (measurable_subtype_coe.comp measurable_fst) measurable_snd hh)
  rw [← planeProduct_full_line_aux hk hh w]
  simp_rw [planeProduct_disintegrate_aux hk hh hk0 hh0 w]
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    sphere_plane_average_aux hh v, coulomb_factor_aux hk0 hh0 v]
  ac_rfl

private lemma gain_constant_aux (X Y : ℝ≥0∞)
    (h : 2 * X = ENNReal.ofReal (2 * Real.pi) * Y) :
    (ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (1 / Real.pi)) * X =
      ENNReal.ofReal (1 / Real.pi) * Y := by
  let D := ENNReal.ofReal (1 / (2 * Real.pi ^ 2))
  have hp := Real.pi_pos
  have h₁ : ENNReal.ofReal (1 / Real.pi) * ENNReal.ofReal (1 / Real.pi) = D * 2 := by
    unfold D
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi),
      ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.pi ^ 2))]
    congr 1
    field_simp
  have h₂ : D * ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal (1 / Real.pi) := by
    unfold D
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * Real.pi ^ 2))]
    congr 1
    field_simp
  rw [h₁, mul_assoc, h, ← mul_assoc, h₂]

/-- (7.7) for two functions: `∫ 𝖳_w k 𝖳_w h dz = π⁻¹ ∫∫ k(v) h(v') / |v - v'| dv dv'` for every `w`. -/
theorem lintegral_gainT_mul {k h : Vec3 → ℝ} (hk : Measurable k) (hh : Measurable h) (hk0 : ∀ v, 0 ≤ k v)
    (hh0 : ∀ v, 0 ≤ h v) (w : Vec3) :
    (∫⁻ z, gainT w k z * gainT w h z) =
      ENNReal.ofReal (1 / Real.pi) * ∫⁻ v : Vec3, ∫⁻ v' : Vec3, ENNReal.ofReal (k v * h v' / ‖v - v'‖) := by
  rw [gainT_product_polar_aux hk hh w]
  exact gain_constant_aux _ _ (planeProduct_average_aux hk hh hk0 hh0 w)

end GasFollowsEuler

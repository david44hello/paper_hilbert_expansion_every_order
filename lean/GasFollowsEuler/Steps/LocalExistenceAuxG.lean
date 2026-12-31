-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LocalExistenceAuxF

import Mathlib.Tactic

@[expose] public section

/-!
# The limit of the approximate solutions
-/

namespace GasFollowsEuler.LocalAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Series of functions with small integrals -/

lemma tsum_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : ℕ → α → ℝ≥0∞} (hG : ∀ j, Measurable (G j))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, (∫⁻ a, G j a ∂μ) ≤ ENNReal.ofReal (M * (1 / 2) ^ j)) :
    ∀ᵐ a ∂μ, ∑' j, G j a ≠ ⊤ := by
  have h1 : (∫⁻ a, ∑' j, G j a ∂μ) < ⊤ := by
    rw [lintegral_tsum fun j => (hG j).aemeasurable]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum h) ?_
    have hs : Summable (fun j : ℕ => M * (1 / 2 : ℝ) ^ j) := summable_geometric_two.mul_left M
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have hm : Measurable (fun a => ∑' j, G j a) := by fun_prop
  filter_upwards [ae_lt_top hm h1.ne] with a ha
  exact ha.ne

lemma summable_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℕ → α → ℝ} (hg : ∀ j, Measurable (g j))
    (hg0 : ∀ j a, 0 ≤ g j a) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, (∫⁻ a, ENNReal.ofReal (g j a) ∂μ) ≤ ENNReal.ofReal (M * (1 / 2) ^ j)) :
    ∀ᵐ a ∂μ, Summable (fun j => g j a) := by
  filter_upwards [tsum_ae (fun j => (hg j).ennreal_ofReal) hM h] with a ha
  have h1 := ENNReal.summable_toReal ha
  refine h1.congr fun j => ?_
  rw [ENNReal.toReal_ofReal (hg0 j a)]

/-- A null sequence of thresholds. -/
lemma thresholds {D : ℕ → ℝ} (hD : ∀ j, 0 < D j) : ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ ∀ j i, j ≤ i → δ i ≤ D j := by
  have hne : ∀ i : ℕ, (Finset.range (i + 1)).Nonempty := fun i => ⟨0, by simp⟩
  refine ⟨fun i => (Finset.range (i + 1)).inf' (hne i) D, fun i => ?_, fun j i hji => ?_⟩
  · exact (Finset.lt_inf'_iff (hne i)).mpr fun j _ => hD j
  · exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))

/-! ### The limit -/

/-- The limit of a sequence of functions, wherever it exists. -/
noncomputable def limF (k : ℕ → ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  (limsup (fun j => ENNReal.ofReal (k j t z)) atTop).toReal

lemma limF_eq {k : ℕ → ℝ → Phase → ℝ} {t : ℝ} {z : Phase} {L : ℝ} (hk : ∀ j, 0 ≤ k j t z)
    (h : Tendsto (fun j => k j t z) atTop (𝓝 L)) : limF k t z = L := by
  have hL : 0 ≤ L := ge_of_tendsto' h hk
  have h1 : Tendsto (fun j => ENNReal.ofReal (k j t z)) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp h
  unfold limF
  rw [h1.limsup_eq, ENNReal.toReal_ofReal hL]

lemma limF_meas {k : ℕ → ℝ → Phase → ℝ} (hk : ∀ j, Measurable (Function.uncurry (k j))) :
    Measurable (Function.uncurry (limF k)) := by
  have h1 : Measurable (fun q : ℝ × Phase => limsup (fun j => ENNReal.ofReal (Function.uncurry (k j) q)) atTop) :=
    Measurable.limsup fun j => (hk j).ennreal_ofReal
  exact h1.ennreal_toReal

/-- A sequence of approximate solutions whose errors tend to zero fast. -/
structure ApproxSeq (p B τ σ : ℝ) (f₀ : Phase → ℝ) (δ : ℕ → ℝ) (k h : ℕ → ℝ → Phase → ℝ) : Prop where
  approx : ∀ j, IsApprox p B τ (δ j) σ f₀ (k j) (h j)
  δ_nonneg : ∀ j, 0 ≤ δ j
  δ_le : ∀ j, δ j ≤ (1 / 2) ^ j
  close : ∀ j i, j ≤ i → ∀ t ∈ Icc (0 : ℝ) τ, uX 1 (k j) (k i) t ≤ (1 / 2) ^ j

section limit

variable {p B τ σ η C c : ℝ} {f₀ : Phase → ℝ} {δ : ℕ → ℝ} {k h : ℕ → ℝ → Phase → ℝ}

lemma dist_meas {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : Phase => uW 1 z.1 * (ang z.2 ^ 2 * |f z - g z|)) :=
  ((uW_measurable 1).comp measurable_fst).mul (((measurable_ang.comp measurable_snd).pow_const 2).mul
    (continuous_abs.measurable.comp (hf.sub hg)))

lemma ApproxSeq.dist_two (hp : 6 < p) (hB : 0 ≤ B) (hs : ApproxSeq p B τ σ f₀ δ k h) {j i : ℕ} (hji : j ≤ i) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) τ) :
    (∫⁻ z : Phase, ENNReal.ofReal (uW 1 z.1 * (ang z.2 ^ 2 * |k j t z - k i t z|))) ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
  have h1 := uX_integrable (r := 1) (s := t) hp hB le_rfl (hs.approx j).k_field.meas (hs.approx i).k_field.meas
    ((hs.approx j).k_field.bound t ht) ((hs.approx i).k_field.bound t ht)
  rw [← ofReal_integral_eq_lintegral_ofReal h1.1 (Eventually.of_forall fun z =>
    mul_nonneg (uW_pos 1 z.1).le (mul_nonneg (sq_nonneg _) (abs_nonneg _)))]
  exact ENNReal.ofReal_le_ofReal (hs.close j i hji t ht)

/-- At each time the sequence converges almost everywhere. -/
lemma ApproxSeq.tendsto (hp : 6 < p) (hB : 0 ≤ B) (hs : ApproxSeq p B τ σ f₀ δ k h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    ∀ᵐ z : Phase ∂volume, Tendsto (fun j => k j t z) atTop (𝓝 (limF k t z)) := by
  have hkm : ∀ j, Measurable (k j t) := fun j => measurable_curry_left (hs.approx j).k_field.meas t
  have h1 := summable_ae (μ := (volume : Measure Phase))
    (g := fun j z => uW 1 z.1 * (ang z.2 ^ 2 * |k j t z - k (j + 1) t z|))
    (fun j => dist_meas (hkm j) (hkm (j + 1)))
    (fun j z => mul_nonneg (uW_pos 1 z.1).le (mul_nonneg (sq_nonneg _) (abs_nonneg _))) zero_le_one
    (fun j => by rw [one_mul]; exact hs.dist_two hp hB (Nat.le_succ j) ht)
  filter_upwards [h1] with z hz
  have hw : 0 < uW 1 z.1 * ang z.2 ^ 2 := mul_pos (uW_pos 1 z.1) (pow_pos (ang_pos z.2) 2)
  have h2 : Summable (fun j => dist (k j t z) (k (j + 1) t z)) := by
    have h3 := hz.mul_left (uW 1 z.1 * ang z.2 ^ 2)⁻¹
    refine h3.congr fun j => ?_
    rw [Real.dist_eq, ← mul_assoc, ← mul_assoc, mul_assoc _ (uW 1 z.1) (ang z.2 ^ 2), inv_mul_cancel₀ hw.ne', one_mul]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h2)
  rw [limF_eq (fun j => (hs.approx j).k_field.nonneg t z) hL]
  exact hL

lemma ApproxSeq.field (hp : 6 < p) (hB : 0 ≤ B) (hs : ApproxSeq p B τ σ f₀ δ k h) : Field p B τ (limF k) := by
  refine ⟨limF_meas fun j => (hs.approx j).k_field.meas, fun t z => ENNReal.toReal_nonneg, fun t ht => norm_of_ae ?_⟩
  have h1 : ∀ᵐ z : Phase ∂volume, ∀ j, ang z.2 ^ p * |k j t z| ≤ B :=
    ae_all_iff.mpr fun j => ae_of_norm hB ((hs.approx j).k_field.bound t ht)
  filter_upwards [h1, hs.tendsto hp hB ht] with z hz1 hz2
  exact le_of_tendsto' ((hz2.abs).const_mul _) hz1

/-- The distance of the sequence to its limit. -/
lemma ApproxSeq.dist_lim (hp : 6 < p) (hB : 0 ≤ B) (hs : ApproxSeq p B τ σ f₀ δ k h) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) τ) :
    (∫⁻ z : Phase, ENNReal.ofReal (uW 1 z.1 * (ang z.2 ^ 2 * |k j t z - limF k t z|))) ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
  have hkm : ∀ j, Measurable (k j t) := fun j => measurable_curry_left (hs.approx j).k_field.meas t
  calc
    _ = ∫⁻ z : Phase, liminf (fun i => ENNReal.ofReal (uW 1 z.1 * (ang z.2 ^ 2 * |k j t z - k i t z|))) atTop := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs.tendsto hp hB ht] with z hz
      have h1 : Tendsto (fun i => ENNReal.ofReal (uW 1 z.1 * (ang z.2 ^ 2 * |k j t z - k i t z|))) atTop
          (𝓝 (ENNReal.ofReal (uW 1 z.1 * (ang z.2 ^ 2 * |k j t z - limF k t z|)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (((tendsto_const_nhds.sub hz).abs.const_mul _).const_mul _)
      exact h1.liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ z : Phase, ENNReal.ofReal (uW 1 z.1 * (ang z.2 ^ 2 * |k j t z - k i t z|))) atTop :=
      lintegral_liminf_le fun i => (dist_meas (hkm j) (hkm i)).ennreal_ofReal
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal ((1 / 2) ^ j)) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [eventually_ge_atTop j] with i hi
      exact hs.dist_two hp hB hi ht
    _ = _ := liminf_const _

/-- The collision operator of the limit. -/
noncomputable def QF (f : ℝ → Phase → ℝ) (s : ℝ) (y : Phase) : ℝ := Q (fun u => f s (y.1, u)) y.2

/-- The right sides converge. -/
lemma ApproxSeq.source (hp : 6 < p) (hσ : 6 < σ) (hσp : σ ≤ p) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (τ : ℝ) (f₀ : Phase → ℝ) (δ : ℕ → ℝ) (k h : ℕ → ℝ → Phase → ℝ), ApproxSeq p B τ σ f₀ δ k h →
      ∀ j, ∀ s ∈ Icc (0 : ℝ) τ,
        (∫⁻ y : Phase, ENNReal.ofReal (uW 1 y.1 * |srcF (k j) (h j) s y - QF (limF k) s y|)) ≤
          ENNReal.ofReal (M * (1 / 2) ^ j) := by
  have hpi := Real.pi_pos
  obtain ⟨η, C, c, hc⟩ := exists_consts hp
  obtain ⟨K₁, hK₁, herr⟩ := errF_lintegral (B := B) hc hσ hσp hB
  obtain ⟨K₂, hK₂, hlip⟩ := Q_diff_slice (B := B) hp hc hB
  refine ⟨Real.pi * K₁ + K₂, by positivity, ?_⟩
  intro τ f₀ δ k h hs j s hsτ
  have hf := hs.field hp hB
  have hsec : Measurable (fun y : Phase => (s, y)) := measurable_const.prodMk measurable_id
  have hem : Measurable (fun y : Phase => errF (k j) (h j) s y) := by
    have e1 := (errF_meas (hs.approx j).k_field.meas (hs.approx j).h_field.meas).comp hsec
    exact e1
  have hQk : Measurable (fun y : Phase => QF (k j) s y) := by
    have e1 := (uniq_measurable_Q (hs.approx j).k_field.meas).comp hsec
    exact e1
  have hQf : Measurable (fun y : Phase => QF (limF k) s y) := by
    have e1 := (uniq_measurable_Q hf.meas).comp hsec
    exact e1
  have hW : Measurable (fun y : Phase => uW 1 y.1) := (uW_measurable 1).comp measurable_fst
  have ha2 : Measurable (fun y : Phase => ang y.2 ^ 2) := (measurable_ang.comp measurable_snd).pow_const 2
  -- the error
  have h1 : (∫⁻ y : Phase, ENNReal.ofReal (uW 1 y.1 * (ang y.2 ^ 2 * |errF (k j) (h j) s y|))) ≤
      ENNReal.ofReal (Real.pi * K₁ * (1 / 2) ^ j) := by
    refine (herr τ (δ j) 1 f₀ (k j) (h j) (hs.δ_nonneg j) one_pos (hs.approx j) s hsτ).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs.δ_le j) (by positivity)
  -- the difference of the collision operators
  have h2 : (∫⁻ y : Phase, ENNReal.ofReal (uW 1 y.1 * |QF (k j) s y - QF (limF k) s y|)) ≤
      ENNReal.ofReal (K₂ * (1 / 2) ^ j) := by
    have hm1 : Measurable (fun y : Phase => ENNReal.ofReal (uW 1 y.1 * |QF (k j) s y - QF (limF k) s y|)) :=
      (hW.mul (continuous_abs.measurable.comp (hQk.sub hQf))).ennreal_ofReal
    have hm2 : Measurable (fun y : Phase => ENNReal.ofReal (uW 1 y.1 * (ang y.2 ^ 2 * |k j s y - limF k s y|))) :=
      (dist_meas (measurable_curry_left (hs.approx j).k_field.meas s) (measurable_curry_left hf.meas s)).ennreal_ofReal
    calc
      _ ≤ ENNReal.ofReal K₂ * ∫⁻ y : Phase, ENNReal.ofReal (uW 1 y.1 * (ang y.2 ^ 2 * |k j s y - limF k s y|)) := by
        rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hm1.aemeasurable,
          MeasureTheory.lintegral_prod _ hm2.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [(hs.approx j).k_field.slice hB hsτ, hf.slice hB hsτ] with x hx1 hx2
        have e1 := hlip _ _ hx1 hx2
        have hw := (uW_pos 1 x).le
        calc
          _ = ENNReal.ofReal (uW 1 x) * ∫⁻ v : Vec3, ENNReal.ofReal |QF (k j) s (x, v) - QF (limF k) s (x, v)| := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun v => ?_
            rw [ENNReal.ofReal_mul hw]
          _ ≤ ENNReal.ofReal (uW 1 x) * (ENNReal.ofReal K₂ *
              ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * |k j s (x, v) - limF k s (x, v)|)) := mul_le_mul_right e1 _
          _ = _ := by
            rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            refine lintegral_congr fun v => ?_
            rw [ENNReal.ofReal_mul hw]
      _ ≤ ENNReal.ofReal K₂ * ENNReal.ofReal ((1 / 2) ^ j) := mul_le_mul_right (hs.dist_lim hp hB j hsτ) _
      _ = _ := (ENNReal.ofReal_mul hK₂).symm
  have hm3 : Measurable (fun y : Phase => ENNReal.ofReal (uW 1 y.1 * (ang y.2 ^ 2 * |errF (k j) (h j) s y|))) :=
    (hW.mul (ha2.mul (continuous_abs.measurable.comp hem))).ennreal_ofReal
  calc
    _ ≤ ∫⁻ y : Phase, (ENNReal.ofReal (uW 1 y.1 * (ang y.2 ^ 2 * |errF (k j) (h j) s y|)) +
        ENNReal.ofReal (uW 1 y.1 * |QF (k j) s y - QF (limF k) s y|)) := by
      refine lintegral_mono fun y => ?_
      have hw := (uW_pos 1 y.1).le
      rw [← ENNReal.ofReal_add (mul_nonneg hw (mul_nonneg (sq_nonneg _) (abs_nonneg _)))
        (mul_nonneg hw (abs_nonneg _)), ← mul_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hw)
      have e1 : srcF (k j) (h j) s y - QF (limF k) s y =
          errF (k j) (h j) s y + (QF (k j) s y - QF (limF k) s y) := by unfold errF QF; ring
      have e2 : 1 ≤ ang y.2 ^ 2 := one_le_pow₀ (one_le_ang y.2)
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact le_mul_of_one_le_left (abs_nonneg _) e2
    _ = _ := lintegral_add_left hm3 _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The weight is bounded from below along a path. -/
lemma uW_path {τ s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) (z : Phase) : uW 1 (|z.1| + τ * |z.2 0|) ≤ uW 1 (tr s z).1 := by
  unfold uW
  refine inv_anti₀ (by positivity) ?_
  have h1 : |z.1 + s * z.2 0| ≤ |z.1| + τ * |z.2 0| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
  have h2 : (z.1 + s * z.2 0) ^ 2 ≤ (|z.1| + τ * |z.2 0|) ^ 2 := by
    rw [← sq_abs (z.1 + s * z.2 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  change 1 + ((z.1 + s * z.2 0) / 1) ^ 2 ≤ _
  simp only [div_one]
  linarith

/-- **The limit solves the equation** along almost every free path, for all times. -/
lemma ApproxSeq.limit_mild (hp : 6 < p) (hσ : 6 < σ) (hσp : σ ≤ p) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hs : ApproxSeq p B τ σ f₀ δ k h) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) τ,
      IntervalIntegrable (fun s => QF (limF k) s (tr s z)) volume 0 t ∧
        limF k t (tr t z) = f₀ z + ∫ s in (0 : ℝ)..t, QF (limF k) s (tr s z) := by
  obtain ⟨M, hM, hsrc⟩ := ApproxSeq.source (B := B) hp hσ hσp hB
  have hf := hs.field hp hB
  let g : ℕ → ℝ × Phase → ℝ := fun j q =>
    uW 1 (tr q.1 q.2).1 * |srcF (k j) (h j) q.1 (tr q.1 q.2) - QF (limF k) q.1 (tr q.1 q.2)|
  have hpath : Measurable (fun q : ℝ × Phase => (q.1, tr q.1 q.2)) := measurable_fst.prodMk tr_meas2
  have hSm : ∀ j, Measurable (fun q : ℝ × Phase => srcF (k j) (h j) q.1 (tr q.1 q.2)) := fun j => by
    have e1 := (srcF_meas (hs.approx j).k_field.meas (hs.approx j).h_field.meas).comp hpath
    exact e1
  have hQm : Measurable (fun q : ℝ × Phase => QF (limF k) q.1 (tr q.1 q.2)) := by
    have e1 := (uniq_measurable_Q hf.meas).comp hpath
    exact e1
  have hgm : ∀ j, Measurable (g j) := fun j =>
    ((uW_measurable 1).comp tr_meas2.fst).mul (continuous_abs.measurable.comp ((hSm j).sub hQm))
  let G : ℕ → Phase → ℝ≥0∞ := fun j z => ∫⁻ s in Icc (0 : ℝ) τ, ENNReal.ofReal (g j (s, z))
  have hGm : ∀ j, Measurable (G j) := fun j => by
    have e1 : Measurable (fun q : Phase × ℝ => ENNReal.ofReal (g j (q.2, q.1))) :=
      ((hgm j).comp measurable_swap).ennreal_ofReal
    exact e1.lintegral_prod_right' (ν := volume.restrict (Icc (0 : ℝ) τ))
  have hGint : ∀ j, (∫⁻ z : Phase, G j z) ≤ ENNReal.ofReal ((M * τ) * (1 / 2) ^ j) := by
    intro j
    have e1 : (∫⁻ z : Phase, G j z) = ∫⁻ s in Icc (0 : ℝ) τ, ∫⁻ z : Phase, ENNReal.ofReal (g j (s, z)) :=
      (lintegral_lintegral_swap (f := fun s z => ENNReal.ofReal (g j (s, z))) (hgm j).ennreal_ofReal.aemeasurable).symm
    rw [e1]
    calc
      _ ≤ ∫⁻ _s in Icc (0 : ℝ) τ, ENNReal.ofReal (M * (1 / 2) ^ j) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hsτ => ?_
        have hsec : Measurable (fun y : Phase => (s, y)) := measurable_const.prodMk measurable_id
        have e2 : Measurable (fun y : Phase =>
            ENNReal.ofReal (uW 1 y.1 * |srcF (k j) (h j) s y - QF (limF k) s y|)) := by
          have e3 : Measurable (fun y : Phase => srcF (k j) (h j) s y) := by
            have e4 := (srcF_meas (hs.approx j).k_field.meas (hs.approx j).h_field.meas).comp hsec
            exact e4
          have e5 : Measurable (fun y : Phase => QF (limF k) s y) := by
            have e6 := (uniq_measurable_Q hf.meas).comp hsec
            exact e6
          exact (((uW_measurable 1).comp measurable_fst).mul
            (continuous_abs.measurable.comp (e3.sub e5))).ennreal_ofReal
        have e7 := (tr_mp s).lintegral_comp e2
        exact e7.le.trans (hsrc τ f₀ δ k h hs j s hsτ)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have hsum := tsum_ae hGm (by positivity : 0 ≤ M * τ) hGint
  have hmild : ∀ᵐ z : Phase ∂volume, ∀ j, ∀ t ∈ Icc (0 : ℝ) τ,
      IntervalIntegrable (fun s => srcF (k j) (h j) s (tr s z)) volume 0 t ∧
        k j t (tr t z) = f₀ z + ∫ s in (0 : ℝ)..t, srcF (k j) (h j) s (tr s z) :=
    ae_all_iff.mpr fun j => (hs.approx j).mild
  filter_upwards [hsum, hmild] with z hz1 hz2
  have hG0 : Tendsto (fun j => G j z) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz1
  have hGfin : ∀ j, G j z ≠ ⊤ := fun j => ne_top_of_tsum_ne_top hz1 j
  let S : ℕ → ℝ → ℝ := fun j s => srcF (k j) (h j) s (tr s z)
  let F : ℝ → ℝ := fun s => QF (limF k) s (tr s z)
  have hsecz : Measurable (fun s : ℝ => (s, z)) := measurable_id.prodMk measurable_const
  have hSzm : ∀ j, Measurable (S j) := fun j => by
    have e1 := (hSm j).comp hsecz
    exact e1
  have hFm : Measurable F := by
    have e1 := hQm.comp hsecz
    exact e1
  let b := uW 1 (|z.1| + τ * |z.2 0|)
  have hb : 0 < b := uW_pos _ _
  have hdiff : ∀ j, (∫⁻ s in Icc (0 : ℝ) τ, ‖S j s - F s‖ₑ) ≤ (ENNReal.ofReal b)⁻¹ * G j z := by
    intro j
    have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
    have e1 : ENNReal.ofReal b * (∫⁻ s in Icc (0 : ℝ) τ, ‖S j s - F s‖ₑ) ≤ G j z := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun s hsτ => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hb.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (uW_path hsτ z) (abs_nonneg _))
    calc (∫⁻ s in Icc (0 : ℝ) τ, ‖S j s - F s‖ₑ)
        = (ENNReal.ofReal b)⁻¹ * (ENNReal.ofReal b * ∫⁻ s in Icc (0 : ℝ) τ, ‖S j s - F s‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul_right e1 _
  have hbinv : (ENNReal.ofReal b)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hb).ne'
  have hFi : IntegrableOn F (Icc (0 : ℝ) τ) volume := by
    have e1 : IntegrableOn (S 0) (Icc (0 : ℝ) τ) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mp (hz2 0 τ ⟨hτ.le, le_rfl⟩).1
    have e2 : IntegrableOn (fun s => S 0 s - F s) (Icc (0 : ℝ) τ) volume := by
      refine ⟨((hSzm 0).sub hFm).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      exact lt_of_le_of_lt (hdiff 0) (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hbinv)
        (lt_top_iff_ne_top.mpr (hGfin 0)))
    refine (e1.sub e2).congr (Eventually.of_forall fun s => ?_)
    simp
  intro t ht
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) τ := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hFt : IntegrableOn F (Ioc (0 : ℝ) t) volume := hFi.mono_set hsub
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hFt, ?_⟩
  have hlim : Tendsto (fun j => ∫ s in Ioc (0 : ℝ) t, S j s) atTop (𝓝 (∫ s in Ioc (0 : ℝ) t, F s)) := by
    refine tendsto_integral_of_L1 F hFt.aestronglyMeasurable (Eventually.of_forall fun j =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (hz2 j t ht).1) ?_
    have e1 : Tendsto (fun j => (ENNReal.ofReal b)⁻¹ * G j z) atTop (𝓝 0) := by
      have e2 := ENNReal.Tendsto.const_mul hG0 (Or.inr hbinv)
      rwa [mul_zero] at e2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e1 (fun j => bot_le) fun j => ?_
    exact (lintegral_mono_set hsub).trans (hdiff j)
  refine limF_eq (fun j => (hs.approx j).k_field.nonneg t _) ?_
  have e3 : (fun j => k j t (tr t z)) = fun j => f₀ z + ∫ s in Ioc (0 : ℝ) t, S j s := by
    ext j
    rw [(hz2 j t ht).2, intervalIntegral.integral_of_le ht.1]
  rw [e3, intervalIntegral.integral_of_le ht.1]
  exact tendsto_const_nhds.add hlim

end limit

/-- **Local solutions** with the initial time zero. -/
theorem local_zero {p : ℝ} (hp : 6 < p) :
    ∃ C₄ ≥ (1 : ℝ), ∀ P ≥ (1 : ℝ), ∃ τ > (0 : ℝ), ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ ≤ ENNReal.ofReal P →
        ∃ f : ℝ → Phase → ℝ, Field p (C₄ * P) τ f ∧ (∀ z, f 0 z = f₀ z) ∧
          ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc (0 : ℝ) τ,
            IntervalIntegrable (fun s => QF f s (tr s z)) volume 0 t ∧
              f t (tr t z) = f₀ z + ∫ s in (0 : ℝ)..t, QF f s (tr s z) := by
  obtain ⟨C₄, hC₄, σ, hσ, hσp, hex⟩ := exists_approx hp
  refine ⟨C₄, hC₄, ?_⟩
  intro P hP
  obtain ⟨τ, hτ, hex'⟩ := hex P hP
  refine ⟨τ, hτ, ?_⟩
  intro f₀ hf₀ hf₀n hf₀b
  have hB : 0 ≤ C₄ * P := by positivity
  have hcl := approx_close (B := C₄ * P) hp hσ hσp hB hτ
  choose! D hD0 hD using hcl
  have he : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  obtain ⟨δ, hδ0, hδ⟩ := thresholds (D := fun j : ℕ => min ((1 / 2 : ℝ) ^ j) (D ((1 / 2) ^ j)))
    (fun j => lt_min (he j) (hD0 _ (he j)))
  choose k h hkh using fun j => hex' f₀ hf₀ hf₀n hf₀b (δ j) (hδ0 j)
  have hs : ApproxSeq p (C₄ * P) τ σ f₀ δ k h := by
    refine ⟨hkh, fun j => (hδ0 j).le, fun j => (hδ j j le_rfl).trans (min_le_left _ _), fun j i hji t ht => ?_⟩
    exact hD _ (he j) (δ j) (δ i) f₀ (k j) (h j) (k i) (h i) (hδ0 j).le ((hδ j j le_rfl).trans (min_le_right _ _))
      (hδ0 i).le ((hδ j i hji).trans (min_le_right _ _)) (hkh j) (hkh i) t ht
  refine ⟨limF k, hs.field hp hB, fun z => ?_, hs.limit_mild hp hσ hσp hB hτ⟩
  refine limF_eq (fun j => (hkh j).k_field.nonneg 0 z) ?_
  simp only [(hkh _).init]
  exact tendsto_const_nhds

end GasFollowsEuler.LocalAux

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ScaledFlowAux1

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

public import GasFollowsEuler.Steps.ScaledFlowAuxSpace

import Mathlib.Tactic

@[expose] public section

/-!
# The difference of two mass coordinates

A function `D(t, x)` with `|∂_x D| ≤ μ + L |D|` and `|∂_t D| ≤ μ + L |D|`, where the integral of `μ` over an interval is at most `Q` at each time.
Then `D` is at most a constant times `Q`, if `D(0, 0) = 0`. The constant depends on `L l`, `L T` and `T / l`, where `l` is the length of the interval.
-/

namespace GasFollowsEuler.DispCore

open MeasureTheory Set Filter BoltzmannRelaxation SFlow

open scoped ENNReal Topology

/-! ### Gronwall's inequality in space -/

private lemma dc_triangle (a b : ℝ) : ENNReal.ofReal |a| ≤ ENNReal.ofReal |b| + ENNReal.ofReal |a - b| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_add_le b (a - b)
  rwa [add_sub_cancel] at this

private lemma dc_right {φ : ℝ → ℝ} {ν : ℝ → ℝ≥0∞} {L Q c d : ℝ} (hL : 0 < L) (hQ : 0 ≤ Q) (hφ : Continuous φ) (hν : Measurable ν)
    (h : ∀ x x', x ≤ x' → ENNReal.ofReal |φ x' - φ x| ≤ ∫⁻ s in Icc x x', (ν s + ENNReal.ofReal (L * |φ s|)))
    (hI : ∫⁻ s in Icc c d, ν s ≤ ENNReal.ofReal Q) {x x' : ℝ} (hx : c ≤ x) (hxx : x ≤ x') (hx' : x' ≤ d) :
    |φ x'| ≤ 2 * Real.exp (2 * L * (d - c)) * (|φ x| + Q) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn (s := Icc x d))
  have h1 : ∀ s ∈ Icc x d, ENNReal.ofReal |φ s| ≤ ENNReal.ofReal (|φ x| + Q) + ENNReal.ofReal L * ∫⁻ r in Icc x s, ENNReal.ofReal |φ r| := by
    intro s hs
    calc ENNReal.ofReal |φ s| ≤ ENNReal.ofReal |φ x| + ENNReal.ofReal |φ s - φ x| := dc_triangle _ _
      _ ≤ ENNReal.ofReal |φ x| + ∫⁻ r in Icc x s, (ν r + ENNReal.ofReal (L * |φ r|)) := add_le_add le_rfl (h x s hs.1)
      _ = ENNReal.ofReal |φ x| + ((∫⁻ r in Icc x s, ν r) + ENNReal.ofReal L * ∫⁻ r in Icc x s, ENNReal.ofReal |φ r|) := by
          rw [lintegral_add_left hν, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp only [ENNReal.ofReal_mul hL.le]
      _ ≤ ENNReal.ofReal |φ x| + (ENNReal.ofReal Q + ENNReal.ofReal L * ∫⁻ r in Icc x s, ENNReal.ofReal |φ r|) := by
          gcongr
          exact (lintegral_mono_set (Icc_subset_Icc hx hs.2)).trans hI
      _ = _ := by rw [← add_assoc, ← ENNReal.ofReal_add (abs_nonneg _) hQ]
  have h2 := sf_gronwall (E := fun s => ENNReal.ofReal |φ s|) (a := x) (b := d) (M := M) (A := |φ x| + Q) (by positivity) hL
    (fun s hs => ENNReal.ofReal_le_ofReal (hM s hs)) h1 x' ⟨hxx, hx'⟩
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine h2.trans ?_
  have h3 : Real.exp (2 * L * (x' - x)) ≤ Real.exp (2 * L * (d - c)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h4 : 0 ≤ |φ x| + Q := by positivity
  calc _ ≤ 2 * (|φ x| + Q) * Real.exp (2 * L * (d - c)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

private lemma dc_neg_int (F : ℝ → ℝ≥0∞) (a b : ℝ) : ∫⁻ s in Icc a b, F (-s) = ∫⁻ s in Icc (-b) (-a), F s := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding F
    (Icc (-b) (-a))
  rw [← h]
  congr 2
  ext s
  simp only [mem_Icc, mem_preimage, neg_le_neg_iff]
  exact and_comm

/-- Two values of `D(t, ·)` in the interval. -/
theorem dc_space {φ : ℝ → ℝ} {ν : ℝ → ℝ≥0∞} {L Q c d : ℝ} (hL : 0 < L) (hQ : 0 ≤ Q) (hφ : Continuous φ) (hν : Measurable ν)
    (h : ∀ x x', x ≤ x' → ENNReal.ofReal |φ x' - φ x| ≤ ∫⁻ s in Icc x x', (ν s + ENNReal.ofReal (L * |φ s|)))
    (hI : ∫⁻ s in Icc c d, ν s ≤ ENNReal.ofReal Q) {x x' : ℝ} (hx : x ∈ Icc c d) (hx' : x' ∈ Icc c d) :
    |φ x'| ≤ 2 * Real.exp (2 * L * (d - c)) * (|φ x| + Q) := by
  rcases le_total x x' with hxx | hxx
  · exact dc_right hL hQ hφ hν h hI hx.1 hxx hx'.2
  · have h1 := dc_right (φ := fun s => φ (-s)) (ν := fun s => ν (-s)) (c := -d) (d := -c) hL hQ (hφ.comp continuous_neg) (hν.comp measurable_neg)
      (fun a b hab => by
        have h2 := h (-b) (-a) (by linarith)
        rw [← dc_neg_int (fun s => ν s + ENNReal.ofReal (L * |φ s|)) a b, abs_sub_comm] at h2
        exact h2)
      (by rw [dc_neg_int ν (-d) (-c), neg_neg, neg_neg]; exact hI) (x := -x) (x' := -x') (by linarith [hx.2]) (by linarith) (by linarith [hx'.1])
    simp only [neg_neg] at h1
    rwa [show -c - -d = d - c by ring] at h1

/-! ### Gronwall's inequality in time -/

/-- The bound for `D` on an interval `[c, d]` that contains zero. -/
theorem dc_main {μ : ℝ → ℝ → ℝ≥0∞} {D : ℝ → ℝ → ℝ} {T' L Q c d : ℝ} (hL : 0 < L) (hQ : 0 ≤ Q) (hT : 0 ≤ T') (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < d)
    (hμ : Measurable (Function.uncurry μ)) (hD : Continuous (Function.uncurry D))
    (space : ∀ t ∈ Icc 0 T', ∀ x x', x ≤ x' → ENNReal.ofReal |D t x' - D t x| ≤ ∫⁻ s in Icc x x', (μ t s + ENNReal.ofReal (L * |D t s|)))
    (time : ∀ᵐ x : ℝ, ∀ t ∈ Icc 0 T', ENNReal.ofReal |D t x - D 0 x| ≤ ∫⁻ s in Icc 0 t, (μ s x + ENNReal.ofReal (L * |D s x|)))
    (hI : ∀ t ∈ Icc 0 T', ∫⁻ s in Icc c d, μ t s ≤ ENNReal.ofReal Q) (h0 : D 0 0 = 0) :
    ∀ t ∈ Icc 0 T', ∀ x ∈ Icc c d,
      |D t x| ≤ 2 * Real.exp (2 * L * (d - c)) *
        (2 * (2 * Real.exp (2 * L * (d - c)) + T' / (d - c)) * Real.exp (2 * L * T') + 1) * Q := by
  obtain ⟨l, hl⟩ : ∃ l, l = d - c := ⟨_, rfl⟩
  have hl0 : 0 < l := by linarith
  rw [← hl]
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * Real.exp (2 * L * l) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  rw [← hG]
  have hDs : ∀ t, Continuous (D t) := fun t => hD.comp (by fun_prop : Continuous fun x : ℝ => (t, x))
  have hμs : ∀ t, Measurable (μ t) := fun t => hμ.comp measurable_prodMk_left
  have hsp : ∀ t ∈ Icc 0 T', ∀ x ∈ Icc c d, ∀ x' ∈ Icc c d, |D t x'| ≤ G * (|D t x| + Q) := by
    intro t ht x hx x' hx'
    have := dc_space hL hQ (hDs t) (hμs t) (space t ht) (hI t ht) hx hx'
    rwa [← hl, ← hG] at this
  have hD0 : ∀ x ∈ Icc c d, |D 0 x| ≤ G * Q := fun x hx => by
    have := hsp 0 ⟨le_rfl, hT⟩ 0 ⟨hc, hd⟩ x hx
    rwa [h0, abs_zero, zero_add] at this
  have hvol : volume (Icc c d) = ENNReal.ofReal l := by rw [Real.volume_Icc, hl]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hD.continuousOn (s := Icc 0 T' ×ˢ Icc c d))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨⟨le_rfl, hT⟩, hc, hd⟩)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ≥0∞, A = fun t => ∫⁻ x in Icc c d, ENNReal.ofReal |D t x| := ⟨_, rfl⟩
  have hAM : ∀ t ∈ Icc 0 T', A t ≤ ENNReal.ofReal (M * l) := by
    intro t ht
    rw [hA]
    calc _ ≤ ∫⁻ _x in Icc c d, ENNReal.ofReal M := setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal (hM (t, x) ⟨ht, hx⟩)
      _ = _ := by rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul hM0]
  have hA0 : A 0 ≤ ENNReal.ofReal (G * Q * l) := by
    rw [hA]
    calc _ ≤ ∫⁻ _x in Icc c d, ENNReal.ofReal (G * Q) := setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal (hD0 x hx)
      _ = _ := by rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
  have hDm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |D q.1 q.2| := (continuous_abs.measurable.comp hD.measurable).ennreal_ofReal
  have hstep : ∀ t ∈ Icc 0 T', A t ≤ ENNReal.ofReal (G * Q * l + T' * Q) + ENNReal.ofReal L * ∫⁻ s in Icc 0 t, A s := by
    intro t ht
    have h1 : ∀ᵐ x : ℝ, ENNReal.ofReal |D t x| ≤ ENNReal.ofReal |D 0 x| + ((∫⁻ s in Icc 0 t, μ s x) + ENNReal.ofReal L * ∫⁻ s in Icc 0 t, ENNReal.ofReal |D s x|) := by
      filter_upwards [time] with x hx
      refine (dc_triangle (D t x) (D 0 x)).trans (add_le_add le_rfl ((hx t ht).trans (le_of_eq ?_)))
      have m0 : Measurable fun s : ℝ => μ s x := hμ.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_add_left m0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [ENNReal.ofReal_mul hL.le]
    have m1 : Measurable fun x : ℝ => ENNReal.ofReal |D 0 x| := hDm.comp measurable_prodMk_left
    have m2 : Measurable fun x : ℝ => ∫⁻ s in Icc 0 t, μ s x := by
      have hsw : Measurable (Function.uncurry fun x s => μ s x) := hμ.comp measurable_swap
      exact hsw.lintegral_prod_right'
    have s1 : ∫⁻ x in Icc c d, ∫⁻ s in Icc 0 t, μ s x = ∫⁻ s in Icc 0 t, ∫⁻ x in Icc c d, μ s x := by
      have hsw : Measurable (Function.uncurry fun x s => μ s x) := hμ.comp measurable_swap
      exact lintegral_lintegral_swap (f := fun x s => μ s x) hsw.aemeasurable
    have s2 : ∫⁻ x in Icc c d, ∫⁻ s in Icc 0 t, ENNReal.ofReal |D s x| = ∫⁻ s in Icc 0 t, A s := by
      rw [hA]
      have hsw : Measurable (Function.uncurry fun x s => ENNReal.ofReal |D s x|) := hDm.comp measurable_swap
      exact lintegral_lintegral_swap (f := fun x s => ENNReal.ofReal |D s x|) hsw.aemeasurable
    have s3 : ∫⁻ s in Icc 0 t, ∫⁻ x in Icc c d, μ s x ≤ ENNReal.ofReal (T' * Q) := by
      calc _ ≤ ∫⁻ _s in Icc 0 t, ENNReal.ofReal Q := setLIntegral_mono' measurableSet_Icc fun s hs => hI s ⟨hs.1, hs.2.trans ht.2⟩
        _ = ENNReal.ofReal (Q * t) := by rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hQ]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht.2 hQ)
    calc A t = ∫⁻ x in Icc c d, ENNReal.ofReal |D t x| := by rw [hA]
      _ ≤ ∫⁻ x in Icc c d, (ENNReal.ofReal |D 0 x| + ((∫⁻ s in Icc 0 t, μ s x) + ENNReal.ofReal L * ∫⁻ s in Icc 0 t, ENNReal.ofReal |D s x|)) :=
          lintegral_mono_ae (ae_restrict_of_ae h1)
      _ = A 0 + ((∫⁻ s in Icc 0 t, ∫⁻ x in Icc c d, μ s x) + ENNReal.ofReal L * ∫⁻ s in Icc 0 t, A s) := by
          rw [lintegral_add_left m1, lintegral_add_left m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, s1, s2, hA]
      _ ≤ ENNReal.ofReal (G * Q * l) + (ENNReal.ofReal (T' * Q) + ENNReal.ofReal L * ∫⁻ s in Icc 0 t, A s) :=
          add_le_add hA0 (add_le_add s3 le_rfl)
      _ = _ := by rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hgr := sf_gronwall (E := A) (a := 0) (b := T') (M := M * l) (A := G * Q * l + T' * Q) (by positivity) hL hAM hstep
  intro t ht x hx
  have h1 := hgr t ht
  rw [sub_zero] at h1
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * (G + T' / l) * Real.exp (2 * L * T') := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have h2 : A t ≤ ENNReal.ofReal (P * Q * l) := by
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : Real.exp (2 * L * t) ≤ Real.exp (2 * L * T') := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    calc _ ≤ 2 * (G * Q * l + T' * Q) * Real.exp (2 * L * T') := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [hP]; field_simp
  obtain ⟨x', hx', hle⟩ := exists_le_setLAverage (μ := volume) (s := Icc c d) (by rw [hvol]; simp [hl0]) (by rw [hvol]; simp)
    ((hDm.comp (measurable_prodMk_left (x := t))).aemeasurable)
  have h4 : |D t x'| ≤ P * Q := by
    rw [setLAverage_eq, hvol] at hle
    have h5 : ENNReal.ofReal |D t x'| ≤ ENNReal.ofReal (P * Q) := by
      refine hle.trans (ENNReal.div_le_of_le_mul ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [hA] at h2
      exact h2
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  calc |D t x| ≤ G * (|D t x'| + Q) := hsp t ht x' hx' x hx
    _ ≤ G * (P * Q + Q) := mul_le_mul_of_nonneg_left (by linarith) hG0.le
    _ = _ := by rw [hP]; ring

end GasFollowsEuler.DispCore

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.FluxAux

@[expose] public section

/-!
# The interaction of all pairs of particles

The integral of `|v₁ - w₁| F(t, x, v) F(t, x, w)` counts the pairs of particles that meet. Along the two free paths the product
of the two values of `F` changes only by the source `q`. So the pairs that meet are bounded by the pairs at the first time and
by the source. A weight that vanishes at the distance `1/ε` makes this small in short time intervals.
-/

namespace GasFollowsEuler

namespace StripTools

open MeasureTheory Set Filter BoltzmannRelaxation FluxTools

open scoped ENNReal Topology

/-! ### One pair -/

theorem pair_core {s t τ κ : ℝ} (hκ : 0 ≤ κ) (hτ : τ ∈ Icc s t) {a α b β : ℝ → ℝ}
    (hα : IntervalIntegrable α volume s t) (ha : ∀ r ∈ Icc s t, a r = a s + ∫ q in s..r, α q)
    (hβ : IntervalIntegrable β volume s t) (hb : ∀ r ∈ Icc s t, b r = b s + ∫ q in s..r, β q)
    (ha0 : ∀ r ∈ Icc s t, 0 ≤ a r) (hb0 : ∀ r ∈ Icc s t, 0 ≤ b r) :
    ENNReal.ofReal (a τ * b τ) ≤ {r | κ * |r - τ| ≤ 1}.indicator (fun r => ENNReal.ofReal (a r * b r)) s +
      ∫⁻ r in Icc s t, {r | κ * |r - τ| ≤ 1}.indicator
        (fun r => ENNReal.ofReal (κ * (a r * b r) + (|α r| * b r + a r * |β r|))) r := by
  obtain ⟨σ, hsσ, hστ, hin, hend⟩ : ∃ σ, s ≤ σ ∧ σ ≤ τ ∧ (∀ r ∈ Icc σ τ, κ * (τ - r) ≤ 1) ∧
      (σ = s ∨ κ * (τ - σ) = 1) := by
    by_cases h : κ * (τ - s) ≤ 1
    · exact ⟨s, le_rfl, hτ.1, fun r hr => le_trans (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hκ) h, Or.inl rfl⟩
    · push Not at h
      have hκ' : 0 < κ := by
        rcases hκ.lt_or_eq with h1 | h1
        · exact h1
        · rw [← h1] at h; norm_num at h
      have h1 : κ * (τ - (τ - 1 / κ)) = 1 := by field_simp; ring
      refine ⟨τ - 1 / κ, ?_, by linarith [one_div_pos.mpr hκ'], fun r hr => ?_, Or.inr h1⟩
      · have h2 : 1 / κ < τ - s := by rw [div_lt_iff₀ hκ']; linarith
        linarith
      · rw [← h1]; exact mul_le_mul_of_nonneg_left (by linarith [hr.1]) hκ
  obtain ⟨hα', ha'⟩ := ac_restrict hsσ hτ.2 hστ hα ha
  obtain ⟨hβ', hb'⟩ := ac_restrict hsσ hτ.2 hστ hβ hb
  have hac := ac_continuousOn hστ hα' ha'
  have hbc := ac_continuousOn hστ hβ' hb'
  have hu : uIcc σ τ = Icc σ τ := uIcc_of_le hστ
  have hsub : ∀ r ∈ Icc σ τ, r ∈ Icc s t := fun r hr => ⟨hsσ.trans hr.1, hr.2.trans hτ.2⟩
  set P : ℝ → ℝ := fun r => a r * b r with hP
  set γ : ℝ → ℝ := fun r => α r * b r + a r * β r with hγ
  have hγi : IntervalIntegrable γ volume σ τ :=
    (hα'.mul_continuousOn (by rw [hu]; exact hbc)).add (hβ'.continuousOn_mul (by rw [hu]; exact hac))
  have hPac : ∀ r ∈ Icc σ τ, P r = P σ + ∫ q in σ..r, γ q := by
    intro r hr
    obtain ⟨hα1, ha1⟩ := ac_restrict le_rfl hr.2 hr.1 hα' ha'
    obtain ⟨hβ1, hb1⟩ := ac_restrict le_rfl hr.2 hr.1 hβ' hb'
    have h1 := ac_prod_sub_eq_integral hr.1 hα1 hβ1 ha1 hb1
    simp only [hP, hγ]; linarith
  have hPc : ContinuousOn P (uIcc σ τ) := by rw [hu]; exact hac.mul hbc
  have h1 := affine_ac (c₀ := 1 - κ * τ) (k := κ) hστ hγi hPac
  set G : ℝ → ℝ := fun r => κ * (a r * b r) + (|α r| * b r + a r * |β r|) with hG
  have hGi : IntervalIntegrable G volume σ τ :=
    (hPc.intervalIntegrable.const_mul κ).add
      ((hα'.abs.mul_continuousOn (by rw [hu]; exact hbc)).add (hβ'.abs.continuousOn_mul (by rw [hu]; exact hac)))
  have hG0 : ∀ r ∈ Icc σ τ, 0 ≤ G r := by
    intro r hr
    have h2 := ha0 r (hsub r hr)
    have h3 := hb0 r (hsub r hr)
    simp only [hG]; positivity
  have h2 : ∫ r in σ..τ, (κ * P r + (1 - κ * τ + κ * r) * γ r) ≤ ∫ r in σ..τ, G r := by
    refine intervalIntegral.integral_mono_on hστ
      ((hPc.intervalIntegrable.const_mul κ).add (hγi.continuousOn_mul (by fun_prop))) hGi fun r hr => ?_
    have h3 := ha0 r (hsub r hr)
    have h4 := hb0 r (hsub r hr)
    have h5 : 0 ≤ 1 - κ * τ + κ * r := by have := hin r hr; linarith
    have h6 : 1 - κ * τ + κ * r ≤ 1 := by
      have := mul_nonneg hκ (sub_nonneg.mpr hr.2); linarith
    have h7 : γ r ≤ |α r| * b r + a r * |β r| :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) h4) (mul_le_mul_of_nonneg_left (le_abs_self _) h3)
    have h8 : 0 ≤ |α r| * b r + a r * |β r| := by positivity
    simp only [hG, hP]
    have h9 : (1 - κ * τ + κ * r) * γ r ≤ (1 - κ * τ + κ * r) * (|α r| * b r + a r * |β r|) :=
      mul_le_mul_of_nonneg_left h7 h5
    have h10 : (1 - κ * τ + κ * r) * (|α r| * b r + a r * |β r|) ≤ 1 * (|α r| * b r + a r * |β r|) :=
      mul_le_mul_of_nonneg_right h6 h8
    linarith
  have hI0 : 0 ≤ ∫ r in σ..τ, G r := intervalIntegral.integral_nonneg hστ hG0
  have hWm : MeasurableSet {r : ℝ | κ * |r - τ| ≤ 1} := measurableSet_le (by fun_prop) measurable_const
  have h3 : ENNReal.ofReal (∫ r in σ..τ, G r) ≤ ∫⁻ r in Icc s t, {r | κ * |r - τ| ≤ 1}.indicator
      (fun r => ENNReal.ofReal (G r)) r := by
    rw [← setLIntegral_ofReal_eq hστ hGi hG0, setLIntegral_indicator hWm]
    refine lintegral_mono_set fun r hr => ⟨?_, hsub r hr⟩
    change κ * |r - τ| ≤ 1
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
    exact hin r hr
  have h4 : ENNReal.ofReal ((1 - κ * τ + κ * σ) * P σ) ≤
      {r | κ * |r - τ| ≤ 1}.indicator (fun r => ENNReal.ofReal (a r * b r)) s := by
    rcases hend with h | h
    · have h5 : s ∈ {r | κ * |r - τ| ≤ 1} := by
        change κ * |s - τ| ≤ 1
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.1]), ← h]
        exact hin σ ⟨le_rfl, hστ⟩
      rw [indicator_of_mem h5, h]
      refine ENNReal.ofReal_le_ofReal ?_
      have h6 : 0 ≤ a s * b s := mul_nonneg (ha0 s ⟨le_rfl, hτ.1.trans hτ.2⟩) (hb0 s ⟨le_rfl, hτ.1.trans hτ.2⟩)
      have h7 : 1 - κ * τ + κ * s ≤ 1 := by
        have := mul_nonneg hκ (sub_nonneg.mpr hτ.1); linarith
      simp only [hP]; nlinarith
    · have h5 : 1 - κ * τ + κ * σ = 0 := by linarith
      rw [h5, zero_mul, ENNReal.ofReal_zero]; exact zero_le
  have h5 : a τ * b τ ≤ (1 - κ * τ + κ * σ) * P σ + ∫ r in σ..τ, G r := by
    have h6 : (1 - κ * τ + κ * τ) * P τ = a τ * b τ := by simp only [hP]; ring
    linarith
  calc ENNReal.ofReal (a τ * b τ) ≤ ENNReal.ofReal ((1 - κ * τ + κ * σ) * P σ + ∫ r in σ..τ, G r) :=
        ENNReal.ofReal_le_ofReal h5
    _ ≤ ENNReal.ofReal ((1 - κ * τ + κ * σ) * P σ) + ENNReal.ofReal (∫ r in σ..τ, G r) := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add h4 h3

/-! ### All pairs -/

/-- The pairs with a distance at most `1/ε`. -/
def close (ε : ℝ) : Set (Phase × Phase) := {p | ε * |p.1.1 - p.2.1| ≤ 1}

theorem measurableSet_close (ε : ℝ) : MeasurableSet (close ε) := measurableSet_le (by fun_prop) measurable_const

/-- The product at the first time. -/
noncomputable def startTerm (ε : ℝ) (F : Phase → ℝ) : Phase × Phase → ℝ≥0∞ :=
  (close ε).indicator fun p => ENNReal.ofReal (F p.1 * F p.2)

/-- The change of the product. -/
noncomputable def changeTerm (ε : ℝ) (F q : Phase → ℝ) : Phase × Phase → ℝ≥0∞ :=
  (close ε).indicator fun p => ENNReal.ofReal (ε * |p.2.2 0 - p.1.2 0| * (F p.1 * F p.2) +
    (|q p.1| * F p.2 + F p.1 * |q p.2|))

/-- The value of `F` on the path of the particle `z`. -/
noncomputable def onPath (t₀ : ℝ) (F : ℝ → Phase → ℝ) (z : Phase) (r : ℝ) : ℝ := F r (z.1 + (r - t₀) * z.2 0, z.2)

theorem crossing_le {t₀ T ε s t : ℝ} (hε : 0 ≤ ε) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) {F q : ℝ → Phase → ℝ}
    (hF0 : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ F t z) {z z' : Phase}
    (hz : ∀ t ∈ Icc t₀ T, IntervalIntegrable (onPath t₀ q z) volume t₀ t ∧
      onPath t₀ F z t = F t₀ z + ∫ s in t₀..t, onPath t₀ q z s)
    (hz' : ∀ t ∈ Icc t₀ T, IntervalIntegrable (onPath t₀ q z') volume t₀ t ∧
      onPath t₀ F z' t = F t₀ z' + ∫ s in t₀..t, onPath t₀ q z' s) :
    crossing t₀ z.1 (z.2 0) s t (fun r y => onPath t₀ F z r * F r y) z' ≤
      startTerm ε (F s) (shift (s - t₀) z, shift (s - t₀) z') +
        ∫⁻ r in Icc s t, changeTerm ε (F r) (q r) (shift (r - t₀) z, shift (r - t₀) z') := by
  unfold crossing
  by_cases hw : z'.2 0 = z.2 0
  · rw [ite_eq_left hw]; exact zero_le
  rw [ite_eq_right hw]
  have hk : z'.2 0 - z.2 0 ≠ 0 := sub_ne_zero.mpr hw
  set τ := crossTime t₀ z.1 (z.2 0) z' with hτd
  by_cases hτ : τ ∈ Icc s t
  swap
  · rw [indicator_of_notMem hτ]; exact zero_le
  rw [indicator_of_mem hτ]
  have hpos : ∀ r, (r - τ) * (z'.2 0 - z.2 0) = z'.1 + (r - t₀) * z'.2 0 - (z.1 + (r - t₀) * z.2 0) := by
    intro r; rw [hτd]; unfold crossTime; field_simp; ring
  have hstart : ∀ {y : Phase}, (∀ t ∈ Icc t₀ T, IntervalIntegrable (onPath t₀ q y) volume t₀ t ∧
      onPath t₀ F y t = F t₀ y + ∫ s in t₀..t, onPath t₀ q y s) →
      IntervalIntegrable (onPath t₀ q y) volume s t ∧
        ∀ r ∈ Icc s t, onPath t₀ F y r = onPath t₀ F y s + ∫ u in s..r, onPath t₀ q y u := by
    intro y hy
    refine ac_restrict hs le_rfl hst (hy t ⟨hs.trans hst, htT⟩).1 fun r hr => ?_
    have h1 := (hy r ⟨hr.1, hr.2.trans htT⟩).2
    have h2 : onPath t₀ F y t₀ = F t₀ y := by simp [onPath]
    rw [h2]; exact h1
  obtain ⟨hα, ha⟩ := hstart hz
  obtain ⟨hβ, hb⟩ := hstart hz'
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  have hmain := pair_core (κ := ε * |z'.2 0 - z.2 0|) (by positivity) hτ hα ha hβ hb
    (fun r hr => hF0 r (hmem r hr) _) (fun r hr => hF0 r (hmem r hr) _)
  have hW : ∀ r, r ∈ {r : ℝ | ε * |z'.2 0 - z.2 0| * |r - τ| ≤ 1} ↔ (shift (r - t₀) z, shift (r - t₀) z') ∈ close ε := by
    intro r
    change ε * |z'.2 0 - z.2 0| * |r - τ| ≤ 1 ↔ ε * |(z.1 + (r - t₀) * z.2 0) - (z'.1 + (r - t₀) * z'.2 0)| ≤ 1
    rw [mul_assoc, ← abs_mul, mul_comm (z'.2 0 - z.2 0), hpos, abs_sub_comm]
  have hleft : onPath t₀ F z τ * F τ (z.1 + z.2 0 * (τ - t₀), z'.2) = onPath t₀ F z τ * onPath t₀ F z' τ := by
    have h1 := hpos τ
    rw [sub_self, zero_mul] at h1
    have h2 : z.1 + z.2 0 * (τ - t₀) = z'.1 + (τ - t₀) * z'.2 0 := by linarith
    simp only [onPath]; rw [h2]
  beta_reduce
  rw [hleft]
  refine hmain.trans (add_le_add ?_ (lintegral_mono fun r => ?_))
  · by_cases h : (shift (s - t₀) z, shift (s - t₀) z') ∈ close ε
    · unfold startTerm
      rw [indicator_of_mem ((hW s).mpr h), indicator_of_mem h]; exact le_rfl
    · rw [indicator_of_notMem (fun h1 => h ((hW s).mp h1))]; exact zero_le
  · by_cases h : (shift (r - t₀) z, shift (r - t₀) z') ∈ close ε
    · unfold changeTerm
      rw [indicator_of_mem ((hW r).mpr h), indicator_of_mem h]; exact le_rfl
    · rw [indicator_of_notMem (fun h1 => h ((hW r).mp h1))]; exact zero_le

theorem shift_pairs (a : ℝ) {H : Phase × Phase → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z : Phase, ∫⁻ y : Phase, H (shift a z, shift a y) = ∫⁻ z : Phase, ∫⁻ y : Phase, H (z, y) := by
  have h1 : ∀ z : Phase, ∫⁻ y : Phase, H (shift a z, shift a y) = ∫⁻ y : Phase, H (shift a z, y) := fun z =>
    lintegral_shift a (h := fun y => H (shift a z, y)) (hH.comp measurable_prodMk_left)
  simp_rw [h1]
  exact lintegral_shift a (h := fun z => ∫⁻ y : Phase, H (z, y)) hH.lintegral_prod_right'

theorem shift_pairs_time (t₀ s t : ℝ) {K : ℝ → Phase × Phase → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) :
    ∫⁻ z : Phase, ∫⁻ y : Phase, ∫⁻ r in Icc s t, K r (shift (r - t₀) z, shift (r - t₀) y) =
      ∫⁻ r in Icc s t, ∫⁻ z : Phase, ∫⁻ y : Phase, K r (z, y) := by
  have hm : Measurable (fun p : (ℝ × Phase) × Phase => K p.1.1 (shift (p.1.1 - t₀) p.1.2, shift (p.1.1 - t₀) p.2)) := by
    have h1 : Measurable (fun p : (ℝ × Phase) × Phase =>
        ((p.1.1, ((p.1.2.1 + (p.1.1 - t₀) * p.1.2.2 0, p.1.2.2), (p.2.1 + (p.1.1 - t₀) * p.2.2 0, p.2.2))) :
          ℝ × (Phase × Phase))) := by fun_prop
    exact hK.comp h1
  have h2 : ∀ z : Phase, ∫⁻ y : Phase, ∫⁻ r in Icc s t, K r (shift (r - t₀) z, shift (r - t₀) y) =
      ∫⁻ r in Icc s t, ∫⁻ y : Phase, K r (shift (r - t₀) z, shift (r - t₀) y) := by
    intro z
    refine lintegral_lintegral_swap (f := fun (y : Phase) (r : ℝ) => K r (shift (r - t₀) z, shift (r - t₀) y)) ?_
    exact (hm.comp (by fun_prop : Measurable fun p : Phase × ℝ => ((p.2, z), p.1))).aemeasurable
  simp_rw [h2]
  rw [lintegral_lintegral_swap (f := fun (z : Phase) (r : ℝ) =>
    ∫⁻ y : Phase, K r (shift (r - t₀) z, shift (r - t₀) y))]
  · exact lintegral_congr fun r => shift_pairs (r - t₀) (hK.comp measurable_prodMk_left)
  · exact (hm.lintegral_prod_right'.comp measurable_swap).aemeasurable

theorem measurable_startTerm (ε : ℝ) {F : Phase → ℝ} (hF : Measurable F) : Measurable (startTerm ε F) :=
  Measurable.indicator (by fun_prop) (measurableSet_close ε)

theorem measurable_changeTerm (ε : ℝ) {F q : ℝ → Phase → ℝ} (hF : Measurable (Function.uncurry F))
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry fun (r : ℝ) (p : Phase × Phase) => changeTerm ε (F r) (q r) p) := by
  have h1 : Measurable fun p : ℝ × (Phase × Phase) => F p.1 p.2.1 := hF.comp (by fun_prop :
    Measurable fun p : ℝ × (Phase × Phase) => (p.1, p.2.1))
  have h2 : Measurable fun p : ℝ × (Phase × Phase) => F p.1 p.2.2 := hF.comp (by fun_prop :
    Measurable fun p : ℝ × (Phase × Phase) => (p.1, p.2.2))
  have h3 : Measurable fun p : ℝ × (Phase × Phase) => |q p.1 p.2.1| := continuous_abs.measurable.comp
    (hq.comp (by fun_prop : Measurable fun p : ℝ × (Phase × Phase) => (p.1, p.2.1)))
  have h4 : Measurable fun p : ℝ × (Phase × Phase) => |q p.1 p.2.2| := continuous_abs.measurable.comp
    (hq.comp (by fun_prop : Measurable fun p : ℝ × (Phase × Phase) => (p.1, p.2.2)))
  have h5 : Measurable fun p : ℝ × (Phase × Phase) => ENNReal.ofReal (ε * |p.2.2.2 0 - p.2.1.2 0| *
      (F p.1 p.2.1 * F p.1 p.2.2) + (|q p.1 p.2.1| * F p.1 p.2.2 + F p.1 p.2.1 * |q p.1 p.2.2|)) :=
    ENNReal.measurable_ofReal.comp (((by fun_prop : Measurable fun p : ℝ × (Phase × Phase) =>
      ε * |p.2.2.2 0 - p.2.1.2 0|).mul (h1.mul h2)).add ((h3.mul h2).add (h1.mul h4)))
  exact h5.indicator (measurable_snd (measurableSet_close ε))

/-- The meeting pairs, before the integration over the first term and the change. -/
theorem interaction_pre {t₀ T ε s t : ℝ} (hε : 0 ≤ ε) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) {F q : ℝ → Phase → ℝ}
    (hFm : Measurable (Function.uncurry F)) (hqm : Measurable (Function.uncurry q))
    (hF0 : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ F t z)
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T, IntervalIntegrable (onPath t₀ q z) volume t₀ t ∧
      onPath t₀ F z t = F t₀ z + ∫ s in t₀..t, onPath t₀ q z s) :
    ∫⁻ r in Icc s t, ∫⁻ z : Phase, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * (F r z * F r (z.1, w))) ≤
      (∫⁻ z : Phase, ∫⁻ y : Phase, startTerm ε (F s) (z, y)) +
      ∫⁻ r in Icc s t, ∫⁻ z : Phase, ∫⁻ y : Phase, changeTerm ε (F r) (q r) (z, y) := by
  have hG : Measurable fun p : (ℝ × Phase) × Vec3 =>
      ENNReal.ofReal (|p.2 0 - p.1.2.2 0| * (F p.1.1 p.1.2 * F p.1.1 (p.1.2.1, p.2))) :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun p : (ℝ × Phase) × Vec3 => |p.2 0 - p.1.2.2 0|).mul
      ((hFm.comp measurable_fst).mul (hFm.comp (by fun_prop :
        Measurable fun p : (ℝ × Phase) × Vec3 => ((p.1.1, (p.1.2.1, p.2)) : ℝ × Phase)))))
  have hG1 := hG.lintegral_prod_right' (ν := (volume : Measure Vec3))
  have e1 : ∀ r, ∫⁻ z : Phase, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * (F r z * F r (z.1, w))) =
      ∫⁻ z : Phase, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| *
        (onPath t₀ F z r * F r (z.1 + (r - t₀) * z.2 0, w))) := fun r =>
    (lintegral_shift (r - t₀) (h := fun z => ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * (F r z * F r (z.1, w))))
      (hG1.comp measurable_prodMk_left)).symm
  have hm2 : Measurable (Function.uncurry fun (r : ℝ) (z : Phase) => ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| *
        (onPath t₀ F z r * F r (z.1 + (r - t₀) * z.2 0, w)))) :=
    hG1.comp (by fun_prop : Measurable fun p : ℝ × Phase => ((p.1, (p.2.1 + (p.1 - t₀) * p.2.2 0, p.2.2)) : ℝ × Phase))
  have hpath : ∀ z : Phase, Measurable (onPath t₀ F z) := fun z =>
    hFm.comp (by fun_prop : Measurable fun r : ℝ => ((r, (z.1 + (r - t₀) * z.2 0, z.2)) : ℝ × Phase))
  have e2 : ∀ z : Phase, ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| *
        (onPath t₀ F z r * F r (z.1 + (r - t₀) * z.2 0, w))) =
      ∫⁻ y : Phase, crossing t₀ z.1 (z.2 0) s t (fun r y => onPath t₀ F z r * F r y) y := by
    intro z
    rw [← flux_eq_crossing t₀ z.1 (z.2 0) s t (F := fun r y => onPath t₀ F z r * F r y) (((hpath z).comp measurable_fst).mul hFm)]
    refine lintegral_congr fun r => lintegral_congr fun w => ?_
    rw [mul_comm (z.2 0) (r - t₀)]
  simp_rw [e1]
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  simp_rw [e2]
  have h3 : ∀ᵐ z : Phase ∂volume, ∫⁻ y : Phase, crossing t₀ z.1 (z.2 0) s t (fun r y => onPath t₀ F z r * F r y) y ≤
      ∫⁻ y : Phase, (startTerm ε (F s) (shift (s - t₀) z, shift (s - t₀) y) +
        ∫⁻ r in Icc s t, changeTerm ε (F r) (q r) (shift (r - t₀) z, shift (r - t₀) y)) := by
    filter_upwards [hmild] with z hz
    refine lintegral_mono_ae ?_
    filter_upwards [hmild] with y hy
    exact crossing_le hε hs hst htT hF0 hz hy
  refine (lintegral_mono_ae h3).trans ?_
  have hSm := measurable_startTerm ε (F := F s) (hFm.comp measurable_prodMk_left)
  have hS1 : Measurable fun p : Phase × Phase => startTerm ε (F s) (shift (s - t₀) p.1, shift (s - t₀) p.2) :=
    hSm.comp (((shift (s - t₀)).measurable.comp measurable_fst).prodMk ((shift (s - t₀)).measurable.comp measurable_snd))
  have h4 : ∀ z : Phase, ∫⁻ y : Phase, (startTerm ε (F s) (shift (s - t₀) z, shift (s - t₀) y) +
        ∫⁻ r in Icc s t, changeTerm ε (F r) (q r) (shift (r - t₀) z, shift (r - t₀) y)) =
      (∫⁻ y : Phase, startTerm ε (F s) (shift (s - t₀) z, shift (s - t₀) y)) +
        ∫⁻ y : Phase, ∫⁻ r in Icc s t, changeTerm ε (F r) (q r) (shift (r - t₀) z, shift (r - t₀) y) := fun z =>
    lintegral_add_left (hS1.comp measurable_prodMk_left) _
  simp_rw [h4]
  rw [lintegral_add_left hS1.lintegral_prod_right', shift_pairs (s - t₀) hSm,
    shift_pairs_time t₀ s t (measurable_changeTerm ε hFm hqm)]

/-- Products over the pairs that are close to each other. -/
theorem close_prod (ε : ℝ) {A F : Phase → ℝ} (hA : Measurable A) (hA0 : ∀ z, 0 ≤ A z) {m : ℝ≥0∞}
    (hm : ∀ x : ℝ, ∫⁻ y : Phase, {y : Phase | ε * |x - y.1| ≤ 1}.indicator (fun y => ENNReal.ofReal (F y)) y ≤ m) :
    ∫⁻ z : Phase, ∫⁻ y : Phase, (close ε).indicator (fun p => ENNReal.ofReal (A p.1 * F p.2)) (z, y) ≤
      m * ∫⁻ z : Phase, ENNReal.ofReal (A z) := by
  have h1 : ∀ z y : Phase, (close ε).indicator (fun p => ENNReal.ofReal (A p.1 * F p.2)) (z, y) =
      ENNReal.ofReal (A z) * {y : Phase | ε * |z.1 - y.1| ≤ 1}.indicator (fun y => ENNReal.ofReal (F y)) y := by
    intro z y
    by_cases h : ε * |z.1 - y.1| ≤ 1
    · rw [indicator_of_mem (show (z, y) ∈ close ε from h),
        indicator_of_mem (show y ∈ {y : Phase | ε * |z.1 - y.1| ≤ 1} from h), ENNReal.ofReal_mul (hA0 z)]
    · rw [indicator_of_notMem (show (z, y) ∉ close ε from h),
        indicator_of_notMem (show y ∉ {y : Phase | ε * |z.1 - y.1| ≤ 1} from h), mul_zero]
  simp_rw [h1]
  calc _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (A z) * m := by
        refine lintegral_mono fun z => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (hm z.1) _
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop), mul_comm]

theorem changeTerm_le {ε : ℝ} (hε : 0 ≤ ε) {F q : Phase → ℝ} (hF : Measurable F) (hq : Measurable q)
    (hF0 : ∀ z, 0 ≤ F z) {m : ℝ≥0∞}
    (hm : ∀ x : ℝ, ∫⁻ y : Phase, {y : Phase | ε * |x - y.1| ≤ 1}.indicator (fun y => ENNReal.ofReal (F y)) y ≤ m) :
    ∫⁻ z : Phase, ∫⁻ y : Phase, changeTerm ε F q (z, y) ≤
      ENNReal.ofReal ε * (∫⁻ z : Phase, ∫⁻ y : Phase, ENNReal.ofReal (|y.2 0 - z.2 0| * (F z * F y))) +
        2 * (m * ∫⁻ z : Phase, ENNReal.ofReal |q z|) := by
  have hqa : Measurable fun z => |q z| := continuous_abs.measurable.comp hq
  set P : Phase × Phase → ℝ≥0∞ := fun p => ENNReal.ofReal (|p.2.2 0 - p.1.2 0| * (F p.1 * F p.2)) with hP
  set A : Phase × Phase → ℝ≥0∞ := (close ε).indicator (fun p => ENNReal.ofReal (|q p.1| * F p.2)) with hA
  set B : Phase × Phase → ℝ≥0∞ := (close ε).indicator (fun p => ENNReal.ofReal (F p.1 * |q p.2|)) with hB
  have hPm : Measurable P := by simp only [hP]; fun_prop
  have hAm : Measurable A := Measurable.indicator (by fun_prop) (measurableSet_close ε)
  have h1 : ∀ p, changeTerm ε F q p ≤ ENNReal.ofReal ε * P p + (A p + B p) := by
    intro p
    unfold changeTerm
    by_cases h : p ∈ close ε
    · simp only [hA, hB, hP]
      rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul hε]
      have h2 := hF0 p.1
      have h3 := hF0 p.2
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact le_of_eq (by congr 1; ring)
    · rw [indicator_of_notMem h]; exact zero_le
  have h2 : ∫⁻ z : Phase, ∫⁻ y : Phase, B (z, y) ≤ m * ∫⁻ z : Phase, ENNReal.ofReal |q z| := by
    have hBm : Measurable B := Measurable.indicator (by fun_prop) (measurableSet_close ε)
    rw [lintegral_lintegral_swap (f := fun z y => B (z, y)) hBm.aemeasurable]
    refine le_trans (le_of_eq ?_) (close_prod ε hqa (fun z => abs_nonneg _) hm)
    refine lintegral_congr fun y => lintegral_congr fun z => ?_
    simp only [hB]
    by_cases h : ε * |z.1 - y.1| ≤ 1
    · rw [indicator_of_mem (show (z, y) ∈ close ε from h),
        indicator_of_mem (show (y, z) ∈ close ε from by change ε * |y.1 - z.1| ≤ 1; rwa [abs_sub_comm]), mul_comm]
    · rw [indicator_of_notMem (show (z, y) ∉ close ε from h),
        indicator_of_notMem (show (y, z) ∉ close ε from fun h1 => h (by
          have h2 : ε * |y.1 - z.1| ≤ 1 := h1
          rwa [abs_sub_comm]))]
  have h3 : ∫⁻ z : Phase, ∫⁻ y : Phase, A (z, y) ≤ m * ∫⁻ z : Phase, ENNReal.ofReal |q z| :=
    close_prod ε hqa (fun z => abs_nonneg _) hm
  calc ∫⁻ z : Phase, ∫⁻ y : Phase, changeTerm ε F q (z, y) ≤
        ∫⁻ z : Phase, ∫⁻ y : Phase, (ENNReal.ofReal ε * P (z, y) + (A (z, y) + B (z, y))) :=
        lintegral_mono fun z => lintegral_mono fun y => h1 (z, y)
    _ = ENNReal.ofReal ε * (∫⁻ z : Phase, ∫⁻ y : Phase, P (z, y)) +
        ((∫⁻ z : Phase, ∫⁻ y : Phase, A (z, y)) + ∫⁻ z : Phase, ∫⁻ y : Phase, B (z, y)) := by
        have h4 : ∀ z : Phase, ∫⁻ y : Phase, (ENNReal.ofReal ε * P (z, y) + (A (z, y) + B (z, y))) =
            ENNReal.ofReal ε * (∫⁻ y : Phase, P (z, y)) +
              ((∫⁻ y : Phase, A (z, y)) + ∫⁻ y : Phase, B (z, y)) := by
          intro z
          rw [lintegral_add_left (f := fun y => ENNReal.ofReal ε * P (z, y)) (by fun_prop),
            lintegral_add_left (f := fun y => A (z, y)) (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [h4]
        rw [lintegral_add_left (f := fun z => ENNReal.ofReal ε * ∫⁻ y : Phase, P (z, y))
            (hPm.lintegral_prod_right'.const_mul _),
          lintegral_add_left (f := fun z => ∫⁻ y : Phase, A (z, y)) hAm.lintegral_prod_right',
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        rw [two_mul]
        gcongr

/-- **The interaction of all pairs.** Here `m` bounds the mass within the distance `1/ε` of a point. -/
theorem interaction {t₀ T ε s t : ℝ} (hε : 0 ≤ ε) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) {F q : ℝ → Phase → ℝ}
    (hFm : Measurable (Function.uncurry F)) (hqm : Measurable (Function.uncurry q))
    (hF0 : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ F t z)
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T, IntervalIntegrable (onPath t₀ q z) volume t₀ t ∧
      onPath t₀ F z t = F t₀ z + ∫ s in t₀..t, onPath t₀ q z s) {m : ℝ≥0∞}
    (hm : ∀ r ∈ Icc s t, ∀ x : ℝ, ∫⁻ y : Phase, {y : Phase | ε * |x - y.1| ≤ 1}.indicator
      (fun y => ENNReal.ofReal (F r y)) y ≤ m) :
    ∫⁻ r in Icc s t, ∫⁻ z : Phase, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| * (F r z * F r (z.1, w))) ≤
      m * (∫⁻ z : Phase, ENNReal.ofReal (F s z)) +
      ∫⁻ r in Icc s t, (ENNReal.ofReal ε *
          (∫⁻ z : Phase, ∫⁻ y : Phase, ENNReal.ofReal (|y.2 0 - z.2 0| * (F r z * F r y))) +
        2 * (m * ∫⁻ z : Phase, ENNReal.ofReal |q r z|)) := by
  refine (interaction_pre hε hs hst htT hFm hqm hF0 hmild).trans ?_
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  have hsI : s ∈ Icc s t := ⟨le_rfl, hst⟩
  refine add_le_add ?_ ?_
  · exact close_prod ε (hFm.comp measurable_prodMk_left) (hF0 s (hmem s hsI)) (hm s hsI)
  · refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
    exact changeTerm_le hε (hFm.comp measurable_prodMk_left) (hqm.comp measurable_prodMk_left) (hF0 r (hmem r hr)) (hm r hr)

end StripTools

end GasFollowsEuler

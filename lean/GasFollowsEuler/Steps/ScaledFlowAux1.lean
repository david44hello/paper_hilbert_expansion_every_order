-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Tactic

@[expose] public section

/-! General lemmas for the proof of the theorem on smooth flows: an integral inequality and the derivative of a
function along a Lipschitz curve. -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma sf_exp_int {a t lam N : ℝ} (hlam : 0 < lam) (hat : a ≤ t) (hN : 0 ≤ N) :
    ENNReal.ofReal lam * ∫⁻ q in Icc a t, ENNReal.ofReal (N * Real.exp (2 * lam * (q - a))) =
      ENNReal.ofReal (N / 2 * (Real.exp (2 * lam * (t - a)) - 1)) := by
  have hc : Continuous fun q : ℝ => N * Real.exp (2 * lam * (q - a)) := by fun_prop
  have hd : ∀ q ∈ uIcc a t, HasDerivAt (fun q => N / (2 * lam) * Real.exp (2 * lam * (q - a)))
      (N * Real.exp (2 * lam * (q - a))) q := by
    intro q _
    have h1 : HasDerivAt (fun q => 2 * lam * (q - a)) (2 * lam * 1) q :=
      ((hasDerivAt_id q).sub_const a).const_mul (2 * lam)
    have h2 := (h1.exp).const_mul (N / (2 * lam))
    convert h2 using 1
    field_simp
  have hI : ∫ q in a..t, N * Real.exp (2 * lam * (q - a)) =
      N / (2 * lam) * (Real.exp (2 * lam * (t - a)) - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.continuousOn.integrableOn_Icc)
    (Eventually.of_forall fun q => by positivity), ← ENNReal.ofReal_mul hlam.le,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat, hI]
  congr 1
  field_simp

/-- Gronwall's inequality for a bounded function, with a factor `2`, without any measurability. -/
theorem sf_gronwall {E : ℝ → ℝ≥0∞} {a b M A lam : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam)
    (hM : ∀ t ∈ Icc a b, E t ≤ ENNReal.ofReal M)
    (h : ∀ t ∈ Icc a b, E t ≤ ENNReal.ofReal A + ENNReal.ofReal lam * ∫⁻ q in Icc a t, E q) :
    ∀ t ∈ Icc a b, E t ≤ ENNReal.ofReal (2 * A * Real.exp (2 * lam * (t - a))) := by
  set M' : ℝ := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have key : ∀ n : ℕ, ∀ t ∈ Icc a b,
      E t ≤ ENNReal.ofReal ((2 * A + M' / 2 ^ n) * Real.exp (2 * lam * (t - a))) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      refine (hM t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 1 ≤ Real.exp (2 * lam * (t - a)) :=
        Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1))
      calc M ≤ (2 * A + M') * 1 := by linarith [le_max_left M 0]
        _ ≤ (2 * A + M' / 2 ^ 0) * Real.exp (2 * lam * (t - a)) := by
          rw [pow_zero, div_one]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    | succ n ih =>
      intro t ht
      have hN : 0 ≤ 2 * A + M' / 2 ^ n := by positivity
      have h1 : 1 ≤ Real.exp (2 * lam * (t - a)) :=
        Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1))
      calc E t ≤ ENNReal.ofReal A + ENNReal.ofReal lam * ∫⁻ q in Icc a t, E q := h t ht
        _ ≤ ENNReal.ofReal A + ENNReal.ofReal lam *
            ∫⁻ q in Icc a t, ENNReal.ofReal ((2 * A + M' / 2 ^ n) * Real.exp (2 * lam * (q - a))) := by
          gcongr ENNReal.ofReal A + ENNReal.ofReal lam * ?_
          refine setLIntegral_mono' measurableSet_Icc fun q hq => ih q ⟨hq.1, hq.2.trans ht.2⟩
        _ = ENNReal.ofReal (A + (2 * A + M' / 2 ^ n) / 2 * (Real.exp (2 * lam * (t - a)) - 1)) := by
          rw [sf_exp_int hlam ht.1 hN, ← ENNReal.ofReal_add hA
            (mul_nonneg (by positivity) (by linarith))]
        _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : M' / 2 ^ (n + 1) = M' / 2 ^ n / 2 := by rw [pow_succ]; field_simp
          rw [h2]
          have h3 : 0 ≤ M' / 2 ^ n := by positivity
          nlinarith
  intro t ht
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * A + M' / 2 ^ n) * Real.exp (2 * lam * (t - a)))) atTop
      (𝓝 (ENNReal.ofReal ((2 * A + 0) * Real.exp (2 * lam * (t - a))))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine Tendsto.mul_const _ (Tendsto.const_add _ ?_)
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul M'
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => key n t ht)

private lemma sf_comp_hasDerivAt {a b : ℝ} {G Gs Gy : ℝ → ℝ → ℝ} {Y : ℝ → ℝ} {s ks : ℝ}
    (hGy : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (G s) (Gy s y) y)
    (hGs : ∀ s ∈ Icc a b, ∀ y, HasDerivWithinAt (fun s' => G s' y) (Gs s y) (Icc a b) s)
    (hc : ContinuousOn (Function.uncurry Gy) (Icc a b ×ˢ univ)) (hs : s ∈ Ioo a b) (hY : HasDerivAt Y ks s) :
    HasDerivAt (fun r => G r (Y r)) (Gs s (Y s) + Gy s (Y s) * ks) s := by
  have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hnhds : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have h2 : HasDerivAt (fun r => G r (Y s)) (Gs s (Y s)) s := (hGs s hsI (Y s)).hasDerivAt hnhds
  have hmvt : ∀ r, ∃ ξ, |ξ - Y s| ≤ |Y r - Y s| ∧ (r ∈ Icc a b → G r (Y r) - G r (Y s) = Gy r ξ * (Y r - Y s)) := by
    intro r
    rcases lt_trichotomy (Y r) (Y s) with h | h | h
    · by_cases hr : r ∈ Icc a b
      · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (G r) (Gy r) h
          (fun y _ => (hGy r hr y).continuousAt.continuousWithinAt) (fun y _ => hGy r hr y)
        refine ⟨ξ, ?_, fun _ => ?_⟩
        · rw [abs_of_neg (by linarith [hξ.2]), abs_of_neg (by linarith)]
          linarith [hξ.1]
        · rw [he]
          have : Y s - Y r ≠ 0 := by linarith
          field_simp
          ring
      · exact ⟨Y s, by simp, fun h => absurd h hr⟩
    · exact ⟨Y s, by simp, fun _ => by rw [h]; ring⟩
    · by_cases hr : r ∈ Icc a b
      · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (G r) (Gy r) h
          (fun y _ => (hGy r hr y).continuousAt.continuousWithinAt) (fun y _ => hGy r hr y)
        refine ⟨ξ, ?_, fun _ => ?_⟩
        · rw [abs_of_pos (by linarith [hξ.1]), abs_of_pos (by linarith)]
          linarith [hξ.2]
        · rw [he]
          have : Y r - Y s ≠ 0 := by linarith
          field_simp
      · exact ⟨Y s, by simp, fun h => absurd h hr⟩
  choose ξ hξ1 hξ2 using hmvt
  have hYc : Tendsto (fun r => |Y r - Y s|) (𝓝 s) (𝓝 0) := by
    have := (hY.continuousAt.tendsto.sub_const (Y s)).abs
    simpa using this
  have hξ : Tendsto ξ (𝓝 s) (𝓝 (Y s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun r => by rw [Real.dist_eq]; exact hξ1 r) hYc
  have hGc : Tendsto (fun r => Gy r (ξ r)) (𝓝 s) (𝓝 (Gy s (Y s))) := by
    have h := hc (s, Y s) ⟨hsI, mem_univ _⟩
    have h' : Tendsto (fun r => (r, ξ r)) (𝓝 s) (𝓝[Icc a b ×ˢ univ] (s, Y s)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.prodMk_nhds hξ), ?_⟩
      filter_upwards [hnhds] with r hr
      exact ⟨hr, mem_univ _⟩
    exact h.tendsto.comp h'
  have h1 : HasDerivAt (fun r => G r (Y r) - G r (Y s)) (Gy s (Y s) * ks) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hsl := hasDerivAt_iff_tendsto_slope.mp hY
    have := (hGc.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))).mul hsl
    refine this.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hnhds] with r hr
    rw [slope_def_field, slope_def_field, hξ2 r hr]
    simp only [sub_self, sub_zero]
    ring
  have h3 := h2.add h1
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp

/-- The change of a function along a curve `Y(s) = Y(a) + ∫ k` with a bounded function `k`. -/
theorem sf_comp {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) {G Gs Gy : ℝ → ℝ → ℝ} {Y k : ℝ → ℝ}
    (hGy : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (G s) (Gy s y) y)
    (hGs : ∀ s ∈ Icc a b, ∀ y, HasDerivWithinAt (fun s' => G s' y) (Gs s y) (Icc a b) s)
    (hc : ContinuousOn (Function.uncurry Gy) (Icc a b ×ˢ univ))
    (hM1 : ∀ s ∈ Icc a b, ∀ y, |Gy s y| ≤ M) (hM2 : ∀ s ∈ Icc a b, ∀ y, |Gs s y| ≤ M)
    (hk : AEStronglyMeasurable k (volume.restrict (Icc a b)))
    (hkM : ∀ᵐ s ∂(volume.restrict (Icc a b)), |k s| ≤ M)
    (hY : ∀ s ∈ Icc a b, Y s - Y a = ∫ r in a..s, k r) :
    ENNReal.ofReal |G b (Y b) - G a (Y a)| ≤
      ∫⁻ s in Icc a b, ENNReal.ofReal |Gs s (Y s) + Gy s (Y s) * k s| := by
  have hkI : IntegrableOn k (Icc a b) := by
    have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
    exact Integrable.of_bound hk M (by simpa [Real.norm_eq_abs] using hkM)
  have hkII : IntervalIntegrable k volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hkI
  have hYL : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |Y t - Y s| ≤ M * |t - s| := by
    intro s hs t ht
    have h1 : Y t - Y s = ∫ r in s..t, k r := by
      have hs' : IntervalIntegrable k volume a s := hkII.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)
      have ht' : IntervalIntegrable k volume a t := hkII.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)
      rw [← intervalIntegral.integral_interval_sub_left ht' hs', ← hY t ht, ← hY s hs]
      ring
    rw [h1, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hkM
    filter_upwards [hkM] with r hr hr'
    refine hr ?_
    rcases le_total s t with h | h
    · rw [uIoc_of_le h] at hr'
      exact ⟨hs.1.trans hr'.1.le, hr'.2.trans ht.2⟩
    · rw [uIoc_of_ge h] at hr'
      exact ⟨ht.1.trans hr'.1.le, hr'.2.trans hs.2⟩
  have hL : LipschitzOnWith (Real.toNNReal (M * M + M)) (fun s => G s (Y s)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have h1 : |G s (Y s) - G s (Y t)| ≤ M * |Y s - Y t| := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G s) (f' := Gy s) (s := univ) (C := M)
        (fun y _ => (hGy s hs y).hasDerivWithinAt) (fun y _ => hM1 s hs y) convex_univ (mem_univ (Y t)) (mem_univ (Y s))
      simpa [Real.norm_eq_abs] using this
    have h2 : |G s (Y t) - G t (Y t)| ≤ M * |s - t| := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s' => G s' (Y t)) (f' := fun s' => Gs s' (Y t))
        (s := Icc a b) (C := M)
        (fun r hr => hGs r hr (Y t)) (fun r hr => hM2 r hr (Y t)) (convex_Icc a b) ht hs
      simpa [Real.norm_eq_abs] using this
    have h3 := hYL t ht s hs
    calc |G s (Y s) - G t (Y t)| = |(G s (Y s) - G s (Y t)) + (G s (Y t) - G t (Y t))| := by ring_nf
      _ ≤ |G s (Y s) - G s (Y t)| + |G s (Y t) - G t (Y t)| := abs_add_le _ _
      _ ≤ M * (M * |s - t|) + M * |s - t| :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hM)) h2
      _ = (M * M + M) * |s - t| := by ring
  have hftc := hL.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hder : ∀ᵐ s ∂(volume.restrict (Icc a b)), deriv (fun s => G s (Y s)) s = Gs s (Y s) + Gy s (Y s) * k s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have ha : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff, measure_singleton]
    have hb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hkII.ae_hasDerivAt_integral, ha, hb] with s hs hsa hsb hsI
    have hsO : s ∈ Ioo a b := ⟨lt_of_le_of_ne hsI.1 (Ne.symm hsa), lt_of_le_of_ne hsI.2 hsb⟩
    have hYd : HasDerivAt Y (k s) s := by
      have h1 := (hs (by rw [uIcc_of_le hab]; exact hsI) a left_mem_uIcc).const_add (Y a)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hsO.1 hsO.2] with r hr
      have := hY r hr
      linarith
    exact (sf_comp_hasDerivAt hGy hGs hc hsO hYd).deriv
  have h0 : G b (Y b) - G a (Y a) = ∫ s in Icc a b, (Gs s (Y s) + Gy s (Y s) * k s) := by
    rw [← integral_congr_ae hder, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact hftc.symm
  rw [h0]
  have := eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Icc a b)) (fun s => Gs s (Y s) + Gy s (Y s) * k s)
  simpa [Real.eNorm_eq_ofReal_abs] using this

end GasFollowsEuler

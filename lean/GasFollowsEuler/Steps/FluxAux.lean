-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartA_Main

@[expose] public section

/-!
# Tools for the flux along a path

Each particle is followed until it crosses the path. One substitution in one variable turns the flux through the path into an
integral over the particles, so the inequality holds for every path.
-/

namespace GasFollowsEuler

namespace FluxTools

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Substitutions -/

theorem lintegral_affine {k : ℝ} (hk : k ≠ 0) (c : ℝ) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h (k * x + c) = ENNReal.ofReal |k⁻¹| * ∫⁻ r, h r := by
  have h1 : ∫⁻ x, h (k * x + c) = ∫⁻ y, h (y + c) ∂(Measure.map (fun x => k * x) volume) := by
    exact (lintegral_map (f := fun y => h (y + c)) (hh.comp (measurable_add_const c)) (measurable_const_mul k)).symm
  rw [h1, Real.map_volume_mul_left hk, lintegral_smul_measure, lintegral_add_right_eq_self h c]
  rfl

/-- The free transport `(x, v) ↦ (x + a v₁, v)`. -/
noncomputable def shift (a : ℝ) : Phase ≃ᵐ Phase where
  toFun := fun z => (z.1 + a * z.2 0, z.2)
  invFun := fun z => (z.1 + (-a) * z.2 0, z.2)
  left_inv := fun z => by ext <;> simp
  right_inv := fun z => by ext <;> simp
  measurable_toFun := by
    change Measurable (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)); fun_prop
  measurable_invFun := by
    change Measurable (fun z : Phase => ((z.1 + (-a) * z.2 0, z.2) : Phase)); fun_prop

theorem shift_apply (a : ℝ) (z : Phase) : shift a z = (z.1 + a * z.2 0, z.2) := rfl

theorem shift_mp (a : ℝ) : MeasurePreserving (shift a) (volume : Measure Phase) volume := by
  refine ⟨(shift a).measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (shift a).measurable hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((shift a).measurable hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    (measurable_prodMk_right hA).nullMeasurableSet

theorem lintegral_shift (a : ℝ) {h : Phase → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z : Phase, h (z.1 + a * z.2 0, z.2) = ∫⁻ z : Phase, h z :=
  (shift_mp a).lintegral_comp hh

/-! ### One particle -/

theorem affine_ac {σ e c₀ k : ℝ} (hσe : σ ≤ e) {a α : ℝ → ℝ} (hα : IntervalIntegrable α volume σ e)
    (ha : ∀ r ∈ Icc σ e, a r = a σ + ∫ q in σ..r, α q) :
    (c₀ + k * e) * a e - (c₀ + k * σ) * a σ = ∫ r in σ..e, (k * a r + (c₀ + k * r) * α r) := by
  refine ac_prod_sub_eq_integral (y := fun r => c₀ + k * r) (y' := fun _ => k) hσe
    intervalIntegrable_const hα (fun r _ => ?_) ha
  simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

theorem ac_restrict {s t σ e : ℝ} (hsσ : s ≤ σ) (het : e ≤ t) (hσe : σ ≤ e) {a α : ℝ → ℝ}
    (hα : IntervalIntegrable α volume s t) (ha : ∀ r ∈ Icc s t, a r = a s + ∫ q in s..r, α q) :
    IntervalIntegrable α volume σ e ∧ ∀ r ∈ Icc σ e, a r = a σ + ∫ q in σ..r, α q := by
  have hst : s ≤ t := by linarith
  have hsub : ∀ {u w : ℝ}, s ≤ u → u ≤ w → w ≤ t → IntervalIntegrable α volume u w := by
    intro u w h1 h2 h3
    refine hα.mono_set ?_
    rw [uIcc_of_le hst, uIcc_of_le h2]
    exact Icc_subset_Icc h1 h3
  refine ⟨hsub hsσ hσe het, fun r hr => ?_⟩
  have h1 := ha r ⟨hsσ.trans hr.1, hr.2.trans het⟩
  have h2 := ha σ ⟨hsσ, hσe.trans het⟩
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hsσ (hσe.trans het))
    (hsub hsσ hr.1 (hr.2.trans het))
  linarith

theorem ac_continuousOn {σ e : ℝ} (hσe : σ ≤ e) {a α : ℝ → ℝ} (hα : IntervalIntegrable α volume σ e)
    (ha : ∀ r ∈ Icc σ e, a r = a σ + ∫ q in σ..r, α q) : ContinuousOn a (Icc σ e) := by
  have hq_on : IntegrableOn α (uIcc σ e) volume := by
    rwa [uIcc_of_le hσe, ← intervalIntegrable_iff_integrableOn_Icc_of_le hσe]
  have hprim := intervalIntegral.continuousOn_primitive_interval hq_on
  rw [uIcc_of_le hσe] at hprim
  exact (continuousOn_const.add hprim).congr fun s hs => ha s hs

theorem particle_core {σ e τ k L : ℝ} (hL : 0 < L) (hσe : σ ≤ e) {a α : ℝ → ℝ}
    (hα : IntervalIntegrable α volume σ e) (ha : ∀ r ∈ Icc σ e, a r = a σ + ∫ q in σ..r, α q)
    (hin : ∀ r ∈ Icc σ e, 0 ≤ (r - τ) * k ∧ (r - τ) * k ≤ L) :
    |(1 - (e - τ) * k / L) * a e - (1 - (σ - τ) * k / L) * a σ + k / L * ∫ r in σ..e, a r| ≤
      ∫ r in σ..e, |α r| := by
  have hcont := ac_continuousOn hσe hα ha
  have hai : IntervalIntegrable a volume σ e := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le hσe]
  have hcα : IntervalIntegrable (fun r => (1 - (r - τ) * k / L) * α r) volume σ e :=
    hα.continuousOn_mul (by fun_prop)
  have h1 := affine_ac (c₀ := 1 + τ * k / L) (k := -(k / L)) hσe hα ha
  have h2 : (∫ r in σ..e, (-(k / L) * a r + (1 + τ * k / L + -(k / L) * r) * α r)) =
      -(k / L) * (∫ r in σ..e, a r) + ∫ r in σ..e, (1 - (r - τ) * k / L) * α r := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hai.const_mul _) hcα]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  have h3 : (1 - (e - τ) * k / L) * a e - (1 - (σ - τ) * k / L) * a σ + k / L * ∫ r in σ..e, a r =
      ∫ r in σ..e, (1 - (r - τ) * k / L) * α r := by
    rw [h2] at h1
    have h4 : (1 - (e - τ) * k / L) = 1 + τ * k / L + -(k / L) * e := by ring
    have h5 : (1 - (σ - τ) * k / L) = 1 + τ * k / L + -(k / L) * σ := by ring
    rw [h4, h5]; linarith
  rw [h3]
  refine (intervalIntegral.abs_integral_le_integral_abs hσe).trans ?_
  refine intervalIntegral.integral_mono_on hσe hcα.abs hα.abs fun r hr => ?_
  obtain ⟨h6, h7⟩ := hin r hr
  have h8 : 0 ≤ (r - τ) * k / L := by positivity
  have h9 : (r - τ) * k / L ≤ 1 := (div_le_one hL).mpr h7
  rw [abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg (α r)]

theorem setLIntegral_ofReal_eq {σ e : ℝ} (hσe : σ ≤ e) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume σ e)
    (hg0 : ∀ r ∈ Icc σ e, 0 ≤ g r) : ∫⁻ r in Icc σ e, ENNReal.ofReal (g r) = ENNReal.ofReal (∫ r in σ..e, g r) := by
  have h1 : IntegrableOn g (Icc σ e) volume := (intervalIntegrable_iff_integrableOn_Icc_of_le hσe).mp hg
  rw [intervalIntegral.integral_of_le hσe, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal h1 ((ae_restrict_mem measurableSet_Icc).mono fun r hr => hg0 r hr)]

/-- The strip `0 ≤ (r - τ) k ≤ L` as a set of times. -/
def inStrip (τ k L : ℝ) : Set ℝ := {r | 0 ≤ (r - τ) * k ∧ (r - τ) * k ≤ L}

theorem measurableSet_inStrip (τ k L : ℝ) : MeasurableSet (inStrip τ k L) :=
  (isClosed_Icc (a := (0 : ℝ)) (b := L)).measurableSet.preimage (by fun_prop : Measurable fun r : ℝ => (r - τ) * k)

theorem particle_flux {s t τ k L : ℝ} (hk : k ≠ 0) (hL : 0 < L) {a α : ℝ → ℝ}
    (hα : IntervalIntegrable α volume s t) (ha : ∀ r ∈ Icc s t, a r = a s + ∫ q in s..r, α q)
    (ha0 : ∀ r ∈ Icc s t, 0 ≤ a r) :
    let A := (Icc s t).indicator (fun r => ENNReal.ofReal (a r)) τ
    let D := ∫⁻ r in Icc s t, (inStrip τ k L).indicator (fun r => ENNReal.ofReal (|k| / L * a r)) r
    let E := (inStrip τ k L).indicator (fun r => ENNReal.ofReal (a r)) s +
      (inStrip τ k L).indicator (fun r => ENNReal.ofReal (a r)) t +
      ∫⁻ r in Icc s t, (inStrip τ k L).indicator (fun r => ENNReal.ofReal |α r|) r
    A ≤ D + E ∧ D ≤ A + E := by
  intro A D E
  have hkL : 0 < |k| / L := by positivity
  -- the times in the strip are an interval
  have hint : ∃ σ e : ℝ, s ≤ σ ∧ e ≤ t ∧ inStrip τ k L ∩ Icc s t = Icc σ e ∧
      ((0 < k ∧ σ = max s τ ∧ e = min t (τ + L / k)) ∨ (k < 0 ∧ σ = max s (τ + L / k) ∧ e = min t τ)) := by
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · refine ⟨max s (τ + L / k), min t τ, le_max_left _ _, min_le_left _ _, ?_, Or.inr ⟨hk', rfl, rfl⟩⟩
      ext r
      simp only [inStrip, mem_inter_iff, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
      have h1 : 0 ≤ (r - τ) * k ↔ r ≤ τ := by
        constructor
        · intro h; by_contra h2; push Not at h2; nlinarith
        · intro h; nlinarith
      have h2 : (r - τ) * k ≤ L ↔ τ + L / k ≤ r := by
        rw [← le_sub_iff_add_le', div_le_iff_of_neg hk']
      rw [h1, h2]; tauto
    · refine ⟨max s τ, min t (τ + L / k), le_max_left _ _, min_le_left _ _, ?_, Or.inl ⟨hk', rfl, rfl⟩⟩
      ext r
      simp only [inStrip, mem_inter_iff, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
      have h1 : 0 ≤ (r - τ) * k ↔ τ ≤ r := by
        constructor
        · intro h; by_contra h2; push Not at h2; nlinarith
        · intro h; nlinarith
      have h2 : (r - τ) * k ≤ L ↔ r ≤ τ + L / k := by
        rw [← sub_le_iff_le_add', le_div_iff₀ hk']
      rw [h1, h2]; tauto
  obtain ⟨σ, e, hsσ, het, hJ, hcase⟩ := hint
  have hset : ∀ g : ℝ → ℝ≥0∞, ∫⁻ r in Icc s t, (inStrip τ k L).indicator g r = ∫⁻ r in Icc σ e, g r := by
    intro g
    rw [setLIntegral_indicator (measurableSet_inStrip τ k L), hJ]
  by_cases hσe : σ ≤ e
  swap
  · -- the particle is not in the strip
    have hem : Icc σ e = ∅ := Icc_eq_empty hσe
    have hD : D = 0 := by simp only [D, hset, hem, Measure.restrict_empty, lintegral_zero_measure]
    have hA : A = 0 := by
      refine indicator_of_notMem (fun h => ?_) _
      have h1 : τ ∈ inStrip τ k L ∩ Icc s t := ⟨by simp [inStrip, hL.le], h⟩
      rw [hJ, hem] at h1; exact h1
    rw [hA, hD]; exact ⟨zero_le, zero_le⟩
  obtain ⟨hα', ha'⟩ := ac_restrict hsσ het hσe hα ha
  have hmem : ∀ r ∈ Icc σ e, r ∈ inStrip τ k L ∧ r ∈ Icc s t := fun r hr => by
    have : r ∈ inStrip τ k L ∩ Icc s t := hJ ▸ hr
    exact this
  have hcore := particle_core (τ := τ) (k := k) hL hσe hα' ha' (fun r hr => (hmem r hr).1)
  have ha0' : ∀ r ∈ Icc σ e, 0 ≤ a r := fun r hr => ha0 r (hmem r hr).2
  have hai : IntervalIntegrable a volume σ e := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hσe]; exact ac_continuousOn hσe hα' ha'
  have hD : D = ENNReal.ofReal (|k| / L * ∫ r in σ..e, a r) := by
    simp only [D, hset]
    rw [setLIntegral_ofReal_eq hσe (hai.const_mul _) (fun r hr => mul_nonneg hkL.le (ha0' r hr)),
      intervalIntegral.integral_const_mul]
  have hQ : ∫⁻ r in Icc s t, (inStrip τ k L).indicator (fun r => ENNReal.ofReal |α r|) r =
      ENNReal.ofReal (∫ r in σ..e, |α r|) := by
    rw [hset, setLIntegral_ofReal_eq hσe hα'.abs (fun r _ => abs_nonneg _)]
  have hq0 : 0 ≤ ∫ r in σ..e, |α r| := intervalIntegral.integral_nonneg hσe fun r _ => abs_nonneg _
  have hI0 : 0 ≤ ∫ r in σ..e, a r := intervalIntegral.integral_nonneg hσe ha0'
  have hσm : σ ∈ Icc σ e := left_mem_Icc.mpr hσe
  have hem : e ∈ Icc σ e := right_mem_Icc.mpr hσe
  have hcle : ∀ r ∈ Icc σ e, 0 ≤ (1 - (r - τ) * k / L) ∧ (1 - (r - τ) * k / L) ≤ 1 := by
    intro r hr
    obtain ⟨h1, h2⟩ := (hmem r hr).1
    have h3 : 0 ≤ (r - τ) * k / L := by positivity
    have h4 : (r - τ) * k / L ≤ 1 := (div_le_one hL).mpr h2
    constructor <;> linarith
  set cσ := (1 - (σ - τ) * k / L) * a σ with hcσ
  set ce := (1 - (e - τ) * k / L) * a e with hce
  have hcσ0 : 0 ≤ cσ := mul_nonneg (hcle σ hσm).1 (ha0' σ hσm)
  have hce0 : 0 ≤ ce := mul_nonneg (hcle e hem).1 (ha0' e hem)
  obtain ⟨hc1, hc2⟩ := abs_le.mp hcore
  have hends : ∀ r ∈ Icc σ e, ENNReal.ofReal ((1 - (r - τ) * k / L) * a r) ≤
      (inStrip τ k L).indicator (fun r => ENNReal.ofReal (a r)) r := by
    intro r hr
    rw [indicator_of_mem (hmem r hr).1]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (hcle r hr).2
    nlinarith [ha0' r hr]
  have hAτ : ∀ r ∈ Icc σ e, r = τ → A = ENNReal.ofReal ((1 - (r - τ) * k / L) * a r) := by
    intro r hr hrτ
    have h1 : τ ∈ Icc s t := hrτ ▸ (hmem r hr).2
    simp only [A]
    rw [indicator_of_mem h1, hrτ]; simp
  set es := (inStrip τ k L).indicator (fun r => ENNReal.ofReal (a r)) s with hes
  set et := (inStrip τ k L).indicator (fun r => ENNReal.ofReal (a r)) t with het'
  have hE : E = es + et + ENNReal.ofReal (∫ r in σ..e, |α r|) := by simp only [E, hQ, hes, het']
  rw [hD, hE]
  rcases hcase with ⟨hk', hσd, hed⟩ | ⟨hk', hσd, hed⟩
  · rw [abs_of_pos hk']
    have hA1 : A ≤ ENNReal.ofReal cσ := by
      by_cases h : τ ∈ Icc s t
      · exact (hAτ σ hσm (hσd.trans (max_eq_right h.1))).le
      · simp only [A]; rw [indicator_of_notMem h]; exact zero_le
    have hA2 : ENNReal.ofReal cσ ≤ A + es := by
      rcases le_total s τ with h | h
      · rw [← hAτ σ hσm (hσd.trans (max_eq_right h))]; exact le_self_add
      · have h1 : σ = s := hσd.trans (max_eq_left h)
        have h2 := hends σ hσm
        rw [h1] at h2
        rw [hcσ, h1]; exact h2.trans le_add_self
    have hE1 : ENNReal.ofReal ce ≤ et := by
      rcases le_total t (τ + L / k) with h | h
      · have h1 : e = t := hed.trans (min_eq_left h)
        have h2 := hends e hem
        rw [h1] at h2
        rw [hce, h1]; exact h2
      · have h1 : e = τ + L / k := hed.trans (min_eq_right h)
        have h2 : ce = 0 := by
          rw [hce, h1]; field_simp; ring
        rw [h2]; simp
    constructor
    · calc A ≤ ENNReal.ofReal cσ := hA1
        _ ≤ ENNReal.ofReal (k / L * (∫ r in σ..e, a r) + (ce + ∫ r in σ..e, |α r|)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (k / L * (∫ r in σ..e, a r)) + (ENNReal.ofReal ce + ENNReal.ofReal (∫ r in σ..e, |α r|)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hce0 hq0]
        _ ≤ _ := by gcongr; exact hE1.trans le_add_self
    · calc ENNReal.ofReal (k / L * (∫ r in σ..e, a r)) ≤ ENNReal.ofReal (cσ + ∫ r in σ..e, |α r|) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal cσ + ENNReal.ofReal (∫ r in σ..e, |α r|) := ENNReal.ofReal_add hcσ0 hq0
        _ ≤ (A + es) + ENNReal.ofReal (∫ r in σ..e, |α r|) := by gcongr
        _ ≤ A + (es + et + ENNReal.ofReal (∫ r in σ..e, |α r|)) := by
            rw [add_assoc]; gcongr; exact le_self_add
  · rw [abs_of_neg hk']
    have hA1 : A ≤ ENNReal.ofReal ce := by
      by_cases h : τ ∈ Icc s t
      · exact (hAτ e hem (hed.trans (min_eq_right h.2))).le
      · simp only [A]; rw [indicator_of_notMem h]; exact zero_le
    have hA2 : ENNReal.ofReal ce ≤ A + et := by
      rcases le_total τ t with h | h
      · rw [← hAτ e hem (hed.trans (min_eq_right h))]; exact le_self_add
      · have h1 : e = t := hed.trans (min_eq_left h)
        have h2 := hends e hem
        rw [h1] at h2
        rw [hce, h1]; exact h2.trans le_add_self
    have hE1 : ENNReal.ofReal cσ ≤ es := by
      rcases le_total (τ + L / k) s with h | h
      · have h1 : σ = s := hσd.trans (max_eq_left h)
        have h2 := hends σ hσm
        rw [h1] at h2
        rw [hcσ, h1]; exact h2
      · have h1 : σ = τ + L / k := hσd.trans (max_eq_right h)
        have h2 : cσ = 0 := by
          rw [hcσ, h1]; field_simp; ring
        rw [h2]; simp
    have hneg : -k / L * (∫ r in σ..e, a r) = -(k / L * ∫ r in σ..e, a r) := by ring
    have hkL' : 0 ≤ -k / L * (∫ r in σ..e, a r) := by
      have : 0 ≤ -k / L := div_nonneg (by linarith) hL.le
      positivity
    constructor
    · calc A ≤ ENNReal.ofReal ce := hA1
        _ ≤ ENNReal.ofReal (-k / L * (∫ r in σ..e, a r) + (cσ + ∫ r in σ..e, |α r|)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (-k / L * (∫ r in σ..e, a r)) +
              (ENNReal.ofReal cσ + ENNReal.ofReal (∫ r in σ..e, |α r|)) := by
            rw [ENNReal.ofReal_add hkL' (by positivity), ENNReal.ofReal_add hcσ0 hq0]
        _ ≤ _ := by gcongr; exact hE1.trans le_self_add
    · calc ENNReal.ofReal (-k / L * (∫ r in σ..e, a r)) ≤ ENNReal.ofReal (ce + ∫ r in σ..e, |α r|) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal ce + ENNReal.ofReal (∫ r in σ..e, |α r|) := ENNReal.ofReal_add hce0 hq0
        _ ≤ (A + et) + ENNReal.ofReal (∫ r in σ..e, |α r|) := by gcongr
        _ ≤ A + (es + et + ENNReal.ofReal (∫ r in σ..e, |α r|)) := by
            rw [add_assoc]; gcongr; exact le_add_self

/-! ### All particles -/

/-- The times at which the particle `z` is in the strip. -/
def stripTimes (t₀ a₀ b L : ℝ) (z : Phase) : Set ℝ :=
  {r | z.1 + (r - t₀) * z.2 0 ∈ Icc (a₀ + b * (r - t₀)) (a₀ + b * (r - t₀) + L)}

theorem measurableSet_strip (t₀ a₀ b L : ℝ) :
    MeasurableSet {p : ℝ × Phase | p.2.1 ∈ Icc (a₀ + b * (p.1 - t₀)) (a₀ + b * (p.1 - t₀) + L)} := by
  have h1 : MeasurableSet {p : ℝ × Phase | a₀ + b * (p.1 - t₀) ≤ p.2.1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {p : ℝ × Phase | p.2.1 ≤ a₀ + b * (p.1 - t₀) + L} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem end_swap (t₀ a₀ b L r : ℝ) {H : Phase → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun z : Phase => (stripTimes t₀ a₀ b L z).indicator (fun r => H (z.1 + (r - t₀) * z.2 0, z.2)) r) ∧
    ∫⁻ z in Icc (a₀ + b * (r - t₀)) (a₀ + b * (r - t₀) + L) ×ˢ (univ : Set Vec3), H z =
      ∫⁻ z : Phase, (stripTimes t₀ a₀ b L z).indicator (fun r => H (z.1 + (r - t₀) * z.2 0, z.2)) r := by
  set N : Set Phase := Icc (a₀ + b * (r - t₀)) (a₀ + b * (r - t₀) + L) ×ˢ (univ : Set Vec3) with hN
  have hNm : MeasurableSet N := measurableSet_Icc.prod MeasurableSet.univ
  have h1 : (fun z : Phase => (stripTimes t₀ a₀ b L z).indicator (fun r => H (z.1 + (r - t₀) * z.2 0, z.2)) r) =
      fun z : Phase => N.indicator H (z.1 + (r - t₀) * z.2 0, z.2) := by
    ext z
    by_cases h : r ∈ stripTimes t₀ a₀ b L z
    · have h' : ((z.1 + (r - t₀) * z.2 0, z.2) : Phase) ∈ N := ⟨h, mem_univ _⟩
      rw [indicator_of_mem h, indicator_of_mem h']
    · have h' : ((z.1 + (r - t₀) * z.2 0, z.2) : Phase) ∉ N := fun h2 => h h2.1
      rw [indicator_of_notMem h, indicator_of_notMem h']
  rw [h1]
  refine ⟨(hH.indicator hNm).comp (shift (r - t₀)).measurable, ?_⟩
  rw [lintegral_shift (r - t₀) (hH.indicator hNm), lintegral_indicator hNm]

theorem strip_swap (t₀ a₀ b L s t : ℝ) {H : ℝ → Phase → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    Measurable (fun z : Phase => ∫⁻ r in Icc s t,
      (stripTimes t₀ a₀ b L z).indicator (fun r => H r (z.1 + (r - t₀) * z.2 0, z.2)) r) ∧
    ∫⁻ r in Icc s t, ∫⁻ z in Icc (a₀ + b * (r - t₀)) (a₀ + b * (r - t₀) + L) ×ˢ (univ : Set Vec3), H r z =
      ∫⁻ z : Phase, ∫⁻ r in Icc s t,
        (stripTimes t₀ a₀ b L z).indicator (fun r => H r (z.1 + (r - t₀) * z.2 0, z.2)) r := by
  have hm : Measurable (Function.uncurry fun (r : ℝ) (z : Phase) =>
      (stripTimes t₀ a₀ b L z).indicator (fun r => H r (z.1 + (r - t₀) * z.2 0, z.2)) r) := by
    have h1 : Measurable (fun p : ℝ × Phase => ((p.1, (p.2.1 + (p.1 - t₀) * p.2.2 0, p.2.2)) : ℝ × Phase)) := by
      fun_prop
    have h2 := (hH.indicator (measurableSet_strip t₀ a₀ b L)).comp h1
    exact h2
  refine ⟨(hm.comp measurable_swap).lintegral_prod_right', ?_⟩
  rw [← lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun r => ?_
  exact (end_swap t₀ a₀ b L r (hH.comp measurable_prodMk_left)).2

/-- The time at which the particle `z` crosses the path. -/
noncomputable def crossTime (t₀ a₀ b : ℝ) (z : Phase) : ℝ := t₀ + (a₀ - z.1) / (z.2 0 - b)

/-- The particles that cross the path in the time interval. -/
noncomputable def crossing (t₀ a₀ b s t : ℝ) (F : ℝ → Phase → ℝ) (z : Phase) : ℝ≥0∞ :=
  if z.2 0 = b then 0
  else (Icc s t).indicator (fun r => ENNReal.ofReal (F r (a₀ + b * (r - t₀), z.2))) (crossTime t₀ a₀ b z)

theorem crossing_measurable (t₀ a₀ b s t : ℝ) {F : ℝ → Phase → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (crossing t₀ a₀ b s t F) := by
  unfold crossing
  have hτ : Measurable (crossTime t₀ a₀ b) := by
    unfold crossTime
    exact measurable_const.add ((measurable_const.sub measurable_fst).div (by fun_prop))
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const ?_
  have h1 : Measurable (fun p : ℝ × Phase => ENNReal.ofReal (F p.1 (a₀ + b * (p.1 - t₀), p.2.2))) :=
    ENNReal.measurable_ofReal.comp (hF.comp (by fun_prop :
      Measurable fun p : ℝ × Phase => ((p.1, (a₀ + b * (p.1 - t₀), p.2.2)) : ℝ × Phase)))
  have h2 := h1.indicator (measurable_fst measurableSet_Icc : MeasurableSet {p : ℝ × Phase | p.1 ∈ Icc s t})
  exact h2.comp (hτ.prodMk measurable_id)

theorem flux_eq_crossing (t₀ a₀ b s t : ℝ) {F : ℝ → Phase → ℝ} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * F r (a₀ + b * (r - t₀), w)) =
      ∫⁻ z : Phase, crossing t₀ a₀ b s t F z := by
  have hm1 : Measurable (fun p : ℝ × Vec3 => ENNReal.ofReal (F p.1 (a₀ + b * (p.1 - t₀), p.2))) :=
    ENNReal.measurable_ofReal.comp (hF.comp (by fun_prop :
      Measurable fun p : ℝ × Vec3 => ((p.1, (a₀ + b * (p.1 - t₀), p.2)) : ℝ × Phase)))
  have hm2 : Measurable (fun p : ℝ × Vec3 => ENNReal.ofReal (|p.2 0 - b| * F p.1 (a₀ + b * (p.1 - t₀), p.2))) := by
    simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact (by fun_prop : Measurable fun p : ℝ × Vec3 => ENNReal.ofReal |p.2 0 - b|).mul hm1
  rw [lintegral_lintegral_swap hm2.aemeasurable, Measure.volume_eq_prod,
    lintegral_prod_symm _ (crossing_measurable t₀ a₀ b s t hF).aemeasurable]
  refine lintegral_congr fun w => ?_
  by_cases hw : w 0 = b
  · simp [crossing, hw]
  have hk : w 0 - b ≠ 0 := sub_ne_zero.mpr hw
  set h : ℝ → ℝ≥0∞ := (Icc s t).indicator (fun r => ENNReal.ofReal (F r (a₀ + b * (r - t₀), w))) with hh
  have hhm : Measurable h :=
    (hm1.comp (by fun_prop : Measurable fun r : ℝ => ((r, w) : ℝ × Vec3))).indicator measurableSet_Icc
  have h1 : ∀ x : ℝ, crossing t₀ a₀ b s t F (x, w) = h (-(w 0 - b)⁻¹ * x + (t₀ + a₀ / (w 0 - b))) := by
    intro x
    simp only [crossing, hw, ite_false, hh, crossTime]
    congr 1; ring
  simp_rw [h1]
  rw [lintegral_affine (neg_ne_zero.mpr (inv_ne_zero hk)) _ hhm, inv_neg, inv_inv, abs_neg, hh,
    lintegral_indicator measurableSet_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _)]

/-- The flux through every path, for all particles whose equation holds along the free paths. -/
theorem flux_every_path {t₀ T L : ℝ} (hL : 0 < L) {F q : ℝ → Phase → ℝ}
    (hFm : Measurable (Function.uncurry F)) (hqm : Measurable (Function.uncurry q))
    (hF0 : ∀ t ∈ Icc t₀ T, ∀ z, 0 ≤ F t z)
    (hmild : ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => q s (z.1 + (s - t₀) * z.2 0, z.2)) volume t₀ t ∧
      F t (z.1 + (t - t₀) * z.2 0, z.2) = F t₀ z + ∫ s in t₀..t, q s (z.1 + (s - t₀) * z.2 0, z.2))
    (b a₀ s t : ℝ) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    let near := fun r => Icc (a₀ + b * (r - t₀)) (a₀ + b * (r - t₀) + L)
    let flux := ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * F r (a₀ + b * (r - t₀), w))
    let mean := ENNReal.ofReal (1 / L) *
      ∫⁻ r in Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * F r z)
    let err := (∫⁻ z in near s ×ˢ (univ : Set Vec3), ENNReal.ofReal (F s z)) +
      (∫⁻ z in near t ×ˢ (univ : Set Vec3), ENNReal.ofReal (F t z)) +
      ∫⁻ r in Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal |q r z|
    flux ≤ mean + err ∧ mean ≤ flux + err := by
  intro near flux mean err
  have hFsm : ∀ r, Measurable (fun z : Phase => ENNReal.ofReal (F r z)) := fun r =>
    ENNReal.measurable_ofReal.comp (hFm.comp measurable_prodMk_left)
  have hGm : Measurable (Function.uncurry fun (r : ℝ) (z : Phase) => ENNReal.ofReal (|z.2 0 - b| / L * F r z)) :=
    ENNReal.measurable_ofReal.comp
      ((by fun_prop : Measurable fun p : ℝ × Phase => |p.2.2 0 - b| / L).mul hFm)
  have hGm' : Measurable (Function.uncurry fun (r : ℝ) (z : Phase) => ENNReal.ofReal (|z.2 0 - b| * F r z)) :=
    ENNReal.measurable_ofReal.comp
      ((by fun_prop : Measurable fun p : ℝ × Phase => |p.2.2 0 - b|).mul hFm)
  have hqm' : Measurable (Function.uncurry fun (r : ℝ) (z : Phase) => ENNReal.ofReal |q r z|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hqm)
  obtain ⟨hDm, hD⟩ := strip_swap t₀ a₀ b L s t hGm
  obtain ⟨hQm, hQ⟩ := strip_swap t₀ a₀ b L s t hqm'
  obtain ⟨hsm, hsE⟩ := end_swap t₀ a₀ b L s (hFsm s)
  obtain ⟨htm, htE⟩ := end_swap t₀ a₀ b L t (hFsm t)
  have hmean : mean = ∫⁻ r in Icc s t, ∫⁻ z in near r ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| / L * F r z) := by
    simp only [mean]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun r => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hfl : flux = ∫⁻ z : Phase, crossing t₀ a₀ b s t F z := flux_eq_crossing t₀ a₀ b s t hFm
  have hcm := crossing_measurable t₀ a₀ b s t hFm
  have herr : err = ∫⁻ z : Phase, (((stripTimes t₀ a₀ b L z).indicator
        (fun r => ENNReal.ofReal (F s (z.1 + (r - t₀) * z.2 0, z.2))) s +
      (stripTimes t₀ a₀ b L z).indicator (fun r => ENNReal.ofReal (F t (z.1 + (r - t₀) * z.2 0, z.2))) t) +
      ∫⁻ r in Icc s t, (stripTimes t₀ a₀ b L z).indicator
        (fun r => ENNReal.ofReal |q r (z.1 + (r - t₀) * z.2 0, z.2)|) r) := by
    refine Eq.symm ((lintegral_add_left (hsm.add htm) _).trans ?_)
    refine congrArg₂ (· + ·) ((lintegral_add_left hsm _).trans ?_) hQ.symm
    exact congrArg₂ (· + ·) hsE.symm htE.symm
  have hpt : ∀ᵐ z : Phase ∂volume,
      let D := ∫⁻ r in Icc s t, (stripTimes t₀ a₀ b L z).indicator
        (fun r => ENNReal.ofReal (|z.2 0 - b| / L * F r (z.1 + (r - t₀) * z.2 0, z.2))) r
      let E := ((stripTimes t₀ a₀ b L z).indicator
          (fun r => ENNReal.ofReal (F s (z.1 + (r - t₀) * z.2 0, z.2))) s +
        (stripTimes t₀ a₀ b L z).indicator (fun r => ENNReal.ofReal (F t (z.1 + (r - t₀) * z.2 0, z.2))) t) +
        ∫⁻ r in Icc s t, (stripTimes t₀ a₀ b L z).indicator
          (fun r => ENNReal.ofReal |q r (z.1 + (r - t₀) * z.2 0, z.2)|) r
      crossing t₀ a₀ b s t F z ≤ D + E ∧ D ≤ crossing t₀ a₀ b s t F z + E := by
    filter_upwards [hmild] with z hz
    intro D E
    by_cases hw : z.2 0 = b
    · have h1 : crossing t₀ a₀ b s t F z = 0 := by simp [crossing, hw]
      have h2 : D = 0 := by
        simp only [D, hw, sub_self, abs_zero, zero_div, zero_mul, ENNReal.ofReal_zero, indicator_zero, lintegral_zero]
      rw [h1, h2]; exact ⟨zero_le, zero_le⟩
    have hk : z.2 0 - b ≠ 0 := sub_ne_zero.mpr hw
    set a : ℝ → ℝ := fun r => F r (z.1 + (r - t₀) * z.2 0, z.2) with ha
    set α : ℝ → ℝ := fun r => q r (z.1 + (r - t₀) * z.2 0, z.2) with hα
    have hac0 : ∀ r ∈ Icc t₀ t, a r = a t₀ + ∫ q in t₀..r, α q := by
      intro r hr
      have h1 := (hz r ⟨hr.1, hr.2.trans htT⟩).2
      simpa [ha, hα] using h1
    obtain ⟨hαi, hac⟩ := ac_restrict hs le_rfl hst (hz t ⟨hs.trans hst, htT⟩).1 hac0
    have hτ : ∀ r, (r - crossTime t₀ a₀ b z) * (z.2 0 - b) = z.1 + (r - t₀) * z.2 0 - (a₀ + b * (r - t₀)) := by
      intro r; unfold crossTime; field_simp; ring
    have hS : inStrip (crossTime t₀ a₀ b z) (z.2 0 - b) L = stripTimes t₀ a₀ b L z := by
      ext r
      simp only [inStrip, stripTimes, mem_ofPred_eq, mem_Icc, hτ]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmain := particle_flux (τ := crossTime t₀ a₀ b z) hk hL hαi hac
      (fun r hr => hF0 r ⟨hs.trans hr.1, hr.2.trans htT⟩ _)
    rw [hS] at hmain
    have hA : (Icc s t).indicator (fun r => ENNReal.ofReal (a r)) (crossTime t₀ a₀ b z) = crossing t₀ a₀ b s t F z := by
      have h0 := hτ (crossTime t₀ a₀ b z)
      rw [sub_self, zero_mul] at h0
      have h1 : z.1 + (crossTime t₀ a₀ b z - t₀) * z.2 0 = a₀ + b * (crossTime t₀ a₀ b z - t₀) := by linarith
      simp only [crossing, hw, ite_false]
      by_cases h2 : crossTime t₀ a₀ b z ∈ Icc s t
      · rw [indicator_of_mem h2, indicator_of_mem h2, ha]
        dsimp only
        rw [h1]
      · rw [indicator_of_notMem h2, indicator_of_notMem h2]
    rw [hA] at hmain
    have hes : ∀ u, (stripTimes t₀ a₀ b L z).indicator (fun r => ENNReal.ofReal (a r)) u =
        (stripTimes t₀ a₀ b L z).indicator (fun r => ENNReal.ofReal (F u (z.1 + (r - t₀) * z.2 0, z.2))) u := by
      intro u
      by_cases h2 : u ∈ stripTimes t₀ a₀ b L z
      · rw [indicator_of_mem h2, indicator_of_mem h2]
      · rw [indicator_of_notMem h2, indicator_of_notMem h2]
    rw [hes s, hes t] at hmain
    exact hmain
  rw [hmean, hfl, herr]
  simp only [near]
  rw [hD]
  constructor
  · rw [← lintegral_add_left hDm]
    exact lintegral_mono_ae (hpt.mono fun z hz => hz.1)
  · rw [← lintegral_add_left hcm]
    exact lintegral_mono_ae (hpt.mono fun z hz => hz.2)

end FluxTools

end GasFollowsEuler

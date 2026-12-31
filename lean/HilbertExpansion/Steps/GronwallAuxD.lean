-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.GronwallAuxB

public import HilbertExpansion.Steps.GronwallAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The integral of the right side of Proposition 4.2
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma gd_young {e r rr η : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hrr : 0 < rr) (hη : 0 < η) :
    r * Real.sqrt e ≤ η / rr * r * e + 1 / (4 * η) * rr * r := by
  have h1 : Real.sqrt e ≤ η / rr * e + 1 / (4 * η) * rr := by
    have h2 := Real.sq_sqrt he
    have h3 : 0 ≤ (η / rr) * (Real.sqrt e - rr / (2 * η)) ^ 2 := by positivity
    have h4 : (η / rr) * (Real.sqrt e - rr / (2 * η)) ^ 2 = η / rr * Real.sqrt e ^ 2 - Real.sqrt e + 1 / (4 * η) * rr := by
      field_simp
      ring
    rw [h4, h2] at h3
    linarith
  calc r * Real.sqrt e ≤ r * (η / rr * e + 1 / (4 * η) * rr) := mul_le_mul_of_nonneg_left h1 hr
    _ = _ := by ring

section

variable {k : Consts} {T ε p T' : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

theorem gamma_nonneg (hF : IsApprox k T ε U F r) (t : ℝ) : 0 ≤ k.γ ε t := by
  have h1 := hF.ε_pos
  have h2 : 0 < k.R ε := Real.rpow_pos_of_pos h1 _
  unfold Consts.γ
  positivity

theorem gamma_continuous (k : Consts) (ε : ℝ) : Continuous (k.γ ε) := by unfold Consts.γ; fun_prop

open Classical in
set_option maxHeartbeats 1000000 in
/-- The integral of the right side of Proposition 4.2. The function `E(s)` bounds `𝓔(s)`, and `L` the length of `S(s)`. -/
theorem rhs_integral (hS : Setting k T ε p T' U F r Y f f₀ y)
    (hint : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → Integrable (fun v => relDensity (g v) ((F.hat Y t x (y t x)).gas v)))
    (hnn : ∀ t ∈ Icc 0 T', ∀ (x : ℝ) (g : Vec3 → ℝ), VelFin g → 0 ≤ velEnt g (F.hat Y t x (y t x)).gas)
    (κ₀ : ℝ) {C₅ L Eb η rr : ℝ} (hC₅ : 0 ≤ C₅) (hL : 0 ≤ L) (hη : 0 < η) (hrr : rr = ∫ s in (0 : ℝ)..(T / ε), r s) (hrr0 : 0 < rr)
    {E : ℝ → ℝ} (hE0 : ∀ s ∈ Icc 0 T', 0 ≤ E s) (hEb : ∀ s ∈ Icc 0 T', E s ≤ Eb)
    (hent : ∀ s ∈ Icc 0 T', F.ent Y y f s ≤ ENNReal.ofReal (E s))
    (hz : ∀ s ∈ Icc 0 T', (∫⁻ x in nearSet (k.C₁ T) ε y s, ENNReal.ofReal (Approx.z Y ε s x (y s x) ^ 2)) ≤ ENNReal.ofReal (C₅ * E s))
    (hvol : ∀ s ∈ Icc 0 T', volume (nearSet (k.C₁ T) ε y s) ≤ ENNReal.ofReal L) :
    (∫⁻ q, ENNReal.ofReal (pointRhs k κ₀ T ε q.1 q.2 (y q.1 q.2) r Y (F.hat Y q.1 q.2 (y q.1 q.2)) (fun v => f q.1 (q.2, v)))
      ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ))) ≤
      (∫⁻ s in Ioc 0 T', ENNReal.ofReal (k.γ ε s * ((k.K + C₅) * E s))) + ENNReal.ofReal (η * k.K * Eb) +
        ENNReal.ofReal ((1 / (4 * η) + k.K) * rr ^ 2 * L) + ENNReal.ofReal (ε ^ 2 * k.R ε ^ (2 * k.q + 1)) *
          ∫⁻ s in Icc 0 T', ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas},
            ENNReal.ofReal (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v))) := by
  have hF := hS.approx
  have hK : 0 < k.K := by linarith [hF.good.one_le_K]
  have hε := hF.ε_pos
  have hR : 0 < k.R ε := Real.rpow_pos_of_pos hε _
  have hsub : ∀ s ∈ Icc 0 T', s ∈ Icc 0 (T / ε) := fun s hs => ⟨hs.1, hs.2.trans hS.hT'.2⟩
  have hr0 : ∀ s ∈ Icc 0 T', 0 ≤ r s := fun s hs => (pow_nonneg hε.le _).trans (hF.r_lower s (hsub s hs))
  have hrK : ∀ s ∈ Icc 0 T', r s ≤ k.K * rr := fun s hs => by rw [hrr]; exact hF.r_upper s (hsub s hs)
  have hT0 := hS.hT'.1
  have hEb0 : 0 ≤ Eb := (hE0 0 ⟨le_rfl, hT0⟩).trans (hEb 0 ⟨le_rfl, hT0⟩)
  let μ := (volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)
  -- the functions
  let e : ℝ × ℝ → ℝ := fun q => velEnt (fun v => f q.1 (q.2, v)) (clampHat F Y y T' q.1 q.2).gas
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | MixNear (k.C₁ T) ε q.2 (y (clampT T' q.1) q.2)}
  let zz : ℝ × ℝ → ℝ := fun q => min 1 (ε * |y (clampT T' q.1) q.2 - Y (clampT T' q.1) q.2|)
  have hem : Measurable e := clamp_velEnt_meas hS
  have hSm : MeasurableSet S := near_meas hS _
  have hzm : Measurable zz := by
    obtain ⟨h1, h2⟩ := clamp_coord hS
    exact (continuous_const.min (continuous_const.mul (h1.sub h2).abs)).measurable
  have hγm : Measurable fun q : ℝ × ℝ => k.γ ε q.1 := (gamma_continuous k ε).measurable.comp measurable_fst
  have hrm : AEMeasurable (fun q : ℝ × ℝ => r q.1) μ := by
    have h1 : AEMeasurable r (volume.restrict (Ioc 0 T')) := by
      have h2 := hF.r_int.1.aestronglyMeasurable.aemeasurable
      exact h2.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hS.hT'.2) le_rfl)
    exact h1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  let A₁ : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (k.γ ε q.1 * e q)
  let A₂ : ℝ × ℝ → ℝ≥0∞ := S.indicator fun q => ENNReal.ofReal (k.γ ε q.1 * zz q ^ 2)
  let A₃ : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (η / rr * r q.1 * e q)
  let A₄ : ℝ × ℝ → ℝ≥0∞ := S.indicator fun q => ENNReal.ofReal ((1 / (4 * η) + k.K) * rr * r q.1)
  let A₅ : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (ε ^ 2 * k.R ε ^ (2 * k.q + 1)) *
    {x : ℝ | κ₀ ≤ velEnt (fun v => f q.1 (x, v)) (F.hat Y q.1 x (y q.1 x)).gas}.indicator
      (fun x => ENNReal.ofReal (dens (fun v => f q.1 (x, v)) ^ 2 * bulkRadius (fun v => f q.1 (x, v)))) q.2
  have m₁ : Measurable A₁ := (hγm.mul hem).ennreal_ofReal
  have m₂ : Measurable A₂ := ((hγm.mul (hzm.pow_const 2)).ennreal_ofReal).indicator hSm
  have m₃ : AEMeasurable A₃ μ := ((hrm.const_mul _).mul hem.aemeasurable).ennreal_ofReal
  have m₄ : AEMeasurable A₄ μ := ((hrm.const_mul _).ennreal_ofReal).indicator hSm
  -- the points
  have hmem : ∀ᵐ q ∂μ, q.1 ∈ Ioc 0 T' := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hpt : ∀ᵐ q ∂μ, ENNReal.ofReal (pointRhs k κ₀ T ε q.1 q.2 (y q.1 q.2) r Y (F.hat Y q.1 q.2 (y q.1 q.2)) (fun v => f q.1 (q.2, v))) ≤
      A₁ q + A₂ q + A₃ q + A₄ q + A₅ q := by
    filter_upwards [hmem, ae_velFin hS] with q hq hv
    obtain ⟨s, x⟩ := q
    have hs : s ∈ Icc 0 T' := Ioc_subset_Icc_self hq
    have hc := clampT_eq hs
    have he : e (s, x) = velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas := by simp only [e, clampHat_eq hs]
    have he0 : 0 ≤ e (s, x) := by rw [he]; exact hnn s hs x _ hv
    have hzz : zz (s, x) = Approx.z Y ε s x (y s x) := by simp only [zz, hc, Approx.z]
    have hSS : (s, x) ∈ S ↔ MixNear (k.C₁ T) ε x (y s x) := by simp only [S, mem_setOf_eq, hc]
    have hg := gamma_nonneg hF s
    have hb : 0 ≤ dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v)) :=
      mul_nonneg (sq_nonneg _) (Real.sInf_nonneg fun _ h => h.1)
    have hrs := hr0 s hs
    -- the four terms
    have g₂ : ENNReal.ofReal (k.γ ε s * (if MixNear (k.C₁ T) ε x (y s x) then Approx.z Y ε s x (y s x) ^ 2 else 0)) ≤ A₂ (s, x) := by
      by_cases h : MixNear (k.C₁ T) ε x (y s x)
      · simp only [A₂, indicator_of_mem (hSS.mpr h), ite_eq_left h, hzz, le_refl]
      · simp only [ite_eq_right h, mul_zero, ENNReal.ofReal_zero, zero_le]
    have g₄ : ENNReal.ofReal (if MixNear (k.C₁ T) ε x (y s x) then r s * Real.sqrt (e (s, x)) + r s ^ 2 else 0) ≤ A₃ (s, x) + A₄ (s, x) := by
      by_cases h : MixNear (k.C₁ T) ε x (y s x)
      · simp only [A₃, A₄, indicator_of_mem (hSS.mpr h), ite_eq_left h]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := gd_young he0 hrs hrr0 hη
        have h2 : r s ^ 2 ≤ k.K * rr * r s := by rw [sq]; exact mul_le_mul_of_nonneg_right (hrK s hs) hrs
        calc r s * Real.sqrt (e (s, x)) + r s ^ 2 ≤ (η / rr * r s * e (s, x) + 1 / (4 * η) * rr * r s) + k.K * rr * r s := add_le_add h1 h2
          _ = _ := by ring
      · simp only [ite_eq_right h, ENNReal.ofReal_zero, zero_le]
    have g₅ : ENNReal.ofReal (ε ^ 2 * k.R ε ^ (2 * k.q + 1) * (if κ₀ ≤ e (s, x) then
        dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v)) else 0)) ≤ A₅ (s, x) := by
      by_cases h : κ₀ ≤ e (s, x)
      · have h' : x ∈ {x : ℝ | κ₀ ≤ velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas} := by rw [mem_setOf_eq, ← he]; exact h
        simp only [A₅, indicator_of_mem h', ite_eq_left h]
        rw [ENNReal.ofReal_mul (by positivity)]
      · simp only [ite_eq_right h, mul_zero, ENNReal.ofReal_zero, zero_le]
    unfold pointRhs
    simp only
    rw [← he]
    refine (ENNReal.ofReal_add_le).trans ((add_le_add ((ENNReal.ofReal_add_le).trans (add_le_add ((ENNReal.ofReal_add_le).trans
      (add_le_add (le_refl (A₁ (s, x))) g₂)) g₅)) g₄).trans (le_of_eq ?_))
    ring
  -- the integrals over `x`
  have hfst : ∀ {g : ℝ → ℝ≥0∞} {h : ℝ → ℝ≥0∞}, (∀ s ∈ Ioc 0 T', g s ≤ h s) → (∫⁻ s in Ioc 0 T', g s) ≤ ∫⁻ s in Ioc 0 T', h s :=
    fun h => setLIntegral_mono' measurableSet_Ioc h
  have hslice : ∀ s ∈ Icc 0 T', (∫⁻ x : ℝ, ENNReal.ofReal (e (s, x))) ≤ ENNReal.ofReal (k.K * E s) := by
    intro s hs
    have h1 := slice_ent hS hint hs
    have h2 : ∀ x, e (s, x) = velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas := fun x => by simp only [e, clampHat_eq hs]
    simp only [h2]
    rw [ENNReal.ofReal_mul hK.le]
    exact h1.trans (mul_le_mul_right (hent s hs) _)
  have hSs : ∀ s ∈ Icc 0 T', ∀ x, (s, x) ∈ S ↔ x ∈ nearSet (k.C₁ T) ε y s := fun s hs x => by
    simp only [S, nearSet, mem_setOf_eq, clampT_eq hs]
  have hSsm : ∀ s ∈ Icc 0 T', MeasurableSet (nearSet (k.C₁ T) ε y s) := fun s hs => by
    have h1 : nearSet (k.C₁ T) ε y s = (fun x : ℝ => (s, x)) ⁻¹' S := by ext x; rw [mem_preimage, hSs s hs]
    rw [h1]
    exact measurable_prodMk_left hSm
  have i₁ : ∫⁻ q, A₁ q ∂μ ≤ ∫⁻ s in Ioc 0 T', ENNReal.ofReal (k.γ ε s * (k.K * E s)) := by
    rw [lintegral_prod _ m₁.aemeasurable]
    refine hfst fun s hs => ?_
    have hs' := Ioc_subset_Icc_self hs
    have hg := gamma_nonneg hF s
    have h1 : ∀ x, A₁ (s, x) = ENNReal.ofReal (k.γ ε s) * ENNReal.ofReal (e (s, x)) := fun x => ENNReal.ofReal_mul hg
    simp only [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hg]
    exact mul_le_mul_right (hslice s hs') _
  have i₂ : ∫⁻ q, A₂ q ∂μ ≤ ∫⁻ s in Ioc 0 T', ENNReal.ofReal (k.γ ε s * (C₅ * E s)) := by
    rw [lintegral_prod _ m₂.aemeasurable]
    refine hfst fun s hs => ?_
    have hs' := Ioc_subset_Icc_self hs
    have hg := gamma_nonneg hF s
    have h1 : ∀ x, A₂ (s, x) = (nearSet (k.C₁ T) ε y s).indicator
        (fun x => ENNReal.ofReal (k.γ ε s) * ENNReal.ofReal (Approx.z Y ε s x (y s x) ^ 2)) x := by
      intro x
      by_cases h : x ∈ nearSet (k.C₁ T) ε y s
      · simp only [A₂, indicator_of_mem h, indicator_of_mem ((hSs s hs' x).mpr h), zz, clampT_eq hs', Approx.z]
        exact ENNReal.ofReal_mul hg
      · simp only [A₂, indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hSs s hs' x).mp h'))]
    simp only [h1]
    rw [lintegral_indicator (hSsm s hs'), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hg]
    exact mul_le_mul_right (hz s hs') _
  have hrint : (∫⁻ s in Ioc 0 T', ENNReal.ofReal (r s)) ≤ ENNReal.ofReal rr := by
    have h1 : IntegrableOn r (Ioc 0 (T / ε)) := hF.r_int.1
    calc (∫⁻ s in Ioc 0 T', ENNReal.ofReal (r s)) ≤ ∫⁻ s in Ioc 0 (T / ε), ENNReal.ofReal (r s) :=
          lintegral_mono_set (Ioc_subset_Ioc_right hS.hT'.2)
      _ = ENNReal.ofReal (∫ s in Ioc 0 (T / ε), r s) := by
          rw [ofReal_integral_eq_lintegral_ofReal h1]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (pow_nonneg hε.le _).trans (hF.r_lower s (Ioc_subset_Icc_self hs))
      _ = ENNReal.ofReal rr := by rw [hrr, intervalIntegral.integral_of_le (hT0.trans hS.hT'.2)]
  have i₃ : ∫⁻ q, A₃ q ∂μ ≤ ENNReal.ofReal (η * k.K * Eb) := by
    rw [lintegral_prod _ m₃]
    have h2 : ∀ s ∈ Ioc 0 T', (∫⁻ x : ℝ, A₃ (s, x)) ≤ ENNReal.ofReal (η / rr * (k.K * Eb)) * ENNReal.ofReal (r s) := by
      intro s hs
      have hs' := Ioc_subset_Icc_self hs
      have hrs := hr0 s hs'
      have h1 : ∀ x, A₃ (s, x) = ENNReal.ofReal (η / rr * r s) * ENNReal.ofReal (e (s, x)) := fun x => ENNReal.ofReal_mul (by positivity)
      simp only [h1]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hslice s hs') _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc η / rr * r s * (k.K * E s) ≤ η / rr * r s * (k.K * Eb) := by have := hEb s hs'; gcongr
        _ = _ := by ring
    refine (hfst h2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hrint _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  have i₄ : ∫⁻ q, A₄ q ∂μ ≤ ENNReal.ofReal ((1 / (4 * η) + k.K) * rr ^ 2 * L) := by
    rw [lintegral_prod _ m₄]
    have h2 : ∀ s ∈ Ioc 0 T', (∫⁻ x : ℝ, A₄ (s, x)) ≤ ENNReal.ofReal ((1 / (4 * η) + k.K) * rr * L) * ENNReal.ofReal (r s) := by
      intro s hs
      have hs' := Ioc_subset_Icc_self hs
      have hrs := hr0 s hs'
      have h1 : ∀ x, A₄ (s, x) = (nearSet (k.C₁ T) ε y s).indicator (fun _ => ENNReal.ofReal ((1 / (4 * η) + k.K) * rr * r s)) x := by
        intro x
        by_cases h : x ∈ nearSet (k.C₁ T) ε y s
        · simp only [A₄, indicator_of_mem h, indicator_of_mem ((hSs s hs' x).mpr h)]
        · simp only [A₄, indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hSs s hs' x).mp h'))]
      simp only [h1]
      rw [lintegral_indicator (hSsm s hs'), setLIntegral_const]
      refine (mul_le_mul_right (hvol s hs') _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    refine (hfst h2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hrint _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have i₅ : ∫⁻ q, A₅ q ∂μ ≤ ENNReal.ofReal (ε ^ 2 * k.R ε ^ (2 * k.q + 1)) *
      ∫⁻ s in Icc 0 T', ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas},
        ENNReal.ofReal (dens (fun v => f s (x, v)) ^ 2 * bulkRadius (fun v => f s (x, v))) := by
    refine (lintegral_prod_le _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    refine hfst fun s hs => ?_
    have hs' := Ioc_subset_Icc_self hs
    have hm : MeasurableSet {x : ℝ | κ₀ ≤ velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas} := by
      have h1 : Measurable fun x : ℝ => e (s, x) := hem.comp measurable_prodMk_left
      have h2 : ∀ x, e (s, x) = velEnt (fun v => f s (x, v)) (F.hat Y s x (y s x)).gas := fun x => by simp only [e, clampHat_eq hs']
      simp only [h2] at h1
      exact measurableSet_le measurable_const h1
    simp only [A₅]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hm]
  -- the sum
  have hsum : (∫⁻ q, (A₁ q + A₂ q + A₃ q + A₄ q + A₅ q) ∂μ) =
      ∫⁻ q, A₁ q ∂μ + ∫⁻ q, A₂ q ∂μ + ∫⁻ q, A₃ q ∂μ + ∫⁻ q, A₄ q ∂μ + ∫⁻ q, A₅ q ∂μ := by
    have n₂ : AEMeasurable (fun q => A₁ q + A₂ q) μ := (m₁.add m₂).aemeasurable
    have n₃ : AEMeasurable (fun q => A₁ q + A₂ q + A₃ q) μ := n₂.add m₃
    have n₄ : AEMeasurable (fun q => A₁ q + A₂ q + A₃ q + A₄ q) μ := n₃.add m₄
    rw [lintegral_add_left' n₄, lintegral_add_left' n₃, lintegral_add_left' n₂, lintegral_add_left' m₁.aemeasurable]
  have h12 : (∫⁻ s in Ioc 0 T', ENNReal.ofReal (k.γ ε s * (k.K * E s))) + (∫⁻ s in Ioc 0 T', ENNReal.ofReal (k.γ ε s * (C₅ * E s))) ≤
      ∫⁻ s in Ioc 0 T', ENNReal.ofReal (k.γ ε s * ((k.K + C₅) * E s)) := by
    refine (le_lintegral_add _ _).trans (hfst fun s hs => ?_)
    have hs' := Ioc_subset_Icc_self hs
    have hg := gamma_nonneg hF s
    have hEs := hE0 s hs'
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine (lintegral_mono_ae hpt).trans ?_
  rw [hsum]
  exact add_le_add (add_le_add (add_le_add ((add_le_add i₁ i₂).trans h12) i₃) i₄) i₅

end

end HilbertExpansion

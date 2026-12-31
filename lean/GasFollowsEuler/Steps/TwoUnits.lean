-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixed

import Mathlib.Tactic

@[expose] public section

/-!
# The units of the mean free path (Section 6)

A solution `f(t, x, v)` of the equation with the mean free path `ε` becomes the solution `f(ε t, ε x, v)` of the equation with `ε = 1`. The time
starts at `0` in both units. The norm does not change, and entropies are divided by `ε`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The function `g(ε x, v)`. -/
def mfpAt (ε : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ := g (ε * z.1, z.2)

/-- The function `f(ε t, ε x, v)`: a gas in the units of the mean free path. -/
def mfp (ε : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ := f (ε * t) (ε * z.1, z.2)

theorem mfp_eq (ε : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : mfp ε f t = mfpAt ε (f (ε * t)) := rfl

/-- The Maxwellian of a flow in the units of the mean free path. -/
theorem mfp_flowGas (ε : ℝ) (U : ℝ → ℝ → State) : mfp ε (flowGas U) = flowGas (scaleFlow ε U) := rfl

/-- The change of the unit of length. -/
private noncomputable def unitEquiv {c : ℝ} (hc : 0 < c) : Phase ≃ᵐ Phase where
  toFun z := (z.1 / c, z.2)
  invFun z := (z.1 * c, z.2)
  left_inv z := by ext <;> simp [hc.ne']
  right_inv z := by ext <;> simp [hc.ne']
  measurable_toFun := by simp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop

private lemma unit_map {c : ℝ} (hc : 0 < c) :
    Measure.map (unitEquiv hc) (volume : Measure Phase) = ENNReal.ofReal c • (volume : Measure Phase) := by
  ext A hA
  have hm : MeasurableSet (unitEquiv hc ⁻¹' A) := (unitEquiv hc).measurable hA
  rw [Measure.map_apply (unitEquiv hc).measurable hA, Measure.smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_apply_symm hm, Measure.prod_apply_symm hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  have h := Real.volume_preimage_mul_right (inv_ne_zero hc.ne') ((fun x : ℝ => ((x, v) : Phase)) ⁻¹' A)
  rw [inv_inv, abs_of_pos hc] at h
  rw [← h]
  rfl

private lemma unit_ae {c : ℝ} (hc : 0 < c) {P : Phase → Prop} :
    (∀ᵐ z : Phase, P (z.1 / c, z.2)) ↔ ∀ᵐ z : Phase, P z := by
  have h1 := (unitEquiv hc).measurableEmbedding.ae_map_iff (μ := (volume : Measure Phase)) (p := P)
  rw [unit_map hc, Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne'] at h1
  exact h1.symm

/-- The norm does not depend on the unit of length. -/
private lemma unit_norm {c : ℝ} (hc : 0 < c) (p : ℝ) (F : Phase → ℝ) :
    phaseNorm p (fun z => F (z.1 / c, z.2)) = phaseNorm p F := by
  have h1 := (unitEquiv hc).measurableEmbedding.essSup_map_measure (μ := (volume : Measure Phase))
    (g := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |F z|))
  rw [unit_map hc, essSup, Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hc).ne'] at h1
  exact h1.symm

/-- The entropy is proportional to the unit of length. -/
private lemma unit_ent {c : ℝ} (hc : 0 < c) (F G : Phase → ℝ) :
    relEnt (fun z => F (z.1 / c, z.2)) (fun z => G (z.1 / c, z.2)) = ENNReal.ofReal c * relEnt F G := by
  have h1 := (unitEquiv hc).measurableEmbedding.lintegral_map (μ := (volume : Measure Phase))
    (fun z : Phase => ENNReal.ofReal (relDensity (F z) (G z)))
  rw [unit_map hc, lintegral_smul_measure] at h1
  exact h1.symm

private lemma unit_interval {G : ℝ → ℝ} {c a t d : ℝ} (hc : 0 < c) (h : IntervalIntegrable G volume a (t / c - d)) :
    IntervalIntegrable (fun s => G (s / c - d)) volume ((a + d) * c) t := by
  have h1 := (h.comp_sub_right d).comp_mul_right (c := c⁻¹)
  have e : (t / c - d + d) / c⁻¹ = t := by field_simp; ring
  rw [e, div_inv_eq_mul] at h1
  simpa only [div_eq_mul_inv] using h1

/-- A solution in other units, and with another origin of the time. -/
private lemma unit_scale {ε ε' p a a' c d : ℝ} {I I' : Set ℝ} (hc : 0 < c) (ha : a' / c - d = a) (hε : ε'⁻¹ = ε⁻¹ / c)
    (hI : ∀ t ∈ I', t / c - d ∈ I) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution ε p a I f f₀) :
    IsSolution ε' p a' I' (fun t z => f (t / c - d) (z.1 / c, z.2)) (fun z => f₀ (z.1 / c, z.2)) := by
  refine ⟨?_, fun t ht z => hf.nonneg _ (hI t ht) _, fun T hT => ?_, ?_, ?_⟩
  · have h1 : Measurable fun q : ℝ × Phase => ((q.1 / c - d, (q.2.1 / c, q.2.2)) : ℝ × Phase) := by fun_prop
    exact hf.meas.comp h1
  · obtain ⟨W, hW⟩ := hf.bounded _ (hI T hT)
    refine ⟨W, fun t ht => ?_⟩
    rw [unit_norm hc p (f (t / c - d))]
    refine hW _ ⟨?_, ?_⟩
    · rw [← ha]; have := ht.1; gcongr
    · have := ht.2; gcongr
  · simp only [ha]
    exact (unit_ae hc (P := fun z => f a z = f₀ z)).mpr hf.init
  · have h1 := (unit_ae hc).mpr hf.mild
    filter_upwards [h1] with z hz t ht
    obtain ⟨h2, h3⟩ := hz _ (hI t ht)
    have hx : ∀ s : ℝ, (z.1 + (s - a') * z.2 0) / c = z.1 / c + (s / c - d - a) * z.2 0 := fun s => by
      rw [← ha]; field_simp; ring
    have ha' : (a + d) * c = a' := by rw [← ha]; field_simp; ring
    simp only [hx]
    set G : ℝ → ℝ := fun s => Q (fun w => f s (z.1 / c + (s - a) * z.2 0, w)) z.2 with hG
    have h4 := unit_interval hc h2
    rw [ha'] at h4
    refine ⟨h4, ?_⟩
    have h5 : (∫ s in a'..t, G (s / c - d)) = c * ∫ s in a..(t / c - d), G s := by
      rw [intervalIntegral.integral_comp_div_sub G hc.ne', ha, smul_eq_mul]
    change _ = _ + ε'⁻¹ * ∫ s in a'..t, G (s / c - d)
    rw [h5, hε, ha, h3]
    field_simp

private lemma mfpAt_eq_div (ε : ℝ) (g : Phase → ℝ) : mfpAt ε g = fun z => g (z.1 / ε⁻¹, z.2) := by
  funext z
  simp only [mfpAt, div_inv_eq_mul, mul_comm]

private lemma isSolution_mfp_aux {ε p : ℝ} (hε : 0 < ε) {I I' : Set ℝ} (hI : ∀ t, t ∈ I' ↔ ε * t ∈ I) {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} : IsSolution ε p 0 I f f₀ ↔ IsSolution 1 p 0 I' (mfp ε f) (mfpAt ε f₀) := by
  constructor
  · intro hf
    have h := unit_scale (ε' := 1) (a' := 0) (d := 0) (I' := I') (inv_pos.2 hε) (by simp)
      (by rw [inv_one, div_self (inv_ne_zero hε.ne')])
      (fun t ht => by rw [div_inv_eq_mul, sub_zero, mul_comm]; exact (hI t).1 ht) hf
    have e1 : mfp ε f = fun t z => f (t / ε⁻¹ - 0) (z.1 / ε⁻¹, z.2) := by
      funext t z
      simp only [mfp, div_inv_eq_mul, mul_comm, sub_zero]
    rw [e1, mfpAt_eq_div]
    exact h
  · intro hf
    have h := unit_scale (ε' := ε) (a' := 0) (d := 0) (I' := I) hε (by simp) (by rw [inv_one, one_div])
      (fun t ht => (hI _).2 (by rw [sub_zero, mul_div_cancel₀ _ hε.ne']; exact ht)) hf
    have e1 : (fun t (z : Phase) => mfp ε f (t / ε - 0) (z.1 / ε, z.2)) = f := by
      funext t z
      simp only [mfp, sub_zero, mul_div_cancel₀ _ hε.ne']
    have e2 : (fun z : Phase => mfpAt ε f₀ (z.1 / ε, z.2)) = f₀ := by
      funext z
      simp only [mfpAt, mul_div_cancel₀ _ hε.ne']
    rw [e1, e2] at h
    exact h

/-- The function `f(t, x, v)` solves the equation with the mean free path `ε` on `[0, T]` if and only if `f(ε t, ε x, v)` solves the one with the
mean free path one on `[0, T/ε]`. -/
theorem isSolution_mfp {ε p T : ℝ} (hε : 0 < ε) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} :
    IsSolution ε p 0 (Icc 0 T) f f₀ ↔ IsSolution 1 p 0 (Icc 0 (T / ε)) (mfp ε f) (mfpAt ε f₀) :=
  isSolution_mfp_aux hε fun t => by
    rw [mem_Icc, mem_Icc, le_div_iff₀ hε, mul_comm ε t, mul_nonneg_iff_of_pos_right hε]

/-- Every function is a gas in the units of the mean free path. -/
theorem mfp_surjective {ε : ℝ} (hε : 0 < ε) (g : ℝ → Phase → ℝ) : ∃ f : ℝ → Phase → ℝ, mfp ε f = g := by
  refine ⟨fun t z => g (t / ε) (z.1 / ε, z.2), ?_⟩
  funext t z
  simp only [mfp]
  rw [mul_div_cancel_left₀ _ hε.ne', mul_div_cancel_left₀ _ hε.ne']

/-- The norm does not depend on the units. -/
theorem phaseNorm_mfpAt {ε : ℝ} (hε : 0 < ε) (p : ℝ) (g : Phase → ℝ) : phaseNorm p (mfpAt ε g) = phaseNorm p g := by
  rw [mfpAt_eq_div]
  exact unit_norm (inv_pos.2 hε) p g

/-- Entropies are divided by `ε`. -/
theorem relEnt_mfpAt {ε : ℝ} (hε : 0 < ε) (g k : Phase → ℝ) :
    ENNReal.ofReal ε * relEnt (mfpAt ε g) (mfpAt ε k) = relEnt g k := by
  rw [mfpAt_eq_div, mfpAt_eq_div, unit_ent (inv_pos.2 hε), ← mul_assoc, ← ENNReal.ofReal_mul hε.le, mul_inv_cancel₀ hε.ne',
    ENNReal.ofReal_one, one_mul]

/-- Equality almost everywhere does not depend on the units. -/
theorem ae_eq_mfpAt {ε : ℝ} (hε : 0 < ε) (g k : Phase → ℝ) : mfpAt ε g =ᵐ[volume] mfpAt ε k ↔ g =ᵐ[volume] k := by
  rw [mfpAt_eq_div, mfpAt_eq_div]
  exact unit_ae (inv_pos.2 hε) (P := fun z => g z = k z)

theorem measurable_mfpAt {ε : ℝ} {g : Phase → ℝ} (hg : Measurable g) : Measurable (mfpAt ε g) :=
  hg.comp (by fun_prop : Measurable fun z : Phase => ((ε * z.1, z.2) : Phase))

end GasFollowsEuler

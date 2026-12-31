-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LocalExistenceAuxB

import Mathlib.Tactic

@[expose] public section

/-!
# Approximate solutions

The equation `∂_t k + v₁ ∂_x k + ν_h k = Q⁺(h, h)`, where `h` is `k` with a delay `ε` along the free paths. It is solved
successively by Duhamel's formula, and the norm of its solution stays bounded for a time that does not depend on `ε`.
-/

namespace GasFollowsEuler.LocalAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Free transport -/

/-- The free transport `(x, v) ↦ (x + a v₁, v)`. -/
noncomputable def tr (a : ℝ) (z : Phase) : Phase := (z.1 + a * z.2 0, z.2)

lemma tr_meas2 : Measurable (fun q : ℝ × Phase => tr q.1 q.2) := by unfold tr; fun_prop

lemma tr_meas (a : ℝ) : Measurable (tr a) := by unfold tr; fun_prop

lemma tr_zero (z : Phase) : tr 0 z = z := by simp [tr]

lemma tr_tr (a b : ℝ) (z : Phase) : tr a (tr b z) = tr (a + b) z := by
  simp only [tr, Prod.mk.injEq, and_true]; ring

lemma tr_mp (a : ℝ) : MeasurePreserving (tr a) (volume : Measure Phase) volume := by
  refine ⟨tr_meas a, ?_⟩
  ext A hA
  rw [Measure.map_apply (tr_meas a) hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm (tr_meas a hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

lemma tr_ae {P : Phase → Prop} (a : ℝ) (h : ∀ᵐ z : Phase ∂volume, P z) : ∀ᵐ z : Phase ∂volume, P (tr a z) :=
  (tr_mp a).quasiMeasurePreserving.ae h

lemma norm_of_ae {p A : ℝ} {g : Phase → ℝ} (h : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g z| ≤ A) :
    phaseNorm p g ≤ ENNReal.ofReal A := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [h] with z hz
  exact ENNReal.ofReal_le_ofReal hz

lemma ae_of_norm {p A : ℝ} {g : Phase → ℝ} (hA : 0 ≤ A) (hg : phaseNorm p g ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g z| ≤ A := by
  filter_upwards [ae_le_essSup (μ := volume) (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
  exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans hg)

/-! ### Fields with a bound -/

/-- A measurable nonnegative function of `(t, x, v)` with `‖h(t)‖_p ≤ B` for `0 ≤ t ≤ τ`. -/
structure Field (p B τ : ℝ) (h : ℝ → Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry h)
  nonneg : ∀ t z, 0 ≤ h t z
  bound : ∀ t ∈ Icc (0 : ℝ) τ, phaseNorm p (h t) ≤ ENNReal.ofReal B

/-- The collision frequency `ν_h`. -/
noncomputable def nuF (h : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ := nu (fun w => h s (z.1, w)) z.2

/-- The gain term `Q⁺(h, h)`. -/
noncomputable def gainF (h : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  Qplus (fun w => h s (z.1, w)) (fun w => h s (z.1, w)) z.2

lemma nuF_nonneg {h : ℝ → Phase → ℝ} (hh : ∀ t z, 0 ≤ h t z) (s : ℝ) (z : Phase) : 0 ≤ nuF h s z :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (hh _ _)

lemma gainF_nonneg {h : ℝ → Phase → ℝ} (hh : ∀ t z, 0 ≤ h t z) (s : ℝ) (z : Phase) : 0 ≤ gainF h s z :=
  integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg (hh _ _) (hh _ _))

lemma nuF_meas {h : ℝ → Phase → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Phase => nuF h q.1 q.2) := by
  have h1 : Measurable (fun k : (ℝ × Phase) × Vec3 => ‖k.1.2.2 - k.2‖) := by fun_prop
  have h2 : Measurable (fun k : (ℝ × Phase) × Vec3 => (k.1.1, ((k.1.2.1, k.2) : Phase))) := by fun_prop
  have h3 := h1.mul (hh.comp h2)
  have h4 := (h3.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
  exact h4

lemma gainF_meas {h : ℝ → Phase → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Phase => gainF h q.1 q.2) := by
  have h1 : Measurable (fun k : ((ℝ × Phase) × Vec3) × Sphere2 => ‖k.1.1.2.2 - k.1.2‖) := by fun_prop
  have h2 : Measurable (fun k : ((ℝ × Phase) × Vec3) × Sphere2 =>
      (k.1.1.1, ((k.1.1.2.1, vPost k.1.1.2.2 k.1.2 k.2.1) : Phase))) := by unfold vPost; fun_prop
  have h3 : Measurable (fun k : ((ℝ × Phase) × Vec3) × Sphere2 =>
      (k.1.1.1, ((k.1.1.2.1, wPost k.1.1.2.2 k.1.2 k.2.1) : Phase))) := by unfold wPost; fun_prop
  have h4 := h1.mul ((hh.comp h2).mul (hh.comp h3))
  have h5 := (h4.stronglyMeasurable.integral_prod_right' (ν := sphereProb))
  have h6 := (h5.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
  exact h6

lemma nuF_path_meas {h : ℝ → Phase → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Phase => nuF h q.1 (tr q.1 q.2)) := by
  have h1 := (nuF_meas hh).comp (measurable_fst.prodMk tr_meas2)
  exact h1

lemma gainF_path_meas {h : ℝ → Phase → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Phase => gainF h q.1 (tr q.1 q.2)) := by
  have h1 := (gainF_meas hh).comp (measurable_fst.prodMk tr_meas2)
  exact h1

lemma slice_adm {p B : ℝ} (hB : 0 ≤ B) {h : ℝ → Phase → ℝ} (hm : Measurable (Function.uncurry h))
    (hn : ∀ t z, 0 ≤ h t z) {s x : ℝ} (hb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |h s (x, w)| ≤ B) :
    VelAdm p B (fun w => h s (x, w)) := by
  have _ := hB
  refine ⟨?_, fun w => hn _ _, ?_⟩
  · have h1 := hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
      Measurable fun w : Vec3 => (s, ((x, w) : Phase)))
    exact h1
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [hb] with w hw
    exact ENNReal.ofReal_le_ofReal hw

/-- For almost every `x` the slice at a time is admissible. -/
lemma Field.slice {p B τ : ℝ} (hB : 0 ≤ B) {h : ℝ → Phase → ℝ} (hh : Field p B τ h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) τ) :
    ∀ᵐ x : ℝ ∂volume, VelAdm p B (fun w => h s (x, w)) := by
  have h1 := ae_of_norm hB (hh.bound s hs)
  rw [Measure.volume_eq_prod] at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  exact slice_adm hB hh.meas hh.nonneg hx

/-- Almost every free path meets only admissible slices, for almost every time. -/
lemma Field.path {p B τ : ℝ} (hB : 0 ≤ B) {h : ℝ → Phase → ℝ} (hh : Field p B τ h) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) τ)), VelAdm p B (fun w => h s ((tr s z).1, w)) := by
  let β : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ w : Vec3, ENNReal.ofReal (ang w ^ p * |h q.1 (q.2, w)| - B)
  have hβm : Measurable β := by
    have h1 : Measurable (fun k : (ℝ × ℝ) × Vec3 => (k.1.1, ((k.1.2, k.2) : Phase))) := by fun_prop
    have h2 : Measurable (fun k : (ℝ × ℝ) × Vec3 => ang k.2 ^ p) := (measurable_ang.comp measurable_snd).pow_const p
    have h3 := continuous_abs.measurable.comp (hh.meas.comp h1)
    have h4 := ((h2.mul h3).sub_const B).ennreal_ofReal
    have h5 := h4.lintegral_prod_right' (ν := (volume : Measure Vec3))
    exact h5
  have hβ : ∀ s x, β (s, x) = 0 → ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |h s (x, w)| ≤ B := by
    intro s x h0
    have h1 : Measurable (fun w : Vec3 => (s, ((x, w) : Phase))) := by fun_prop
    have h2 := ((measurable_ang.pow_const p).mul (continuous_abs.measurable.comp (hh.meas.comp h1))).sub_const B
    have h3 := (lintegral_eq_zero_iff h2.ennreal_ofReal).mp h0
    filter_upwards [h3] with w hw
    have h4 := ENNReal.ofReal_eq_zero.mp hw
    linarith [show ang w ^ p * |h s (x, w)| - B ≤ 0 from h4]
  have hset : MeasurableSet {q : ℝ × Phase | β (q.1, (tr q.1 q.2).1) = 0} := by
    have h1 : Measurable (fun q : ℝ × Phase => (q.1, (tr q.1 q.2).1)) := measurable_fst.prodMk tr_meas2.fst
    exact (hβm.comp h1) (measurableSet_singleton 0)
  have hall : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) τ)), ∀ᵐ z : Phase ∂volume, β (s, (tr s z).1) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 : ∀ᵐ x : ℝ ∂volume, β (s, x) = 0 := by
      have h2 := ae_of_norm hB (hh.bound s hs)
      rw [Measure.volume_eq_prod] at h2
      filter_upwards [Measure.ae_ae_of_ae_prod h2] with x hx
      simp only [β]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hx] with w hw
      exact ENNReal.ofReal_eq_zero.mpr (by linarith)
    have h3 : ∀ᵐ z : Phase ∂volume, β (s, z.1) = 0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae h1
    exact tr_ae s h3
  have h1 := (Measure.ae_ae_comm hset).mp hall
  filter_upwards [h1] with z hz
  filter_upwards [hz] with s hs
  exact slice_adm hB hh.meas hh.nonneg (hβ _ _ hs)

/-! ### Bounds along the paths -/

lemma nu_bound {p : ℝ} (hp : 6 < p) : ∃ c ≥ (1 : ℝ), ∀ A : ℝ, 0 ≤ A → ∀ g : Vec3 → ℝ, VelAdm p A g → ∀ v : Vec3,
    Integrable (fun w => ‖v - w‖ * g w) ∧ nu g v ≤ c * A * ang v := by
  have hI : 0 ≤ ∫ w : Vec3, ang w ^ (-4 : ℝ) := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  refine ⟨1 + 2 * ∫ w : Vec3, ang w ^ (-4 : ℝ), by linarith, ?_⟩
  intro A hA g hg v
  have hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [ae_le_essSup (μ := volume) (f := fun w : Vec3 => ENNReal.ofReal (ang w ^ p * |g w|))] with w hw
    have h1 := (ENNReal.ofReal_le_ofReal_iff hA).mp (hw.trans hg.bound)
    rw [abs_of_nonneg (hg.nonneg w)] at h1
    rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p), mul_comm]
    exact h1
  obtain ⟨h1, h2⟩ := core_nu_envelope (by linarith) hA hg.meas hg.nonneg hb v
  refine ⟨h1, h2.trans ?_⟩
  have h3 : 0 ≤ A * ang v := mul_nonneg hA (ang_pos v).le
  nlinarith

/-- The constants of the approximation: `η` and `C` of the gain, `c` of the loss. -/
structure Consts (p η C c : ℝ) : Prop where
  η_pos : 0 < η
  η_lt : η < 1
  one_le_C : 1 ≤ C
  one_le_c : 1 ≤ c
  gain : ∀ A : ℝ, 0 ≤ A → ∀ g : Vec3 → ℝ, VelAdm p A g → ∀ v : Vec3,
    QplusENN g g v < ⊤ ∧ ang v ^ p * Qplus g g v ≤ (1 - η) * A * nu g v + C * A ^ 2
  loss : ∀ A : ℝ, 0 ≤ A → ∀ g : Vec3 → ℝ, VelAdm p A g → ∀ v : Vec3,
    Integrable (fun w => ‖v - w‖ * g w) ∧ nu g v ≤ c * A * ang v

lemma exists_consts {p : ℝ} (hp : 6 < p) : ∃ η C c : ℝ, Consts p η C c := by
  obtain ⟨η, hη, C, hC, h1⟩ := gain_bound hp
  obtain ⟨c, hc, h2⟩ := nu_bound hp
  exact ⟨η, C, c, hη.1, hη.2, hC, hc, h1, h2⟩

lemma ii_of_ae {F : ℝ → ℝ} (hF : Measurable F) {t M τ : ℝ} (ht : t ∈ Icc (0 : ℝ) τ)
    (h : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) τ)), |F s| ≤ M) : IntervalIntegrable F volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' hF.aestronglyMeasurable ?_
  have h1 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)), |F s| ≤ M :=
    h.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
  filter_upwards [h1] with s hs
  exact hs

/-- What holds on almost every free path. -/
structure PathOK (p B τ C c : ℝ) (η : ℝ) (h : ℝ → Phase → ℝ) (z : Phase) : Prop where
  nu_le : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) τ)), nuF h s (tr s z) ≤ c * B * ang z.2
  gain_le : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) τ)),
    ang z.2 ^ p * gainF h s (tr s z) ≤ (1 - η) * B * nuF h s (tr s z) + C * B ^ 2

lemma Field.pathOK {p B τ η C c : ℝ} (hc : Consts p η C c) (hB : 0 ≤ B) {h : ℝ → Phase → ℝ} (hh : Field p B τ h) :
    ∀ᵐ z : Phase ∂volume, PathOK p B τ C c η h z := by
  filter_upwards [hh.path hB] with z hz
  constructor
  · filter_upwards [hz] with s hs
    exact (hc.loss B hB _ hs z.2).2
  · filter_upwards [hz] with s hs
    exact (hc.gain B hB _ hs z.2).2

section path

variable {p B τ η C c : ℝ} {h : ℝ → Phase → ℝ} {z : Phase}

lemma PathOK.gain_abs (hc : Consts p η C c) (hB : 0 ≤ B) (hz : PathOK p B τ C c η h z) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) τ)), ang z.2 ^ p * gainF h s (tr s z) ≤ (c + C) * B ^ 2 * ang z.2 := by
  filter_upwards [hz.nu_le, hz.gain_le] with s h1 h2
  have h3 := one_le_ang z.2
  have h4 : 0 ≤ 1 - η := by linarith [hc.η_lt]
  have h5 : (1 - η) * B * nuF h s (tr s z) ≤ (1 - η) * B * (c * B * ang z.2) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg h4 hB)
  have hc0 : 0 ≤ c := by linarith [hc.one_le_c]
  have hC0 : 0 ≤ C := by linarith [hc.one_le_C]
  have h6 : (1 - η) * B * (c * B * ang z.2) ≤ c * B ^ 2 * ang z.2 := by
    have : 0 ≤ c * B ^ 2 * ang z.2 := by positivity
    nlinarith [hc.η_pos]
  have h7 : C * B ^ 2 ≤ C * B ^ 2 * ang z.2 := le_mul_of_one_le_right (by positivity) h3
  linarith

lemma PathOK.nu_ii (hhm : Measurable (Function.uncurry h)) (hhn : ∀ t z, 0 ≤ h t z)
    (hz : PathOK p B τ C c η h z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    IntervalIntegrable (fun s => nuF h s (tr s z)) volume 0 t := by
  have hm : Measurable (fun s => nuF h s (tr s z)) := by
    have h1 := (nuF_path_meas hhm).comp (measurable_id.prodMk measurable_const : Measurable fun s : ℝ => (s, z))
    exact h1
  refine ii_of_ae hm (M := c * B * ang z.2) ht ?_
  filter_upwards [hz.nu_le] with s hs
  rw [abs_of_nonneg (nuF_nonneg hhn _ _)]
  exact hs

lemma PathOK.gain_ii (hc : Consts p η C c) (hB : 0 ≤ B) (hhm : Measurable (Function.uncurry h))
    (hhn : ∀ t z, 0 ≤ h t z) (hz : PathOK p B τ C c η h z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    IntervalIntegrable (fun s => gainF h s (tr s z)) volume 0 t := by
  have hm : Measurable (fun s => gainF h s (tr s z)) := by
    have h1 := (gainF_path_meas hhm).comp (measurable_id.prodMk measurable_const : Measurable fun s : ℝ => (s, z))
    exact h1
  have hE : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos _) p
  refine ii_of_ae hm (M := (c + C) * B ^ 2 * ang z.2 / ang z.2 ^ p) ht ?_
  filter_upwards [hz.gain_abs hc hB] with s hs
  rw [abs_of_nonneg (gainF_nonneg hhn _ _), le_div_iff₀ hE, mul_comm]
  exact hs

end path

/-! ### Duhamel's formula -/

/-- The solution along the free path that starts at `z`. -/
noncomputable def lag (f₀ : Phase → ℝ) (h : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  f₀ z * Real.exp (-(∫ r in Icc (0 : ℝ) t, nuF h r (tr r z))) +
    ∫ s in Icc (0 : ℝ) t, Real.exp (-(∫ r in Icc s t, nuF h r (tr r z))) * gainF h s (tr s z)

/-- The solution as a function of `(t, x, v)`. -/
noncomputable def eul (f₀ : Phase → ℝ) (h : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ := lag f₀ h t (tr (-t) z)

lemma lag_nonneg {f₀ : Phase → ℝ} (hf₀ : ∀ z, 0 ≤ f₀ z) {h : ℝ → Phase → ℝ} (hh : ∀ t z, 0 ≤ h t z) (t : ℝ) (z : Phase) :
    0 ≤ lag f₀ h t z :=
  add_nonneg (mul_nonneg (hf₀ z) (Real.exp_pos _).le)
    (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (gainF_nonneg hh _ _))

lemma lag_meas {f₀ : Phase → ℝ} (hf₀ : Measurable f₀) {h : ℝ → Phase → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (fun q : ℝ × Phase => lag f₀ h q.1 q.2) := by
  have hN : Measurable (fun k : (ℝ × Phase) × ℝ => nuF h k.2 (tr k.2 k.1.2)) := by
    have h1 := (nuF_path_meas hh).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst) :
      Measurable fun k : (ℝ × Phase) × ℝ => (k.2, k.1.2))
    exact h1
  have hN2 : Measurable (fun k : ((ℝ × Phase) × ℝ) × ℝ => nuF h k.2 (tr k.2 k.1.1.2)) := by
    have h1 := (nuF_path_meas hh).comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)) :
      Measurable fun k : ((ℝ × Phase) × ℝ) × ℝ => (k.2, k.1.1.2))
    exact h1
  have hP : Measurable (fun k : (ℝ × Phase) × ℝ => gainF h k.2 (tr k.2 k.1.2)) := by
    have h1 := (gainF_path_meas hh).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst) :
      Measurable fun k : (ℝ × Phase) × ℝ => (k.2, k.1.2))
    exact h1
  have hE1 : Measurable (fun q : ℝ × Phase => ∫ r in Icc (0 : ℝ) q.1, nuF h r (tr r q.2)) :=
    measurable_setIntegral_Icc (α := ℝ × Phase) (a := fun _ => 0) (b := fun q => q.1)
      (F := fun k => nuF h k.2 (tr k.2 k.1.2)) measurable_const measurable_fst hN
  have hE2 : Measurable (fun k : (ℝ × Phase) × ℝ => ∫ r in Icc k.2 k.1.1, nuF h r (tr r k.1.2)) :=
    measurable_setIntegral_Icc (α := (ℝ × Phase) × ℝ) (a := fun k => k.2) (b := fun k => k.1.1)
      (F := fun k => nuF h k.2 (tr k.2 k.1.1.2)) measurable_snd (measurable_fst.comp measurable_fst) hN2
  have hI : Measurable (fun q : ℝ × Phase => ∫ s in Icc (0 : ℝ) q.1,
      Real.exp (-(∫ r in Icc s q.1, nuF h r (tr r q.2))) * gainF h s (tr s q.2)) :=
    measurable_setIntegral_Icc (α := ℝ × Phase) (a := fun _ => 0) (b := fun q => q.1)
      (F := fun k => Real.exp (-(∫ r in Icc k.2 k.1.1, nuF h r (tr r k.1.2))) * gainF h k.2 (tr k.2 k.1.2))
      measurable_const measurable_fst (hE2.neg.exp.mul hP)
  unfold lag
  exact ((hf₀.comp measurable_snd).mul hE1.neg.exp).add hI

lemma eul_meas {f₀ : Phase → ℝ} (hf₀ : Measurable f₀) {h : ℝ → Phase → ℝ} (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (eul f₀ h)) := by
  have h1 : Measurable (fun q : ℝ × Phase => (q.1, tr (-q.1) q.2)) :=
    measurable_fst.prodMk (tr_meas2.comp (measurable_fst.neg.prodMk measurable_snd))
  have h2 := (lag_meas hf₀ hh).comp h1
  exact h2

lemma lag_of_nonpos {f₀ : Phase → ℝ} {h : ℝ → Phase → ℝ} {t : ℝ} (ht : t ≤ 0) (z : Phase) : lag f₀ h t z = f₀ z := by
  have h0 : (volume : Measure ℝ).restrict (Icc (0 : ℝ) t) = 0 := by
    rw [Measure.restrict_eq_zero, Real.volume_Icc]
    exact ENNReal.ofReal_eq_zero.mpr (by linarith)
  unfold lag
  rw [h0]
  simp

lemma lag_congr {f₀ : Phase → ℝ} {h h' : ℝ → Phase → ℝ} {t : ℝ} (hh : ∀ s ≤ t, h s = h' s) (z : Phase) :
    lag f₀ h t z = lag f₀ h' t z := by
  have hN : ∀ s ≤ t, ∀ y, nuF h s y = nuF h' s y := fun s hs y => by unfold nuF; rw [hh s hs]
  have hP : ∀ s ≤ t, ∀ y, gainF h s y = gainF h' s y := fun s hs y => by unfold gainF; rw [hh s hs]
  have h1 : ∀ s, (∫ r in Icc s t, nuF h r (tr r z)) = ∫ r in Icc s t, nuF h' r (tr r z) := fun s =>
    setIntegral_congr_fun measurableSet_Icc fun r hr => hN r hr.2 _
  unfold lag
  rw [h1 0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  simp only [h1 s, hP s hs.2]

section duhamel

variable {p B τ η C c : ℝ} {h : ℝ → Phase → ℝ} {z : Phase} {f₀ : Phase → ℝ}

/-- The equation along a path. -/
lemma lag_eq (hc : Consts p η C c) (hB : 0 ≤ B) (hhm : Measurable (Function.uncurry h)) (hhn : ∀ t z, 0 ≤ h t z)
    (hz : PathOK p B τ C c η h z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    IntervalIntegrable (fun s => nuF h s (tr s z) * lag f₀ h s z) volume 0 t ∧
      lag f₀ h t z = f₀ z + ∫ s in (0 : ℝ)..t, (gainF h s (tr s z) - nuF h s (tr s z) * lag f₀ h s z) :=
  ac_of_duhamel_eq (g := fun s => lag f₀ h s z) (P := fun s => gainF h s (tr s z)) (N := fun s => nuF h s (tr s z))
    ht.1 (fun s _ => nuF_nonneg hhn _ _) (hz.nu_ii hhm hhn ht) (hz.gain_ii hc hB hhm hhn ht) fun _ _ => rfl

/-- The bound of the norm. -/
lemma lag_le (hc : Consts p η C c) (hB : 0 ≤ B) (hhm : Measurable (Function.uncurry h)) (hhn : ∀ t z, 0 ≤ h t z)
    (hz : PathOK p B τ C c η h z) (hf₀ : ang z.2 ^ p * f₀ z ≤ (1 - η) * B) (hτ : C * B ^ 2 * τ ≤ η * B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : ang z.2 ^ p * lag f₀ h t z ≤ B := by
  let E := ang z.2 ^ p
  let N : ℝ → ℝ := fun s => nuF h s (tr s z)
  let G : ℝ → ℝ := fun s => gainF h s (tr s z)
  have hη1 : 0 ≤ 1 - η := by linarith [hc.η_lt]
  have hC0 : 0 ≤ C := by linarith [hc.one_le_C]
  have hNi : IntervalIntegrable N volume 0 t := hz.nu_ii hhm hhn ht
  have hGi : IntervalIntegrable G volume 0 t := hz.gain_ii hc hB hhm hhn ht
  have hNl := (lag_eq (f₀ := f₀) hc hB hhm hhn hz ht).1
  have h0 : lag f₀ h 0 z = f₀ z := lag_of_nonpos le_rfl z
  have hNy : IntervalIntegrable (fun s => N s * (E * lag f₀ h s z)) volume 0 t := by
    refine (hNl.const_mul E).congr fun s _ => ?_
    simp only [N]; ring
  have hy : ∀ s ∈ Icc (0 : ℝ) t, E * lag f₀ h s z = E * lag f₀ h 0 z +
      ∫ r in (0 : ℝ)..s, (E * G r - N r * (E * lag f₀ h r z)) := by
    intro s hs
    have h1 := (lag_eq (f₀ := f₀) hc hB hhm hhn hz (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Icc (0 : ℝ) τ)).2
    rw [h1, h0, mul_add, ← intervalIntegral.integral_const_mul]
    congr 2
    ext r
    simp only [G, N]; ring
  have hbd : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) t)), E * G s ≤ ((1 - η) * B) * N s + C * B ^ 2 :=
    hz.gain_le.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
  have h1 := duhamel_ineq_ac (y := fun s => E * lag f₀ h s z) (P := fun s => E * G s) (N := N) (h := fun _ => C * B ^ 2)
    (A := (1 - η) * B) ht.1 (mul_nonneg hη1 hB) (fun s _ => nuF_nonneg hhn _ _) (fun _ _ => by positivity) hNi
    (hGi.const_mul E) hNy intervalIntegrable_const hy hbd
  simp only [h0, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  have hx1 := (Real.exp_pos (-∫ s in (0 : ℝ)..t, N s)).le
  have h2 : E * f₀ z * Real.exp (-∫ s in (0 : ℝ)..t, N s) ≤ (1 - η) * B * Real.exp (-∫ s in (0 : ℝ)..t, N s) :=
    mul_le_mul_of_nonneg_right hf₀ hx1
  have h3 : t * (C * B ^ 2) ≤ C * B ^ 2 * τ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  change E * lag f₀ h t z ≤ B
  nlinarith

/-- The solution is Lipschitz in time along a path. -/
lemma lag_lip (hc : Consts p η C c) (hB : 0 ≤ B) (hhm : Measurable (Function.uncurry h)) (hhn : ∀ t z, 0 ≤ h t z)
    (hz : PathOK p B τ C c η h z) (hf₀n : ∀ z, 0 ≤ f₀ z)
    (hf₀ : ang z.2 ^ p * f₀ z ≤ (1 - η) * B) (hτ : C * B ^ 2 * τ ≤ η * B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    |lag f₀ h t z - lag f₀ h s z| ≤ (t - s) * ((2 * c + C) * B ^ 2 * ang z.2 ^ (1 - p)) := by
  have ht' : t ∈ Icc (0 : ℝ) τ := ⟨hs.trans hst, ht⟩
  have hs' : s ∈ Icc (0 : ℝ) τ := ⟨hs, hst.trans ht⟩
  obtain ⟨h1, h2⟩ := lag_eq (f₀ := f₀) hc hB hhm hhn hz ht'
  obtain ⟨h3, h4⟩ := lag_eq (f₀ := f₀) hc hB hhm hhn hz hs'
  have hi1 := (hz.gain_ii hc hB hhm hhn ht').sub h1
  have hi2 := (hz.gain_ii hc hB hhm hhn hs').sub h3
  have hE : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos _) p
  have ha := ang_pos z.2
  have hc0 : 0 ≤ c := by linarith [hc.one_le_c]
  have he : ang z.2 ^ (1 - p) = ang z.2 / ang z.2 ^ p := by
    rw [Real.rpow_sub ha, Real.rpow_one]
  have hdiff : lag f₀ h t z - lag f₀ h s z =
      ∫ r in s..t, (gainF h r (tr r z) - nuF h r (tr r z) * lag f₀ h r z) := by
    rw [h2, h4, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hi1 hi2]
  have hae : ∀ᵐ r ∂volume, r ∈ uIoc s t →
      ‖gainF h r (tr r z) - nuF h r (tr r z) * lag f₀ h r z‖ ≤ (2 * c + C) * B ^ 2 * ang z.2 ^ (1 - p) := by
    have h5 := (ae_restrict_iff' measurableSet_Icc).mp (hz.gain_abs hc hB)
    have h6 := (ae_restrict_iff' measurableSet_Icc).mp hz.nu_le
    filter_upwards [h5, h6] with r hr5 hr6 hr
    rw [uIoc_of_le hst] at hr
    have hr' : r ∈ Icc (0 : ℝ) τ := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
    have hG := hr5 hr'
    have hN := hr6 hr'
    have hL := lag_le (f₀ := f₀) hc hB hhm hhn hz hf₀ hτ hr'
    have hL0 := lag_nonneg hf₀n hhn r z
    have hG0 := gainF_nonneg hhn r (tr r z)
    have hN0 := nuF_nonneg hhn r (tr r z)
    rw [Real.norm_eq_abs, he, ← mul_div_assoc, le_div_iff₀ hE]
    have h7 : nuF h r (tr r z) * (ang z.2 ^ p * lag f₀ h r z) ≤ (c * B * ang z.2) * B :=
      mul_le_mul hN hL (mul_nonneg hE.le hL0) (by positivity)
    have h8 : |gainF h r (tr r z) - nuF h r (tr r z) * lag f₀ h r z| ≤
        gainF h r (tr r z) + nuF h r (tr r z) * lag f₀ h r z := by
      have := mul_nonneg hN0 hL0
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ (gainF h r (tr r z) + nuF h r (tr r z) * lag f₀ h r z) * ang z.2 ^ p :=
          mul_le_mul_of_nonneg_right h8 hE.le
      _ = ang z.2 ^ p * gainF h r (tr r z) + nuF h r (tr r z) * (ang z.2 ^ p * lag f₀ h r z) := by ring
      _ ≤ (c + C) * B ^ 2 * ang z.2 + (c * B * ang z.2) * B := add_le_add hG h7
      _ = _ := by ring
  have h9 := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rw [hdiff, ← Real.norm_eq_abs]
  refine h9.trans (le_of_eq ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]; ring

end duhamel

end GasFollowsEuler.LocalAux

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Strip

public import GasFollowsEuler.Steps.Flux

public import GasFollowsEuler.Steps.StripAuxC

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open StripTools

/-! ### The gas with bounded velocities -/

/-- `k` for `|v| ≤ R`, and zero for larger velocities. -/
private noncomputable def cut (R : ℝ) (k : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ := if ‖z.2‖ ≤ R then k r z else 0

private theorem cut_measurable (R : ℝ) {k : ℝ → Phase → ℝ} (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (cut R k)) :=
  Measurable.ite (measurableSet_le (by fun_prop : Measurable fun q : ℝ × Phase => ‖q.2.2‖) measurable_const) hk
    measurable_const

/-- The source `Q(f, f)`. -/
private noncomputable def src (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ := Q (fun u => f r (z.1, u)) z.2

private theorem cut_mild {p t₀ T R : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => cut R (src f) s (z.1 + (s - t₀) * z.2 0, z.2)) volume t₀ t ∧
      cut R f t (z.1 + (t - t₀) * z.2 0, z.2) =
        cut R f t₀ z + ∫ s in t₀..t, cut R (src f) s (z.1 + (s - t₀) * z.2 0, z.2) := by
  filter_upwards [hsol.mild] with z hz t ht
  by_cases h : ‖z.2‖ ≤ R
  · simp only [cut, h, ite_true]
    refine ⟨(hz t ht).1, ?_⟩
    rw [(hz t ht).2, inv_one, one_mul]; rfl
  · simp only [cut, h, ite_false, intervalIntegral.integral_zero, add_zero]
    exact ⟨intervalIntegrable_const, trivial⟩

/-- The mean speed of the gas with bounded velocities relative to the path. -/
private theorem mean_lower {ℓ C R κ : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hκ : κ ∈ Ioo (0 : ℝ) 1) {k : Phase → ℝ}
    (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z) (x b : ℝ)
    (h₁ : ENNReal.ofReal C⁻¹ ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (k z))
    (h₂ : (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ}, ENNReal.ofReal (k z)) ≤
      ENNReal.ofReal (C⁻¹ / 2)) :
    ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) ≤
      ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * if ‖z.2‖ ≤ R then k z else 0) := by
  have hκ0 := hκ.1
  have hCi : 0 < C⁻¹ := by positivity
  set bad : Set Vec3 := {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ} with hbad
  set good : Set Vec3 := {v : Vec3 | ‖v‖ ≤ R ∧ κ ≤ |v 0 - b|} with hgood
  have hgm : MeasurableSet good :=
    (measurableSet_le (by fun_prop : Measurable fun v : Vec3 => ‖v‖) measurable_const).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun v : Vec3 => |v 0 - b|))
  have hun : Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3) ⊆ Icc x (x + 2 * ℓ) ×ˢ good ∪ Icc x (x + 2 * ℓ) ×ˢ bad := by
    rintro ⟨y, v⟩ ⟨hy, -⟩
    by_cases h : v ∈ bad
    · exact Or.inr ⟨hy, h⟩
    · refine Or.inl ⟨hy, ?_⟩
      simp only [hbad, mem_ofPred_eq, not_or, not_lt] at h
      exact h
  have h3 : ENNReal.ofReal (C⁻¹ / 2) ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z) := by
    have h4 : ENNReal.ofReal (C⁻¹ / 2) + ENNReal.ofReal (C⁻¹ / 2) ≤
        (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z)) + ENNReal.ofReal (C⁻¹ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact (h₁.trans (lintegral_mono_set hun)).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl h₂))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h4
  have hsp : ∀ v ∈ good, κ * (1 + |b|) / (1 + 2 * R) ≤ |v 0 - b| := by
    rintro v ⟨hv1, hv2⟩
    have hv0 : |v 0| ≤ R := le_trans (by simpa using PiLp.norm_apply_le v 0) hv1
    rw [div_le_iff₀ (by linarith)]
    by_cases hb : |b| ≤ 2 * R
    · exact mul_le_mul hv2 (by linarith) (by positivity) (abs_nonneg _)
    · push Not at hb
      have h5 : |b| / 2 ≤ |v 0 - b| := by
        have h6 : |b| ≤ |v 0 - b| + |v 0| := by
          have h7 := abs_sub_abs_le_abs_sub b (v 0)
          rw [abs_sub_comm] at h7; linarith
        linarith
      have h8 : κ * (1 + |b|) ≤ 1 * (1 + |b|) := mul_le_mul_of_nonneg_right hκ.2.le (by positivity)
      have h9 : |b| / 2 * (1 + 2 * R) ≤ |v 0 - b| * (1 + 2 * R) := mul_le_mul_of_nonneg_right h5 (by linarith)
      nlinarith [abs_nonneg b]
  calc ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) =
        ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R)) * ENNReal.ofReal (C⁻¹ / 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R)) * ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z) := by
        gcongr
    _ = ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * k z) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (|z.2 0 - b| * if ‖z.2‖ ≤ R then k z else 0) := by
        refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_Icc.prod hgm)).mono fun z hz => ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ite_eq_left hz.2.1]
        exact mul_le_mul_of_nonneg_right (hsp z.2 hz.2) (hk0 z)
    _ ≤ _ := lintegral_mono_set (prod_mono le_rfl (subset_univ _))

private theorem cut_abs_le (R : ℝ) (f : ℝ → Phase → ℝ) (r x : ℝ) (v : Vec3) :
    |cut R (src f) r (x, v)| ≤ |Q (fun u => f r (x, u)) v| := by
  unfold cut
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

private theorem src_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (src f)) := meas_Q hf

private theorem slice_abs_measurable {k : ℝ → Phase → ℝ} (hk : Measurable (Function.uncurry k)) (r : ℝ) :
    Measurable fun z : Phase => ENNReal.ofReal |k r z| := by
  have h1 : Measurable (k r) := hk.comp measurable_prodMk_left
  fun_prop

private theorem cut_src_measurable (R : ℝ) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (r : ℝ) :
    Measurable fun z : Phase => ENNReal.ofReal |cut R (src f) r z| :=
  slice_abs_measurable (k := cut R (src f)) (cut_measurable R (src_measurable hf)) r

private theorem lintegral_strip_prod (I : Set ℝ) {h : Phase → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z in I ×ˢ (univ : Set Vec3), h z = ∫⁻ x in I, ∫⁻ v : Vec3, h (x, v) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hh.aemeasurable]

private theorem src_slice {p t₀ T W R : ℝ} (hp : 6 < p) (hW0 : 0 ≤ W) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {r : ℝ} (hr : r ∈ Icc t₀ T) (hW : phaseNorm p (f r) ≤ ENNReal.ofReal W)
    (I : Set ℝ) :
    ∫⁻ z in I ×ˢ (univ : Set Vec3), ENNReal.ofReal |cut R (src f) r z| ≤ ∫⁻ x in I, imb (fun v => f r (x, v)) := by
  rw [lintegral_strip_prod I (cut_src_measurable R hsol.meas r)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_slice hW)] with x hx
  have hfx : Measurable fun v : Vec3 => f r (x, v) :=
    hsol.meas.comp (by fun_prop : Measurable fun v : Vec3 => ((r, (x, v)) : ℝ × Phase))
  have h1 := abs_Q_le hp hfx (fun v => hsol.nonneg r hr _) hW0 hx
  exact lintegral_mono_ae (h1.mono fun v hv => (ENNReal.ofReal_le_ofReal (cut_abs_le R f r x v)).trans hv)

/-- The source in the strip is at most the imbalance of the collisions. -/
private theorem src_strip {p t₀ T ℓ R : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {s t : ℝ} (hs : t₀ ≤ s) (htT : t ≤ T) (a b : ℝ) :
    ∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal |cut R (src f) r z| ≤ stripImbalance ℓ t₀ f s t a b := by
  obtain ⟨W, hW⟩ := hsol.bounded T ⟨hT, le_rfl⟩
  have h1 : stripImbalance ℓ t₀ f s t a b = ∫⁻ r in Icc s t,
      ∫⁻ x in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ), imb (fun v => f r (x, v)) := rfl
  rw [h1]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
  have hr' : r ∈ Icc t₀ T := ⟨hs.trans hr.1, hr.2.trans htT⟩
  exact src_slice hp (le_max_right W 0) hsol hr' ((hW r hr').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _

/-! ### The collision frequency along the free paths -/

/-- `∫ ⟨w⟩ f dw` at `(t, x)`. -/
private noncomputable def angMass (f : ℝ → Phase → ℝ) (r x : ℝ) : ℝ≥0∞ := ∫⁻ w : Vec3, ENNReal.ofReal (ang w * f r (x, w))

private theorem angMass_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => angMass f q.1 q.2 := by
  have hang : Measurable ang := measurable_ang
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
    hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => ((q.1.1, (q.1.2, q.2)) : ℝ × Phase))
  have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => ENNReal.ofReal (ang q.2 * f q.1.1 (q.1.2, q.2)) := by fun_prop
  exact h2.lintegral_prod_right' (ν := (volume : Measure Vec3))

/-- Along almost every free path the density of the gas is bounded for almost every time. -/
private theorem angMass_path {p t₀ T : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂(volume.restrict (Icc t₀ T)),
      angMass f r (z.1 + (r - t₀) * z.2 0) ≤ ENNReal.ofReal N := by
  obtain ⟨W, hW⟩ := hsol.bounded T ⟨hT, le_rfl⟩
  set I : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1))) with hI
  have hIf : I ≠ ⊤ := (lintegral_ang_rpow_neg_lt_top (by linarith)).ne
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  refine ⟨max W 0 * I.toReal, mul_nonneg hW0 ENNReal.toReal_nonneg, ?_⟩
  have hN : ENNReal.ofReal (max W 0 * I.toReal) = ENNReal.ofReal (max W 0) * I := by
    rw [ENNReal.ofReal_mul hW0, ENNReal.ofReal_toReal hIf]
  rw [hN]
  have h1 : ∀ᵐ r ∂(volume.restrict (Icc t₀ T)), ∀ᵐ z : Phase ∂volume,
      angMass f r (z.1 + (r - t₀) * z.2 0) ≤ ENNReal.ofReal (max W 0) * I := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_
    have h2 : ∀ᵐ x : ℝ ∂volume, angMass f r x ≤ ENNReal.ofReal (max W 0) * I := by
      filter_upwards [ae_slice (W := max W 0) ((hW r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))] with x hx
      exact ang_decay (fun v => hsol.nonneg r hr _) hW0 hx
    have h3 : ∀ᵐ z : Phase ∂volume, angMass f r z.1 ≤ ENNReal.ofReal (max W 0) * I :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))).ae h2
    exact (FluxTools.shift_mp (r - t₀)).quasiMeasurePreserving.ae h3
  refine (Measure.ae_ae_comm ?_).mp h1
  have h4 : Measurable fun q : ℝ × Phase => angMass f q.1 (q.2.1 + (q.1 - t₀) * q.2.2 0) :=
    (angMass_measurable hsol.meas).comp (by fun_prop :
      Measurable fun q : ℝ × Phase => (q.1, q.2.1 + (q.1 - t₀) * q.2.2 0))
  exact measurableSet_le h4 measurable_const

/-- The integral of the collision frequency is the one in the extended sense. -/
private theorem nu_integral {t₀ T N : ℝ} {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z) {z : Phase}
    (hz : ∀ᵐ r ∂(volume.restrict (Icc t₀ T)), angMass f r (z.1 + (r - t₀) * z.2 0) ≤ ENNReal.ofReal N)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    0 ≤ ∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 ∧
    ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) =
      ENNReal.ofReal (∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2) := by
  set ν : ℝ → ℝ := fun q => nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 with hν
  have hm0 : Measurable fun q : ℝ × Vec3 => ‖z.2 - q.2‖ * f q.1 (z.1 + (q.1 - t₀) * z.2 0, q.2) :=
    (by fun_prop : Measurable fun q : ℝ × Vec3 => ‖z.2 - q.2‖).mul (hf.comp (by fun_prop :
      Measurable fun q : ℝ × Vec3 => ((q.1, (z.1 + (q.1 - t₀) * z.2 0, q.2)) : ℝ × Phase)))
  have hνm : Measurable ν := hm0.stronglyMeasurable.integral_prod_right'.measurable
  have hsub : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs htT
  have hB : 0 ≤ 2 * ang z.2 := by have := ang_pos z.2; positivity
  have hae : ∀ᵐ r ∂(volume.restrict (Icc s t)), 0 ≤ ν r ∧ ν r ≤ 2 * ang z.2 * max N 0 ∧
      ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) = ENNReal.ofReal (ν r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_mono (Measure.restrict_mono hsub le_rfl) hz] with r hr hrz
    have hr0 := hf0 r (hsub hr)
    have hms : Measurable fun w : Vec3 => ‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w) :=
      (by fun_prop : Measurable fun w : Vec3 => ‖z.2 - w‖).mul (hf.comp (by fun_prop :
        Measurable fun w : Vec3 => ((r, (z.1 + (r - t₀) * z.2 0, w)) : ℝ × Phase)))
    have h0 : ∀ w : Vec3, 0 ≤ ‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w) := fun w => mul_nonneg (norm_nonneg _) (hr0 _)
    have h1 : ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) ≤
        ENNReal.ofReal (2 * ang z.2 * max N 0) := by
      calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (2 * ang z.2) * ENNReal.ofReal (ang w * f r (z.1 + (r - t₀) * z.2 0, w)) := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_mul hB]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul z.2 w) (hr0 _)
        _ = ENNReal.ofReal (2 * ang z.2) * angMass f r (z.1 + (r - t₀) * z.2 0) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 * ang z.2) * ENNReal.ofReal (max N 0) := by
            gcongr
            exact hrz.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        _ = _ := (ENNReal.ofReal_mul hB).symm
    have h2 : ν r = (∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w))).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hms.aestronglyMeasurable
    refine ⟨h2 ▸ ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [h2]; exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB (le_max_right _ _)) h1
    · rw [h2, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)]
  have hint : Integrable ν (volume.restrict (Icc s t)) := by
    have hc : Integrable (fun _ : ℝ => 2 * ang z.2 * max N 0) (volume.restrict (Icc s t)) :=
      integrableOn_const (measure_Icc_lt_top.ne)
    refine hc.mono' hνm.aestronglyMeasurable (hae.mono fun r hr => ?_)
    rw [Real.norm_of_nonneg hr.1]; exact hr.2.1
  have heq : ∫ q in s..t, ν q = ∫ q in Icc s t, ν q := by
    rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  rw [heq]
  refine ⟨integral_nonneg_of_ae (hae.mono fun r hr => hr.1), ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun r hr => hr.1)]
  exact lintegral_congr_ae (hae.mono fun r hr => hr.2.2)

/-- The relative speed is at least a part of its first component. -/
private theorem speed_lower {R c₁ : ℝ} (hR : 1 ≤ R) (hc : 0 < c₁) (v : Vec3) :
    ∃ k : ℝ, 0 < k ∧ (∀ w : Vec3, ‖w‖ ≤ R → k * |w 0 - v 0| ≤ ‖v - w‖) ∧
      c₁ / (8 * (1 + 2 * R)) * ang v ≤ k * (c₁ / 2 * (1 + |v 0|)) := by
  have hang : ang v ≤ 1 + ‖v‖ := by
    have h1 := ang_sq v
    have h2 := ang_pos v
    have h3 := norm_nonneg v
    nlinarith
  have hcomp : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := by
    intro w
    rw [norm_sub_rev, ← PiLp.sub_apply]
    simpa using PiLp.norm_apply_le (w - v) 0
  have hR' : 0 < 1 + 2 * R := by linarith
  by_cases hv : ‖v‖ ≤ 2 * R
  · refine ⟨1, one_pos, fun w _ => by rw [one_mul]; exact hcomp w, ?_⟩
    have h1 : c₁ / (8 * (1 + 2 * R)) * ang v ≤ c₁ / (8 * (1 + 2 * R)) * (1 + 2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : c₁ / (8 * (1 + 2 * R)) * (1 + 2 * R) = c₁ / 8 := by field_simp
    have h3 := mul_nonneg hc.le (abs_nonneg (v 0))
    rw [h2] at h1
    linarith
  · push Not at hv
    have hv0 : 0 < ‖v‖ := by linarith
    have hd : 0 < |v 0| + R := by have := abs_nonneg (v 0); linarith
    refine ⟨‖v‖ / (2 * (|v 0| + R)), by positivity, fun w hw => ?_, ?_⟩
    · have h1 : |w 0 - v 0| ≤ |v 0| + R := by
        have h2 : |w 0| ≤ R := le_trans (by simpa using PiLp.norm_apply_le w 0) hw
        have h3 := abs_sub (w 0) (v 0)
        linarith
      have h4 : ‖v‖ / (2 * (|v 0| + R)) * |w 0 - v 0| ≤ ‖v‖ / (2 * (|v 0| + R)) * (|v 0| + R) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h5 : ‖v‖ / (2 * (|v 0| + R)) * (|v 0| + R) = ‖v‖ / 2 := by field_simp
      have h6 := norm_sub_norm_le v w
      linarith
    · have h1 : c₁ / (8 * (1 + 2 * R)) * ang v ≤ c₁ / (8 * (1 + 2 * R)) * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans ?_
      have h2 : c₁ / (8 * (1 + 2 * R)) * (2 * ‖v‖) = c₁ * ‖v‖ / 4 * (1 / (1 + 2 * R)) := by field_simp; norm_num
      have h3 : ‖v‖ / (2 * (|v 0| + R)) * (c₁ / 2 * (1 + |v 0|)) = c₁ * ‖v‖ / 4 * ((1 + |v 0|) / (|v 0| + R)) := by
        field_simp; norm_num
      rw [h2, h3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hR' hd]
      have h4 := mul_nonneg (abs_nonneg (v 0)) (by linarith : 0 ≤ R)
      nlinarith

/-- The choice of the constants. -/
private theorem choice {c₁ C Cs H₁ κ Δ : ℝ} (hc : 0 < c₁) (hC : 1 ≤ C) (hCs : 1 ≤ Cs) (hH : 1 ≤ H₁)
    (hκ0 : 0 < κ) (hκ : κ ≤ c₁ ^ 2 / (16 * Cs ^ 2) / 4) (hΔ : 1 + 4 * H₁ / (c₁ ^ 2 / (16 * Cs ^ 2)) + 8 * C / c₁ ≤ Δ) :
    2 * C + Cs * Real.sqrt ((1 + Δ) * (H₁ + κ * Δ)) ≤ c₁ / 2 * Δ := by
  set μ := c₁ ^ 2 / (16 * Cs ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  have h1 : 0 < 4 * H₁ / μ := by positivity
  have h2 : 0 < 8 * C / c₁ := by positivity
  have hΔ1 : 1 ≤ Δ := by linarith
  have h3 : H₁ ≤ μ / 4 * Δ := by
    have h4 : 4 * H₁ / μ ≤ Δ := by linarith
    rw [div_le_iff₀ hμ0] at h4; linarith
  have h5 : 2 * C ≤ c₁ / 4 * Δ := by
    have h6 : 8 * C / c₁ ≤ Δ := by linarith
    rw [div_le_iff₀ hc] at h6; linarith
  have h7 : κ * Δ ≤ μ / 4 * Δ := mul_le_mul_of_nonneg_right hκ (by linarith)
  have h8 : (1 + Δ) * (H₁ + κ * Δ) ≤ (c₁ * Δ / (4 * Cs)) ^ 2 := by
    have h9 : (c₁ * Δ / (4 * Cs)) ^ 2 = (2 * Δ) * (μ / 2 * Δ) := by rw [hμ]; field_simp; norm_num
    rw [h9]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h10 : Real.sqrt ((1 + Δ) * (H₁ + κ * Δ)) ≤ c₁ * Δ / (4 * Cs) :=
    (Real.sqrt_le_sqrt h8).trans (Real.sqrt_sq (by positivity)).le
  have h11 : Cs * Real.sqrt ((1 + Δ) * (H₁ + κ * Δ)) ≤ Cs * (c₁ * Δ / (4 * Cs)) :=
    mul_le_mul_of_nonneg_left h10 (by linarith)
  have h12 : Cs * (c₁ * Δ / (4 * Cs)) = c₁ / 4 * Δ := by field_simp
  linarith

/-- **Proposition 4.3, (i):** the loss along the free paths. -/
theorem loss_along_paths {p m B H₁ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hH : 1 ≤ H₁) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ c₃ ∈ Ioo (0 : ℝ) 1, ∃ T₁ ≥ (1 : ℝ),
      ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp m B H₁ κ t₀ T f S →
          ∀ᵐ z : Phase ∂volume, ∀ s t, t₀ ≤ s → s + T₁ ≤ t → t ≤ T →
            c₃ * ang z.2 * (t - s) ≤ ∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 := by
  obtain ⟨ℓ, hℓ, C, hC, hgas⟩ := gas_in_interval hm hB hH
  have hCi : 0 < C⁻¹ := by positivity
  obtain ⟨R, hR, κs, hκs, hsmall⟩ := small_masses hm hB hH hℓ (C⁻¹ / 2) (by positivity)
  obtain ⟨Cs, hCs, hstrip⟩ := strip_bounds hp hm hB hH hℓ
  have hκs0 := hκs.1
  have hℓ0 : 0 < ℓ := by linarith
  have hC0 : 0 < C := by linarith
  have hR' : 0 < 1 + 2 * R := by linarith
  set c₁ := κs / (4 * ℓ * C * (1 + 2 * R)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ < 1 := by
    rw [hc₁, div_lt_one (by positivity)]
    have h1 : 1 ≤ ℓ * C := by nlinarith
    have h2 : 1 ≤ ℓ * C * (1 + 2 * R) := by nlinarith
    linarith [hκs.2]
  set μ := c₁ ^ 2 / (16 * Cs ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  set κ := min (1 / 2) (μ / 4) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨κ, ⟨hκ0, hκ1⟩, c₁ / (8 * (1 + 2 * R)), ⟨by positivity, ?_⟩, 1 + 4 * H₁ / μ + 8 * C / c₁, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · have h1 : 0 ≤ 4 * H₁ / μ := by positivity
    have h2 : 0 ≤ 8 * C / c₁ := by positivity
    linarith
  intro t₀ T f f₀ S hT hsol hent
  obtain ⟨N, -, hN⟩ := angMass_path hp hT hsol
  filter_upwards [hN] with z hz s t hs hst₁ htT
  have hT₁ : 0 < 1 + 4 * H₁ / μ + 8 * C / c₁ := by positivity
  have hst : s ≤ t := by linarith
  have hδ : 0 ≤ t - s := by linarith
  set b := z.2 0 with hb
  set a := z.1 with ha
  have hgr : ∀ r ∈ Icc t₀ T, _ := fun r hr => hgas (f r) (S r) (hsol.meas.comp measurable_prodMk_left) (hsol.nonneg r hr)
    (hent.meas.comp measurable_prodMk_left) (hent.box r hr) (hent.ent r hr)
  have hsr : ∀ r ∈ Icc t₀ T, _ := fun r hr => hsmall (f r) (S r) (hsol.meas.comp measurable_prodMk_left)
    (hsol.nonneg r hr) (hent.meas.comp measurable_prodMk_left) (hent.box r hr) (hent.ent r hr)
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  -- the flux through the path
  have hflux := (FluxTools.flux_every_path (L := 2 * ℓ) (by positivity) (cut_measurable R hsol.meas)
    (cut_measurable R (src_measurable hsol.meas)) (fun r hr y => by
      unfold cut; split_ifs
      · exact hsol.nonneg r hr y
      · exact le_rfl) (cut_mild hsol) b a s t hs hst htT).2
  set flux := ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * cut R f r (a + b * (r - t₀), w)) with hfl
  -- the mean flux
  have hmean : ENNReal.ofReal (c₁ * (1 + |b|) * (t - s)) ≤ ENNReal.ofReal (1 / (2 * ℓ)) *
      ∫⁻ r in Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (|y.2 0 - b| * cut R f r y) := by
    have h1 : ∫⁻ _ in Icc s t, ENNReal.ofReal (κs * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) ≤
        ∫⁻ r in Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (|y.2 0 - b| * cut R f r y) := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
      have hr' := hmem r hr
      exact mean_lower hC hR hκs (hsol.meas.comp measurable_prodMk_left) (hsol.nonneg r hr') _ b ((hgr r hr').2.1 _)
        ((hsr r hr').1 _ b)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hc₁]; field_simp; norm_num
  -- the errors
  have hmass : ∀ r ∈ Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (cut R f r y) ≤ ENNReal.ofReal C := by
    intro r hr
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans ((hgr r (hmem r hr)).1 _)
    have h1 := one_le_ang y.2
    have h2 := hsol.nonneg r (hmem r hr) y
    have h3 : 1 ≤ ang y.2 ^ 2 := one_le_pow₀ h1
    unfold cut
    split_ifs
    · nlinarith
    · positivity
  have hsrc : ∫⁻ r in Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal |cut R (src f) r y| ≤ ENNReal.ofReal (Cs * Real.sqrt ((1 + (t - s)) * (H₁ + κ * (t - s)))) := by
    refine (src_strip hp hT hsol hs htT a b).trans
      ((hstrip κ t₀ T f f₀ S hκ0 hκ1.le hT hsol hent s t a b hs hst htT).2.trans ?_)
    rw [ENNReal.ofReal_mul (by linarith), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_mul (by linarith)]
    gcongr
    exact hent.prod s t hs hst htT
  have hchoice := choice (Δ := t - s) hc₁0 hC hCs hH hκ0 (min_le_right _ _) (by rw [← hμ]; linarith)
  have hlow : ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) ≤ flux := by
    have h1 : ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) + ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) ≤
        flux + ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have h2 : c₁ / 2 * (1 + |b|) * (t - s) + c₁ / 2 * (1 + |b|) * (t - s) = c₁ * (1 + |b|) * (t - s) := by ring
      rw [h2]
      refine hmean.trans (hflux.trans (add_le_add le_rfl ?_))
      refine (add_le_add (add_le_add (hmass s ⟨le_rfl, hst⟩) (hmass t ⟨hst, le_rfl⟩)) hsrc).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ c₁ / 2 * |b| * (t - s) := by positivity
      nlinarith
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
  -- the collision frequency
  obtain ⟨k, hk0, hk1, hk2⟩ := speed_lower hR hc₁0 z.2
  obtain ⟨hnu0, hnu⟩ := nu_integral hsol.meas hsol.nonneg hz hs hst htT
  have hfin : ENNReal.ofReal k * flux ≤ ∫⁻ r in Icc s t, ∫⁻ w : Vec3,
      ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) := by
    rw [hfl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
    beta_reduce
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_mul hk0.le, mul_comm b (r - t₀)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hsol.nonneg r (hmem r hr) (z.1 + (r - t₀) * z.2 0, w)
    unfold cut
    split_ifs with h2
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk1 w h2) h1
    · rw [mul_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) h1
  rw [hnu] at hfin
  refine (ENNReal.ofReal_le_ofReal_iff hnu0).mp (le_trans ?_ hfin)
  calc ENNReal.ofReal (c₁ / (8 * (1 + 2 * R)) * ang z.2 * (t - s)) ≤
        ENNReal.ofReal (k * (c₁ / 2 * (1 + |b|) * (t - s))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk2 hδ
    _ = ENNReal.ofReal k * ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) := ENNReal.ofReal_mul hk0.le
    _ ≤ _ := by gcongr

end GasFollowsEuler

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixed

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.EntropyCutoff

public import GasFollowsEuler.Steps.TwoMixedIdentityAuxB

public import GasFollowsEuler.Steps.EntropyCrudeAuxN

public import GasFollowsEuler.Steps.EntropyCrudeAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# The entropy relative to the mixed reference (Lemma 8.2)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The weighted production `∫_s^t ∫ θ̄ 𝔇 dx dr`. -/
noncomputable def mixProd (M : MixRef) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (M.θ r (y r x)) * entProd (fun v => f r (x, v))

/-- An iterated integral over `(t, z)` as an integral over the product. -/
private theorem mi_iter {s t : ℝ} (hst : s ≤ t) {H : ℝ × Phase → ℝ}
    (hH : Integrable H ((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) {G : ℝ → Phase → ℝ}
    (h : ∀ r ∈ Ioc s t, ∀ z, G r z = H (r, z)) :
    ∫ r in s..t, ∫ z : Phase, G r z = ∫ q, H q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  rw [intervalIntegral.integral_of_le hst, integral_prod _ hH]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
    integral_congr_ae (Eventually.of_forall fun z => h r hr z)

/-- The integral over `(t, x)` of functions that agree almost everywhere. -/
private theorem mi_iter_line {s t : ℝ} (hst : s ≤ t) {B H : ℝ × ℝ → ℝ}
    (hH : Integrable H ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)))
    (h : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), B q = H q) :
    ∫ r in s..t, ∫ x : ℝ, B (r, x) = ∫ q, H q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  have hB : Integrable B ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
    hH.congr (by filter_upwards [h] with q hq using hq.symm)
  rw [intervalIntegral.integral_of_le hst, ← integral_prod _ hB]
  exact integral_congr_ae h

/-- The terms with `f log f` are integrable. -/
private theorem mi_L_int {p W t₀ T s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hs : t₀ ≤ s) (ht : t ≤ T)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (Function.uncurry f)) (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z)
    (hb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) {k : ℝ → ℝ → ℝ}
    (hk : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (r, y')) :
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (deriv (fun s' => k s' (y q.1 q.2.1)) q.1 * ecL 0 f q.1 q.2 +
        deriv (k q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL 0 f q.1 q.2)))
        ((volume.restrict (Ioc s t)).prod volume) ∧
      Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (k q.1 (y q.1 q.2.1) * ecL 0 f q.1 q.2))
        ((volume.restrict (Ioc s t)).prod volume) ∧
      ∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ z.1 * (k r (y r z.1) * ecL 0 f r z)) volume := by
  obtain ⟨CL, hCL, hCLb⟩ := ecL_bound hp hW hf0 hb
  obtain ⟨hc0, hct, hcy⟩ := ec_kappa_cont hk hy
  obtain ⟨D, hD, hDw⟩ := ec_weights (s := s) (t := t) hp hW hs ht hfm hb
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono_left (Icc_subset_Icc hs ht)
  obtain ⟨w1, w2, w3⟩ := hDw (ecL 0 f) CL (ecL_meas hfm 0) hCL (hCLb 0 le_rfl zero_le_one)
  have hLm : Measurable fun q : ℝ × Phase => ecL 0 f q.1 q.2 := ecL_meas hfm 0
  have hVm : Measurable fun q : ℝ × Phase => ecV f q.1 q.2 := ecV_meas hfm
  have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · have i1 := (ecW_prod hχ.continuous hχs (hct.mono hsub)).int hLm.aestronglyMeasurable w1
    have i2 := (ecW_prod hχ.continuous hχs (hcy.mono hsub)).int (h := fun q => ecV f q.1 q.2 * ecL 0 f q.1 q.2)
      (hVm.mul hLm).aestronglyMeasurable w2
    refine (i1.add i2).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]; ring
  · have i1 := (ecW_prod (hχ.continuous_deriv le_rfl) hχs.deriv (hc0.mono hsub)).int
      (h := fun q => q.2.2 0 * ecL 0 f q.1 q.2) (hv0.mul hLm).aestronglyMeasurable w3
    refine i1.congr (Eventually.of_forall fun q => ?_)
    dsimp only; ring
  · have i1 := (ecW_slice hχ.continuous hχs (ec_slice_cont hc0 hr)).int (h := ecL 0 f r) (C := CL)
      (ec_meas_slice (ecL_meas hfm 0) r).aestronglyMeasurable (by
        filter_upwards [hCLb 0 le_rfl zero_le_one r hr] with z hz
        exact hz.trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hCL))
    refine i1.congr (Eventually.of_forall fun z => ?_)
    dsimp only; ring

/-- A continuous coefficient with a cut-off is integrable over `(t, x)`. -/
private theorem mi_line_int {s t : ℝ} {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Icc s t ×ˢ univ)) :
    Integrable (fun q : ℝ × ℝ => χ q.2 * c q) ((volume.restrict (Ioc s t)).prod volume) := by
  obtain ⟨K, hK, hKb⟩ := ec_bdd hχs hc
  have h1 : Integrable (fun q : ℝ × ℝ => K * |χ q.2|) ((volume.restrict (Ioc s t)).prod volume) := by
    have h2 : Integrable (fun _ : ℝ => K) (volume.restrict (Ioc s t)) := integrable_const _
    exact h2.mul_prod (hχ.integrable_of_hasCompactSupport hχs).abs
  refine h1.mono' ((hχ.comp continuous_snd).aestronglyMeasurable.mul (ec_aesm_line hc)) ?_
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with q hq
  exact hKb q.1 (Ioc_subset_Icc_self hq) q.2

/-- The balance with a cut-off as a statement on real numbers, and the integrability of all terms. -/
theorem mi_cutoff_key {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hp : 6 < p) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T') :
    0 ≤ (∫ z : Phase, χ z.1 * M.entDens y f s z) - (∫ z : Phase, χ z.1 * M.entDens y f t z)
        + (∫ r in s..t, ∫ x : ℝ, χ x * mixRate M r x (y r x) (fun v => f r (x, v)))
        + (∫ r in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * M.entDens y f r z) ∧
    (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * M.θ r (y r x)) * entProd (fun v => f r (x, v))) ≤
      ENNReal.ofReal ((∫ z : Phase, χ z.1 * M.entDens y f s z) - (∫ z : Phase, χ z.1 * M.entDens y f t z)
        + (∫ r in s..t, ∫ x : ℝ, χ x * mixRate M r x (y r x) (fun v => f r (x, v)))
        + ∫ r in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * M.entDens y f r z) ∧
    Integrable (fun q : ℝ × ℝ => χ q.2 * mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    ∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * M.entDens y f r z) := by
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have hI : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'.2
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT0 hf
  have hθC := fun r (hr : r ∈ Icc 0 T') Y => hM.smooth_θ (hI hr) Y
  have hpC := fun r (hr : r ∈ Icc 0 T') Y => hM.smooth_p r (hI hr) Y
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc 0 T' ×ˢ univ := prod_mono_left hsubI
  have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T' := ⟨hs.trans hst, ht⟩
  have hIoc : ∀ r ∈ Ioc s t, r ∈ Icc 0 T' := fun r hr => hsubI (Ioc_subset_Icc_self hr)
  -- the inequality for `f log f`, and the exact balance of the other terms
  have hlog := ec_entropy_log hp hT0 hf hy hs hst ht hχ hχs hχ0 hθC (fun r hr Y => (hM.θ_pos (hI hr) Y).le)
  obtain ⟨l1, l2, l3⟩ := mi_L_int (s := s) (t := t) hp hW hs ht hf.meas hf.nonneg hb hy.cont hχ hχs hθC
  obtain ⟨t1, t2, t3, t4⟩ := mi_test hM hp hT' hf hy hs hst ht hχ hχs
  obtain ⟨p1, _, p3⟩ := ec_transport_line hp hT0 hf hy hs hst ht hχ hχs hpC 0
  obtain ⟨m1, m2, m3⟩ := mi_gas_int hM hT' hy.cont hs ht hχ hχs
  -- the entropy at a fixed time
  have hE : ∀ r ∈ Icc 0 T', (∫ z : Phase, χ z.1 * M.entDens y f r z) =
      (∫ z : Phase, χ z.1 * (M.θ r (y r z.1) * ecL 0 f r z)) +
      (∫ z : Phase, χ z.1 * (f r z * miK M r z.1 (y r z.1) z.2)) + ∫ x : ℝ, χ x * M.p r (y r x) := by
    intro r hr
    rw [← (m1 r hr).2, ec_int_add3 (l3 r hr) (t1 r hr) (m1 r hr).1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [mi_entDens hM (hI hr) y z (hf.nonneg r hr z)]; ring
  -- the flux term
  have hflux : (∫ r in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * M.entDens y f r z) =
      (∫ q, q.2.2 0 * deriv χ q.2.1 * (M.θ q.1 (y q.1 q.2.1) * ecL 0 f q.1 q.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, deriv χ q.2 * (M.p q.1 (y q.1 q.2) * M.u q.1 q.2) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    rw [← m3, ec_int_add3 l2 t3 m2]
    refine mi_iter hst ((l2.add t3).add m2) fun r hr z => ?_
    rw [mi_entDens hM (hI (hIoc r hr)) y z (hf.nonneg r (hIoc r hr) z)]
    simp only [Pi.add_apply]; ring
  -- the integration by parts for the pressure
  have cid : ContinuousOn (Function.uncurry fun _ x : ℝ => x) (Icc 0 T' ×ˢ univ) := continuous_snd.continuousOn
  obtain ⟨hu0, -, hux⟩ := ec_kappa_cont (fun r hr y' => hM.smooth_u r (hI hr) y') cid
  obtain ⟨hp0, -, hpy⟩ := ec_kappa_cont hpC hy.cont
  have n1 : Integrable (fun q : ℝ × ℝ => deriv χ q.2 * (M.p q.1 (y q.1 q.2) * M.u q.1 q.2))
      ((volume.restrict (Ioc s t)).prod volume) :=
    mi_line_int (hχ.continuous_deriv le_rfl) hχs.deriv ((hp0.mul hu0).mono hsub)
  have n2 : Integrable (fun q : ℝ × ℝ => χ q.2 * (M.ux q.1 q.2 * M.p q.1 (y q.1 q.2) +
      M.u q.1 q.2 * (M.dp q.1 (y q.1 q.2) * dens (fun v => f q.1 (q.2, v))))) ((volume.restrict (Ioc s t)).prod volume) := by
    have j1 : Integrable (fun q : ℝ × ℝ => χ q.2 * (M.ux q.1 q.2 * M.p q.1 (y q.1 q.2)))
        ((volume.restrict (Ioc s t)).prod volume) := mi_line_int hχ.continuous hχs ((ContinuousOn.mul hux hp0).mono hsub)
    have hc : ContinuousOn (fun q : ℝ × ℝ => M.u q.1 q.2 * M.dp q.1 (y q.1 q.2)) (Icc 0 T' ×ˢ univ) := ContinuousOn.mul hu0 hpy
    have j2 := (ec_assoc (ec_f_int (φ := fun _ => 1) (C := 1) hp hW hf.meas (fun r hr => hb r (hsubI hr)) hχ.continuous hχs
      (hc.mono hsub) measurable_const zero_le_one
      (Eventually.of_forall fun q => by rw [abs_one, one_mul]; exact (ec_pow_le3 q.2.2).1))).1
    refine (j1.add j2).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]
    rw [integral_const_mul]
    simp only [one_mul]
    change _ + _ * dens (fun v => f q.1 (q.2, v)) = _
    ring
  have hibp : ∫ q, deriv χ q.2 * (M.p q.1 (y q.1 q.2) * M.u q.1 q.2) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) =
      -∫ q, χ q.2 * (M.ux q.1 q.2 * M.p q.1 (y q.1 q.2) +
        M.u q.1 q.2 * (M.dp q.1 (y q.1 q.2) * dens (fun v => f q.1 (q.2, v)))) ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    rw [integral_prod _ n1, integral_prod _ n2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    exact mi_ibp hM hp hT' hf hy (hIoc r hr) hχ hχs
  -- the macroscopic part
  obtain ⟨c1, c2⟩ := ec_assoc t2
  obtain ⟨d1, d2⟩ := ec_assoc l1
  have hsl := (ec_ae_velAdm_prod hf.meas (fun r hr => hf.nonneg r (hsubI hr)) (fun r hr => hb r (hsubI hr))).mono
    fun q hq => mi_slice hM (hI (hIoc q.1 hq.1)) (y q.1 q.2) (χ q.2) hp hW hq.2
  have hrate : Integrable (fun q : ℝ × ℝ => χ q.2 * mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)))
      ((volume.restrict (Ioc s t)).prod volume) :=
    (((c1.add d1).add p1).add n2).congr (hsl.mono fun q hq => hq.symm)
  have hbal : (∫ r in s..t, ∫ x : ℝ, χ x * mixRate M r x (y r x) (fun v => f r (x, v))) =
      (∫ q, χ q.2.1 * (f q.1 q.2 *
        (miD M q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * deriv (miA M q.1) (y q.1 q.2.1)))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2.1 * (deriv (fun s' => M.θ s' (y q.1 q.2.1)) q.1 * ecL 0 f q.1 q.2 +
        deriv (M.θ q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL 0 f q.1 q.2))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2 * (deriv (fun s' => M.p s' (y q.1 q.2)) q.1 + deriv (M.p q.1) (y q.1 q.2) *
        (0 * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v))))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) +
      ∫ q, χ q.2 * (M.ux q.1 q.2 * M.p q.1 (y q.1 q.2) +
        M.u q.1 q.2 * (M.dp q.1 (y q.1 q.2) * dens (fun v => f q.1 (q.2, v))))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    have h5 := ((c1.add d1).add p1).add n2
    have h6 := integral_add ((c1.add d1).add p1) n2
    have h7 := integral_add (c1.add d1) p1
    have h8 := integral_add c1 d1
    simp only [Pi.add_apply] at h6 h7 h8
    rw [← c2, ← d2, ← h8, ← h7, ← h6]
    exact mi_iter_line (B := fun q => χ q.2 * mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))) hst h5 hsl
  -- the left side as an integral over the product
  have hleft : (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * M.θ r (y r x)) * entProd (fun v => f r (x, v))) =
      ∫⁻ q, ENNReal.ofReal (χ q.2 * M.θ q.1 (y q.1 q.2)) * entProd (fun v => f q.1 (q.2, v))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    have hθm := (ec_kappa_cont hθC hy.cont).1.mono hsub
    have hEm : Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v)) :=
      ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v))
        (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
    have hcm : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2 * M.θ q.1 (y q.1 q.2)))
        ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hχ.continuous.comp continuous_snd).aestronglyMeasurable.mul (ec_aesm_line hθm)).aemeasurable)
    have hprod : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2 * M.θ q.1 (y q.1 q.2)) *
        entProd (fun v => f q.1 (q.2, v))) ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
      hcm.mul hEm.aemeasurable
    rw [lintegral_prod _ hprod, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hreal := EntAux.en_entropy_log hp hT0 hf hy hs hst ht hχ hχs hχ0 hθC (fun r hr Y => (hM.θ_pos (hI hr) Y).le)
  have hEint : ∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * M.entDens y f r z) := by
    intro r hr
    refine (((l3 r hr).add (t1 r hr)).add (m1 r hr).1).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    rw [mi_entDens hM (hI hr) y z (hf.nonneg r hr z)]; ring
  simp only [mul_zero, integral_zero, add_zero] at p3
  refine ⟨?_, ?_, hrate, hEint⟩
  · rw [hE s hsT, hE t htT, hflux, hbal, hibp]
    linarith [t4, p3]
  · rw [hleft]
    refine hlog.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hE s hsT, hE t htT, hflux, hbal, hibp]
    linarith [t4, p3]

/-! ### The region where the right side is not zero -/

/-- Outside of the set `S` and where `∂_yθ̄ = 0` the right side of the identity is zero, for every gas. -/
theorem mixRate_zero {C C₀ ε T : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) {x y' : ℝ}
    (hS : ¬ MixNear C₀ ε x y') (hθ : M.dθ t y' = 0) (g : Vec3 → ℝ) : mixRate M t x y' g = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hM.not_near ht hS
  unfold mixRate mixFlux mixB
  rw [h1, h2, h3, h4, hθ]; ring

/-- The parameters of `M̂` are measurable functions of `x`. -/
theorem mix_stateMeas {C C₀ ε T : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) {Y : ℝ → ℝ}
    (hY : Measurable Y) : SFlow.StateMeas fun x => M.state t x (Y x) := by
  have h1 : Continuous (M.ρ t) := continuous_iff_continuousAt.mpr fun y =>
    (mix_sections ((mi_smooth_ρ hM ht y).differentiableAt one_ne_zero)).2.continuousAt
  have h2 : Continuous (M.u t) := continuous_iff_continuousAt.mpr fun y =>
    (mix_sections ((hM.smooth_u t ht y).differentiableAt one_ne_zero)).2.continuousAt
  have h3 : Continuous (M.θ t) := continuous_iff_continuousAt.mpr fun y =>
    (mix_sections ((hM.smooth_θ ht y).differentiableAt one_ne_zero)).2.continuousAt
  exact ⟨h1.measurable.comp hY, h2.measurable, h3.measurable.comp hY⟩

/-- `θ̄ ≥ (C e^C)⁻¹`, so the entropy without the weight is bounded by `𝓔`. -/
theorem relEnt_le_mixEnt {C C₀ ε T : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T)
    (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) : relEnt (f t) (M.gas y t) ≤ ENNReal.ofReal (C * Real.exp C) * M.ent y f t := by
  have hB : 0 < C * Real.exp C := mul_pos hM.C_pos (Real.exp_pos _)
  unfold relEnt MixRef.ent
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul hB.le]
  rcases le_total (relDensity (f t z) (M.gas y t z)) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hM.box ht 0 (y t z.1)).2.2.2.1
    have h2 : 1 ≤ C * Real.exp C * M.θ t (y t z.1) := by
      calc (1 : ℝ) = C * Real.exp C * (C * Real.exp C)⁻¹ := (mul_inv_cancel₀ hB.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hB.le
    unfold MixRef.entDens
    rw [← mul_assoc]
    exact le_mul_of_one_le_left h0 h2

/-- If the entropy is finite at the time zero, the region where the flow varies stays in a bounded interval of `x` for the gas. -/
theorem mi_far {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hp : 6 < p) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y) (hE : M.ent y f 0 < ⊤) :
    ∃ R₀ ≥ (1 : ℝ), ∀ r ∈ Icc 0 T', ∀ x, R₀ ≤ |x| → ¬ MixNear C₀ ε x (y r x) ∧ M.dθ r (y r x) = 0 := by
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have h0 : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.trans hT'.2⟩
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT0 hf
  have hC := hM.C_pos
  obtain ⟨B, hBd⟩ : ∃ B, B = C * Real.exp C := ⟨_, rfl⟩
  have hB : 1 ≤ B := by rw [hBd]; nlinarith [hM.one_le_C, Real.one_le_exp hC.le]
  have hB0 : 0 < B := by linarith
  have hm : 0 < B⁻¹ := inv_pos.mpr hB0
  obtain ⟨Cy, hCy, hY⟩ := SFlow.young_interval hm hB
  -- the entropy at the time zero
  obtain ⟨e, he, hent⟩ : ∃ e : ℝ, 0 < e ∧ relEnt (f 0) (M.gas y 0) ≤ ENNReal.ofReal e := by
    refine ⟨B * (M.ent y f 0).toReal + 1, by positivity, ?_⟩
    calc relEnt (f 0) (M.gas y 0) ≤ ENNReal.ofReal B * M.ent y f 0 := by rw [hBd]; exact relEnt_le_mixEnt hM h0T y f
      _ = ENNReal.ofReal (B * (M.ent y f 0).toReal) := by rw [ENNReal.ofReal_mul hB0.le, ENNReal.ofReal_toReal hE.ne]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hyc : Continuous (y 0) := ec_slice_cont hy.cont h0
  have hSm := mix_stateMeas hM h0T hyc.measurable
  have hbox : ∀ x, (M.state 0 x (y 0 x)).InBox B⁻¹ B := fun x => by rw [hBd]; exact hM.box h0T x _
  -- the mass in an interval
  set c₇ := Cy * e + Cy ^ 2 * e * B / 2 with hc₇
  have hmass : ∀ a b : ℝ, a ≤ b → B⁻¹ / 2 * (b - a) - c₇ ≤ y 0 b - y 0 a := by
    intro a b hab
    have h1 := SFlow.dens_diff_integral hm hB hY hp hW hSm hbox (ec_meas_slice hf.meas 0) (hf.nonneg 0 h0) (hb 0 h0) he hent hab
    have i1 : IntervalIntegrable (fun x => dens (fun v => f 0 (x, v))) volume a b :=
      SFlow.dens_intervalIntegrable hp hW (ec_meas_slice hf.meas 0) (hb 0 h0) _ _
    have i2 : IntervalIntegrable (fun x => (M.state 0 x (y 0 x)).ρ) volume a b := by
      have h2 : Continuous (M.ρ 0) := continuous_iff_continuousAt.mpr fun y =>
        (mix_sections ((mi_smooth_ρ hM h0T y).differentiableAt one_ne_zero)).2.continuousAt
      exact (h2.comp hyc).intervalIntegrable _ _
    have i3 := i1.sub i2
    have hX : 0 ≤ b - a := by linarith
    have h3 : |∫ x in a..b, (dens (fun v => f 0 (x, v)) - (M.state 0 x (y 0 x)).ρ)| ≤ Cy * (e + Real.sqrt (e * (b - a))) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans ?_ h1)
      have h4 := SFlow.ofReal_abs_integral_le (fun x => dens (fun v => f 0 (x, v)) - (M.state 0 x (y 0 x)).ρ) a b
      rwa [min_eq_left hab, max_eq_right hab] at h4
    have h5 : B⁻¹ * (b - a) ≤ ∫ x in a..b, (M.state 0 x (y 0 x)).ρ := by
      have h6 : ∫ _ in a..b, B⁻¹ = B⁻¹ * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← h6]
      exact intervalIntegral.integral_mono_on hab intervalIntegrable_const i2 fun x _ => (hbox x).1
    rw [intervalIntegral.integral_sub i1 i2] at h3
    have h7 := (abs_le.mp h3).1
    have h8 := hy.space 0 h0 a b
    -- Young's inequality for the square root
    have h9 : Cy * Real.sqrt (e * (b - a)) ≤ B⁻¹ / 2 * (b - a) + Cy ^ 2 * e * B / 2 := by
      have h10 := Real.sq_sqrt (by positivity : 0 ≤ e * (b - a))
      set q := Real.sqrt (e * (b - a)) with hq
      have h11 : b - a = q ^ 2 / e := by rw [h10]; field_simp
      rw [h11]
      have h12 : 0 ≤ (q / (B * e) - Cy) ^ 2 * (B * e) / 2 := by positivity
      have h13 : (q / (B * e) - Cy) ^ 2 * (B * e) / 2 = B⁻¹ / 2 * (q ^ 2 / e) + Cy ^ 2 * e * B / 2 - Cy * q := by
        field_simp; ring
      linarith
    rw [h8, hc₇]; nlinarith
  -- the mass coordinate at later times
  obtain ⟨K, hK⟩ := massCoord_lipschitz hp W hW
  have hKl := hK 0 T' x₀ f f₀ y hT0 hf hb hy
  have htime : ∀ r ∈ Icc 0 T', ∀ x, |y r x - y 0 x| ≤ K * T' := by
    intro r hr x
    have h1 := hKl.dist_le_mul (r, x) ⟨hr, mem_univ _⟩ (0, x) ⟨h0, mem_univ _⟩
    have h2 : dist ((r, x) : ℝ × ℝ) (0, x) = r := by
      rw [Prod.dist_eq]; simp [Real.dist_eq, abs_of_nonneg hr.1, hr.1]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hr.2 K.2)
  obtain ⟨L, hL⟩ := hM.dθ_far
  have hc0 : 0 < C₀ / ε := div_pos hM.C₀_pos hM.ε_pos
  set Λ := |L| + C₀ / ε + 1 + |y 0 0| + c₇ + K * T' with hΛ
  have hc7 : 0 ≤ c₇ := by positivity
  have hKT : 0 ≤ (K : ℝ) * T' := mul_nonneg K.2 hT0
  have hΛ0 : 0 ≤ Λ := by positivity
  refine ⟨2 * B * Λ + C₀ / ε + 1, by nlinarith [mul_nonneg hB0.le hΛ0], fun r hr x hx => ?_⟩
  have hxΛ : Λ ≤ B⁻¹ / 2 * |x| := by
    have h1 : 2 * B * Λ ≤ |x| := by linarith
    calc Λ = B⁻¹ / 2 * (2 * B * Λ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hxC : C₀ / ε < |x| := by nlinarith [mul_nonneg hB0.le hΛ0]
  obtain ⟨t1, t2⟩ := abs_le.mp (htime r hr x)
  obtain ⟨z1, z2⟩ := abs_le.mp (le_refl |y 0 0|)
  have hLa := le_abs_self L
  have hLn := abs_nonneg L
  rcases le_total 0 x with h1 | h1
  · rw [abs_of_nonneg h1] at hxΛ hxC
    have h2 := hmass 0 x h1
    rw [sub_zero] at h2
    have h3 : |L| + C₀ / ε + 1 ≤ y r x := by linarith
    refine ⟨?_, hL r ⟨hr.1, hr.2.trans hT'.2⟩ _ ?_⟩
    · rintro (h4 | ⟨_, h4⟩ | ⟨h4, _⟩)
      · rw [abs_of_nonneg h1] at h4; linarith
      · linarith
      · linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y r x)]; linarith
  · rw [abs_of_nonpos h1] at hxΛ hxC
    have h2 := hmass x 0 h1
    rw [zero_sub] at h2
    have h3 : y r x ≤ -(|L| + C₀ / ε + 1) := by linarith
    refine ⟨?_, hL r ⟨hr.1, hr.2.trans hT'.2⟩ _ ?_⟩
    · rintro (h4 | ⟨h4, _⟩ | ⟨_, h4⟩)
      · rw [abs_of_nonpos h1] at h4; linarith
      · linarith
      · linarith
    · rw [abs_of_nonpos (by linarith : y r x ≤ 0)]; linarith

/-! ### The limit of large cut-offs -/

/-- The flux through a cut-off, if the energy flux at almost every point is at most `a 𝖾 + b`. -/
private theorem mi_flux_le {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y) {r : ℝ} (hr : r ∈ Icc 0 T')
    {χ : ℝ → ℝ} {Cχ L : ℝ} (hL : 1 ≤ L) (hCχ : 1 ≤ Cχ) (hχ : EntAux.IsCut Cχ L χ) {a : ℝ≥0∞} (ha : a ≠ ⊤) {b : ℝ} (hb : 0 ≤ b)
    (hab : ∀ᵐ x : ℝ, (∫⁻ v : Vec3, ENNReal.ofReal |v 0| *
      ENNReal.ofReal (relDensity (f r (x, v)) ((M.state r x (y r x)).gas v))) ≤
        a * EntAux.ent0 (fun v => f r (x, v)) (M.state r x (y r x)).gas + ENNReal.ofReal b) :
    ENNReal.ofReal |∫ z : Phase, z.2 0 * deriv χ z.1 * M.entDens y f r z| ≤
      ENNReal.ofReal (Cχ / L) * a * M.ent y f r + ENNReal.ofReal (4 * Cχ * (C * Real.exp C) * b) := by
  have hL0 : 0 < L := by linarith
  have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hT'.2⟩
  have hB0 : 0 < C * Real.exp C := mul_pos hM.C_pos (Real.exp_pos _)
  have hyc : Continuous (y r) := ec_slice_cont hy.cont hr
  have hSm := mix_stateMeas hM hrT hyc.measurable
  have hgas : Measurable fun z : Phase => (M.state r z.1 (y r z.1)).gas z.2 := SFlow.gas_field_meas hSm
  have hfm : Measurable (f r) := ec_meas_slice hf.meas r
  have hrel : Measurable fun z : Phase => relDensity (f r z) ((M.state r z.1 (y r z.1)).gas z.2) := SFlow.relDensity_meas hfm hgas
  have hθm : Measurable fun x : ℝ => ENNReal.ofReal (M.θ r (y r x)) := ENNReal.measurable_ofReal.comp hSm.2.2
  have hχm : Measurable fun x : ℝ => ENNReal.ofReal |deriv χ x| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hχ.smooth.continuous_deriv le_rfl).measurable)
  have hv : Measurable fun z : Phase => ENNReal.ofReal |z.2 0| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (by fun_prop))
  set J : Set ℝ := Icc (-(2 * L)) (2 * L) with hJ
  -- the integral as an iterated lower integral
  have h1 : ENNReal.ofReal |∫ z : Phase, z.2 0 * deriv χ z.1 * M.entDens y f r z| ≤
      ∫⁻ x : ℝ, ENNReal.ofReal |deriv χ x| * (ENNReal.ofReal (M.θ r (y r x)) *
        ∫⁻ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (f r (x, v)) ((M.state r x (y r x)).gas v))) := by
    have h2 : ENNReal.ofReal |∫ z : Phase, z.2 0 * deriv χ z.1 * M.entDens y f r z| ≤
        ∫⁻ z : Phase, ENNReal.ofReal |deriv χ z.1| * (ENNReal.ofReal (M.θ r (y r z.1)) *
          (ENNReal.ofReal |z.2 0| * ENNReal.ofReal (relDensity (f r z) ((M.state r z.1 (y r z.1)).gas z.2)))) := by
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
      have h3 := hM.entDens_nonneg hrT (y := y) (f := f) (z := z) (hf.nonneg r hr z)
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg h3]
      unfold MixRef.entDens
      rw [mul_comm |z.2 0|, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_mul (hM.θ_pos hrT _).le]
      exact le_of_eq (by change _ * _ * (_ * ENNReal.ofReal (relDensity (f r z) ((M.state r z.1 (y r z.1)).gas z.2))) = _; ring)
    refine h2.trans (le_of_eq ?_)
    have hm : Measurable fun z : Phase => ENNReal.ofReal |deriv χ z.1| * (ENNReal.ofReal (M.θ r (y r z.1)) *
          (ENNReal.ofReal |z.2 0| * ENNReal.ofReal (relDensity (f r z) ((M.state r z.1 (y r z.1)).gas z.2)))) :=
      (hχm.comp measurable_fst).mul ((hθm.comp measurable_fst).mul (hv.mul (ENNReal.measurable_ofReal.comp hrel)))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hEx : M.ent y f r = ∫⁻ x : ℝ, ENNReal.ofReal (M.θ r (y r x)) *
      EntAux.ent0 (fun v => f r (x, v)) (M.state r x (y r x)).gas := by
    unfold MixRef.ent
    have hm : Measurable fun z : Phase => ENNReal.ofReal (M.θ r (y r z.1)) *
        ENNReal.ofReal (relDensity (f r z) ((M.state r z.1 (y r z.1)).gas z.2)) :=
      (hθm.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp hrel)
    have h4 : (fun z : Phase => ENNReal.ofReal (M.entDens y f r z)) = fun z : Phase => ENNReal.ofReal (M.θ r (y r z.1)) *
        ENNReal.ofReal (relDensity (f r z) ((M.state r z.1 (y r z.1)).gas z.2)) := funext fun z =>
      ENNReal.ofReal_mul (hM.θ_pos hrT _).le
    rw [h4, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  refine h1.trans ?_
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal |deriv χ x| * (ENNReal.ofReal (M.θ r (y r x)) *
      ∫⁻ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (f r (x, v)) ((M.state r x (y r x)).gas v))) ≤
      ENNReal.ofReal (Cχ / L) * a * (ENNReal.ofReal (M.θ r (y r x)) *
        EntAux.ent0 (fun v => f r (x, v)) (M.state r x (y r x)).gas) +
        J.indicator (fun _ => ENNReal.ofReal (Cχ / L * (C * Real.exp C) * b)) x := by
    filter_upwards [hab] with x hx
    by_cases hxJ : x ∈ J
    · rw [indicator_of_mem hxJ]
      have hθ : M.θ r (y r x) ≤ C * Real.exp C := (hM.box hrT x _).2.2.2.2
      calc _ ≤ ENNReal.ofReal (Cχ / L) * (ENNReal.ofReal (M.θ r (y r x)) *
            (a * EntAux.ent0 (fun v => f r (x, v)) (M.state r x (y r x)).gas + ENNReal.ofReal b)) := by
            gcongr
            exact hχ.deriv_le x
        _ = ENNReal.ofReal (Cχ / L) * a * (ENNReal.ofReal (M.θ r (y r x)) *
              EntAux.ent0 (fun v => f r (x, v)) (M.state r x (y r x)).gas) +
              ENNReal.ofReal (Cχ / L) * (ENNReal.ofReal (M.θ r (y r x)) * ENNReal.ofReal b) := by ring
        _ ≤ _ := by
            gcongr
            rw [mul_assoc, ENNReal.ofReal_mul (p := Cχ / L) (by positivity), ENNReal.ofReal_mul (p := C * Real.exp C) hB0.le]
            gcongr
    · rw [hχ.deriv_zero x hxJ]; simp
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha), ← hEx, lintegral_indicator_const measurableSet_Icc]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; ring

/-- The balance on the whole line, if the flux through the cut-offs tends to a finite limit `R` from above. In the first use `R` contains a bound
for the flux, in the second one the flux tends to zero. -/
private theorem mi_whole {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hp : 6 < p) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y) {Cχ : ℝ} {χ : ℕ → ℝ → ℝ} {L : ℕ → ℝ} (hL : ∀ n : ℕ, (n : ℝ) + 1 ≤ L n)
    (hχ : ∀ n, EntAux.IsCut Cχ (L n) (χ n)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T') {R : ℝ≥0∞} {err : ℕ → ℝ≥0∞}
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ n, ENNReal.ofReal (∫ z : Phase, χ n z.1 * M.entDens y f t z) +
      (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ n x * M.θ r (y r x)) * entProd (fun v => f r (x, v))) ≤ R + err n) :
    M.ent y f t + mixProd M y f s t ≤ R := by
  have hI : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'.2
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have htT : t ∈ Icc 0 T' := ⟨hs.trans hst, ht⟩
  -- a measurable version of the weighted production
  have hθc := (ec_kappa_cont (fun r (hr : r ∈ Icc 0 T') Y => hM.smooth_θ (hI hr) Y) hy.cont).1
  set Θ : ℝ × ℝ → ℝ := fun q => M.θ (projIcc 0 T' hT0 q.1) (y (projIcc 0 T' hT0 q.1) q.2) with hΘ
  have hΘc : Continuous Θ := by
    have h1 : Continuous fun q : ℝ × ℝ => (((projIcc 0 T' hT0 q.1 : Icc 0 T') : ℝ), q.2) :=
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
    exact hθc.comp_continuous h1 fun q => ⟨(projIcc 0 T' hT0 q.1).2, mem_univ _⟩
  have hΘe : ∀ r ∈ Icc 0 T', ∀ x, Θ (r, x) = M.θ r (y r x) := fun r hr x => by
    simp only [hΘ, projIcc_of_mem hT0 hr]
  have hEm : Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v)) :=
    ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v))
      (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
  set D : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Θ q) * entProd (fun v => f q.1 (q.2, v)) with hD
  have hDm : Measurable D := (ENNReal.measurable_ofReal.comp hΘc.measurable).mul hEm
  have hsub : ∀ r ∈ Icc s t, r ∈ Icc 0 T' := fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hprod : mixProd M y f s t = 1 * ∫⁻ q in Icc s t, ∫⁻ x, D (q, x) := by
    rw [one_mul]
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => lintegral_congr fun x => ?_
    simp only [hD, hΘe r (hsub r hr) x]
  rw [hprod]
  refine EntAux.cut_limit hDm ENNReal.one_ne_top herr fun n => le_trans ?_ (h n)
  have hLn := hL n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ∀ x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), χ n x = 1 := fun x hx =>
    (hχ n).eq_one x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine add_le_add ?_ ?_
  · -- the entropy in the box
    obtain ⟨-, -, -, hint⟩ := mi_cutoff_key hM hp hT' hf hy (hχ n).smooth (hχ n).comp (hχ n).nonneg hs hst ht
    have hpos : ∀ z : Phase, 0 ≤ χ n z.1 * M.entDens y f t z := fun z =>
      mul_nonneg ((hχ n).nonneg _) (hM.entDens_nonneg (hI htT) (hf.nonneg t htT z))
    rw [ofReal_integral_eq_lintegral_ofReal (hint t htT) (Eventually.of_forall hpos)]
    calc (∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (M.entDens y f t z)) =
          ∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (χ n z.1 * M.entDens y f t z) := by
            refine setLIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun z hz => ?_
            simp only [h1 z.1 hz.1, one_mul]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · rw [one_mul]
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    calc (∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), D (r, x)) =
          ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ENNReal.ofReal (χ n x * M.θ r (y r x)) * entProd (fun v => f r (x, v)) := by
            refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
            simp only [hD, hΘe r (hsub r hr) x, h1 x hx, one_mul]
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Everything that Lemma 8.2 claims, in one statement. -/
private theorem mi_all {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hp : 6 < p) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y) (hE : M.ent y f 0 < ⊤) :
    (∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal A) ∧
      Integrable (fun q : ℝ × ℝ => mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)))
        ((volume.restrict (Ioc 0 T')).prod volume) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T' →
        0 ≤ (M.ent y f s).toReal + ∫ r in s..t, ∫ x : ℝ, mixRate M r x (y r x) (fun v => f r (x, v)) ∧
        M.ent y f t + mixProd M y f s t ≤
          ENNReal.ofReal ((M.ent y f s).toReal + ∫ r in s..t, ∫ x : ℝ, mixRate M r x (y r x) (fun v => f r (x, v))) := by
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have h0 : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0⟩
  have hI : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'.2
  have hC := hM.C_pos
  have hB : 1 ≤ C * Real.exp C := by nlinarith [hM.one_le_C, Real.one_le_exp hC.le]
  have hB0 : 0 < C * Real.exp C := by linarith
  have hm : 0 < (C * Real.exp C)⁻¹ := inv_pos.mpr hB0
  obtain ⟨W₀, hW₀, hb₀⟩ := ec_sol_bound hT0 hf
  have hb : ∀ r ∈ Icc 0 T', phaseNorm p (f r) ≤ ENNReal.ofReal (max 1 W₀) := fun r hr =>
    (hb₀ r hr).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨R₀, hR₀, hfar⟩ := mi_far hM hp hT' hf hy hE
  obtain ⟨Cχ, hCχ, hcut⟩ := EntAux.exists_cut
  obtain ⟨K₂, hK₂, hfl⟩ := EntAux.flux_vel hm hB hp (le_max_left 1 W₀)
  set G : ℝ × ℝ → ℝ := fun q => mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)) with hG
  have hG0 : ∀ r ∈ Icc 0 T', ∀ x, R₀ ≤ |x| → G (r, x) = 0 := fun r hr x hx =>
    mixRate_zero hM (hI hr) (hfar r hr x hx).1 (hfar r hr x hx).2 _
  -- the cut-offs, which are one where the right side is not zero
  set L : ℕ → ℝ := fun n => (n : ℝ) + 1 + R₀ with hLd
  have hL1 : ∀ n, 1 ≤ L n := fun n => by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; simp only [hLd]; linarith
  have hLn : ∀ n : ℕ, (n : ℝ) + 1 ≤ L n := fun n => by simp only [hLd]; linarith
  choose χ hχ using fun n => hcut (L n) (hL1 n)
  have hχG : ∀ n, ∀ r ∈ Icc 0 T', ∀ x, χ n x * G (r, x) = G (r, x) := by
    intro n r hr x
    rcases le_total R₀ |x| with hx | hx
    · rw [hG0 r hr x hx, mul_zero]
    · obtain ⟨x1, x2⟩ := abs_le.mp hx
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [(hχ n).eq_one x ⟨by simp only [hLd]; linarith, by simp only [hLd]; linarith⟩, one_mul]
  have hGi : Integrable G ((volume.restrict (Ioc 0 T')).prod volume) := by
    obtain ⟨-, -, h1, -⟩ := mi_cutoff_key hM hp hT' hf hy (hχ 0).smooth (hχ 0).comp (hχ 0).nonneg le_rfl hT0 le_rfl
    refine h1.congr ?_
    have hmem : ∀ᵐ q ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)), q.1 ∈ Ioc 0 T' :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with q hq
    exact hχG 0 q.1 (Ioc_subset_Icc_self hq) q.2
  -- the flux through a cut-off
  set F : ℕ → ℝ → ℝ := fun n r => ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * M.entDens y f r z with hF
  set I : ℝ → ℝ → ℝ := fun s t => ∫ r in s..t, ∫ x : ℝ, G (r, x) with hId
  have hadm : ∀ r ∈ Icc 0 T', ∀ᵐ x : ℝ, VelAdm p (max 1 W₀) (fun v => f r (x, v)) := fun r hr =>
    ec_ae_velAdm (ec_meas_slice hf.meas r) (hf.nonneg r hr) (hb r hr)
  -- the balance for one cut-off
  have hone : ∀ n s t, 0 ≤ s → s ≤ t → t ≤ T' → M.ent y f s < ⊤ → ∀ b : ℝ, 0 ≤ b → (∀ r ∈ Icc s t, |F n r| ≤ b) →
      0 ≤ (M.ent y f s).toReal + I s t + b * (t - s) ∧
      ENNReal.ofReal (∫ z : Phase, χ n z.1 * M.entDens y f t z) +
        (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ n x * M.θ r (y r x)) * entProd (fun v => f r (x, v))) ≤
        ENNReal.ofReal ((M.ent y f s).toReal + I s t + b * (t - s)) := by
    intro n s t hs hst ht hEs b hb0 hFb
    have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
    have htT : t ∈ Icc 0 T' := ⟨hs.trans hst, ht⟩
    obtain ⟨k1, k2, -, k4⟩ := mi_cutoff_key hM hp hT' hf hy (hχ n).smooth (hχ n).comp (hχ n).nonneg hs hst ht
    have e1 : (∫ r in s..t, ∫ x : ℝ, χ n x * mixRate M r x (y r x) (fun v => f r (x, v))) = I s t := by
      simp only [hId]
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      exact integral_congr_ae (Eventually.of_forall fun x => hχG n r ⟨hs.trans hr.1.le, hr.2.trans ht⟩ x)
    rw [e1] at k1 k2
    -- the entropy at the beginning
    have hnn : ∀ r ∈ Icc 0 T', ∀ z : Phase, 0 ≤ χ n z.1 * M.entDens y f r z := fun r hr z =>
      mul_nonneg ((hχ n).nonneg _) (hM.entDens_nonneg (hI hr) (hf.nonneg r hr z))
    have e2 : (∫ z : Phase, χ n z.1 * M.entDens y f s z) ≤ (M.ent y f s).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn s hsT)) (k4 s hsT).aestronglyMeasurable]
      refine ENNReal.toReal_mono hEs.ne (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_of_le_one_left (hM.entDens_nonneg (hI hsT) (hf.nonneg s hsT z)) ((hχ n).le_one _)
    have e3 : (∫ r in s..t, ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * M.entDens y f r z) ≤ b * (t - s) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := F n) (C := b)
        (fun r hr => by rw [uIoc_of_le hst] at hr; exact hFb r (Ioc_subset_Icc_self hr))
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - s)] at h1
      exact (le_abs_self _).trans h1
    have e4 : 0 ≤ ∫ z : Phase, χ n z.1 * M.entDens y f t z := integral_nonneg (hnn t htT)
    refine ⟨by linarith, ?_⟩
    calc _ ≤ ENNReal.ofReal (∫ z : Phase, χ n z.1 * M.entDens y f t z) + ENNReal.ofReal
          ((∫ z : Phase, χ n z.1 * M.entDens y f s z) - (∫ z : Phase, χ n z.1 * M.entDens y f t z) + I s t +
            ∫ r in s..t, ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * M.entDens y f r z) := by gcongr
      _ = ENNReal.ofReal ((∫ z : Phase, χ n z.1 * M.entDens y f t z) +
          ((∫ z : Phase, χ n z.1 * M.entDens y f s z) - (∫ z : Phase, χ n z.1 * M.entDens y f t z) + I s t +
            ∫ r in s..t, ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * M.entDens y f r z)) := (ENNReal.ofReal_add e4 k1).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  -- first a rough bound for the flux, and so for the entropy
  set b₀ := 4 * Cχ * (C * Real.exp C) * K₂ with hb₀d
  have hb₀0 : 0 ≤ b₀ := by positivity
  have hF1 : ∀ n, ∀ r ∈ Icc 0 T', |F n r| ≤ b₀ := by
    intro n r hr
    have h1 := mi_flux_le hM hT' hf hy hr (hL1 n) hCχ (hχ n) (a := 0) ENNReal.zero_ne_top (b := K₂) (by linarith) (by
      filter_upwards [hadm r hr] with x hx
      rw [zero_mul, zero_add]
      exact (hfl _ (hM.box (hI hr) x _) _ hx).2.1)
    rw [mul_zero, zero_mul, zero_add] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hb₀0).mp h1
  have hstep1 : ∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal ((M.ent y f 0).toReal + I 0 t + b₀ * (t - 0)) := by
    intro t ht
    have h1 := mi_whole hM hp hT' hf hy (Cχ := Cχ) hLn hχ (s := 0) (t := t) le_rfl ht.1 ht.2
      (R := ENNReal.ofReal ((M.ent y f 0).toReal + I 0 t + b₀ * (t - 0))) (err := fun _ => 0) tendsto_const_nhds
      (fun n => by
        rw [add_zero]
        exact (hone n 0 t le_rfl ht.1 ht.2 hE b₀ hb₀0 fun r hr => hF1 n r ⟨hr.1, hr.2.trans ht.2⟩).2)
    exact le_self_add.trans h1
  obtain ⟨A, hA, hAb⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal A := by
    have hGn : 0 ≤ ∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)) := integral_nonneg fun _ => norm_nonneg _
    refine ⟨(M.ent y f 0).toReal + (∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ))) + b₀ * T',
      by positivity, fun t ht => (hstep1 t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h1 : I 0 t ≤ ∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)) := by
      have hsub : (volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ) ≤ (volume.restrict (Ioc 0 T')).prod volume :=
        Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl
      have hGt : Integrable G ((volume.restrict (Ioc 0 t)).prod volume) := hGi.mono_measure hsub
      simp only [hId]
      rw [intervalIntegral.integral_of_le ht.1, ← integral_prod _ hGt]
      calc _ ≤ ∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ)) :=
            (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
        _ ≤ _ := integral_mono_measure hsub (Eventually.of_forall fun _ => norm_nonneg _) hGi.norm
    have h2 : b₀ * (t - 0) ≤ b₀ * T' := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 hb₀0
    linarith
  -- now the flux tends to zero
  set δ := (p - 6) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set b₁ : ℕ → ℝ := fun n => Cχ * A * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) +
    4 * Cχ * (C * Real.exp C) * K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-δ) with hb₁
  have hb₁0 : ∀ n, 0 ≤ b₁ n := fun n => by simp only [hb₁]; positivity
  have hF2 : ∀ n, ∀ r ∈ Icc 0 T', |F n r| ≤ b₁ n := by
    intro n r hr
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    set V := ((n : ℝ) + 1) ^ (1 / 2 : ℝ) with hV
    have hV1 : 1 ≤ V := Real.one_le_rpow hn1 (by norm_num)
    have hV0 : 0 < V := by linarith
    have h1 := mi_flux_le hM hT' hf hy hr (hL1 n) hCχ (hχ n) (a := ENNReal.ofReal V) ENNReal.ofReal_ne_top
      (b := K₂ * V ^ (-δ)) (by positivity) (by
        filter_upwards [hadm r hr] with x hx
        exact (hfl _ (hM.box (hI hr) x _) _ hx).1 V hV1)
    refine (ENNReal.ofReal_le_ofReal_iff (hb₁0 n)).mp (h1.trans ?_)
    have hL0 : 0 < L n := by linarith [hL1 n]
    calc _ ≤ ENNReal.ofReal (Cχ / L n) * ENNReal.ofReal V * ENNReal.ofReal A +
          ENNReal.ofReal (4 * Cχ * (C * Real.exp C) * (K₂ * V ^ (-δ))) := by gcongr; exact hAb r hr
      _ = ENNReal.ofReal (Cχ / L n * V * A + 4 * Cχ * (C * Real.exp C) * (K₂ * V ^ (-δ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hb₁]
          have h2 : V / L n ≤ ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
            calc V / L n ≤ V / ((n : ℝ) + 1) := div_le_div_of_nonneg_left hV0.le hn0 (hLn n)
              _ = _ := by
                rw [hV, div_eq_mul_inv, ← Real.rpow_neg_one ((n : ℝ) + 1), ← Real.rpow_add hn0]; norm_num
          have h3 : Cχ / L n * V * A = Cχ * A * (V / L n) := by ring
          rw [h3]
          have h4 : Cχ * A * (V / L n) ≤ Cχ * A * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith [h4]
  refine ⟨⟨A, hA, hAb⟩, hGi, fun s t hs hst ht => ?_⟩
  have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
  have hEs : M.ent y f s < ⊤ := (hAb s hsT).trans_lt ENNReal.ofReal_lt_top
  have hst0 : 0 ≤ t - s := by linarith
  have hlim : Tendsto (fun n => ENNReal.ofReal (b₁ n * (t - s))) atTop (𝓝 0) := by
    have h1 := EntAux.err_tendsto hδ0 (Cχ * A * (t - s)) (4 * Cχ * (C * Real.exp C) * K₂ * (t - s))
    refine h1.congr fun n => ?_
    congr 1; simp only [hb₁]; ring
  have hlimR : Tendsto (fun n => b₁ n * (t - s)) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (mul_nonneg (hb₁0 n) hst0)]
  have hb1 := fun n => hone n s t hs hst ht hEs (b₁ n) (hb₁0 n) fun r hr => hF2 n r ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hnonneg : 0 ≤ (M.ent y f s).toReal + I s t := by
    have h1 : Tendsto (fun n => (M.ent y f s).toReal + I s t + b₁ n * (t - s)) atTop (𝓝 ((M.ent y f s).toReal + I s t + 0)) :=
      tendsto_const_nhds.add hlimR
    rw [add_zero] at h1
    exact ge_of_tendsto' h1 fun n => (hb1 n).1
  refine ⟨hnonneg, mi_whole hM hp hT' hf hy (Cχ := Cχ) hLn hχ hs hst ht hlim fun n => ((hb1 n).2).trans ?_⟩
  exact ENNReal.ofReal_add_le

/-- The production without the weight is bounded by the weighted one. -/
theorem totalProd_le_mixProd {C C₀ ε T T' : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T') :
    totalProd f s t ≤ ENNReal.ofReal (C * Real.exp C) * mixProd M y f s t := by
  have hB0 : 0 < C * Real.exp C := mul_pos hM.C_pos (Real.exp_pos _)
  unfold totalProd mixProd
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h1 := (hM.box ⟨hs.trans hr.1, (hr.2.trans ht).trans hT'.2⟩ 0 (y r x)).2.2.2.1
  rw [← mul_assoc, ← ENNReal.ofReal_mul hB0.le]
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = C * Real.exp C * (C * Real.exp C)⁻¹ := (mul_inv_cancel₀ hB0.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hB0.le

/-- The first part of Lemma 8.2: if the entropy is finite at the time zero, it is bounded on `[0, T']`, the production is finite, and the right side
of the identity is integrable. The bounds may depend on the norm of the solution and on `ε`. -/
theorem mixed_finite {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hp : 6 < p) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y) (hE : M.ent y f 0 < ⊤) :
    (∃ A : ℝ, ∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal A) ∧ mixProd M y f 0 T' < ⊤ ∧ totalProd f 0 T' < ⊤ ∧
      IntegrableOn (fun q : ℝ × ℝ => mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))) (Icc 0 T' ×ˢ univ) := by
  obtain ⟨⟨A, hA, hAb⟩, hG, hall⟩ := mi_all hM hp hT' hf hy hE
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have h1 := (hall 0 T' le_rfl hT0 le_rfl).2
  have h2 : mixProd M y f 0 T' < ⊤ := (le_add_self.trans h1).trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨A, hAb⟩, h2, (totalProd_le_mixProd hM hT' le_rfl le_rfl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2), ?_⟩
  have h3 : volume.restrict (Icc 0 T' ×ˢ (univ : Set ℝ)) = (volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  unfold IntegrableOn
  rw [h3]; exact hG

/-- Lemma 8.2 with a bound for the right side at almost every point, in the form in which Sections 8, 12 and 13 use it: if
`(mixRate)₊ ≤ G` almost everywhere, then `𝓔(t) + ∫∫ θ̄ 𝔇 ≤ 𝓔(s) + ∫∫ G`. -/
theorem mixed_identity_le {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hp : 6 < p) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y) (hE : M.ent y f 0 < ⊤) {G : ℝ → ℝ → ℝ≥0∞}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T')
    (hG : ∀ᵐ r ∂(volume.restrict (Icc s t)), ∀ᵐ x : ℝ,
      ENNReal.ofReal (mixRate M r x (y r x) (fun v => f r (x, v))) ≤ G r x) :
    M.ent y f t + mixProd M y f s t ≤ M.ent y f s + ∫⁻ r in Icc s t, ∫⁻ x : ℝ, G r x := by
  obtain ⟨⟨A, hA, hAb⟩, hGi, hall⟩ := mi_all hM hp hT' hf hy hE
  obtain ⟨h1, h2⟩ := hall s t hs hst ht
  have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
  have hEs : M.ent y f s ≠ ⊤ := ((hAb s hsT).trans_lt ENNReal.ofReal_lt_top).ne
  have hsub : (volume.restrict (Ioc s t)).prod (volume : Measure ℝ) ≤ (volume.restrict (Ioc 0 T')).prod volume :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl) le_rfl
  have hGt := hGi.mono_measure hsub
  refine h2.trans ?_
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_toReal hEs]
  refine add_le_add le_rfl ?_
  rw [intervalIntegral.integral_of_le hst, ← integral_prod _ hGt]
  -- the integral is at most the one of the positive part
  have h3 : ENNReal.ofReal (∫ q, mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))
      ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) ≤
      ∫⁻ q, ENNReal.ofReal (mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := EntAux.ofReal_integral_le _
  refine h3.trans ?_
  have hae : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))))
      ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hGt.aestronglyMeasurable.aemeasurable
  rw [lintegral_prod _ hae, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine lintegral_mono_ae ?_
  filter_upwards [hG] with r hr
  exact lintegral_mono_ae hr

/-- `𝓔` does not jump upwards: for every `η > 0` there is `τ > 0` such that `𝓔(t) ≤ 𝓔(s) + η` for `s ≤ t ≤ s + τ`. -/
theorem mixed_no_jump {C C₀ ε T p T' x₀ : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hp : 6 < p) (hT' : T' ∈ Icc 0 T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T') f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y) (hE : M.ent y f 0 < ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ τ > (0 : ℝ), ∀ s t, 0 ≤ s → s ≤ t → t ≤ s + τ → t ≤ T' → M.ent y f t ≤ M.ent y f s + ENNReal.ofReal η := by
  obtain ⟨⟨A, hA, hAb⟩, hGi, -⟩ := mi_all hM hp hT' hf hy hE
  -- the integral of the right side over a short time interval is small
  set G : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (mixRate M q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))) with hG
  have hae : AEMeasurable G ((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hGi.aestronglyMeasurable.aemeasurable
  have hfin : ∫⁻ r in Ioc 0 T', ∫⁻ x, G (r, x) ≠ ⊤ := by
    rw [← lintegral_prod _ hae]
    refine ((lintegral_mono fun q => ?_).trans_lt hGi.2).ne
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨τ, hτ, hτδ⟩ : ∃ τ > (0 : ℝ), ENNReal.ofReal τ < δ := by
    rcases eq_or_ne δ ⊤ with h | h
    · exact ⟨1, one_pos, by rw [h]; exact ENNReal.ofReal_lt_top⟩
    · refine ⟨δ.toReal / 2, half_pos (ENNReal.toReal_pos hδ.ne' h), ?_⟩
      have h1 := ENNReal.toReal_pos hδ.ne' h
      calc ENNReal.ofReal (δ.toReal / 2) < ENNReal.ofReal δ.toReal := (ENNReal.ofReal_lt_ofReal_iff h1).mpr (by linarith)
        _ = δ := ENNReal.ofReal_toReal h
  refine ⟨τ, hτ, fun s t hs hst hstτ ht => ?_⟩
  have h1 := mixed_identity_le hM hp hT' hf hy hE (G := fun r x => G (r, x)) hs hst ht
    (Eventually.of_forall fun r => Eventually.of_forall fun x => le_rfl)
  refine (le_self_add.trans h1).trans (add_le_add le_rfl ?_)
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := s) (b := t))]
  have h2 := hsmall (Ioc s t) (by
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hτδ)
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc hs ht)] at h2
  exact h2.le

end GasFollowsEuler

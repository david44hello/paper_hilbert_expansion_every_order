-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.TestBalance

public import GasFollowsEuler.Steps.EntropyCutoffAuxH

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- An iterated integral over `(t, z)` as an integral over the product. -/
private theorem ec_iter {s t : ℝ} (hst : s ≤ t) {H : ℝ × Phase → ℝ}
    (hH : Integrable H ((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) {G : ℝ → Phase → ℝ}
    (h : ∀ r ∈ Ioc s t, ∀ z, G r z = H (r, z)) :
    ∫ r in s..t, ∫ z : Phase, G r z = ∫ q, H q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  rw [intervalIntegral.integral_of_le hst, integral_prod _ hH]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
    integral_congr_ae (Eventually.of_forall fun z => h r hr z)

/-- An iterated integral over `(t, x)` as an integral over the product. -/
private theorem ec_iter_line {s t : ℝ} (hst : s ≤ t) {B H : ℝ × ℝ → ℝ}
    (hH : Integrable H ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)))
    (h : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), B q = H q) :
    ∫ r in s..t, ∫ x : ℝ, B (r, x) = ∫ q, H q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  have hB : Integrable B ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
    hH.congr (by filter_upwards [h] with q hq using hq.symm)
  rw [intervalIntegral.integral_of_le hst, ← integral_prod _ hB]
  exact integral_congr_ae h

private theorem ec_int_add5 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c d e : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (hd : Integrable d μ) (he : Integrable e μ) :
    Integrable (fun q => a q + b q + c q + (d q - e q)) μ ∧
      (∫ q, a q ∂μ) + (∫ q, b q ∂μ) + (∫ q, c q ∂μ) + ((∫ q, d q ∂μ) - ∫ q, e q ∂μ) =
        ∫ q, (a q + b q + c q + (d q - e q)) ∂μ := by
  have h1 : Integrable (fun q => a q + b q + c q) μ := (ha.add hb).add hc
  have h2 : Integrable (fun q => d q - e q) μ := hd.sub he
  exact ⟨h1.add h2, by rw [integral_add h1 h2, ec_int_add3 ha hb hc, integral_sub hd he]⟩

/-- The terms with `f log f` are integrable. -/
private theorem ec_L_int {p W t₀ T s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hs : t₀ ≤ s) (ht : t ≤ T)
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

private theorem ec_phi_meas : Measurable fun q : (ℝ × ℝ × ℝ) × Vec3 =>
    q.1.2.2 * maxwellian (q.1.1)⁻¹ (q.1.2.1 • e1) q.1.2.2 q.2 := by
  unfold maxwellian; fun_prop

/-- The terms with `θ̄ M̄`. -/
private theorem ecM_int {c : RefConst} (hc : c.Good) {t₀ T s t : ℝ} (hs : t₀ ≤ s) (ht : t ≤ T) {F : Ref}
    {A R : ℝ → ℝ → ℝ} (hF : IsRef c t₀ T F A R) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    (∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ z.1 * ecM F r (y r z.1) z.2) volume ∧
      ∫ z : Phase, χ z.1 * ecM F r (y r z.1) z.2 = ∫ x : ℝ, χ x * F.pres r (y r x)) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * ecM F q.1 (y q.1 q.2.1) q.2.2)
      ((volume.restrict (Ioc s t)).prod volume) ∧
    ∫ q, q.2.2 0 * deriv χ q.2.1 * ecM F q.1 (y q.1 q.2.1) q.2.2
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) =
      ∫ q, deriv χ q.2 * ecPu F q.1 (y q.1 q.2) * 1 ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  obtain ⟨C, hC, hCb⟩ := ecM_bound hc hF
  have hsubI : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs ht
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono_left hsubI
  have cτ := (ec_kappa_cont (fun r hr Y => (ec_ref_C1 hc hF hr Y).1) hy).1
  have cu := (ec_kappa_cont (fun r hr Y => (ec_ref_C1 hc hF hr Y).2.1) hy).1
  have cθ := (ec_kappa_cont (fun r hr Y => (ec_ref_C1 hc hF hr Y).2.2.1) hy).1
  have hmem : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hmem' : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine ⟨fun r hr => ?_, ?_⟩
  · have hm : Measurable fun z : Phase => ecM F r (y r z.1) z.2 := by
      have h1 : Measurable fun z : Phase => ((F.τ r (y r z.1), F.u r (y r z.1), F.θ r (y r z.1)), z.2) :=
        (((ec_slice_cont cτ hr).measurable.comp measurable_fst).prodMk
          (((ec_slice_cont cu hr).measurable.comp measurable_fst).prodMk
            ((ec_slice_cont cθ hr).measurable.comp measurable_fst))).prodMk measurable_snd
      exact ec_phi_meas.comp h1
    have i1 : Integrable (fun z : Phase => χ z.1 * ecM F r (y r z.1) z.2) volume := by
      have := (ecW_slice hχ.continuous hχs (continuous_const (y := (1 : ℝ)))).int
        (h := fun z : Phase => ecM F r (y r z.1) z.2) hm.aestronglyMeasurable (C := C) (Eventually.of_forall fun z =>
          (hCb r hr _ _).trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) _) hC))
      simpa only [mul_one] using this
    refine ⟨i1, ?_⟩
    have i2 := i1
    rw [Measure.volume_eq_prod] at i2 ⊢
    rw [integral_prod _ i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_const_mul, (ecM_moments hc hF hr _).1]
  · have hm : AEStronglyMeasurable (fun q : ℝ × Phase => ecM F q.1 (y q.1 q.2.1) q.2.2)
        ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
      have h1 : AEMeasurable (fun q : ℝ × Phase => ((F.τ q.1 (y q.1 q.2.1), F.u q.1 (y q.1 q.2.1),
          F.θ q.1 (y q.1 q.2.1)), q.2.2)) ((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) :=
        ((ec_aesm (cτ.mono hsub)).aemeasurable.prodMk ((ec_aesm (cu.mono hsub)).aemeasurable.prodMk
          (ec_aesm (cθ.mono hsub)).aemeasurable)).prodMk
            (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2).aemeasurable
      exact (ec_phi_meas.comp_aemeasurable h1).aestronglyMeasurable
    have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
    have i1 : Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * ecM F q.1 (y q.1 q.2.1) q.2.2)
        ((volume.restrict (Ioc s t)).prod volume) := by
      have := (ecW_prod (s := s) (t := t) (hχ.continuous_deriv le_rfl) hχs.deriv
        (c := fun _ => (1 : ℝ)) continuousOn_const).int
        (h := fun q : ℝ × Phase => q.2.2 0 * ecM F q.1 (y q.1 q.2.1) q.2.2) (hv0.aestronglyMeasurable.mul hm) (C := C)
        (by
          filter_upwards [hmem] with q hq
          rw [abs_mul]
          calc |q.2.2 0| * |ecM F q.1 (y q.1 q.2.1) q.2.2| ≤ ang q.2.2 * (C * ang q.2.2 ^ (-5 : ℝ)) :=
                mul_le_mul (ec_coord_le _ 0) (hCb q.1 (hsubI (Ioc_subset_Icc_self hq)) _ _) (abs_nonneg _) (ang_pos _).le
            _ = C * ang q.2.2 ^ (-4 : ℝ) := by rw [← ec_ang_mul5]; ring)
      refine this.congr (Eventually.of_forall fun q => ?_)
      dsimp only; ring
    refine ⟨i1, ?_⟩
    rw [← (ec_assoc i1).2]
    refine integral_congr_ae ?_
    filter_upwards [hmem'] with q hq
    have e1 : (fun v : Vec3 => v 0 * deriv χ q.2 * ecM F q.1 (y q.1 q.2) v) =
        fun v => deriv χ q.2 * (v 0 * ecM F q.1 (y q.1 q.2) v) := by funext v; ring
    rw [e1, integral_const_mul, (ecM_moments hc hF (hsubI (Ioc_subset_Icc_self hq)) _).2, mul_one]

/-- **Lemma 2.3**, the inequality with a cut-off in space: the entropy relative to the reference, with the
temperature of the reference as a weight and in the mass coordinate of the gas. -/
theorem entropy_cutoff {c : RefConst} (hc : c.Good) {p t₀ T x₀ : ℝ} (hp : 6 < p) (ht₀ : 1 ≤ t₀) (hT : t₀ ≤ T)
    {F : Ref} {A r : ℝ → ℝ → ℝ} (hF : IsRef c t₀ T F A r)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀)
    {y : ℝ → ℝ → ℝ} (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ q (y q x)) * entProd (fun v => f q (x, v))) ≤
      ENNReal.ofReal ((∫ z : Phase, χ z.1 * wEnt F y f s z) - (∫ z : Phase, χ z.1 * wEnt F y f t z)
        + (∫ q in s..t, ∫ x : ℝ, χ x * balance F q (y q x) (fun v => f q (x, v)))
        + ∫ q in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * wEnt F y f q z) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT hf
  have hC1 := fun r (hr : r ∈ Icc t₀ T) Y => ec_ref_C1 hc hF hr Y
  have hθC := fun r (hr : r ∈ Icc t₀ T) Y => (hC1 r hr Y).2.2.1
  have hpC := fun r (hr : r ∈ Icc t₀ T) Y => (hC1 r hr Y).2.2.2.1
  have hαC := fun r (hr : r ∈ Icc t₀ T) Y => (hC1 r hr Y).2.2.2.2.1
  have hβC := fun r (hr : r ∈ Icc t₀ T) Y => (hC1 r hr Y).2.2.2.2.2.1
  have hqC := fun r (hr : r ∈ Icc t₀ T) Y => (hC1 r hr Y).2.2.2.2.2.2
  have hsubI : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs ht
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono_left hsubI
  have hsT : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc t₀ T := ⟨hs.trans hst, ht⟩
  have hIoc : ∀ r ∈ Ioc s t, r ∈ Icc t₀ T := fun r hr => hsubI (Ioc_subset_Icc_self hr)
  -- the inequality for `f log f`, and the exact balance of the other terms
  have hlog := ec_entropy_log hp hT hf hy hs hst ht hχ hχs hχ0 hθC
    (fun r hr Y => (ec_ref_pos hc hF hr Y).2.le)
  obtain ⟨l1, l2, l3⟩ := ec_L_int (s := s) (t := t) hp hW hs ht hf.meas hf.nonneg hb hy.cont hχ hχs hθC
  obtain ⟨K, hK⟩ := ec_ref_bounds hc ht₀ hF
  obtain ⟨t1, t2, t3, t4⟩ := ec_test hp hT hf hy hs hst ht hχ hχs hαC hβC hK
  obtain ⟨p1, _, p3⟩ := ec_transport_line hp hT hf hy hs hst ht hχ hχs hpC 0
  obtain ⟨a1, a2, a3⟩ := ec_transport_line hp hT hf hy hs hst ht hχ hχs hqC 1
  obtain ⟨b1, _, b3⟩ := ec_transport_line hp hT hf hy hs hst ht hχ hχs hqC 0
  obtain ⟨m1, m2, m3⟩ := ecM_int (s := s) (t := t) hc hs ht hF hy.cont hχ hχs
  -- the entropy at a fixed time
  have hE : ∀ r ∈ Icc t₀ T, (∫ z : Phase, χ z.1 * wEnt F y f r z) =
      (∫ z : Phase, χ z.1 * (F.θ r (y r z.1) * ecL 0 f r z)) +
      (∫ z : Phase, χ z.1 * (f r z * (ecA F r (y r z.1) + ecB F r (y r z.1) * z.2 0 + ‖z.2‖ ^ 2 / 2))) +
      ∫ x : ℝ, χ x * F.pres r (y r x) := by
    intro r hr
    rw [← (m1 r hr).2, ec_int_add3 (l3 r hr) (t1 r hr) (m1 r hr).1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ec_wEnt hc hF hr y z (hf.nonneg r hr z)]; ring
  -- the flux term
  have hflux : (∫ q in s..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * wEnt F y f q z) =
      (∫ q, q.2.2 0 * deriv χ q.2.1 * (F.θ q.1 (y q.1 q.2.1) * ecL 0 f q.1 q.2)
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 *
        (ecA F q.1 (y q.1 q.2.1) + ecB F q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, deriv χ q.2 * ecPu F q.1 (y q.1 q.2) * 1 ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    rw [← m3, ec_int_add3 l2 t3 m2]
    refine ec_iter hst ((l2.add t3).add m2) fun r hr z => ?_
    rw [ec_wEnt hc hF (hIoc r hr) y z (hf.nonneg r (hIoc r hr) z)]
    simp only [Pi.add_apply]; ring
  -- the macroscopic part
  obtain ⟨c1, c2⟩ := ec_assoc t2
  obtain ⟨d1, d2⟩ := ec_assoc l1
  have hbal : (∫ q in s..t, ∫ x : ℝ, χ x * balance F q (y q x) (fun v => f q (x, v))) =
      (∫ q, χ q.2.1 * (f q.1 q.2 *
        ((deriv (fun s' => ecA F s' (y q.1 q.2.1)) q.1 + deriv (fun s' => ecB F s' (y q.1 q.2.1)) q.1 * q.2.2 0) +
          ecV f q.1 q.2 * (deriv (ecA F q.1) (y q.1 q.2.1) + deriv (ecB F q.1) (y q.1 q.2.1) * q.2.2 0)))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2.1 * (deriv (fun s' => F.θ s' (y q.1 q.2.1)) q.1 * ecL 0 f q.1 q.2 +
        deriv (F.θ q.1) (y q.1 q.2.1) * (ecV f q.1 q.2 * ecL 0 f q.1 q.2))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2 * (deriv (fun s' => F.pres s' (y q.1 q.2)) q.1 + deriv (F.pres q.1) (y q.1 q.2) *
        (0 * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v))))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) +
      ((∫ q, χ q.2 * (deriv (fun s' => ecPu F s' (y q.1 q.2)) q.1 + deriv (ecPu F q.1) (y q.1 q.2) *
        (1 * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v))))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) -
      ∫ q, χ q.2 * (deriv (fun s' => ecPu F s' (y q.1 q.2)) q.1 + deriv (ecPu F q.1) (y q.1 q.2) *
        (0 * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v))))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) := by
    obtain ⟨h5, h6⟩ := ec_int_add5 c1 d1 p1 a1 b1
    rw [← c2, ← d2, h6]
    refine ec_iter_line (B := fun q => χ q.2 * balance F q.1 (y q.1 q.2) (fun v => f q.1 (q.2, v))) hst h5 ?_
    filter_upwards [ec_ae_velAdm_prod hf.meas (fun r hr => hf.nonneg r (hsubI hr)) (fun r hr => hb r (hsubI hr))]
      with q hq
    exact ec_balance_slice hc hF (hIoc q.1 hq.1) (y q.1 q.2) (χ q.2) hp hW hq.2
  -- the left side as an integral over the product
  have hleft : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ q (y q x)) * entProd (fun v => f q (x, v))) =
      ∫⁻ q, ENNReal.ofReal (χ q.2 * F.θ q.1 (y q.1 q.2)) * entProd (fun v => f q.1 (q.2, v))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
    have hθm := (ec_kappa_cont hθC hy.cont).1.mono hsub
    have hEm : Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v)) :=
      ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v))
        (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
    have hcm : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2 * F.θ q.1 (y q.1 q.2)))
        ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hχ.continuous.comp continuous_snd).aestronglyMeasurable.mul (ec_aesm_line hθm)).aemeasurable)
    have hprod : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (χ q.2 * F.θ q.1 (y q.1 q.2)) *
        entProd (fun v => f q.1 (q.2, v))) ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
      hcm.mul hEm.aemeasurable
    rw [lintegral_prod _ hprod, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hleft]
  refine hlog.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hE s hsT, hE t htT, hflux, hbal]
  simp only [mul_zero, integral_zero, add_zero] at p3 b3
  linarith [t4, p3, a3, b3]

end GasFollowsEuler

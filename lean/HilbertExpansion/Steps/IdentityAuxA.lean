-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.GronwallAuxA

public import GasFollowsEuler.Steps.TwoMixedIdentity

public import Mathlib.Analysis.Calculus.FDeriv.Partial

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Lemma 4.1, part A: the balance of a test function, and the velocity `u^A` as a smooth function

`id_test_gen` is the balance of a test function from the library of [L], with its three terms separated. `uA` is the velocity `u^A(t, x) = ū(t, y^A(t, x))`, extended to a
neighbourhood of the time interval. Some private tools of TwoMixedTest.lean are repeated.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Measurability -/

theorem idt_limit_measurable {α : Type*} [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S)
    {u : ℕ → α → ℝ} (hu : ∀ n, Measurable (u n)) {g : α → ℝ}
    (h : ∀ a ∈ S, Tendsto (fun n => u n a) atTop (𝓝 (g a))) : Measurable (S.indicator g) := by
  refine measurable_of_tendsto_metrizable (f := fun n => S.indicator (u n)) (fun n => (hu n).indicator hS) ?_
  rw [tendsto_pi_nhds]
  intro a
  by_cases ha : a ∈ S
  · simpa only [indicator_of_mem ha] using h a ha
  · simp only [indicator_of_notMem ha]; exact tendsto_const_nhds

theorem idt_quotient {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1))⁻¹ * (g (t + 1 / (n + 1)) - g t)) atTop (𝓝 (deriv g t)) := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  exact h1.comp h2

/-- The derivatives of `k` are measurable for the times in the interval. -/
theorem idt_deriv_measurable {t₀ T : ℝ} {k : ℝ → ℝ → ℝ → Vec3 → ℝ}
    (hkm : Measurable fun q : (ℝ × ℝ) × Phase => k q.1.1 q.2.1 q.1.2 q.2.2)
    (hkd : ∀ t ∈ Icc t₀ T, ∀ x y' v, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2 v) (t, x, y')) :
    Measurable ({q : (ℝ × ℝ) × Phase | q.1.1 ∈ Icc t₀ T}.indicator
        fun q => deriv (fun s' => k s' (q.2.1 + (s' - q.1.1) * q.2.2 0) q.1.2 q.2.2) q.1.1) ∧
      Measurable ({q : (ℝ × ℝ) × Phase | q.1.1 ∈ Icc t₀ T}.indicator
        fun q => deriv (fun y' => k q.1.1 q.2.1 y' q.2.2) q.1.2) := by
  have hS : MeasurableSet {q : (ℝ × ℝ) × Phase | q.1.1 ∈ Icc t₀ T} :=
    measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)
  constructor
  · refine idt_limit_measurable hS (u := fun n q => ((1 : ℝ) / (n + 1))⁻¹ *
      (k (q.1.1 + 1 / (n + 1)) (q.2.1 + (q.1.1 + 1 / (n + 1) - q.1.1) * q.2.2 0) q.1.2 q.2.2 -
        k q.1.1 (q.2.1 + (q.1.1 - q.1.1) * q.2.2 0) q.1.2 q.2.2)) (fun n => ?_) fun q hq => ?_
    · have h1 : Measurable fun q : (ℝ × ℝ) × Phase =>
          (((q.1.1 + 1 / ((n : ℝ) + 1), q.1.2), (q.2.1 + (q.1.1 + 1 / ((n : ℝ) + 1) - q.1.1) * q.2.2 0, q.2.2)) :
            (ℝ × ℝ) × Phase) := by fun_prop
      have h2 : Measurable fun q : (ℝ × ℝ) × Phase =>
          (((q.1.1, q.1.2), (q.2.1 + (q.1.1 - q.1.1) * q.2.2 0, q.2.2)) : (ℝ × ℝ) × Phase) := by fun_prop
      exact ((hkm.comp h1).sub (hkm.comp h2)).const_mul _
    · refine idt_quotient (g := fun s' => k s' (q.2.1 + (s' - q.1.1) * q.2.2 0) q.1.2 q.2.2) ?_
      have h1 := (hkd q.1.1 hq (q.2.1 + (q.1.1 - q.1.1) * q.2.2 0) q.1.2 q.2.2).differentiableAt one_ne_zero
      exact DifferentiableAt.comp (g := fun q' : ℝ × ℝ × ℝ => k q'.1 q'.2.1 q'.2.2 q.2.2)
        (f := fun s' : ℝ => (s', q.2.1 + (s' - q.1.1) * q.2.2 0, q.1.2)) q.1.1 h1 (by fun_prop)
  · refine idt_limit_measurable hS (u := fun n q => ((1 : ℝ) / (n + 1))⁻¹ *
      (k q.1.1 q.2.1 (q.1.2 + 1 / (n + 1)) q.2.2 - k q.1.1 q.2.1 q.1.2 q.2.2)) (fun n => ?_) fun q hq => ?_
    · have h1 : Measurable fun q : (ℝ × ℝ) × Phase =>
          (((q.1.1, q.1.2 + 1 / ((n : ℝ) + 1)), q.2) : (ℝ × ℝ) × Phase) := by fun_prop
      exact ((hkm.comp h1).sub hkm).const_mul _
    · refine idt_quotient (g := fun y' => k q.1.1 q.2.1 y' q.2.2) ?_
      have h1 := (hkd q.1.1 hq q.2.1 q.1.2 q.2.2).differentiableAt one_ne_zero
      exact DifferentiableAt.comp (g := fun q' : ℝ × ℝ × ℝ => k q'.1 q'.2.1 q'.2.2 q.2.2)
        (f := fun y' : ℝ => (q.1.1, q.2.1, y')) q.1.2 h1 (by fun_prop)

/-- The mass coordinate agrees on the time interval with a measurable function. -/
theorem idt_coord_measurable {t₀ T : ℝ} (hT : t₀ ≤ T) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ)) :
    ∃ y' : ℝ × ℝ → ℝ, Measurable y' ∧ ∀ r ∈ Icc t₀ T, ∀ x, y' (r, x) = y r x := by
  refine ⟨fun q => y (projIcc t₀ T hT q.1) q.2, ?_, fun r hr x => by
    simp only [projIcc_of_mem hT hr]⟩
  refine Continuous.measurable ?_
  have h1 : Continuous fun q : ℝ × ℝ => (((projIcc t₀ T hT q.1 : Icc t₀ T) : ℝ), q.2) :=
    (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  exact hy.comp_continuous h1 fun q => ⟨(projIcc t₀ T hT q.1).2, mem_univ _⟩

/-- A function that is continuously differentiable near each point of a set agrees near this set with a measurable function. -/
theorem id_fix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] {g : X → ℝ} {S : Set X}
    (hg : ∀ q ∈ S, ContDiffAt ℝ 1 g q) : ∃ g' : X → ℝ, Measurable g' ∧ ∀ q ∈ S, g' =ᶠ[𝓝 q] g := by
  set U := interior {q | ContinuousAt g q} with hU
  have hUo : IsOpen U := isOpen_interior
  have hSU : S ⊆ U := by
    intro q hq
    rw [hU, mem_interior_iff_mem_nhds]
    filter_upwards [(hg q hq).eventually (by simp)] with q' hq' using hq'.continuousAt
  have hcont : ContinuousOn g U := fun q hq => (interior_subset hq : ContinuousAt g q).continuousWithinAt
  classical
  refine ⟨U.piecewise g (fun _ => 0), hcont.measurable_piecewise continuousOn_const hUo.measurableSet, fun q hq => ?_⟩
  filter_upwards [hUo.mem_nhds (hSU hq)] with q' hq'
  exact Set.piecewise_eq_of_mem _ _ _ hq'

/-! ### The balance with separated terms -/

/-- The balance of `∫∫ χ f k(t, x, y(t, x), v) dv dx`, with the integrability of each term. `kt` is the derivative along the free path and `ky` the
one with respect to the mass coordinate. -/
theorem id_test_gen {p T' x₀ : ℝ} (hp : 6 < p) (hT0 : 0 ≤ T') {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T') f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T') {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {k kt ky : ℝ → ℝ → ℝ → Vec3 → ℝ} (hkm : Measurable fun q : (ℝ × ℝ) × Phase => k q.1.1 q.2.1 q.1.2 q.2.2)
    (hkd : ∀ t ∈ Icc 0 T', ∀ x y' v, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2 v) (t, x, y'))
    (hkt : ∀ t ∈ Icc 0 T', ∀ x y' (v : Vec3), deriv (fun s => k s (x + (s - t) * v 0) y' v) t = kt t x y' v)
    (hky : ∀ t ∈ Icc 0 T', ∀ x y' v, deriv (fun y'' => k t x y'' v) y' = ky t x y' v)
    {Ck : ℝ} (hkb : ∀ t ∈ Icc 0 T', ∀ x y' v, |k t x y' v| ≤ Ck * ang v ^ 2 ∧ |kt t x y' v| ≤ Ck * ang v ^ 2 ∧
      |ky t x y' v| ≤ Ck * ang v ^ 2) :
    (∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * (f r z * k r z.1 (y r z.1) z.2)) volume) ∧
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (f q.1 q.2 *
      (kt q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * ky q.1 q.2.1 (y q.1 q.2.1) q.2.2)))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ z : Phase, χ z.1 * (f t z * k t z.1 (y t z.1) z.2)) - (∫ z : Phase, χ z.1 * (f s z * k s z.1 (y s z.1) z.2)) =
      (∫ q, χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2)
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2.1 * (f q.1 q.2 *
        (kt q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * ky q.1 q.2.1 (y q.1 q.2.1) q.2.2))
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2)
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT0 hf
  obtain ⟨D, hD, hDb⟩ := ecV_ae (s := s) (t := t) hp hW hs ht hf.meas hb
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
  have hCk : 0 ≤ Ck := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hkb s hsT 0 0 0).1) (pow_pos (ang_pos _) 2)
  have hb' : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W := fun r hr => hb r (hsubI hr)
  have hf0' : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z := fun r hr => hf.nonneg r (hsubI hr)
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hVm : Measurable fun q : ℝ × Phase => ecV f q.1 q.2 := ecV_meas hf.meas
  have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
  have hone : ContinuousOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Icc s t ×ˢ univ) := continuousOn_const
  have h3 : ∀ v : Vec3, ang v ^ (3 : ℝ) = ang v * ang v ^ 2 := fun v => by rw [← (ec_pow_le3 v).2.2.2]; ring
  -- measurable versions
  obtain ⟨y', hy'm, hy'⟩ := idt_coord_measurable hT0 hy.cont
  obtain ⟨hD1, hD2⟩ := idt_deriv_measurable hkm hkd
  set S : Set ((ℝ × ℝ) × Phase) := {q | q.1.1 ∈ Icc 0 T'} with hS
  have hj : Measurable fun q : ℝ × Phase => (((q.1, y' (q.1, q.2.1)), q.2) : (ℝ × ℝ) × Phase) :=
    (measurable_fst.prodMk (hy'm.comp (by fun_prop))).prodMk (by fun_prop)
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ × Phase → ℝ, K0 = fun q => k q.1 q.2.1 (y' (q.1, q.2.1)) q.2.2 := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ × Phase → ℝ, K1 = fun q =>
    S.indicator (fun q => deriv (fun s' => k s' (q.2.1 + (s' - q.1.1) * q.2.2 0) q.1.2 q.2.2) q.1.1) ((q.1, y' (q.1, q.2.1)), q.2) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ × Phase → ℝ, K2 = fun q =>
    S.indicator (fun q => deriv (fun y' => k q.1.1 q.2.1 y' q.2.2) q.1.2) ((q.1, y' (q.1, q.2.1)), q.2) := ⟨_, rfl⟩
  have m0 : Measurable K0 := by rw [hK0]; exact hkm.comp hj
  have m1 : Measurable K1 := by rw [hK1]; exact hD1.comp hj
  have m2 : Measurable K2 := by rw [hK2]; exact hD2.comp hj
  have e0 : ∀ r ∈ Icc 0 T', ∀ z : Phase, K0 (r, z) = k r z.1 (y r z.1) z.2 := fun r hr z => by rw [hK0]; simp only [hy' r hr]
  have hmem : ∀ r ∈ Icc 0 T', ∀ (a : ℝ) (z : Phase), ((r, a), z) ∈ S := fun r hr a z => hr
  have e1' : ∀ r ∈ Icc 0 T', ∀ z : Phase, K1 (r, z) = kt r z.1 (y r z.1) z.2 := fun r hr z => by
    rw [hK1]; simp only [indicator_of_mem (hmem r hr _ _), hy' r hr]; exact hkt r hr _ _ _
  have e2' : ∀ r ∈ Icc 0 T', ∀ z : Phase, K2 (r, z) = ky r z.1 (y r z.1) z.2 := fun r hr z => by
    rw [hK2]; simp only [indicator_of_mem (hmem r hr _ _), hy' r hr]; exact hky r hr _ _ _
  set μ := (volume.restrict (Ioc s t)).prod (volume : Measure Phase) with hμ
  have hae : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 T' := by
    have h1 : ∀ᵐ q ∂μ, q.1 ∈ Ioc s t := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with q hq using hsubI (Ioc_subset_Icc_self hq)
  -- one time
  have hslice : ∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * (f r z * k r z.1 (y r z.1) z.2)) volume := by
    intro r hr
    have hm : Measurable fun z : Phase => f r z * k r z.1 (y r z.1) z.2 := by
      have h1 : Measurable fun z : Phase => K0 (r, z) := m0.comp (measurable_const.prodMk measurable_id)
      simp only [e0 r hr] at h1
      exact (ec_meas_slice hf.meas r).mul h1
    have h1 := (ecW_slice_gen (a := p - 2) (by linarith) hχ.continuous hχs (continuous_const (y := (1 : ℝ)))).int
      (h := fun z : Phase => f r z * k r z.1 (y r z.1) z.2) hm.aestronglyMeasurable (C := W * Ck) (by
        filter_upwards [ec_ae_bound hW (hb r hr)] with z hz
        have h2 : ang z.2 ^ 2 * ang z.2 ^ (-p) = ang z.2 ^ (-(p - 2)) := by
          rw [← Real.rpow_natCast (ang z.2) 2, ← Real.rpow_add (ang_pos _)]; congr 1; push_cast; ring
        rw [abs_mul]
        calc |f r z| * |k r z.1 (y r z.1) z.2| ≤ (W * ang z.2 ^ (-p)) * (Ck * ang z.2 ^ 2) :=
              mul_le_mul hz (hkb r hr _ _ _).1 (abs_nonneg _) (mul_nonneg hW (ec_rpow_nonneg _ _))
          _ = W * Ck * ang z.2 ^ (-(p - 2)) := by rw [← h2]; ring)
    simpa only [mul_one] using h1
  -- the three integrals
  have hI0 : Integrable (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2)) μ := by
    have h1 := ec_joint_Q (ψ := K0) hp hW hCk hf.meas hf0' hb' hχ.continuous hχs hone m0 (fun r hr => Eventually.of_forall fun z => by
      rw [e0 r (hsubI hr)]; exact (hkb r (hsubI hr) _ _ _).1)
    refine h1.congr ?_
    filter_upwards [hae] with q hq
    rw [show K0 q = K0 (q.1, q.2) from rfl, e0 q.1 hq]; ring
  have hI1 : Integrable (fun q : ℝ × Phase => χ q.2.1 * (f q.1 q.2 *
      (kt q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * ky q.1 q.2.1 (y q.1 q.2.1) q.2.2))) μ := by
    have h1 := ec_f_int (φ := fun q => K1 q + ecV f q.1 q.2 * K2 q) (C := Ck + D * Ck) hp hW hf.meas hb' hχ.continuous hχs hone
      (m1.add (hVm.mul m2)) (by positivity) (by
        filter_upwards [hae, hDb] with q hq hV
        rw [show K1 q = K1 (q.1, q.2) from rfl, show K2 q = K2 (q.1, q.2) from rfl, e1' q.1 hq, e2' q.1 hq, h3]
        obtain ⟨-, b1, b2⟩ := hkb q.1 hq q.2.1 (y q.1 q.2.1) q.2.2
        have ha := one_le_ang q.2.2
        calc _ ≤ |kt q.1 q.2.1 (y q.1 q.2.1) q.2.2| + |ecV f q.1 q.2 * ky q.1 q.2.1 (y q.1 q.2.1) q.2.2| := abs_add_le _ _
          _ ≤ Ck * ang q.2.2 ^ 2 + D * ang q.2.2 * (Ck * ang q.2.2 ^ 2) := by
              rw [abs_mul]; exact add_le_add b1 (mul_le_mul hV b2 (abs_nonneg _) (by positivity))
          _ ≤ Ck * (ang q.2.2 * ang q.2.2 ^ 2) + D * ang q.2.2 * (Ck * ang q.2.2 ^ 2) := by
              gcongr; exact le_mul_of_one_le_left (by positivity) ha
          _ = _ := by ring)
    refine h1.congr ?_
    filter_upwards [hae] with q hq
    rw [show K1 q = K1 (q.1, q.2) from rfl, show K2 q = K2 (q.1, q.2) from rfl, e1' q.1 hq, e2' q.1 hq]; ring
  have hI2 : Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2)) μ := by
    have h1 := ec_f_int (φ := fun q => q.2.2 0 * K0 q) (C := Ck) hp hW hf.meas hb' hdχ hχs.deriv hone (hv0.mul m0) hCk (by
        filter_upwards [hae] with q hq
        rw [show K0 q = K0 (q.1, q.2) from rfl, e0 q.1 hq, h3, abs_mul]
        calc _ ≤ ang q.2.2 * (Ck * ang q.2.2 ^ 2) :=
              mul_le_mul (ec_coord_le _ 0) (hkb q.1 hq _ _ _).1 (abs_nonneg _) (ang_pos _).le
          _ = _ := by ring)
    refine h1.congr ?_
    filter_upwards [hae] with q hq
    rw [show K0 q = K0 (q.1, q.2) from rfl, e0 q.1 hq]; ring
  refine ⟨hslice, hI0, hI1, hI2, ?_⟩
  have hbal := mixed_test_balance (k := k) (Ck := Ck) hp hT0 hf hy hχ hχs hkm hkd
    (fun r hr x y' v => by rw [hkt r hr, hky r hr]; exact hkb r hr x y' v) hs hst ht
  rw [hbal, ec_int_add3 hI0 hI1 hI2, intervalIntegral.integral_of_le hst]
  refine Eq.trans ?_ (integral_prod _ ((hI0.add hI1).add hI2)).symm
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hrT : r ∈ Icc 0 T' := hsubI (Ioc_subset_Icc_self hr)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  rw [hkt r hrT _ _ z.2, hky r hrT _ _ z.2]
  simp only [ecV]; ring

/-! ### The velocity `u^A` -/

/-- A function of two real variables with continuous partial derivatives is continuously differentiable. -/
theorem id_contDiff {g a b : ℝ → ℝ → ℝ} (h1 : ∀ t x, HasDerivAt (fun s => g s x) (a t x) t) (h2 : ∀ t x, HasDerivAt (g t) (b t x) x)
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b)) : ContDiff ℝ 1 (Function.uncurry g) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun q => (a q.1 q.2 • (1 : ℝ →L[ℝ] ℝ)).coprod (b q.1 q.2 • (1 : ℝ →L[ℝ] ℝ)), ?_, fun q => ?_⟩
  · have h3 : (fun q : ℝ × ℝ => (a q.1 q.2 • (1 : ℝ →L[ℝ] ℝ)).coprod (b q.1 q.2 • (1 : ℝ →L[ℝ] ℝ))) =
        fun q => Function.uncurry a q • ContinuousLinearMap.fst ℝ ℝ ℝ + Function.uncurry b q • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      funext q; ext <;> simp [Function.uncurry]
    rw [h3]
    exact (ha.smul continuous_const).add (hb.smul continuous_const)
  · have h3 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q) (f := g) (f₁ := fun t x => a t x • (1 : ℝ →L[ℝ] ℝ))
      (f₂ := fun t x => b t x • (1 : ℝ →L[ℝ] ℝ))
      (Eventually.of_forall fun v => (h1 v.1 v.2).hasFDerivAt.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry]))
      (Eventually.of_forall fun v => (h2 v.1 v.2).hasFDerivAt.congr_fderiv (by ext; simp [Function.HasUncurry.uncurry]))
      (ha.smul continuous_const).continuousAt (hb.smul continuous_const).continuousAt
    exact h3.hasFDerivAt

/-- The flux of the mass `ρ̄ ū`. -/
noncomputable def Approx.mfl (F : Approx) (t z : ℝ) : ℝ := F.ρ t z * F.u t z

/-- The mass coordinate `y^A`, extended beyond the time interval `[0, a]` by straight lines. -/
noncomputable def extY (F : Approx) (Y : ℝ → ℝ → ℝ) (a t x : ℝ) : ℝ :=
  Y (clampT a t) x - (t - clampT a t) * F.mfl (clampT a t) (Y (clampT a t) x)

/-- The velocity `u^A(t, x)`. -/
noncomputable def uA (F : Approx) (Y : ℝ → ℝ → ℝ) (a t x : ℝ) : ℝ := F.u t (extY F Y a t x)

section

variable {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}

theorem extY_eq {a t : ℝ} (ht : t ∈ Icc 0 a) (x : ℝ) : extY F Y a t x = Y t x := by
  unfold extY; rw [clampT_eq ht, sub_self, zero_mul, sub_zero]

theorem uA_eq {a t : ℝ} (ht : t ∈ Icc 0 a) (x : ℝ) : uA F Y a t x = F.u t (Y t x) := by unfold uA; rw [extY_eq ht]

/-- The fields are twice continuously differentiable on the strip. -/
theorem id_fields (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (z : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry F.ρ) (t, z) ∧ ContDiffAt ℝ 2 (Function.uncurry F.u) (t, z) ∧
      ContDiffAt ℝ 2 (Function.uncurry F.θ) (t, z) ∧ ContDiffAt ℝ 2 (Function.uncurry F.mfl) (t, z) := by
  have h0 : 0 < F.τ t z := (inv_pos.mpr (by linarith [hF.good.one_le_K])).trans_le (hF.box_τ t ht z).1
  have h1 : ContDiffAt ℝ 2 (Function.uncurry F.ρ) (t, z) := (hF.smooth_τ t ht z).inv h0.ne'
  exact ⟨h1, hF.smooth_u t ht z, hF.smooth_θ t ht z, h1.mul (hF.smooth_u t ht z)⟩

/-- The partial derivatives of a smooth function are continuous along `y^A`, with the time cut off. -/
theorem id_along (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {g : ℝ → ℝ → ℝ}
    (hg : ∀ t ∈ Icc 0 (T / ε), ∀ z, ContDiffAt ℝ 2 (Function.uncurry g) (t, z)) :
    Continuous (fun q : ℝ × ℝ => g (clampT (T / ε) q.1) (Y (clampT (T / ε) q.1) q.2)) ∧
      Continuous (fun q : ℝ × ℝ => deriv (g (clampT (T / ε) q.1)) (Y (clampT (T / ε) q.1) q.2)) := by
  have hT : 0 ≤ T / ε := (div_pos hF.T_pos hF.ε_pos).le
  obtain ⟨h1, -, h3⟩ := ec_kappa_cont (k := g) (fun t ht z => (hg t ht z).of_le (by norm_num)) (massMap_continuousOn hF hY)
  have h4 : Continuous fun q : ℝ × ℝ => (clampT (T / ε) q.1, q.2) := ((clampT_continuous _).comp continuous_fst).prodMk continuous_snd
  exact ⟨h1.comp_continuous h4 fun q => ⟨clampT_mem hT _, mem_univ _⟩, h3.comp_continuous h4 fun q => ⟨clampT_mem hT _, mem_univ _⟩⟩

theorem extY_time (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) (t x : ℝ) :
    HasDerivAt (fun s => extY F Y (T / ε) s x) (-F.mfl (clampT (T / ε) t) (Y (clampT (T / ε) t) x)) t := by
  have hT : 0 < T / ε := div_pos hF.T_pos hF.ε_pos
  obtain ⟨a, ha⟩ : ∃ a, a = T / ε := ⟨_, rfl⟩
  rw [← ha] at hT hY ⊢
  have h0a : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, hT.le⟩
  have haa : a ∈ Icc 0 a := ⟨hT.le, le_rfl⟩
  -- the three pieces
  have hline : ∀ (c s : ℝ), HasDerivAt (fun s => Y c x - (s - c) * F.mfl c (Y c x)) (-F.mfl c (Y c x)) s := fun c s => by
    have h1 := (((hasDerivAt_id' s).sub_const c).mul_const (F.mfl c (Y c x))).const_sub (Y c x)
    simpa using h1
  have p1 : ∀ s ≤ 0, HasDerivWithinAt (fun s => extY F Y a s x) (-F.mfl 0 (Y 0 x)) (Iic 0) s := fun s hs => by
    refine (hline 0 s).hasDerivWithinAt.congr (fun w hw => ?_) ?_
    all_goals unfold extY
    · have : clampT a w = 0 := by unfold clampT; rw [min_eq_right ((show w ≤ 0 from hw).trans hT.le), max_eq_left (show w ≤ 0 from hw)]
      rw [this]
    · have : clampT a s = 0 := by unfold clampT; rw [min_eq_right (hs.trans hT.le), max_eq_left hs]
      rw [this]
  have p3 : ∀ s, a ≤ s → HasDerivWithinAt (fun s => extY F Y a s x) (-F.mfl a (Y a x)) (Ici a) s := fun s hs => by
    refine (hline a s).hasDerivWithinAt.congr (fun w hw => ?_) ?_
    all_goals unfold extY
    · have : clampT a w = a := by unfold clampT; rw [min_eq_left (show a ≤ w from hw), max_eq_right hT.le]
      rw [this]
    · have : clampT a s = a := by unfold clampT; rw [min_eq_left hs, max_eq_right hT.le]
      rw [this]
  have p2 : ∀ s ∈ Icc 0 a, HasDerivWithinAt (fun s => extY F Y a s x) (-F.mfl s (Y s x)) (Icc 0 a) s := fun s hs =>
    (hY.time s hs x).congr (fun w hw => extY_eq hw x) (extY_eq hs x)
  rcases lt_trichotomy t 0 with h | h | h
  · have e : clampT a t = 0 := by unfold clampT; rw [min_eq_right (h.le.trans hT.le), max_eq_left h.le]
    rw [e]; exact (p1 t h.le).hasDerivAt (Iic_mem_nhds h)
  · subst h
    rw [clampT_eq h0a]
    have h1 := (p1 0 le_rfl).union (p2 0 h0a)
    refine h1.hasDerivAt ?_
    filter_upwards [Iio_mem_nhds hT] with w hw
    rcases le_total w 0 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2, le_of_lt hw⟩
  · rcases lt_trichotomy t a with h' | h' | h'
    · rw [clampT_eq ⟨h.le, h'.le⟩]; exact (p2 t ⟨h.le, h'.le⟩).hasDerivAt (Icc_mem_nhds h h')
    · subst h'
      rw [clampT_eq haa]
      have h1 := (p2 t haa).union (p3 t le_rfl)
      refine h1.hasDerivAt ?_
      filter_upwards [Ioi_mem_nhds hT] with w hw
      rcases le_total w t with h2 | h2
      · exact Or.inl ⟨le_of_lt hw, h2⟩
      · exact Or.inr h2
    · have e : clampT a t = a := by unfold clampT; rw [min_eq_left h'.le, max_eq_right hT.le]
      rw [e]; exact (p3 t h'.le).hasDerivAt (Ici_mem_nhds h')

theorem extY_space (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) (t x : ℝ) :
    HasDerivAt (extY F Y (T / ε) t) (F.ρ (clampT (T / ε) t) (Y (clampT (T / ε) t) x) - (t - clampT (T / ε) t) *
      (deriv (F.mfl (clampT (T / ε) t)) (Y (clampT (T / ε) t) x) * F.ρ (clampT (T / ε) t) (Y (clampT (T / ε) t) x))) x := by
  have hT : 0 ≤ T / ε := (div_pos hF.T_pos hF.ε_pos).le
  have hc := clampT_mem hT t
  have h1 := hY.space _ hc x
  have h2 : HasDerivAt (F.mfl (clampT (T / ε) t)) (deriv (F.mfl (clampT (T / ε) t)) (Y (clampT (T / ε) t) x)) (Y (clampT (T / ε) t) x) :=
    (mix_sections ((id_fields hF hc _).2.2.2.differentiableAt two_ne_zero)).2.hasDerivAt
  exact h1.sub ((h2.comp x h1).const_mul _)

/-- The extended mass coordinate is continuously differentiable. -/
theorem extY_contDiff (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) :
    ContDiff ℝ 1 (Function.uncurry (extY F Y (T / ε))) := by
  obtain ⟨m1, m2⟩ := id_along hF hY (g := F.mfl) fun t ht z => (id_fields hF ht z).2.2.2
  obtain ⟨r1, -⟩ := id_along hF hY (g := F.ρ) fun t ht z => (id_fields hF ht z).1
  have hc : Continuous fun q : ℝ × ℝ => q.1 - clampT (T / ε) q.1 := continuous_fst.sub ((clampT_continuous _).comp continuous_fst)
  exact id_contDiff (extY_time hF hY) (extY_space hF hY) m1.neg (r1.sub (hc.mul (m2.mul r1)))

/-- `u^A` is continuously differentiable near the strip. -/
theorem uA_smooth (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (uA F Y (T / ε))) (t, x) := by
  have h1 : ContDiffAt ℝ 1 (Function.uncurry F.u) (t, extY F Y (T / ε) t x) := (hF.smooth_u t ht _).of_le (by norm_num)
  exact ContDiffAt.comp (g := Function.uncurry F.u) (f := fun q : ℝ × ℝ => (q.1, Function.uncurry (extY F Y (T / ε)) q)) (t, x) h1
    (contDiffAt_fst.prodMk (extY_contDiff hF hY).contDiffAt)

/-- The derivatives of `u^A`: `∂_t u^A = 𝖺 - u^A 𝖻` and `∂_x u^A = 𝖻`. -/
theorem uA_deriv (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x : ℝ) :
    deriv (fun s => uA F Y (T / ε) s x) t = F.acc t (Y t x) - F.u t (Y t x) * F.ux t (Y t x) ∧
      deriv (uA F Y (T / ε) t) x = F.ux t (Y t x) := by
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt (Function.uncurry F.u) L (t, Y t x) :=
    ⟨_, ((hF.smooth_u t ht (Y t x)).differentiableAt two_ne_zero).hasFDerivAt⟩
  have hs := mix_sections ((hF.smooth_u t ht (Y t x)).differentiableAt two_ne_zero)
  have h1 := extY_time hF hY t x
  have h2 := extY_space hF hY t x
  rw [clampT_eq ht] at h1 h2
  have hYe := extY_eq (F := F) (Y := Y) ht x
  constructor
  · have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => ((s, extY F Y (T / ε) s x) : ℝ × ℝ)) t hL
      ((hasDerivAt_id' t).prodMk h1) (by simp only [hYe])
    have h4 : HasDerivAt (fun s => F.u s (Y t x)) (F.acc t (Y t x)) t := hs.1.hasDerivAt
    have h5 : F.acc t (Y t x) = L (1, 0) :=
      h4.unique (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, Y t x) : ℝ × ℝ)) t hL
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)))
    have h6 : deriv (F.u t) (Y t x) = L (0, 1) :=
      hs.2.hasDerivAt.unique (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((t, s) : ℝ × ℝ)) (Y t x) hL
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)))
    have h7 : deriv (fun s => uA F Y (T / ε) s x) t = _ := h3.deriv
    rw [h7, flowAux_clm _ (1, _), ← h5, ← h6]
    unfold Approx.ux Approx.mfl; ring
  · have h3 : HasDerivAt (F.u t) (deriv (F.u t) (Y t x)) (extY F Y (T / ε) t x) := by rw [hYe]; exact hs.2.hasDerivAt
    have h4 : HasDerivAt (uA F Y (T / ε) t) _ x := h3.comp x h2
    rw [h4.deriv]; unfold Approx.ux; ring

end

end HilbertExpansion

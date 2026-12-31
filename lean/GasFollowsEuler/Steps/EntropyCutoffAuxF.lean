-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.TestBalance

public import GasFollowsEuler.Steps.EntropyCutoffAuxE

public import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part F: functions of `(t, y(t, x))` and collision invariants

The balance of `∫ χ k(t, y(t, x)) dx`, and `test_balance` for `k = α + β v₁ + |v|² / 2`, where the collision term vanishes.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Moments of a Maxwellian -/

theorem ec_e1_zero : e1 0 = 1 := by simp [e1, stdBasis]

theorem ec_max_line {m0 temp : ℝ} (hm : 0 < m0) (ht : 0 < temp) (w : ℝ) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ v, |maxwellian m0 (w • e1) temp v| ≤ K * ang v ^ (-5 : ℝ)) ∧
      Integrable (maxwellian m0 (w • e1) temp) volume ∧
      Integrable (fun v : Vec3 => v 0 * maxwellian m0 (w • e1) temp v) volume ∧
      ∫ v, maxwellian m0 (w • e1) temp v = m0 ∧ ∫ v : Vec3, v 0 * maxwellian m0 (w • e1) temp v = m0 * w := by
  have hmeas : Measurable (maxwellian m0 (w • e1) temp) := by unfold maxwellian; fun_prop
  have hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ v, |maxwellian m0 (w • e1) temp v| ≤ K * ang v ^ (-5 : ℝ) := by
    obtain ⟨K, hK0, hK⟩ := maxwellian_weighted_bound 5 m0 temp (w • e1) (by norm_num) hm ht
    refine ⟨K, hK0.le, fun v => ?_⟩
    rw [abs_of_pos (maxwellian_pos hm ht _ _), Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _), mul_comm]
    exact hK v
  obtain ⟨K, hK0, hKb⟩ := hK
  have h1 : Integrable (maxwellian m0 (w • e1) temp) volume :=
    (ec_int4.const_mul K).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun v =>
      (hKb v).trans (mul_le_mul_of_nonneg_left (ec_rpow_mono (by norm_num) v) hK0))
  have hb4 : ∀ v : Vec3, ang v * (K * ang v ^ (-5 : ℝ)) = K * ang v ^ (-4 : ℝ) := fun v => by
    rw [← ec_ang_mul5]; ring
  have h2 : Integrable (fun v : Vec3 => v 0 * maxwellian m0 (w • e1) temp v) volume :=
    (ec_int4.const_mul K).mono' ((by fun_prop : Measurable fun v : Vec3 => v 0).mul hmeas).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul, ← hb4]
        exact mul_le_mul (ec_coord_le v 0) (hKb v) (abs_nonneg _) (ang_pos v).le)
  have h3 : Integrable (fun v : Vec3 => maxwellian m0 (w • e1) temp v • v) volume :=
    (ec_int4.const_mul K).mono' (hmeas.smul measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [norm_smul, Real.norm_eq_abs, ← hb4, mul_comm]
        exact mul_le_mul (norm_le_ang v) (hKb v) (abs_nonneg _) (ang_pos v).le)
  refine ⟨⟨K, hK0, hKb⟩, h1, h2, integral_maxwellian ht _, ?_⟩
  have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm h3
  have h5 : (∫ v : Vec3, maxwellian m0 (w • e1) temp v • v) 0 =
      ∫ v : Vec3, maxwellian m0 (w • e1) temp v * v 0 := by
    simpa [EuclideanSpace.proj, smul_eq_mul] using h4.symm
  rw [integral_maxwellian_smul ht, PiLp.smul_apply, PiLp.smul_apply, ec_e1_zero, smul_eq_mul, smul_eq_mul,
    mul_one] at h5
  rw [h5]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only; ring

/-! ### The balance of `∫ χ k(t, y(t, x)) dx` -/

theorem ec_transport_line {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {k : ℝ → ℝ → ℝ} (hk : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (r, y')) (w : ℝ) :
    Integrable (fun q : ℝ × ℝ => χ q.2 * (deriv (fun s' => k s' (y q.1 q.2)) q.1 +
        deriv (k q.1) (y q.1 q.2) * (w * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v)))))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × ℝ => deriv χ q.2 * k q.1 (y q.1 q.2) * w) ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ x : ℝ, χ x * k t (y t x)) - (∫ x : ℝ, χ x * k s (y s x)) =
      (∫ q, χ q.2 * (deriv (fun s' => k s' (y q.1 q.2)) q.1 +
        deriv (k q.1) (y q.1 q.2) * (w * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v))))
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ))) +
      ∫ q, deriv χ q.2 * k q.1 (y q.1 q.2) * w ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
  obtain ⟨⟨K, hK0, hKb⟩, hN1, hN2, hN3, hN4⟩ := ec_max_line one_pos one_pos w
  set N := maxwellian 1 (w • e1) 1 with hN
  rw [one_mul] at hN4
  have hNm : Measurable N := by rw [hN]; unfold maxwellian; fun_prop
  have hmain := ec_transport_mul hp hT hf hy hs hst ht hχ hχs hk (h := fun _ z => N z.2) (η := fun _ _ => 0)
    (hNm.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)) hK0
    (fun r _ => Eventually.of_forall fun z => hKb z.2)
    (Eventually.of_forall fun z r _ => ⟨by simp, by simp [ecShift]⟩) (by simp)
  obtain ⟨h1, h2, h3⟩ := hmain
  obtain ⟨a1, a2⟩ := ec_assoc h1
  obtain ⟨b1, b2⟩ := ec_assoc h2
  have ea : ∀ q : ℝ × ℝ, (∫ v : Vec3, χ q.2 * (deriv (fun s' => k s' (y q.1 q.2)) q.1 * N v +
      deriv (k q.1) (y q.1 q.2) * (ecV f q.1 (q.2, v) * N v))) =
      χ q.2 * (deriv (fun s' => k s' (y q.1 q.2)) q.1 +
        deriv (k q.1) (y q.1 q.2) * (w * dens (fun v => f q.1 (q.2, v)) - massFlux (fun v => f q.1 (q.2, v)))) := by
    intro q
    set A := deriv (fun s' => k s' (y q.1 q.2)) q.1
    set B := deriv (k q.1) (y q.1 q.2)
    set ρ := dens (fun v => f q.1 (q.2, v)) with hρ
    set m := massFlux (fun v => f q.1 (q.2, v)) with hm
    have e1 : (fun v : Vec3 => χ q.2 * (A * N v + B * (ecV f q.1 (q.2, v) * N v))) =
        fun v => (χ q.2 * (A - B * m)) * N v + (χ q.2 * B * ρ) * (v 0 * N v) := by
      funext v; simp only [ecV, ← hρ, ← hm]; ring
    rw [e1, integral_add (hN1.const_mul _) (hN2.const_mul _), integral_const_mul, integral_const_mul, hN3, hN4]
    ring
  have eb : ∀ q : ℝ × ℝ, (∫ v : Vec3, v 0 * deriv χ q.2 * (k q.1 (y q.1 q.2) * N v)) =
      deriv χ q.2 * k q.1 (y q.1 q.2) * w := by
    intro q
    have e1 : (fun v : Vec3 => v 0 * deriv χ q.2 * (k q.1 (y q.1 q.2) * N v)) =
        fun v => (deriv χ q.2 * k q.1 (y q.1 q.2)) * (v 0 * N v) := by funext v; ring
    rw [e1, integral_const_mul, hN4]
  simp only [ea] at a1 a2
  simp only [eb] at b1 b2
  refine ⟨a1, b1, ?_⟩
  have ec : ∀ r, (∫ z : Phase, χ z.1 * (k r (y r z.1) * N z.2)) = ∫ x : ℝ, χ x * k r (y r x) := by
    intro r
    have e1 : (fun z : Phase => χ z.1 * (k r (y r z.1) * N z.2)) = fun z => (χ z.1 * k r (y r z.1)) * N z.2 := by
      funext z; ring
    rw [e1, Measure.volume_eq_prod, integral_prod_mul (fun x => χ x * k r (y r x)) N, hN3, mul_one]
  rw [ec, ec] at h3
  rw [h3, a2, b2]; simp

/-! ### Measurable versions -/

/-- A function that is continuously differentiable near a set agrees near this set with a measurable function. -/
theorem ec_fix {g : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hg : ∀ q ∈ S, ContDiffAt ℝ 1 g q) :
    ∃ g' : ℝ × ℝ → ℝ, Measurable g' ∧ ∀ q ∈ S, g' =ᶠ[𝓝 q] g := by
  set U := interior {q | ContinuousAt g q} with hU
  have hUo : IsOpen U := isOpen_interior
  have hSU : S ⊆ U := by
    intro q hq
    rw [hU, mem_interior_iff_mem_nhds]
    filter_upwards [(hg q hq).eventually (by simp)] with q' hq' using hq'.continuousAt
  have hcont : ContinuousOn g U := fun q hq => (interior_subset hq : ContinuousAt g q).continuousWithinAt
  classical
  refine ⟨U.piecewise g (fun _ => 0), ?_, fun q hq => ?_⟩
  · exact hcont.measurable_piecewise continuousOn_const hUo.measurableSet
  · filter_upwards [hUo.mem_nhds (hSU hq)] with q' hq'
    exact Set.piecewise_eq_of_mem _ _ _ hq'

/-! ### `test_balance` for collision invariants -/

theorem ecV_ae {p W t₀ T s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hs : t₀ ≤ s) (ht : t ≤ T) {f : ℝ → Phase → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hb : ∀ r ∈ Icc t₀ T, phaseNorm p (f r) ≤ ENNReal.ofReal W) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)),
      |ecV f q.1 q.2| ≤ D * ang q.2.2 := by
  obtain ⟨D, hD, hDb⟩ := ecV_bound hp hW hb
  refine ⟨2 * D, by positivity, ec_ae_prod (P := fun q => |ecV f q.1 q.2| ≤ 2 * D * ang q.2.2)
    (measurableSet_le (continuous_abs.measurable.comp (ecV_meas hfm))
      ((ec_ang_meas.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul (2 * D)))
    fun r hr => ?_⟩
  filter_upwards [ec_ae_phase_of_line (hDb r ⟨hs.trans hr.1.le, hr.2.trans ht⟩)] with z hz using hz.2.2 z.2

/-- `χ φ f` is integrable if `φ` grows at most like `⟨v⟩³`. -/
theorem ec_f_int {p W s t : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {f : ℝ → Phase → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hb : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ × ℝ → ℝ}
    (hc : ContinuousOn c (Icc s t ×ˢ univ)) {φ : ℝ × Phase → ℝ} (hφm : Measurable φ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), |φ q| ≤ C * ang q.2.2 ^ (3 : ℝ)) :
    Integrable (fun q : ℝ × Phase => χ q.2.1 * c (q.1, q.2.1) * (φ q * f q.1 q.2))
      ((volume.restrict (Ioc s t)).prod volume) := by
  have hbf : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)),
      |f q.1 q.2| ≤ W * ang q.2.2 ^ (-p) :=
    ec_ae_prod (P := fun q => |f q.1 q.2| ≤ W * ang q.2.2 ^ (-p))
      (measurableSet_le (continuous_abs.measurable.comp hfm)
        (((ec_ang_rpow_meas (-p)).comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2)).const_mul W))
      fun r hr => ec_ae_bound hW (hb r (Ioc_subset_Icc_self hr))
  refine (ecW_prod_gen (a := p - 3) (by linarith) hχ hχs hc).int (C := C * W)
    (h := fun q => φ q * f q.1 q.2) (hφm.mul hfm).aestronglyMeasurable ?_
  filter_upwards [hbf, hφ] with q hq1 hq2
  rw [abs_mul]
  calc |φ q| * |f q.1 q.2| ≤ (C * ang q.2.2 ^ (3 : ℝ)) * (W * ang q.2.2 ^ (-p)) :=
        mul_le_mul hq2 hq1 (abs_nonneg _) (mul_nonneg hC (ec_rpow_nonneg _ _))
    _ = C * W * (ang q.2.2 ^ (3 : ℝ) * ang q.2.2 ^ (-p)) := by ring
    _ = C * W * ang q.2.2 ^ (-(p - 3)) := by
        rw [← Real.rpow_add (ang_pos _)]; congr 2; ring

theorem ec_f_int_slice {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Phase → ℝ}
    (hgm : Measurable g) (hb : phaseNorm p g ≤ ENNReal.ofReal W)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) {c : ℝ → ℝ} (hc : Continuous c)
    {φ : Vec3 → ℝ} (hφm : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ v, |φ v| ≤ C * ang v ^ (3 : ℝ)) :
    Integrable (fun z : Phase => χ z.1 * c z.1 * (φ z.2 * g z)) volume := by
  refine (ecW_slice_gen (a := p - 3) (by linarith) hχ hχs hc).int (C := C * W)
    (h := fun z => φ z.2 * g z) ((hφm.comp measurable_snd).mul hgm).aestronglyMeasurable ?_
  filter_upwards [ec_ae_bound hW hb] with z hz
  rw [abs_mul]
  calc |φ z.2| * |g z| ≤ (C * ang z.2 ^ (3 : ℝ)) * (W * ang z.2 ^ (-p)) :=
        mul_le_mul (hφ z.2) hz (abs_nonneg _) (mul_nonneg hC (ec_rpow_nonneg _ _))
    _ = C * W * (ang z.2 ^ (3 : ℝ) * ang z.2 ^ (-p)) := by ring
    _ = C * W * ang z.2 ^ (-(p - 3)) := by
        rw [← Real.rpow_add (ang_pos _)]; congr 2; ring

theorem ec_pow_le3 (v : Vec3) : 1 ≤ ang v ^ (3 : ℝ) ∧ ang v ≤ ang v ^ (3 : ℝ) ∧ ang v ^ 2 ≤ ang v ^ (3 : ℝ) ∧
    ang v ^ 3 = ang v ^ (3 : ℝ) := by
  have h1 := one_le_ang v
  have h3 : ang v ^ (3 : ℝ) = ang v ^ 3 := by norm_cast
  rw [h3]
  refine ⟨one_le_pow₀ h1, ?_, ?_, rfl⟩
  · exact le_self_pow₀ h1 (by norm_num)
  · exact pow_le_pow_right₀ h1 (by norm_num)

theorem ec_test {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {α β : ℝ → ℝ → ℝ} (hα : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry α) (r, y'))
    (hβ : ∀ r ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry β) (r, y')) {K : ℝ}
    (hK : ∀ r ∈ Icc t₀ T, ∀ y', (|α r y'| ≤ K ∧ |β r y'| ≤ K) ∧
      (|deriv (fun s' => α s' y') r| ≤ K ∧ |deriv (fun s' => β s' y') r| ≤ K) ∧
      |deriv (α r) y'| ≤ K ∧ |deriv (β r) y'| ≤ K) :
    (∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ z.1 * (f r z *
      (α r (y r z.1) + β r (y r z.1) * z.2 0 + ‖z.2‖ ^ 2 / 2))) volume) ∧
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (f q.1 q.2 *
      ((deriv (fun s' => α s' (y q.1 q.2.1)) q.1 + deriv (fun s' => β s' (y q.1 q.2.1)) q.1 * q.2.2 0) +
        ecV f q.1 q.2 * (deriv (α q.1) (y q.1 q.2.1) + deriv (β q.1) (y q.1 q.2.1) * q.2.2 0))))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 *
      (α q.1 (y q.1 q.2.1) + β q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2)))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ z : Phase, χ z.1 * (f t z * (α t (y t z.1) + β t (y t z.1) * z.2 0 + ‖z.2‖ ^ 2 / 2))) -
      (∫ z : Phase, χ z.1 * (f s z * (α s (y s z.1) + β s (y s z.1) * z.2 0 + ‖z.2‖ ^ 2 / 2))) =
      (∫ q, χ q.2.1 * (f q.1 q.2 *
        ((deriv (fun s' => α s' (y q.1 q.2.1)) q.1 + deriv (fun s' => β s' (y q.1 q.2.1)) q.1 * q.2.2 0) +
          ecV f q.1 q.2 * (deriv (α q.1) (y q.1 q.2.1) + deriv (β q.1) (y q.1 q.2.1) * q.2.2 0)))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 *
        (α q.1 (y q.1 q.2.1) + β q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2))
            ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT hf
  obtain ⟨D, hD, hDb⟩ := ecV_ae (s := s) (t := t) hp hW hs ht hf.meas hb
  obtain ⟨ha0, hat, hay⟩ := ec_kappa_cont hα hy.cont
  obtain ⟨hb0, hbt, hby⟩ := ec_kappa_cont hβ hy.cont
  have hsubI : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs ht
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono_left hsubI
  have hb' : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W := fun r hr => hb r (hsubI hr)
  have hf0' : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z := fun r hr => hf.nonneg r (hsubI hr)
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hVm : Measurable fun q : ℝ × Phase => ecV f q.1 q.2 := ecV_meas hf.meas
  have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
  have hvn : Measurable fun q : ℝ × Phase => ‖q.2.2‖ ^ 2 / 2 := by fun_prop
  have hone : ContinuousOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Icc s t ×ˢ univ) := continuousOn_const
  have hsq : ∀ v : Vec3, ‖v‖ ^ 2 / 2 ≤ ang v ^ 2 := fun v => by rw [ang_sq]; nlinarith [sq_nonneg ‖v‖]
  have hsq0 : ∀ v : Vec3, 0 ≤ ‖v‖ ^ 2 / 2 := fun v => by positivity
  set μ := (volume.restrict (Ioc s t)).prod (volume : Measure Phase) with hμ
  -- the integrals over one time
  have hS : ∀ r ∈ Icc t₀ T, Integrable (fun z : Phase => χ z.1 * (f r z *
      (α r (y r z.1) + β r (y r z.1) * z.2 0 + ‖z.2‖ ^ 2 / 2))) volume := by
    intro r hr
    have i1 := ec_f_int_slice (φ := fun _ => 1) hp hW (ec_meas_slice hf.meas r) (hb r hr) hχ.continuous hχs
      (ec_slice_cont ha0 hr) measurable_const zero_le_one (fun v => by rw [abs_one, one_mul]; exact (ec_pow_le3 v).1)
    have i2 := ec_f_int_slice (φ := fun v => v 0) hp hW (ec_meas_slice hf.meas r) (hb r hr) hχ.continuous hχs
      (ec_slice_cont hb0 hr) (by fun_prop) zero_le_one
      (fun v => by rw [one_mul]; exact (ec_coord_le v 0).trans (ec_pow_le3 v).2.1)
    have i3 := ec_f_int_slice (φ := fun v => ‖v‖ ^ 2 / 2) hp hW (ec_meas_slice hf.meas r) (hb r hr) hχ.continuous hχs
      (continuous_const (y := (1 : ℝ))) (by fun_prop) zero_le_one
      (fun v => by rw [one_mul, abs_of_nonneg (hsq0 v)]; exact (hsq v).trans (ec_pow_le3 v).2.2.1)
    refine ((i1.add i2).add i3).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]; ring
  -- the integrals over `(t, x, v)`
  have hall : ∀ {ψ : ℝ → ℝ} {c : ℝ × ℝ → ℝ} {φ : ℝ × Phase → ℝ} (C : ℝ), Continuous ψ → HasCompactSupport ψ →
      ContinuousOn c (Icc s t ×ˢ univ) → Measurable φ → 0 ≤ C → (∀ᵐ q ∂μ, |φ q| ≤ C * ang q.2.2 ^ (3 : ℝ)) →
      Integrable (fun q : ℝ × Phase => ψ q.2.1 * c (q.1, q.2.1) * (φ q * f q.1 q.2)) μ :=
    fun C h1 h2 h3 h4 h5 h6 => ec_f_int hp hW hf.meas hb' h1 h2 h3 h4 h5 h6
  have hI1 : Integrable (fun q : ℝ × Phase => χ q.2.1 * (f q.1 q.2 *
      ((deriv (fun s' => α s' (y q.1 q.2.1)) q.1 + deriv (fun s' => β s' (y q.1 q.2.1)) q.1 * q.2.2 0) +
        ecV f q.1 q.2 * (deriv (α q.1) (y q.1 q.2.1) + deriv (β q.1) (y q.1 q.2.1) * q.2.2 0)))) μ := by
    have i1 := hall (φ := fun _ => 1) 1 hχ.continuous hχs (hat.mono hsub) measurable_const zero_le_one
      (Eventually.of_forall fun q => by rw [abs_one, one_mul]; exact (ec_pow_le3 q.2.2).1)
    have i2 := hall (φ := fun q => q.2.2 0) 1 hχ.continuous hχs (hbt.mono hsub) hv0 zero_le_one
      (Eventually.of_forall fun q => by rw [one_mul]; exact (ec_coord_le q.2.2 0).trans (ec_pow_le3 q.2.2).2.1)
    have i3 := hall (φ := fun q => ecV f q.1 q.2) D hχ.continuous hχs (hay.mono hsub) hVm hD (by
      filter_upwards [hDb] with q hq
      exact hq.trans (mul_le_mul_of_nonneg_left (ec_pow_le3 q.2.2).2.1 hD))
    have i4 := hall (φ := fun q => ecV f q.1 q.2 * q.2.2 0) D hχ.continuous hχs (hby.mono hsub) (hVm.mul hv0) hD (by
      filter_upwards [hDb] with q hq
      rw [abs_mul]
      calc |ecV f q.1 q.2| * |q.2.2 0| ≤ (D * ang q.2.2) * ang q.2.2 :=
            mul_le_mul hq (ec_coord_le _ 0) (abs_nonneg _) (mul_nonneg hD (ang_pos _).le)
        _ = D * ang q.2.2 ^ 2 := by ring
        _ ≤ D * ang q.2.2 ^ (3 : ℝ) := mul_le_mul_of_nonneg_left (ec_pow_le3 q.2.2).2.2.1 hD)
    refine (((i1.add i2).add i3).add i4).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]; ring
  have hI2 : Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 *
      (α q.1 (y q.1 q.2.1) + β q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2))) μ := by
    have i1 := hall (φ := fun q => q.2.2 0) 1 hdχ hχs.deriv (ha0.mono hsub) hv0 zero_le_one
      (Eventually.of_forall fun q => by rw [one_mul]; exact (ec_coord_le q.2.2 0).trans (ec_pow_le3 q.2.2).2.1)
    have i2 := hall (φ := fun q => q.2.2 0 * q.2.2 0) 1 hdχ hχs.deriv (hb0.mono hsub) (hv0.mul hv0) zero_le_one
      (Eventually.of_forall fun q => by
        rw [one_mul, abs_mul]
        calc |q.2.2 0| * |q.2.2 0| ≤ ang q.2.2 * ang q.2.2 :=
              mul_le_mul (ec_coord_le _ 0) (ec_coord_le _ 0) (abs_nonneg _) (ang_pos _).le
          _ = ang q.2.2 ^ 2 := by ring
          _ ≤ ang q.2.2 ^ (3 : ℝ) := (ec_pow_le3 q.2.2).2.2.1)
    have i3 := hall (φ := fun q => q.2.2 0 * (‖q.2.2‖ ^ 2 / 2)) 1 hdχ hχs.deriv hone (hv0.mul hvn) zero_le_one
      (Eventually.of_forall fun q => by
        rw [one_mul, abs_mul, abs_of_nonneg (hsq0 _)]
        calc |q.2.2 0| * (‖q.2.2‖ ^ 2 / 2) ≤ ang q.2.2 * ang q.2.2 ^ 2 :=
              mul_le_mul (ec_coord_le _ 0) (hsq _) (hsq0 _) (ang_pos _).le
          _ = ang q.2.2 ^ 3 := by ring
          _ ≤ ang q.2.2 ^ (3 : ℝ) := (ec_pow_le3 q.2.2).2.2.2.le)
    refine ((i1.add i2).add i3).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]; ring
  -- the collision term
  have hQ : Integrable (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 *
      (α q.1 (y q.1 q.2.1) + β q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2))) μ := by
    have h1a : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
    have i1 := ec_joint_Q (ψ := fun _ => 1) hp hW zero_le_one hf.meas hf0' hb' hχ.continuous hχs (ha0.mono hsub)
      measurable_const (fun r _ => Eventually.of_forall fun z => by rw [abs_one, one_mul]; exact h1a z.2)
    have i2 := ec_joint_Q (ψ := fun q => q.2.2 0) hp hW zero_le_one hf.meas hf0' hb' hχ.continuous hχs (hb0.mono hsub)
      hv0 (fun r _ => Eventually.of_forall fun z => by
        rw [one_mul]; exact (ec_coord_le z.2 0).trans (by nlinarith [one_le_ang z.2]))
    have i3 := ec_joint_Q (ψ := fun q => ‖q.2.2‖ ^ 2 / 2) hp hW zero_le_one hf.meas hf0' hb' hχ.continuous hχs hone
      hvn (fun r _ => Eventually.of_forall fun z => by rw [one_mul, abs_of_nonneg (hsq0 _)]; exact hsq z.2)
    refine ((i1.add i2).add i3).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply]; ring
  have hQ0 : ∫ q, χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 *
      (α q.1 (y q.1 q.2.1) + β q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2)) ∂μ = 0 := by
    rw [← (ec_assoc hQ).2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ec_ae_velAdm_prod hf.meas hf0' hb'] with q hq
    have h1 := (ec_invariant hp hW hq.2 (α q.1 (y q.1 q.2)) (β q.1 (y q.1 q.2)) (1 / 2)).2
    have h2 : (fun v : Vec3 => χ q.2 * (Q (fun w => f q.1 (q.2, w)) v *
        (α q.1 (y q.1 q.2) + β q.1 (y q.1 q.2) * v 0 + ‖v‖ ^ 2 / 2))) =
        fun v => χ q.2 * ((α q.1 (y q.1 q.2) + β q.1 (y q.1 q.2) * v 0 + 1 / 2 * ‖v‖ ^ 2) *
          Q (fun w => f q.1 (q.2, w)) v) := by funext v; ring
    dsimp only [Pi.zero_apply]
    rw [h2, integral_const_mul, h1, mul_zero]
  refine ⟨hS, hI1, hI2, ?_⟩
  -- `test_balance` for measurable versions of `α` and `β`
  obtain ⟨α', hα'm, hα'⟩ := ec_fix (S := Icc t₀ T ×ˢ univ) (g := Function.uncurry α) fun q hq => hα q.1 hq.1 q.2
  obtain ⟨β', hβ'm, hβ'⟩ := ec_fix (S := Icc t₀ T ×ˢ univ) (g := Function.uncurry β) fun q hq => hβ q.1 hq.1 q.2
  have hv1 : ∀ r ∈ Icc t₀ T, ∀ y', α' (r, y') = α r y' ∧ β' (r, y') = β r y' := fun r hr y' =>
    ⟨(hα' (r, y') ⟨hr, mem_univ _⟩).eq_of_nhds, (hβ' (r, y') ⟨hr, mem_univ _⟩).eq_of_nhds⟩
  have hdt : ∀ r ∈ Icc t₀ T, ∀ y' (v : Vec3),
      deriv (fun s' => α' (s', y') + β' (s', y') * v 0 + ‖v‖ ^ 2 / 2) r =
        deriv (fun s' => α s' y') r + deriv (fun s' => β s' y') r * v 0 := by
    intro r hr y' v
    have hc : ContinuousAt (fun s' : ℝ => (s', y')) r := by fun_prop
    have e1 : (fun s' => α' (s', y')) =ᶠ[𝓝 r] fun s' => α s' y' := hc.eventually (hα' (r, y') ⟨hr, mem_univ _⟩)
    have e2 : (fun s' => β' (s', y')) =ᶠ[𝓝 r] fun s' => β s' y' := hc.eventually (hβ' (r, y') ⟨hr, mem_univ _⟩)
    have d1 : DifferentiableAt ℝ (fun s' => α s' y') r :=
      ((hα r hr y').differentiableAt one_ne_zero).comp r (f := fun s' : ℝ => (s', y')) (by fun_prop)
    have d2 : DifferentiableAt ℝ (fun s' => β s' y') r :=
      ((hβ r hr y').differentiableAt one_ne_zero).comp r (f := fun s' : ℝ => (s', y')) (by fun_prop)
    have h1 := (d1.hasDerivAt.congr_of_eventuallyEq e1).add ((d2.hasDerivAt.congr_of_eventuallyEq e2).mul_const (v 0))
    exact (h1.add_const (‖v‖ ^ 2 / 2)).deriv
  have hdy : ∀ r ∈ Icc t₀ T, ∀ y' (v : Vec3),
      deriv (fun y'' => α' (r, y'') + β' (r, y'') * v 0 + ‖v‖ ^ 2 / 2) y' =
        deriv (α r) y' + deriv (β r) y' * v 0 := by
    intro r hr y' v
    have hc : ContinuousAt (fun s' : ℝ => (r, s')) y' := by fun_prop
    have e1 : (fun s' => α' (r, s')) =ᶠ[𝓝 y'] fun s' => α r s' := hc.eventually (hα' (r, y') ⟨hr, mem_univ _⟩)
    have e2 : (fun s' => β' (r, s')) =ᶠ[𝓝 y'] fun s' => β r s' := hc.eventually (hβ' (r, y') ⟨hr, mem_univ _⟩)
    have d1 : DifferentiableAt ℝ (fun s' => α r s') y' :=
      ((hα r hr y').differentiableAt one_ne_zero).comp y' (f := fun s' : ℝ => (r, s')) (by fun_prop)
    have d2 : DifferentiableAt ℝ (fun s' => β r s') y' :=
      ((hβ r hr y').differentiableAt one_ne_zero).comp y' (f := fun s' : ℝ => (r, s')) (by fun_prop)
    have h1 := (d1.hasDerivAt.congr_of_eventuallyEq e1).add ((d2.hasDerivAt.congr_of_eventuallyEq e2).mul_const (v 0))
    exact (h1.add_const (‖v‖ ^ 2 / 2)).deriv
  have hlin : ∀ (a b : ℝ) (v : Vec3), |a| ≤ K → |b| ≤ K → |a + b * v 0| ≤ (K + K) * ang v ^ 2 := by
    intro a b v h1 h2
    have hK0 : 0 ≤ K := (abs_nonneg _).trans h1
    have h3 := one_le_ang v
    have h4 : |b * v 0| ≤ K * ang v := by
      rw [abs_mul]; exact mul_le_mul h2 (ec_coord_le v 0) (abs_nonneg _) hK0
    have h5 : ang v ≤ ang v ^ 2 := by nlinarith
    have h6 : 1 ≤ ang v ^ 2 := by nlinarith
    calc |a + b * v 0| ≤ |a| + |b * v 0| := abs_add_le _ _
      _ ≤ K * ang v ^ 2 + K * ang v ^ 2 := add_le_add (h1.trans (le_mul_of_one_le_right hK0 h6))
          (h4.trans (mul_le_mul_of_nonneg_left h5 hK0))
      _ = (K + K) * ang v ^ 2 := by ring
  have hbal := test_balance (k := fun r y' v => α' (r, y') + β' (r, y') * v 0 + ‖v‖ ^ 2 / 2) (Ck := K + K + 1)
    hp hT hf hy hχ hχs
    (((hα'm.comp measurable_fst).add ((hβ'm.comp measurable_fst).mul
      (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0))).add
        (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => ‖q.2‖ ^ 2 / 2))
    (fun r hr y' v => by
      have h1 : ContDiffAt ℝ 1 α' (r, y') := (hα r hr y').congr_of_eventuallyEq (hα' (r, y') ⟨hr, mem_univ _⟩)
      have h2 : ContDiffAt ℝ 1 β' (r, y') := (hβ r hr y').congr_of_eventuallyEq (hβ' (r, y') ⟨hr, mem_univ _⟩)
      exact (h1.add (h2.mul contDiffAt_const)).add contDiffAt_const)
    (fun r hr y' v => by
      obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩ := hK r hr y'
      have hsqn := sq_nonneg (ang v)
      rw [hdt r hr y' v, hdy r hr y' v]
      dsimp only
      rw [(hv1 r hr y').1, (hv1 r hr y').2]
      refine ⟨?_, (hlin _ _ v k3 k4).trans (by nlinarith), (hlin _ _ v k5 k6).trans (by nlinarith)⟩
      calc |α r y' + β r y' * v 0 + ‖v‖ ^ 2 / 2| ≤ |α r y' + β r y' * v 0| + |‖v‖ ^ 2 / 2| := abs_add_le _ _
        _ ≤ (K + K) * ang v ^ 2 + ang v ^ 2 := by
            rw [abs_of_nonneg (hsq0 v)]; exact add_le_add (hlin _ _ v k1 k2) (hsq v)
        _ = (K + K + 1) * ang v ^ 2 := by ring)
    hs hst ht
  have hsT : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc t₀ T := ⟨hs.trans hst, ht⟩
  dsimp only at hbal
  simp only [(hv1 s hsT _).1, (hv1 s hsT _).2, (hv1 t htT _).1, (hv1 t htT _).2] at hbal
  rw [hbal]
  have hsum := ec_int_add3 hQ hI1 hI2
  rw [hQ0, zero_add] at hsum
  have hsumI : Integrable (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 *
      (α q.1 (y q.1 q.2.1) + β q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2)) +
      χ q.2.1 * (f q.1 q.2 *
        ((deriv (fun s' => α s' (y q.1 q.2.1)) q.1 + deriv (fun s' => β s' (y q.1 q.2.1)) q.1 * q.2.2 0) +
          ecV f q.1 q.2 * (deriv (α q.1) (y q.1 q.2.1) + deriv (β q.1) (y q.1 q.2.1) * q.2.2 0))) +
      q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 *
        (α q.1 (y q.1 q.2.1) + β q.1 (y q.1 q.2.1) * q.2.2 0 + ‖q.2.2‖ ^ 2 / 2))) μ := (hQ.add hI1).add hI2
  rw [hsum, integral_prod _ hsumI, intervalIntegral.integral_of_le hst]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hrT : r ∈ Icc t₀ T := hsubI (Ioc_subset_Icc_self hr)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [hdt r hrT _ z.2, hdy r hrT _ z.2, (hv1 r hrT _).1, (hv1 r hrT _).2]
  simp only [ecV]; ring

end GasFollowsEuler

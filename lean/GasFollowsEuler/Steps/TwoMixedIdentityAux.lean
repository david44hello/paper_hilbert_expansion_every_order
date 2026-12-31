-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixed

public import GasFollowsEuler.Steps.TwoMixedTest

public import GasFollowsEuler.Steps.EntropyCutoff

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Lemma 8.2: the three parts of the computation with a cut-off in space

`θ̄ h[f | M̂] = θ̄ f log f + f K + θ̄ M̂` with `K = θ̄ (s̄ + c₀ - 5/2) + ½ |v - u^E e₁|²`. The first part is in EntropyCutoffAuxE.lean. Here are the balance of
`∫∫ χ f K`, the integration by parts in `x` for `p̄ u^E`, the integrals of `θ̄ M̂`, and the algebra at one point.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The flux of the entropy and the macroscopic terms: the right side of the identity in Lemma 8.2 without the term `-θ̄ 𝔇`. -/
noncomputable def mixRate (M : MixRef) (t x y' : ℝ) (g : Vec3 → ℝ) : ℝ := mixFlux M t y' g + mixB M t x y' g

/-- `a = θ̄ (s̄ + c₀ - 5/2)`. -/
noncomputable def miA (M : MixRef) (t y : ℝ) : ℝ := M.θ t y * (M.s y + entC₀ - 5 / 2)

/-- `K = a + ½ |v - u^E e₁|²`. -/
noncomputable def miK (M : MixRef) (t x y' : ℝ) (v : Vec3) : ℝ := miA M t y' + M.u t x ^ 2 / 2 - M.u t x * v 0 + ‖v‖ ^ 2 / 2

/-- `∂_t a + (u^E - v₁) (∂_t u^E + v₁ ∂_x u^E)`, the derivative of `K` along a free path for fixed `y'`. -/
noncomputable def miD (M : MixRef) (t x y' : ℝ) (v : Vec3) : ℝ :=
  deriv (fun r => miA M r y') t + (M.u t x - v 0) * (deriv (fun r => M.u r x) t + v 0 * M.ux t x)

section

variable {C C₀ ε T : ℝ} {M : MixRef}

theorem mi_smooth_A (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (miA M)) (t, y) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ => M.s q.2 + entC₀ - 5 / 2 :=
    ((h.smooth_s.comp contDiff_snd).add contDiff_const).sub contDiff_const
  exact (h.smooth_θ ht y).mul h1.contDiffAt

theorem mi_A_t (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    deriv (fun r => miA M r y) t = -(2 / 3) * M.θ t y * M.b t y * (M.s y + entC₀ - 5 / 2) :=
  ((h.θ_t ht y).mul_const _).deriv

theorem mi_gas_eq (M : MixRef) (y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) :
    M.gas y t z = maxwellian (M.ρ t (y t z.1)) (M.u t z.1 • e1) (M.θ t (y t z.1)) z.2 := rfl

/-- The three parts of the density of the entropy. -/
theorem mi_entDens (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ → ℝ → ℝ) {f : ℝ → Phase → ℝ} (z : Phase)
    (hf0 : 0 ≤ f t z) :
    M.entDens y f t z = M.θ t (y t z.1) * ecL 0 f t z + f t z * miK M t z.1 (y t z.1) z.2 +
      M.θ t (y t z.1) * M.gas y t z := by
  have hρ := h.ρ_pos ht (y t z.1)
  have hθ := h.θ_pos ht (y t z.1)
  have hs := h.entropy ht (y t z.1)
  unfold MixRef.entDens
  rw [mi_gas_eq, ec_relDensity hf0 (maxwellian_pos hρ hθ _ _), ec_log_max hρ hθ, SFlow.norm_sub_e1_sq]
  unfold ecL miK miA entC₀
  rw [zero_mul, add_zero, hs]
  field_simp
  ring

/-- All coefficients are bounded on the strip. -/
theorem mi_bounds (h : IsMixRef C C₀ ε T M) : ∃ K ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ x y,
    |miA M t y| ≤ K ∧ |deriv (fun r => miA M r y) t| ≤ K ∧ |deriv (miA M t) y| ≤ K ∧
      |M.u t x| ≤ K ∧ |deriv (fun r => M.u r x) t| ≤ K ∧ |M.ux t x| ≤ K := by
  have hC := h.C_pos
  have hε := h.ε_pos
  -- the entropy has a bounded derivative
  obtain ⟨L, hL1, hL2⟩ := h.far_s
  have hs0 : ∀ y, |L| + 1 ≤ |y| → deriv M.s y = 0 := by
    intro y hy
    have h1 : M.s =ᶠ[𝓝 y] fun _ => M.s y := by
      have hy' : |L| < |y| := by linarith
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at hy'
        filter_upwards [lt_mem_nhds hy'] with z hz
        exact hL1 _ _ (by linarith [le_abs_self L]) (by linarith [le_abs_self L])
      · rw [abs_of_nonpos h0] at hy'
        filter_upwards [gt_mem_nhds (by linarith : y < -|L|)] with z hz
        exact hL2 _ _ (by linarith [le_abs_self L]) (by linarith [le_abs_self L])
    rw [h1.deriv_eq, deriv_const]
  obtain ⟨K₁, hK₁, hs1⟩ := mix_bounded (T := T) (L := |L| + 1) (k := fun _ y => deriv M.s y)
    (fun t _ y => ((h.smooth_s.continuous_deriv le_rfl).comp continuous_snd).continuousAt) (fun t _ y hy => hs0 y hy)
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨1, le_rfl, fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hT)⟩
  obtain ⟨K₂, hK₂⟩ := h.dθ_bdd hT
  have hK₂0 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0 ⟨le_rfl, hT⟩ 0)
  set B := C * Real.exp C with hB
  have hB0 : 0 < B := by positivity
  set c := C + |entC₀| + 5 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hsc : ∀ y, |M.s y + entC₀ - 5 / 2| ≤ c := fun y => by
    have h1 := h.box_s y
    have h2 := abs_sub (M.s y + entC₀) (5 / 2)
    have h3 := abs_add_le (M.s y) entC₀
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] at h2
    linarith
  have hθb : ∀ t ∈ Icc 0 T, ∀ y, |M.θ t y| ≤ B := fun t ht y => by
    rw [abs_of_pos (h.θ_pos ht y)]; exact (h.box ht 0 y).2.2.2.2
  refine ⟨1 + B * c + B * (C * ε) * c + (K₂ * c + B * K₁) + C + (C * ε + C * (C * ε)) + C * ε, ?_, ?_⟩
  · have : 0 ≤ B * K₁ := by positivity
    have : 0 ≤ B * (C * ε) * c := by positivity
    have : 0 ≤ K₂ * c := by positivity
    have : 0 ≤ B * c := by positivity
    have : 0 ≤ C * (C * ε) := by positivity
    have : 0 ≤ C * ε := by positivity
    linarith
  intro t ht x y
  have a1 : 0 ≤ B * K₁ := by positivity
  have a2 : 0 ≤ B * (C * ε) * c := by positivity
  have a3 : 0 ≤ K₂ * c := by positivity
  have a4 : 0 ≤ B * c := by positivity
  have a5 : 0 ≤ C * (C * ε) := by positivity
  have a6 : 0 ≤ C * ε := by positivity
  have b1 : |miA M t y| ≤ B * c := by
    unfold miA; rw [abs_mul]; exact mul_le_mul (hθb t ht y) (hsc y) (abs_nonneg _) hB0.le
  have b2 : |deriv (fun r => miA M r y) t| ≤ B * (C * ε) * c := by
    rw [mi_A_t h ht, abs_mul, abs_mul, abs_mul]
    have h1 : |(-(2 / 3) : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_pos] <;> norm_num
    calc _ ≤ 1 * B * (C * ε) * c := by
          gcongr
          · exact hθb t ht y
          · exact h.b_le t ht y
          · exact hsc y
      _ = _ := by ring
  have b3 : |deriv (miA M t) y| ≤ K₂ * c + B * K₁ := by
    have h1 : HasDerivAt (M.θ t) (M.dθ t y) y := (mix_sections ((h.smooth_θ ht y).differentiableAt one_ne_zero)).2.hasDerivAt
    have h2 : HasDerivAt M.s (deriv M.s y) y := ((h.smooth_s.differentiable one_ne_zero) y).hasDerivAt
    have h3 : HasDerivAt (miA M t) (M.dθ t y * (M.s y + entC₀ - 5 / 2) + M.θ t y * deriv M.s y) y :=
      h1.mul ((h2.add_const entC₀).sub_const (5 / 2))
    rw [h3.deriv]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hK₂ t ht y) (hsc y) (abs_nonneg _) hK₂0
    · rw [abs_mul]; exact mul_le_mul (hθb t ht y) (hs1 t ht y) (abs_nonneg _) hB0.le
  have b4 := h.box_u t ht x
  have b6 : |M.ux t x| ≤ C * ε := by rw [h.u_x t ht x]; exact h.b_le t ht _
  have b5 : |deriv (fun r => M.u r x) t| ≤ C * ε + C * (C * ε) := by
    have h1 := h.u_t t ht x
    have h2 : deriv (fun r => M.u r x) t = -M.dp t (M.yE t x) - M.u t x * M.ux t x := by linarith
    rw [h2]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]; exact h.dp_le t ht _
    · rw [abs_mul]; exact mul_le_mul b4 b6 (abs_nonneg _) hC.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The derivatives of the velocity at a point: the derivative along the line with the velocity `c`. -/
theorem mi_u_path (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (x c : ℝ) :
    HasDerivAt (fun r => M.u r (x + (r - t) * c)) (deriv (fun r => M.u r x) t + c * M.ux t x) t := by
  have hd := ((h.smooth_u t ht x).differentiableAt one_ne_zero).hasFDerivAt
  have e1 : deriv (fun r => M.u r x) t = fderiv ℝ (Function.uncurry M.u) (t, x) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => ((r, x) : ℝ × ℝ)) t hd ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).deriv
  have e2 : M.ux t x = fderiv ℝ (Function.uncurry M.u) (t, x) (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((t, x) : ℝ × ℝ)) x hd ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
  have h1 : HasDerivAt (fun r : ℝ => ((r, x + (r - t) * c) : ℝ × ℝ)) (1, c) t := by
    have h2 : HasDerivAt (fun r : ℝ => x + (r - t) * c) c t := by
      have h3 := (((hasDerivAt_id' t).sub_const t).mul_const c).const_add x
      simpa using h3
    exact (hasDerivAt_id' _).prodMk h2
  have h4 := HasFDerivAt.comp_hasDerivAt_of_eq t hd h1 (by simp)
  refine h4.congr_deriv ?_
  rw [e1, e2, flowAux_clm _ (1, c)]; ring

/-! ### The balance of the part `f K` -/

/-- The balance of `∫∫ χ f K dv dx`. -/
theorem mi_test (h : IsMixRef C C₀ ε T M) {p T' x₀ : ℝ} (hp : 6 < p) (hT' : T' ∈ Icc 0 T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T') f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T') {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) :
    (∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * (f r z * miK M r z.1 (y r z.1) z.2)) volume) ∧
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (f q.1 q.2 *
      (miD M q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * deriv (miA M q.1) (y q.1 q.2.1))))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ z : Phase, χ z.1 * (f t z * miK M t z.1 (y t z.1) z.2)) - (∫ z : Phase, χ z.1 * (f s z * miK M s z.1 (y s z.1) z.2)) =
      (∫ q, χ q.2.1 * (f q.1 q.2 *
        (miD M q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * deriv (miA M q.1) (y q.1 q.2.1)))
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2)
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have hI : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT'.2
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT0 hf
  obtain ⟨D, hD, hDb⟩ := ecV_ae (s := s) (t := t) hp hW hs ht hf.meas hb
  obtain ⟨K, hK1, hK⟩ := mi_bounds h
  have hK0 : 0 ≤ K := by linarith
  have cid : ContinuousOn (Function.uncurry fun _ x : ℝ => x) (Icc 0 T' ×ˢ univ) := continuous_snd.continuousOn
  obtain ⟨ha0, hat, hay⟩ := ec_kappa_cont (fun r hr y' => mi_smooth_A h (hI hr) y') hy.cont
  obtain ⟨hu0, hut, hux⟩ := ec_kappa_cont (fun r hr y' => h.smooth_u r (hI hr) y') cid
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hsub : Icc s t ×ˢ (univ : Set ℝ) ⊆ Icc 0 T' ×ˢ univ := prod_mono_left hsubI
  have hb' : ∀ r ∈ Icc s t, phaseNorm p (f r) ≤ ENNReal.ofReal W := fun r hr => hb r (hsubI hr)
  have hf0' : ∀ r ∈ Icc s t, ∀ z, 0 ≤ f r z := fun r hr => hf.nonneg r (hsubI hr)
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hVm : Measurable fun q : ℝ × Phase => ecV f q.1 q.2 := ecV_meas hf.meas
  have hv0 : Measurable fun q : ℝ × Phase => q.2.2 0 := by fun_prop
  have hvn : Measurable fun q : ℝ × Phase => ‖q.2.2‖ ^ 2 / 2 := by fun_prop
  have hone : ContinuousOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Icc s t ×ˢ univ) := continuousOn_const
  have hsq : ∀ v : Vec3, ‖v‖ ^ 2 / 2 ≤ ang v ^ 2 := fun v => by rw [ang_sq]; nlinarith [sq_nonneg ‖v‖]
  have hsq0 : ∀ v : Vec3, 0 ≤ ‖v‖ ^ 2 / 2 := fun v => by positivity
  -- the coefficients of `1` and of `v₁` in `K`
  have hc0 : ContinuousOn (fun q : ℝ × ℝ => miA M q.1 (y q.1 q.2) + M.u q.1 q.2 ^ 2 / 2) (Icc 0 T' ×ˢ univ) :=
    ha0.add ((hu0.pow 2).div_const 2)
  have hc1 : ContinuousOn (fun q : ℝ × ℝ => -M.u q.1 q.2) (Icc 0 T' ×ˢ univ) := hu0.neg
  -- the coefficients of `1`, `v₁` and `v₁²` in `D`
  have hd0 : ContinuousOn (fun q : ℝ × ℝ => deriv (fun r => miA M r (y q.1 q.2)) q.1 +
      M.u q.1 q.2 * deriv (fun r => M.u r q.2) q.1) (Icc 0 T' ×ˢ univ) := hat.add (hu0.mul hut)
  have hd1 : ContinuousOn (fun q : ℝ × ℝ => -deriv (fun r => M.u r q.2) q.1 + M.u q.1 q.2 * M.ux q.1 q.2) (Icc 0 T' ×ˢ univ) :=
    hut.neg.add (hu0.mul hux)
  have hd2 : ContinuousOn (fun q : ℝ × ℝ => -M.ux q.1 q.2) (Icc 0 T' ×ˢ univ) := ContinuousOn.neg hux
  set μ := (volume.restrict (Ioc s t)).prod (volume : Measure Phase) with hμ
  -- the integrals over one time
  have hS : ∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * (f r z * miK M r z.1 (y r z.1) z.2)) volume := by
    intro r hr
    have i1 := ec_f_int_slice (φ := fun _ => 1) hp hW (ec_meas_slice hf.meas r) (hb r hr) hχ.continuous hχs
      (ec_slice_cont hc0 hr) measurable_const zero_le_one (fun v => by rw [abs_one, one_mul]; exact (ec_pow_le3 v).1)
    have i2 := ec_f_int_slice (φ := fun v => v 0) hp hW (ec_meas_slice hf.meas r) (hb r hr) hχ.continuous hχs
      (ec_slice_cont hc1 hr) (by fun_prop) zero_le_one
      (fun v => by rw [one_mul]; exact (ec_coord_le v 0).trans (ec_pow_le3 v).2.1)
    have i3 := ec_f_int_slice (φ := fun v => ‖v‖ ^ 2 / 2) hp hW (ec_meas_slice hf.meas r) (hb r hr) hχ.continuous hχs
      (continuous_const (y := (1 : ℝ))) (by fun_prop) zero_le_one
      (fun v => by rw [one_mul, abs_of_nonneg (hsq0 v)]; exact (hsq v).trans (ec_pow_le3 v).2.2.1)
    refine ((i1.add i2).add i3).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, miK]; ring
  -- the integrals over `(t, x, v)`
  have hall : ∀ {ψ : ℝ → ℝ} {c : ℝ × ℝ → ℝ} {φ : ℝ × Phase → ℝ} (C : ℝ), Continuous ψ → HasCompactSupport ψ →
      ContinuousOn c (Icc s t ×ˢ univ) → Measurable φ → 0 ≤ C → (∀ᵐ q ∂μ, |φ q| ≤ C * ang q.2.2 ^ (3 : ℝ)) →
      Integrable (fun q : ℝ × Phase => ψ q.2.1 * c (q.1, q.2.1) * (φ q * f q.1 q.2)) μ :=
    fun C h1 h2 h3 h4 h5 h6 => ec_f_int hp hW hf.meas hb' h1 h2 h3 h4 h5 h6
  have hvv : ∀ q : ℝ × Phase, |q.2.2 0 * q.2.2 0| ≤ 1 * ang q.2.2 ^ (3 : ℝ) := fun q => by
    rw [one_mul, abs_mul]
    calc |q.2.2 0| * |q.2.2 0| ≤ ang q.2.2 * ang q.2.2 :=
          mul_le_mul (ec_coord_le _ 0) (ec_coord_le _ 0) (abs_nonneg _) (ang_pos _).le
      _ = ang q.2.2 ^ 2 := by ring
      _ ≤ ang q.2.2 ^ (3 : ℝ) := (ec_pow_le3 q.2.2).2.2.1
  have hI1 : Integrable (fun q : ℝ × Phase => χ q.2.1 * (f q.1 q.2 *
      (miD M q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * deriv (miA M q.1) (y q.1 q.2.1)))) μ := by
    have i1 := hall (φ := fun _ => 1) 1 hχ.continuous hχs (hd0.mono hsub) measurable_const zero_le_one
      (Eventually.of_forall fun q => by rw [abs_one, one_mul]; exact (ec_pow_le3 q.2.2).1)
    have i2 := hall (φ := fun q => q.2.2 0) 1 hχ.continuous hχs (hd1.mono hsub) hv0 zero_le_one
      (Eventually.of_forall fun q => by rw [one_mul]; exact (ec_coord_le q.2.2 0).trans (ec_pow_le3 q.2.2).2.1)
    have i3 := hall (φ := fun q => ecV f q.1 q.2) D hχ.continuous hχs (hay.mono hsub) hVm hD (by
      filter_upwards [hDb] with q hq
      exact hq.trans (mul_le_mul_of_nonneg_left (ec_pow_le3 q.2.2).2.1 hD))
    have i4 := hall (φ := fun q => q.2.2 0 * q.2.2 0) 1 hχ.continuous hχs (hd2.mono hsub) (hv0.mul hv0) zero_le_one
      (Eventually.of_forall hvv)
    refine (((i1.add i2).add i3).add i4).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, miD]; ring
  have hI2 : Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 *
      (f q.1 q.2 * miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2)) μ := by
    have i1 := hall (φ := fun q => q.2.2 0) 1 hdχ hχs.deriv (hc0.mono hsub) hv0 zero_le_one
      (Eventually.of_forall fun q => by rw [one_mul]; exact (ec_coord_le q.2.2 0).trans (ec_pow_le3 q.2.2).2.1)
    have i2 := hall (φ := fun q => q.2.2 0 * q.2.2 0) 1 hdχ hχs.deriv (hc1.mono hsub) (hv0.mul hv0) zero_le_one
      (Eventually.of_forall hvv)
    have i3 := hall (φ := fun q => q.2.2 0 * (‖q.2.2‖ ^ 2 / 2)) 1 hdχ hχs.deriv hone (hv0.mul hvn) zero_le_one
      (Eventually.of_forall fun q => by
        rw [one_mul, abs_mul, abs_of_nonneg (hsq0 _)]
        calc |q.2.2 0| * (‖q.2.2‖ ^ 2 / 2) ≤ ang q.2.2 * ang q.2.2 ^ 2 :=
              mul_le_mul (ec_coord_le _ 0) (hsq _) (hsq0 _) (ang_pos _).le
          _ = ang q.2.2 ^ 3 := by ring
          _ ≤ ang q.2.2 ^ (3 : ℝ) := (ec_pow_le3 q.2.2).2.2.2.le)
    refine ((i1.add i2).add i3).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, miK]; ring
  -- the collision term
  have hQ : Integrable (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 *
      miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2)) μ := by
    have h1a : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
    have i1 := ec_joint_Q (ψ := fun _ => 1) hp hW zero_le_one hf.meas hf0' hb' hχ.continuous hχs (hc0.mono hsub)
      measurable_const (fun r _ => Eventually.of_forall fun z => by rw [abs_one, one_mul]; exact h1a z.2)
    have i2 := ec_joint_Q (ψ := fun q => q.2.2 0) hp hW zero_le_one hf.meas hf0' hb' hχ.continuous hχs (hc1.mono hsub)
      hv0 (fun r _ => Eventually.of_forall fun z => by
        rw [one_mul]; exact (ec_coord_le z.2 0).trans (by nlinarith [one_le_ang z.2]))
    have i3 := ec_joint_Q (ψ := fun q => ‖q.2.2‖ ^ 2 / 2) hp hW zero_le_one hf.meas hf0' hb' hχ.continuous hχs hone
      hvn (fun r _ => Eventually.of_forall fun z => by rw [one_mul, abs_of_nonneg (hsq0 _)]; exact hsq z.2)
    refine ((i1.add i2).add i3).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, miK]; ring
  have hQ0 : ∫ q, χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2) ∂μ = 0 := by
    rw [← (ec_assoc hQ).2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ec_ae_velAdm_prod hf.meas hf0' hb'] with q hq
    have h1 := (ec_invariant hp hW hq.2 (miA M q.1 (y q.1 q.2) + M.u q.1 q.2 ^ 2 / 2) (-M.u q.1 q.2) (1 / 2)).2
    have h2 : (fun v : Vec3 => χ q.2 * (Q (fun w => f q.1 (q.2, w)) v * miK M q.1 q.2 (y q.1 q.2) v)) =
        fun v => χ q.2 * ((miA M q.1 (y q.1 q.2) + M.u q.1 q.2 ^ 2 / 2 + -M.u q.1 q.2 * v 0 + 1 / 2 * ‖v‖ ^ 2) *
          Q (fun w => f q.1 (q.2, w)) v) := by funext v; simp only [miK]; ring
    dsimp only [Pi.zero_apply]
    rw [h2, integral_const_mul, h1, mul_zero]
  refine ⟨hS, hI1, hI2, ?_⟩
  -- the balance for measurable versions of the coefficients
  obtain ⟨α', hα'm, hα'⟩ := ec_fix (S := Icc 0 T' ×ˢ univ) (g := Function.uncurry (miA M)) fun q hq => mi_smooth_A h (hI hq.1) q.2
  obtain ⟨u', hu'm, hu'⟩ := ec_fix (S := Icc 0 T' ×ˢ univ) (g := Function.uncurry M.u) fun q hq => h.smooth_u q.1 (hI hq.1) q.2
  have hv1 : ∀ r ∈ Icc 0 T', ∀ y', α' (r, y') = miA M r y' ∧ u' (r, y') = M.u r y' := fun r hr y' =>
    ⟨(hα' (r, y') ⟨hr, mem_univ _⟩).eq_of_nhds, (hu' (r, y') ⟨hr, mem_univ _⟩).eq_of_nhds⟩
  set k : ℝ → ℝ → ℝ → Vec3 → ℝ := fun r x y' v => α' (r, y') + u' (r, x) ^ 2 / 2 - u' (r, x) * v 0 + ‖v‖ ^ 2 / 2 with hk
  have hkK : ∀ r ∈ Icc 0 T', ∀ x y' v, k r x y' v = miK M r x y' v := fun r hr x y' v => by
    simp only [hk, miK]; rw [(hv1 r hr y').1, (hv1 r hr x).2]
  have hdt : ∀ r ∈ Icc 0 T', ∀ x y' (v : Vec3), deriv (fun s' => k s' (x + (s' - r) * v 0) y' v) r = miD M r x y' v := by
    intro r hr x y' v
    have hc : ContinuousAt (fun s' : ℝ => (s', y')) r := by fun_prop
    have e1 : (fun s' => α' (s', y')) =ᶠ[𝓝 r] fun s' => miA M s' y' := hc.eventually (hα' (r, y') ⟨hr, mem_univ _⟩)
    have d1 : HasDerivAt (fun s' => miA M s' y') (deriv (fun s' => miA M s' y') r) r :=
      (mix_sections ((mi_smooth_A h (hI hr) y').differentiableAt one_ne_zero)).1.hasDerivAt
    have hc2 : Tendsto (fun s' : ℝ => ((s', x + (s' - r) * v 0) : ℝ × ℝ)) (𝓝 r) (𝓝 (r, x)) := by
      have h1 : ContinuousAt (fun s' : ℝ => ((s', x + (s' - r) * v 0) : ℝ × ℝ)) r := by fun_prop
      have h2 : ((r, x + (r - r) * v 0) : ℝ × ℝ) = (r, x) := by simp
      rw [← h2]; exact h1
    have e2 : (fun s' => u' (s', x + (s' - r) * v 0)) =ᶠ[𝓝 r] fun s' => M.u s' (x + (s' - r) * v 0) :=
      hc2.eventually (hu' (r, x) ⟨hr, mem_univ _⟩)
    have d2 := (mi_u_path h (hI hr) x (v 0)).congr_of_eventuallyEq e2
    have h1 := (((d1.congr_of_eventuallyEq e1).add ((d2.pow 2).div_const 2)).sub (d2.mul_const (v 0))).add_const (‖v‖ ^ 2 / 2)
    refine (h1.congr_deriv ?_).deriv
    have h3 : u' (r, x + (r - r) * v 0) = M.u r x := by
      rw [sub_self, zero_mul, add_zero]; exact (hv1 r hr x).2
    rw [h3]; simp only [miD]; push_cast; ring
  have hdy : ∀ r ∈ Icc 0 T', ∀ x y' (v : Vec3), deriv (fun y'' => k r x y'' v) y' = deriv (miA M r) y' := by
    intro r hr x y' v
    have hc : ContinuousAt (fun s' : ℝ => (r, s')) y' := by fun_prop
    have e1 : (fun s' => α' (r, s')) =ᶠ[𝓝 y'] fun s' => miA M r s' := hc.eventually (hα' (r, y') ⟨hr, mem_univ _⟩)
    have d1 : HasDerivAt (miA M r) (deriv (miA M r) y') y' :=
      (mix_sections ((mi_smooth_A h (hI hr) y').differentiableAt one_ne_zero)).2.hasDerivAt
    exact ((((d1.congr_of_eventuallyEq e1).add_const (u' (r, x) ^ 2 / 2)).sub_const (u' (r, x) * v 0)).add_const
      (‖v‖ ^ 2 / 2)).deriv
  have hbal := mixed_test_balance (k := k) (Ck := K + 2 * K * (K + 1) + K ^ 2 + K + 1) hp hT0 hf hy hχ hχs
    ((((hα'm.comp measurable_fst).add (((hu'm.comp
      (by fun_prop : Measurable fun q : (ℝ × ℝ) × Phase => ((q.1.1, q.2.1) : ℝ × ℝ))).pow_const 2).div_const 2)).sub
      ((hu'm.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Phase => ((q.1.1, q.2.1) : ℝ × ℝ))).mul
        (by fun_prop : Measurable fun q : (ℝ × ℝ) × Phase => q.2.2 0))).add
        (by fun_prop : Measurable fun q : (ℝ × ℝ) × Phase => ‖q.2.2‖ ^ 2 / 2))
    (fun r hr x y' v => by
      have h1 : ContDiffAt ℝ 1 α' (r, y') := (mi_smooth_A h (hI hr) y').congr_of_eventuallyEq (hα' (r, y') ⟨hr, mem_univ _⟩)
      have h2 : ContDiffAt ℝ 1 u' (r, x) := (h.smooth_u r (hI hr) x).congr_of_eventuallyEq (hu' (r, x) ⟨hr, mem_univ _⟩)
      have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => α' (q.1, q.2.2)) (r, x, y') :=
        ContDiffAt.comp (g := α') (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (r, x, y') h1 (by fun_prop)
      have h4 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ => u' (q.1, q.2.1)) (r, x, y') :=
        ContDiffAt.comp (g := u') (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (r, x, y') h2 (by fun_prop)
      exact ((h3.add ((h4.pow 2).div_const 2)).sub (h4.mul contDiffAt_const)).add contDiffAt_const)
    (fun r hr x y' v => by
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hK r (hI hr) x y'
      have ha := one_le_ang v
      have hv := ec_coord_le v 0
      have hsqn : 1 ≤ ang v ^ 2 := by nlinarith
      have hle : ang v ≤ ang v ^ 2 := by nlinarith
      rw [hdt r hr x y' v, hdy r hr x y' v, hkK r hr]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : |miK M r x y' v| ≤ |miA M r y'| + |M.u r x| ^ 2 / 2 + |M.u r x| * |v 0| + ‖v‖ ^ 2 / 2 := by
          unfold miK
          calc _ ≤ |miA M r y' + M.u r x ^ 2 / 2 - M.u r x * v 0| + |‖v‖ ^ 2 / 2| := abs_add_le _ _
            _ ≤ |miA M r y' + M.u r x ^ 2 / 2| + |M.u r x * v 0| + |‖v‖ ^ 2 / 2| := by gcongr; exact abs_sub _ _
            _ ≤ |miA M r y'| + |M.u r x ^ 2 / 2| + |M.u r x * v 0| + |‖v‖ ^ 2 / 2| := by gcongr; exact abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_of_nonneg (hsq0 v), abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine h1.trans ?_
        have h2 : |M.u r x| ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) k4 2
        have h3 : |M.u r x| * |v 0| ≤ K * ang v := mul_le_mul k4 hv (abs_nonneg _) hK0
        have h4 := hsq v
        have h5 : K * ang v ≤ K * ang v ^ 2 := mul_le_mul_of_nonneg_left hle hK0
        have h6 : K ≤ K * ang v ^ 2 := le_mul_of_one_le_right hK0 hsqn
        have h7 : K ^ 2 ≤ K ^ 2 * ang v ^ 2 := le_mul_of_one_le_right (sq_nonneg K) hsqn
        have h8 : 0 ≤ 2 * K * (K + 1) * ang v ^ 2 := by positivity
        have h9 := sq_nonneg K
        nlinarith
      · unfold miD
        have h1 : |M.u r x - v 0| ≤ (K + 1) * ang v := by
          calc _ ≤ |M.u r x| + |v 0| := abs_sub _ _
            _ ≤ K * ang v + ang v := add_le_add (k4.trans (le_mul_of_one_le_right hK0 ha)) hv
            _ = _ := by ring
        have h2 : |deriv (fun r => M.u r x) r + v 0 * M.ux r x| ≤ 2 * K * ang v := by
          calc _ ≤ |deriv (fun r => M.u r x) r| + |v 0 * M.ux r x| := abs_add_le _ _
            _ ≤ K * ang v + ang v * K := by
                rw [abs_mul]
                exact add_le_add (k5.trans (le_mul_of_one_le_right hK0 ha)) (mul_le_mul hv k6 (abs_nonneg _) (by linarith))
            _ = _ := by ring
        calc _ ≤ |deriv (fun r => miA M r y') r| + |(M.u r x - v 0) * (deriv (fun r => M.u r x) r + v 0 * M.ux r x)| := abs_add_le _ _
          _ ≤ K * ang v ^ 2 + (K + 1) * ang v * (2 * K * ang v) := by
              rw [abs_mul]
              exact add_le_add (k2.trans (le_mul_of_one_le_right hK0 hsqn)) (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
          _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (ang v)), mul_nonneg hK0 (sq_nonneg (ang v)), sq_nonneg (ang v)]
      · refine k3.trans ?_
        have h6 : K ≤ K * ang v ^ 2 := le_mul_of_one_le_right hK0 hsqn
        nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (ang v)), mul_nonneg hK0 (sq_nonneg (ang v)), sq_nonneg (ang v)])
    hs hst ht
  have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T' := ⟨hs.trans hst, ht⟩
  simp only [hkK s hsT, hkK t htT] at hbal
  rw [hbal]
  have hsum := ec_int_add3 hQ hI1 hI2
  rw [hQ0, zero_add] at hsum
  have hsumI := (hQ.add hI1).add hI2
  rw [hsum, intervalIntegral.integral_of_le hst]
  have hsumI' : Integrable (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 *
      miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2) + χ q.2.1 * (f q.1 q.2 *
      (miD M q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * deriv (miA M q.1) (y q.1 q.2.1))) +
      q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * miK M q.1 q.2.1 (y q.1 q.2.1) q.2.2)) μ := hsumI
  rw [integral_prod _ hsumI']
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hrT : r ∈ Icc 0 T' := hsubI (Ioc_subset_Icc_self hr)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [hdt r hrT _ _ z.2, hdy r hrT _ _ z.2, hkK r hrT]
  simp only [ecV]; ring

end

end GasFollowsEuler

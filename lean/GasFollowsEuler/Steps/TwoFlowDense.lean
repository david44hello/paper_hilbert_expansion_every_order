-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMacro

public import GasFollowsEuler.Steps.TwoDense

public import GasFollowsEuler.Steps.TwoMixedIdentity

public import GasFollowsEuler.Steps.ScaledFlowAuxSpace

public import GasFollowsEuler.Steps.MassCoordAux

import Mathlib.Tactic

@[expose] public section

/-!
# Dense gas near a flow (Lemma 8.5)

The first theorem holds for all Maxwellians with parameters in a box, which may depend on `(t, x)`, and for every level `Λ`. Lemma 8.5, the second pass
in Section 13.4 and the lower bound in Section 13.5 use it with `Λ = ε^{-1/2}`, and Section 12 with a constant `Λ`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `ρ r_b ≤ C (1 + 𝖾)` for every gas. This is used where the gas is not very dense. -/
theorem dens_mul_radius_le {m B : ℝ} (hm : 0 < m) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      dens g * bulkRadius g ≤ K * (1 + velEnt g S.gas) := by
  obtain ⟨K₀, hK₀, h⟩ := moment_le (B := B) hm
  set b := 2 * (1 + (max 1 B) ^ 2) + 1 with hb
  have hb1 : 1 ≤ b := by rw [hb]; nlinarith [sq_nonneg (max 1 B)]
  have hb0 : 0 < b := by linarith
  refine ⟨2 * b * K₀, by nlinarith, fun S hS g hg => ?_⟩
  obtain ⟨-, hA, -⟩ := h S hS g hg
  have e0 := (velEnt_facts hm hS hg).2.1
  set A := ∫ v, ang v ^ 2 * g v
  have hd : 0 ≤ dens g := tb_dens_nonneg hg.nonneg
  have iA : Integrable fun v => ang v ^ 2 * g v := velFin_int hg (ec_ang_meas.pow_const 2) zero_le_one
    (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
  have hρA : dens g ≤ A := integral_mono hg.integrable iA fun v =>
    le_mul_of_one_le_left (hg.nonneg v) (one_le_ang_sq v)
  have hgoal : dens g * bulkRadius g ≤ 2 * b * A := by
    rcases eq_or_lt_of_le hd with h0 | h0
    · rw [← h0, zero_mul]; have : 0 ≤ A := by linarith
      positivity
    have hA0 : 0 < A := by linarith
    -- the ball
    set r := 2 * Real.sqrt (b * A / dens g) with hr
    have hq : 0 < b * A / dens g := by positivity
    have hr0 : 0 < r := by have := Real.sqrt_pos.mpr hq; positivity
    have hr2 : r ^ 2 = 4 * (b * A / dens g) := by rw [hr, mul_pow, Real.sq_sqrt hq.le]; ring
    have hu : S.u ^ 2 ≤ (max 1 B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (inBox_max hS).2.2.1 2
    have hfull : IsFull g (S.u • e1) r := by
      unfold IsFull
      have h1 := integral_add_compl (Metric.isClosed_closedBall (x := S.u • e1) (ε := r)).measurableSet hg.integrable
      have h2 : (∫ v in (Metric.closedBall (S.u • e1) r)ᶜ, g v) ≤ dens g / 4 := by
        have h3 : (∫ v in (Metric.closedBall (S.u • e1) r)ᶜ, g v) ≤
            ∫ v in (Metric.closedBall (S.u • e1) r)ᶜ, (r ^ 2)⁻¹ * b * (ang v ^ 2 * g v) := by
          refine setIntegral_mono_on hg.integrable.integrableOn (iA.const_mul _).integrableOn
            Metric.isClosed_closedBall.measurableSet.compl fun v hv => ?_
          rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hv
          have h4 : r ^ 2 ≤ ‖v - S.u • e1‖ ^ 2 := pow_le_pow_left₀ hr0.le hv.le 2
          have h5 := le_of_abs_le (centered_ang S.u v)
          have h6 : r ^ 2 ≤ b * ang v ^ 2 := by
            refine h4.trans (h5.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
            rw [hb]; linarith
          have h7 : 1 ≤ (r ^ 2)⁻¹ * (b * ang v ^ 2) := by
            rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
          calc g v ≤ (r ^ 2)⁻¹ * (b * ang v ^ 2) * g v := le_mul_of_one_le_left (hg.nonneg v) h7
            _ = _ := by ring
        refine h3.trans ((setIntegral_le_integral (iA.const_mul _) (Eventually.of_forall fun v =>
          mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hg.nonneg v)))).trans ?_)
        rw [integral_const_mul, hr2]
        refine le_of_eq ?_
        change _ * A = _
        field_simp
      change (∫ v in Metric.closedBall (S.u • e1) r, g v) + _ = dens g at h1
      linarith
    have h8 := bulkRadius_le hr0.le hfull
    have h9 : dens g * r ≤ 2 * b * A := by
      have h10 : (dens g * r) ^ 2 ≤ (2 * b * A) ^ 2 := by
        rw [mul_pow, hr2]
        calc dens g ^ 2 * (4 * (b * A / dens g)) = 4 * b * A * dens g := by field_simp
          _ ≤ 4 * b * A * (b * A) := by
              refine mul_le_mul_of_nonneg_left (hρA.trans (le_mul_of_one_le_left hA0.le hb1)) (by positivity)
          _ = _ := by ring
      exact le_of_sq_le_sq h10 (by positivity)
    exact (mul_le_mul_of_nonneg_left h8 hd).trans h9
  calc _ ≤ 2 * b * A := hgoal
    _ ≤ 2 * b * (K₀ * (1 + velEnt g S.gas)) := by gcongr
    _ = _ := by ring

/-- The level is integrable. -/
theorem levelG_int {β : ℝ} (hβ : 0 < β) (Λ : ℝ) (u₀ : Vec3) : Integrable (levelG Λ β u₀) := by
  have hθ : 0 < 1 / (2 * β) := by positivity
  have hN : 0 < (2 * Real.pi * (1 / (2 * β))) ^ (-(3 : ℝ) / 2) := by positivity
  refine ((tb_maxw_velFin one_pos hθ u₀).integrable.const_mul
    (Λ * ((2 * Real.pi * (1 / (2 * β))) ^ (-(3 : ℝ) / 2))⁻¹)).congr (Eventually.of_forall fun v => ?_)
  unfold levelG maxwellian
  simp only
  have : -‖v - u₀‖ ^ 2 / (2 * (1 / (2 * β))) = -(β * ‖v - u₀‖ ^ 2) := by field_simp
  rw [this]
  field_simp

theorem levelG_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (β : ℝ) (u₀ v : Vec3) : 0 ≤ levelG Λ β u₀ v :=
  mul_nonneg hΛ (Real.exp_pos _).le

theorem levelG_meas (Λ β : ℝ) (u₀ : Vec3) : Measurable (levelG Λ β u₀) := by
  unfold levelG; fun_prop

/-- (8.10): the mass and the energy flux of the gas above the level `Λ e^{-β |v|²}` at one point, with one `β` for all states in the box, and gas
with `ρ ≥ C Λ` has at most an eighth of its mass below this level. -/
theorem level_box {m B : ℝ} (hm : 0 < m) :
    ∃ β > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ Λ₀ ≥ (2 : ℝ), ∀ Λ ≥ Λ₀, ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      (∫⁻ v, ENNReal.ofReal (above (levelG Λ β 0) g v)) ≤ ENNReal.ofReal (K / Real.log Λ * velEnt g S.gas) ∧
      (∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) g v)) ≤ ENNReal.ofReal (K * velEnt g S.gas) ∧
      (K * Λ ≤ dens g → (∫ v, min (g v) (levelG Λ β 0 v)) ≤ dens g / 8) := by
  obtain ⟨B', hB'⟩ : ∃ B', B' = max 1 B := ⟨_, rfl⟩
  have hB1 : 1 ≤ B' := by rw [hB']; exact le_max_left _ _
  have hB0 : 0 < B' := by linarith
  obtain ⟨_, _, Cg, hCg, hbd⟩ := SFlow.box_gas_between hm hB1
  set β := (8 * B')⁻¹ with hβd
  have hβ : 0 < β := by positivity
  set N₀ := (2 * Real.pi * (2 * B')) ^ (-(3 : ℝ) / 2) with hN₀
  have hN0 : 0 < N₀ := by positivity
  have hgauss : ∀ S : State, S.InBox m B → ∀ v, S.gas v ≤ Cg * N₀ * Real.exp (-(2 * β * ‖v - 0‖ ^ 2)) := by
    intro S hS v
    refine ((hbd S (by rw [hB']; exact inBox_max hS) v).2).trans (le_of_eq ?_)
    unfold maxwellian
    rw [one_mul, hβd]
    have : -‖v - 0‖ ^ 2 / (2 * (2 * B')) = -(2 * (8 * B')⁻¹ * ‖v - 0‖ ^ 2) := by field_simp; ring
    rw [this]; ring
  obtain ⟨C, hC, Λ₀, hΛ₀, hent⟩ := level_entropy hβ (by positivity : 0 < Cg * N₀) 0
  set I := ∫ v : Vec3, levelG 1 β 0 v with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => levelG_nonneg zero_le_one _ _ _
  refine ⟨β, hβ, 2 * C + 8 * I, by linarith, Λ₀, hΛ₀, fun Λ hΛ S hS g hg => ?_⟩
  have hΛ2 : 2 ≤ Λ := hΛ₀.trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hC0 : 0 < C := by linarith
  have hlog2 : 1 / 2 ≤ Real.log Λ := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_log two_pos hΛ2
    linarith
  have hlog : 0 < Real.log Λ := by linarith
  have hsq : 1 / 2 ≤ Real.sqrt (Real.log Λ) := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨-, e0, e1⟩ := velEnt_facts hm hS hg
  have hrel : ∀ v, 0 ≤ relDensity (g v) (S.gas v) := fun v => relEntropy_integrand_nonneg (hg.nonneg v)
    (maxwellian_pos (SFlow.inBox_ρ_pos hm hS) (SFlow.inBox_θ_pos hm hS) _ _)
  have hpt : ∀ v, levelG (Λ / 2) β 0 v ≤ g v → Real.log Λ * g v ≤ C * relDensity (g v) (S.gas v) ∧
      Real.sqrt (Real.log Λ) * ((1 + ‖v‖) * g v) ≤ C * relDensity (g v) (S.gas v) := fun v hv =>
    hent Λ hΛ v (g v) (S.gas v) (maxwellian_pos (SFlow.inBox_ρ_pos hm hS) (SFlow.inBox_θ_pos hm hS) _ _) (hgauss S hS v) hv
  have hmono : ∀ v, levelG (Λ / 2) β 0 v ≤ levelG Λ β 0 v := fun v =>
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  refine ⟨?_, ?_, fun hd => ?_⟩
  · -- the mass
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (C / Real.log Λ) * ENNReal.ofReal (relDensity (g v) (S.gas v)) := by
          refine lintegral_mono fun v => ?_
          beta_reduce
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold above
          refine max_le ?_ (mul_nonneg (by positivity) (hrel v))
          rcases le_or_gt (g v) (levelG Λ β 0 v) with h1 | h1
          · exact (sub_nonpos.mpr h1).trans (mul_nonneg (by positivity) (hrel v))
          · have h2 := (hpt v ((hmono v).trans h1.le)).1
            have h3 := levelG_nonneg hΛ0.le β 0 v
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
            nlinarith
      _ = ENNReal.ofReal (C / Real.log Λ) * ENNReal.ofReal (velEnt g S.gas) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e1]
      _ = ENNReal.ofReal (C / Real.log Λ * velEnt g S.gas) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ e0)
          gcongr; linarith
  · -- the energy flux
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (2 * C) * ENNReal.ofReal (relDensity (g v) (S.gas v)) := by
          refine lintegral_mono fun v => ?_
          beta_reduce
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hv0 := norm_nonneg v
          rcases le_or_gt (g v) (levelG (Λ / 2) β 0 v) with h1 | h1
          · unfold above
            rw [max_eq_right (sub_nonpos.mpr h1), mul_zero]
            exact mul_nonneg (by positivity) (hrel v)
          · have h2 := (hpt v h1.le).2
            have h3 := levelG_nonneg (by linarith : 0 ≤ Λ / 2) β 0 v
            have h4 : above (levelG (Λ / 2) β 0) g v ≤ g v := max_le (by linarith) (hg.nonneg v)
            have h5 : (1 + ‖v‖) * above (levelG (Λ / 2) β 0) g v ≤ (1 + ‖v‖) * g v := by gcongr
            have h6 : 0 ≤ (1 + ‖v‖) * g v := mul_nonneg (by linarith) (hg.nonneg v)
            have h7 : 1 / 2 * ((1 + ‖v‖) * g v) ≤ Real.sqrt (Real.log Λ) * ((1 + ‖v‖) * g v) :=
              mul_le_mul_of_nonneg_right hsq h6
            linarith
      _ = ENNReal.ofReal (2 * C) * ENNReal.ofReal (velEnt g S.gas) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e1]
      _ = ENNReal.ofReal (2 * C * velEnt g S.gas) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) e0)
  · -- the mass below the level
    have iG := levelG_int hβ Λ 0
    have h1 : (∫ v, min (g v) (levelG Λ β 0 v)) ≤ ∫ v, levelG Λ β 0 v := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun v => le_min (hg.nonneg v) (levelG_nonneg hΛ0.le _ _ _)) iG
        (Eventually.of_forall fun v => min_le_right _ _)
    have h2 : (∫ v, levelG Λ β 0 v) = Λ * I := by
      rw [hI, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      unfold levelG; simp only; ring
    rw [h2] at h1
    have h3 : 8 * (Λ * I) ≤ dens g := by
      refine le_trans ?_ hd
      nlinarith [mul_pos hC0 hΛ0]
    linarith

/-- The bound at one point: gas that is not dense by `𝖾`, dense gas by the collisions above the level. -/
private theorem far_point {K₁ K₂ κ₀ Λ β e : ℝ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hκ : 0 < κ₀) (hΛ : 0 < Λ) {g : Vec3 → ℝ} (hg : VelFin g)
    (he : κ₀ ≤ e) (h1 : dens g * bulkRadius g ≤ K₂ * (1 + e))
    (h2 : K₁ * Λ ≤ dens g → (∫ v, min (g v) (levelG Λ β 0 v)) ≤ dens g / 8) :
    ENNReal.ofReal (dens g ^ 2 * bulkRadius g) ≤ ENNReal.ofReal (K₁ * K₂ * (1 + κ₀⁻¹) * Λ) * ENNReal.ofReal e +
      ENNReal.ofReal (128 / 7) * selfColl (above (levelG Λ β 0) g) := by
  have he0 : 0 < e := hκ.trans_le he
  rcases le_or_gt (K₁ * Λ) (dens g) with hd | hd
  · have h3 := dense_lower hg (levelG_meas Λ β 0) (levelG_nonneg hΛ.le β 0) (h2 hd)
    refine le_trans ?_ (le_add_of_nonneg_left (zero_le))
    calc _ = ENNReal.ofReal (128 / 7) * ENNReal.ofReal (7 / 128 * (dens g ^ 2 * bulkRadius g)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ (le_add_of_nonneg_right (zero_le))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd0 : 0 ≤ dens g := tb_dens_nonneg hg.nonneg
    have hr0 := bulkRadius_nonneg g
    have h4 : 1 ≤ κ₀⁻¹ * e := by rw [← div_eq_inv_mul, le_div_iff₀ hκ]; linarith
    calc dens g ^ 2 * bulkRadius g = dens g * (dens g * bulkRadius g) := by ring
      _ ≤ K₁ * Λ * (K₂ * (1 + e)) := mul_le_mul hd.le h1 (mul_nonneg hd0 hr0) (by positivity)
      _ ≤ K₁ * Λ * (K₂ * (κ₀⁻¹ * e + e)) := by gcongr
      _ = _ := by ring

/-- The entropy is the integral of the entropy at the points `x`, and measurable in the time. -/
private theorem far_tonelli {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) {S : ℝ → ℝ → State}
    (hS : Measurable fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2) :
    (∀ t, relEnt (f t) (fun z => (S t z.1).gas z.2) =
      ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f t (x, v)) ((S t x).gas v))) ∧
    (∀ t, Measurable fun x : ℝ => ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f t (x, v)) ((S t x).gas v))) ∧
    Measurable fun t => relEnt (f t) (fun z => (S t z.1).gas z.2) := by
  have h1 : Measurable fun q : ℝ × Phase => ENNReal.ofReal (relDensity (f q.1 q.2) ((S q.1 q.2.1).gas q.2.2)) :=
    (EntAux.relDensity_meas (a := fun q : ℝ × Phase => f q.1 q.2) hf hS).ennreal_ofReal
  have h2 : ∀ t, Measurable fun z : Phase => ENNReal.ofReal (relDensity (f t z) ((S t z.1).gas z.2)) := fun t =>
    h1.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun t => ?_, fun t => ?_, h1.lintegral_prod_right'⟩
  · unfold relEnt
    rw [Measure.volume_eq_prod, lintegral_prod _ (h2 t).aemeasurable]
  · exact (h2 t).lintegral_prod_right'

/-- The number of collisions of the gas that is far from the reference, `𝖾 ≥ κ₀`: with the bound `E` for the entropy it is at most
`C Λ ∫ 𝓔 + C ((E / log Λ)² + (1 + E / log Λ)² 𝖣)`. -/
theorem far_dense {m B κ₀ : ℝ} (hm : 0 < m) (hκ : 0 < κ₀) :
    ∃ K ≥ (1 : ℝ), ∃ Λ₀ ≥ (2 : ℝ), ∀ Λ ≥ Λ₀, ∀ (p t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State),
      6 < p → IsSolution 1 p t₀ (Icc t₀ T) f f₀ → Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2) →
      (∀ t ∈ Icc t₀ T, ∀ x, (S t x).InBox m B) → ∀ E ≥ (0 : ℝ),
      (∀ t ∈ Icc t₀ T, relEnt (f t) (fun z => (S t z.1).gas z.2) ≤ ENNReal.ofReal E) →
        (∫⁻ t in Icc t₀ T, ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas},
          ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v)))) ≤
        ENNReal.ofReal (K * Λ) * (∫⁻ t in Icc t₀ T, relEnt (f t) (fun z => (S t z.1).gas z.2)) +
          ENNReal.ofReal K * (ENNReal.ofReal ((E / Real.log Λ) ^ 2) +
            ENNReal.ofReal ((1 + E / Real.log Λ) ^ 2) * totalProd f t₀ T) := by
  obtain ⟨K₂, hK₂, hrad⟩ := dens_mul_radius_le (B := B) hm
  obtain ⟨β, hβ, K₁, hK₁, Λ₀, hΛ₀, hlev⟩ := level_box (B := B) hm
  obtain ⟨C, hC, hden⟩ := dense_gas hβ 0
  have hK10 : 0 < K₁ := by linarith
  have hC0 : 0 < C := by linarith
  set A := K₁ * K₂ * (1 + κ₀⁻¹) with hA
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ K₁ * K₂ := one_le_mul_of_one_le_of_one_le hK₁ hK₂
    have h2 : 0 < κ₀⁻¹ := inv_pos.mpr hκ
    rw [hA]; nlinarith
  refine ⟨A + 128 / 7 * C * K₁ ^ 2, by nlinarith [mul_pos hC0 (pow_pos hK10 2)], Λ₀, hΛ₀,
    fun Λ hΛ p t₀ T f f₀ S hp hf hSm hbox E hE hent => ?_⟩
  have hΛ2 : 2 ≤ Λ := hΛ₀.trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hlog : 0 < Real.log Λ := Real.log_pos (by linarith)
  rcases lt_or_ge T t₀ with hT | hT
  · rw [Icc_eq_empty (not_le.mpr hT)]; simp
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT hf
  obtain ⟨hF1, hF2, hF3⟩ := far_tonelli hf.meas hSm
  -- almost every slice
  have hsl : ∀ t ∈ Icc t₀ T, ∀ᵐ x : ℝ, VelFin (fun v => f t (x, v)) := by
    intro t ht
    filter_upwards [MassCoordAux.velAdm_slice (ec_meas_slice hf.meas t) (hb t ht) (hf.nonneg t ht)] with x hx
    exact ⟨p, hp, W, hx⟩
  set e0 : ℝ → ℝ → ℝ≥0∞ := fun t x => ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f t (x, v)) ((S t x).gas v)) with he0
  set m₀ := K₁ * (E / Real.log Λ) with hm₀
  have hq0 : 0 ≤ E / Real.log Λ := by positivity
  have hm0 : 0 ≤ m₀ := by positivity
  -- the mass above the level
  have hmass : ∀ t ∈ Icc t₀ T, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (above (levelG Λ β 0) (fun v => f t (x, v)) v)) ≤
      ENNReal.ofReal m₀ := by
    intro t ht
    calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (K₁ / Real.log Λ) * e0 t x := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsl t ht] with x hx
          refine ((hlev Λ hΛ (S t x) (hbox t ht x) _ hx).1).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (by positivity), (velEnt_facts hm (hbox t ht x) hx).2.2]
      _ = ENNReal.ofReal (K₁ / Real.log Λ) * relEnt (f t) (fun z => (S t z.1).gas z.2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hF1 t]
      _ ≤ ENNReal.ofReal (K₁ / Real.log Λ) * ENNReal.ofReal E := by gcongr; exact hent t ht
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), hm₀]; congr 1; ring
  have hflux : ∀ t ∈ Icc t₀ T, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) (fun v => f t (x, v)) v)) ≤
      ENNReal.ofReal K₁ * relEnt (f t) (fun z => (S t z.1).gas z.2) := by
    intro t ht
    calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal K₁ * e0 t x := by
          refine lintegral_mono_ae ?_
          filter_upwards [hsl t ht] with x hx
          refine ((hlev Λ hΛ (S t x) (hbox t ht x) _ hx).2.1).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (by positivity), (velEnt_facts hm (hbox t ht x) hx).2.2]
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hF1 t]
  have hD := hden p Λ m₀ t₀ (Icc t₀ T) (Icc t₀ T) f f₀ (by linarith) (by linarith) hm0 ordConnected_Icc ⟨le_rfl, hT⟩ ordConnected_Icc
    (fun t ht => ⟨ht, ht.1⟩) hf hmass
  -- the integral over `x` at a fixed time
  have hx : ∀ t ∈ Icc t₀ T, (∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas},
      ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v)))) ≤
      ENNReal.ofReal (A * Λ) * relEnt (f t) (fun z => (S t z.1).gas z.2) +
        ENNReal.ofReal (128 / 7) * ∫⁻ x : ℝ, selfColl (above (levelG Λ β 0) (fun v => f t (x, v))) := by
    intro t ht
    have hmF : Measurable fun x : ℝ => ENNReal.ofReal (A * Λ) * e0 t x := (hF2 t).const_mul _
    have hpt : ∀ᵐ x : ℝ, κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas →
        ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v))) ≤
          ENNReal.ofReal (A * Λ) * e0 t x + ENNReal.ofReal (128 / 7) * selfColl (above (levelG Λ β 0) (fun v => f t (x, v))) := by
      filter_upwards [hsl t ht] with x hx he
      have h1 := far_point hK₁ hK₂ hκ hΛ0 hx he (hrad _ (hbox t ht x) _ hx) (hlev Λ hΛ _ (hbox t ht x) _ hx).2.2
      rwa [(velEnt_facts hm (hbox t ht x) hx).2.2] at h1
    have hind : (∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas},
        ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v)))) ≤
        ∫⁻ x : ℝ, {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas}.indicator (fun x =>
          ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v)))) x := by
      have h3 : Measurable fun x : ℝ => velEnt (fun v => f t (x, v)) (S t x).gas := by
        have h4 : Measurable fun z : Phase => relDensity (f t z) ((S t z.1).gas z.2) :=
          EntAux.relDensity_meas (ec_meas_slice hf.meas t) (hSm.comp (measurable_const.prodMk measurable_id))
        exact (h4.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
      rw [lintegral_indicator (measurableSet_le measurable_const h3)]
    refine hind.trans ?_
    calc _ ≤ ∫⁻ x : ℝ, (ENNReal.ofReal (A * Λ) * e0 t x +
          ENNReal.ofReal (128 / 7) * selfColl (above (levelG Λ β 0) (fun v => f t (x, v)))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt] with x hx
          exact indicator_apply_le' (fun h => hx h) (fun _ => zero_le)
      _ = _ := by
          rw [lintegral_add_left hmF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hF1 t]
  -- the integral over the time
  set J := ∫⁻ t in Icc t₀ T, relEnt (f t) (fun z => (S t z.1).gas z.2) with hJ
  set P := totalProd f t₀ T with hP
  have hJ2 : (∫⁻ t in Icc t₀ T, ∫⁻ x : ℝ, ∫⁻ v,
      ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) (fun v => f t (x, v)) v)) ≤ ENNReal.ofReal K₁ * J := by
    rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Icc hflux
  have hJ3 : (∫⁻ t in Icc t₀ T, ∫⁻ x : ℝ, selfColl (above (levelG Λ β 0) (fun v => f t (x, v)))) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (m₀ ^ 2) + ENNReal.ofReal ((1 + m₀) ^ 2) * P +
        ENNReal.ofReal Λ * (ENNReal.ofReal K₁ * J)) := by
    refine hD.trans ?_
    gcongr
    exact le_rfl
  calc _ ≤ ∫⁻ t in Icc t₀ T, (ENNReal.ofReal (A * Λ) * relEnt (f t) (fun z => (S t z.1).gas z.2) +
        ENNReal.ofReal (128 / 7) * ∫⁻ x : ℝ, selfColl (above (levelG Λ β 0) (fun v => f t (x, v)))) :=
        setLIntegral_mono' measurableSet_Icc hx
    _ = ENNReal.ofReal (A * Λ) * J + ENNReal.ofReal (128 / 7) *
        ∫⁻ t in Icc t₀ T, ∫⁻ x : ℝ, selfColl (above (levelG Λ β 0) (fun v => f t (x, v))) := by
        rw [lintegral_add_left (hF3.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (A * Λ) * J + ENNReal.ofReal (128 / 7) * (ENNReal.ofReal C * (ENNReal.ofReal (m₀ ^ 2) +
        ENNReal.ofReal ((1 + m₀) ^ 2) * P + ENNReal.ofReal Λ * (ENNReal.ofReal K₁ * J))) := by gcongr
    _ = ENNReal.ofReal (A * Λ + 128 / 7 * C * (Λ * K₁)) * J + (ENNReal.ofReal (128 / 7 * C * m₀ ^ 2) +
        ENNReal.ofReal (128 / 7 * C * (1 + m₀) ^ 2) * P) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 128 / 7 * C) (by positivity),
          ENNReal.ofReal_mul (p := 128 / 7 * C) (by positivity), ENNReal.ofReal_mul (p := 128 / 7 * C) (by positivity),
          ENNReal.ofReal_mul (p := 128 / 7) (by positivity), ENNReal.ofReal_mul (p := Λ) (by positivity)]
        ring
    _ ≤ _ := by
        have hK2 : K₁ ≤ K₁ ^ 2 := by nlinarith
        have hk0 : 0 ≤ 128 / 7 * C := by positivity
        have hR : ∀ K : ℝ, 0 ≤ K → ENNReal.ofReal (K * Λ) * J + ENNReal.ofReal K * (ENNReal.ofReal ((E / Real.log Λ) ^ 2) +
            ENNReal.ofReal ((1 + E / Real.log Λ) ^ 2) * P) = ENNReal.ofReal (K * Λ) * J +
              (ENNReal.ofReal (K * (E / Real.log Λ) ^ 2) + ENNReal.ofReal (K * (1 + E / Real.log Λ) ^ 2) * P) := fun K hK => by
          rw [ENNReal.ofReal_mul (p := K) (q := (E / Real.log Λ) ^ 2) hK,
            ENNReal.ofReal_mul (p := K) (q := (1 + E / Real.log Λ) ^ 2) hK]; ring
        rw [hR _ (by positivity)]
        refine add_le_add ?_ (add_le_add ?_ ?_)
        · gcongr
          calc _ = (A + 128 / 7 * C * K₁) * Λ := by ring
            _ ≤ _ := by gcongr
        · refine ENNReal.ofReal_le_ofReal ?_
          calc 128 / 7 * C * m₀ ^ 2 = 128 / 7 * C * K₁ ^ 2 * (E / Real.log Λ) ^ 2 := by rw [hm₀]; ring
            _ ≤ _ := by gcongr; linarith
        · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have h1 : (1 + m₀) ^ 2 ≤ K₁ ^ 2 * (1 + E / Real.log Λ) ^ 2 := by
            rw [← mul_pow]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            rw [hm₀, mul_add]; linarith
          calc 128 / 7 * C * (1 + m₀) ^ 2 ≤ 128 / 7 * C * (K₁ ^ 2 * (1 + E / Real.log Λ) ^ 2) := by gcongr
            _ = 128 / 7 * C * K₁ ^ 2 * (1 + E / Real.log Λ) ^ 2 := by ring
            _ ≤ _ := by gcongr; linarith

/-- The set where the mass coordinate is at most `a` and the density at least `K⁻¹` has at most the length `2 a K`. -/
theorem strip_length {r Y : ℝ → ℝ} (hrm : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hri : ∀ a b, IntervalIntegrable r volume a b)
    (hY : ∀ x x', Y x' - Y x = ∫ z in x..x', r z) (hc : Continuous Y) {K a : ℝ} (hK : 0 < K) (ha : 0 ≤ a) {A : Set ℝ}
    (hA : ∀ x ∈ A, |Y x| ≤ a) (hA2 : ∀ᵐ x : ℝ, x ∈ A → K⁻¹ ≤ r x) : volume A ≤ ENNReal.ofReal (2 * a * K) := by
  have key : ∀ n : ℕ, volume (A ∩ Icc (-(n : ℝ)) n) ≤ ENNReal.ofReal (2 * a * K) := by
    intro n
    set Z := {x : ℝ | |Y x| ≤ a} ∩ Icc (-(n : ℝ)) n with hZ
    have hZc : IsCompact Z := isCompact_Icc.inter_left (isClosed_le hc.abs continuous_const)
    have hAZ : A ∩ Icc (-(n : ℝ)) n ⊆ Z := fun x hx => ⟨hA x hx.1, hx.2⟩
    rcases Z.eq_empty_or_nonempty with h0 | h0
    · have h1 : A ∩ Icc (-(n : ℝ)) n = ∅ := subset_empty_iff.mp (hAZ.trans h0.le)
      rw [h1, measure_empty]; exact bot_le
    have hα := hZc.sInf_mem h0
    have hω := hZc.sSup_mem h0
    obtain ⟨α, hαd⟩ : ∃ α, α = sInf Z := ⟨_, rfl⟩
    obtain ⟨ω, hωd⟩ : ∃ ω, ω = sSup Z := ⟨_, rfl⟩
    have hZI : Z ⊆ Icc α ω := fun x hx => ⟨hαd ▸ csInf_le hZc.bddBelow hx, hωd ▸ le_csSup hZc.bddAbove hx⟩
    rw [← hαd] at hα
    rw [← hωd] at hω
    have hαω : α ≤ ω := (hZI hα).2
    have h1 : (∫⁻ x in Icc α ω, ENNReal.ofReal (r x)) ≤ ENNReal.ofReal (2 * a) := by
      have h2 : IntegrableOn r (Icc α ω) := (intervalIntegrable_iff_integrableOn_Icc_of_le hαω).mp (hri α ω)
      rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hr0), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hαω, ← hY]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := (abs_le.mp (show |Y α| ≤ a from hα.1)).1
      have h4 := (abs_le.mp (show |Y ω| ≤ a from hω.1)).2
      linarith
    have h5 : volume (A ∩ Icc (-(n : ℝ)) n) ≤ (volume.restrict (Icc α ω)) {x | ENNReal.ofReal K⁻¹ ≤ ENNReal.ofReal (r x)} := by
      calc _ ≤ volume (A ∩ Icc α ω) := measure_mono fun x (hx : x ∈ A ∩ Icc (-(n : ℝ)) n) => ⟨hx.1, hZI (hAZ hx)⟩
        _ = (volume.restrict (Icc α ω)) A := (Measure.restrict_apply' measurableSet_Icc).symm
        _ ≤ _ := by
            refine measure_mono_ae ?_
            filter_upwards [ae_restrict_of_ae hA2] with x hx hxA
            exact ENNReal.ofReal_le_ofReal (hx hxA)
    have h6 := mul_meas_ge_le_lintegral (μ := volume.restrict (Icc α ω)) hrm.ennreal_ofReal (ENNReal.ofReal K⁻¹)
    calc _ ≤ (volume.restrict (Icc α ω)) {x | ENNReal.ofReal K⁻¹ ≤ ENNReal.ofReal (r x)} := h5
      _ = ENNReal.ofReal K * (ENNReal.ofReal K⁻¹ * (volume.restrict (Icc α ω)) {x | ENNReal.ofReal K⁻¹ ≤ ENNReal.ofReal (r x)}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK.le, mul_inv_cancel₀ hK.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (2 * a) := by gcongr; exact h6.trans h1
      _ = _ := by rw [← ENNReal.ofReal_mul hK.le]; congr 1; ring
  have hU : A = ⋃ n : ℕ, A ∩ Icc (-(n : ℝ)) n := by
    rw [← inter_iUnion]
    refine (inter_eq_left.mpr fun x _ => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  have hmono : Monotone fun n : ℕ => A ∩ Icc (-(n : ℝ)) n := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact inter_subset_inter_right _ (Icc_subset_Icc (by linarith) hij')
  rw [hU, hmono.measure_iUnion]
  exact iSup_le key

/-- The mass coordinate of a solution at a fixed time: the density is integrable on bounded intervals. -/
theorem sol_dens {p t₀ T : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀)
    {t : ℝ} (ht : t ∈ Icc t₀ T) : (Measurable fun x : ℝ => dens (fun v => f t (x, v))) ∧ (∀ x, 0 ≤ dens (fun v => f t (x, v))) ∧
      (∀ a b, IntervalIntegrable (fun x : ℝ => dens (fun v => f t (x, v))) volume a b) ∧ ∀ᵐ x : ℝ, VelFin (fun v => f t (x, v)) := by
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT hf
  refine ⟨tb_dens_meas (F := fun x : ℝ => fun v => f t (x, v)) (ec_meas_slice hf.meas t),
    fun x => tb_dens_nonneg fun v => hf.nonneg t ht _, fun a b => SFlow.dens_intervalIntegrable hp hW (ec_meas_slice hf.meas t) (hb t ht) a b, ?_⟩
  filter_upwards [MassCoordAux.velAdm_slice (ec_meas_slice hf.meas t) (hb t ht) (hf.nonneg t ht)] with x hx
  exact ⟨p, hp, W, hx⟩

/-- The gas near the reference in the region where the flow varies: at each time the set of these `x` has at most the length `C/ε`, because the
density is at least a constant there. -/
theorem near_length {C C₀ κ₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀)
    (hκ : ∃ K₁ ≥ (1 : ℝ), ∀ S : State, S.InBox (C * Real.exp C)⁻¹ (C * Real.exp C) → ∀ g : Vec3 → ℝ, VelFin g →
      velEnt g S.gas < κ₀ → K₁⁻¹ ≤ dens g) :
    ∃ K ≥ (1 : ℝ), ∀ (ε T p T' x₀ : ℝ) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      IsMixRef C C₀ ε T M → 6 < p → T' ∈ Icc 0 T → IsSolution 1 p 0 (Icc 0 T') f f₀ → IsMassCoord 0 x₀ (Icc 0 T') f y →
        ∀ t ∈ Icc 0 T', volume {x : ℝ | |y t x| ≤ C₀ / ε ∧
          velEnt (fun v => f t (x, v)) (M.state t x (y t x)).gas < κ₀} ≤ ENNReal.ofReal (K / ε) := by
  obtain ⟨K₁, hK₁, h⟩ := hκ
  have hK0 : 0 < K₁ := by linarith
  refine ⟨2 * C₀ * K₁ + 1, by nlinarith [mul_pos hC₀ hK0], fun ε T p T' x₀ M f f₀ y hM hp hT' hf hy t ht => ?_⟩
  have hε := hM.ε_pos
  obtain ⟨h1, h2, h3, h4⟩ := sol_dens hp hT'.1 hf ht
  refine (strip_length (A := {x : ℝ | |y t x| ≤ C₀ / ε ∧ velEnt (fun v => f t (x, v)) (M.state t x (y t x)).gas < κ₀}) h1 h2 h3 (hy.space t ht) (ec_slice_cont hy.cont ht) hK0 (by positivity : 0 ≤ C₀ / ε)
    (fun x hx => hx.1) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · filter_upwards [h4] with x hx hxA
    exact h _ (hM.box ⟨ht.1, ht.2.trans hT'.2⟩ x _) _ hx hxA.2
  · rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hε]; linarith

/-- The states of the mixed reference as a measurable function of `(t, x)`. -/
theorem mix_state_field {C C₀ ε T T' : ℝ} {M : MixRef} (hM : IsMixRef C C₀ ε T M) (hT' : T' ≤ T) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T' ×ˢ univ)) :
    ∃ S : ℝ → ℝ → State, Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2) ∧
      ∀ t ∈ Icc 0 T', ∀ x, S t x = M.state t x (y t x) := by
  classical
  have hsub : ∀ t ∈ Icc 0 T', t ∈ Icc 0 T := fun t ht => ⟨ht.1, ht.2.trans hT'⟩
  set D : Set (ℝ × ℝ) := Icc 0 T' ×ˢ univ with hD
  have hDm : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
  obtain ⟨c1, -, -⟩ := ec_kappa_cont (k := M.ρ) (fun t ht y => mi_smooth_ρ hM (hsub t ht) y) hy
  obtain ⟨c2, -, -⟩ := ec_kappa_cont (k := M.θ) (fun t ht y => hM.smooth_θ (hsub t ht) y) hy
  have c3 : ContinuousOn (fun q : ℝ × ℝ => M.u q.1 q.2) D := fun q hq =>
    (hM.smooth_u q.1 (hsub _ hq.1) q.2).continuousAt.continuousWithinAt
  set S : ℝ → ℝ → State := fun t x => if (t, x) ∈ D then M.state t x (y t x) else ⟨1, 0, 1⟩ with hS
  have key : ∀ (φ : State → ℝ) (k : ℝ × ℝ → ℝ), ContinuousOn k D → (∀ q ∈ D, φ (M.state q.1 q.2 (y q.1 q.2)) = k q) →
      Measurable fun q : ℝ × ℝ => φ (S q.1 q.2) := by
    intro φ k hk he
    have h1 : Measurable (D.piecewise k fun _ => φ ⟨1, 0, 1⟩) := hk.measurable_piecewise continuousOn_const hDm
    convert h1 using 1
    funext q
    by_cases hq : q ∈ D
    · rw [piecewise_eq_of_mem _ _ _ hq, ← he q hq, hS]; simp only; rw [if_pos hq]
    · rw [piecewise_eq_of_notMem _ _ _ hq, hS]; simp only; rw [if_neg hq]
  have m1 := key State.ρ _ c1 fun q _ => rfl
  have m2 := key State.u _ c3 fun q _ => rfl
  have m3 := key State.θ _ c2 fun q _ => rfl
  refine ⟨S, ?_, fun t ht x => if_pos ⟨ht, mem_univ _⟩⟩
  have hπ : Measurable fun q : ℝ × Phase => ((q.1, q.2.1) : ℝ × ℝ) := by fun_prop
  have h1' := m1.comp hπ
  have h2' := m2.comp hπ
  have h3' := m3.comp hπ
  simp only [Function.comp_def] at h1' h2' h3'
  have h4 : Measurable fun q : ℝ × Phase => (S q.1 q.2.1).u • e1 := h2'.smul_const e1
  have h5 : Measurable fun q : ℝ × Phase => ‖q.2.2 - (S q.1 q.2.1).u • e1‖ ^ 2 :=
    (((measurable_snd.comp measurable_snd).sub h4).norm).pow_const 2
  unfold State.gas maxwellian
  exact (h1'.mul ((h3'.const_mul (2 * Real.pi)).pow_const (-(3 : ℝ) / 2))).mul
    (Real.measurable_exp.comp (h5.neg.div (h3'.const_mul 2)))

/-- **Lemma 8.5.** Here `E` is any bound for `𝓔` on the time interval. The constant depends on the constants of the reference and on `T`. -/
theorem flow_dense {C C₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (T : ℝ) :
    ∃ K ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∀ (p T' x₀ : ℝ) (M : MixRef) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      IsMixRef C C₀ ε (T / ε) M → 6 < p → T' ∈ Icc 0 (T / ε) → IsSolution 1 p 0 (Icc 0 T') f f₀ →
      IsMassCoord 0 x₀ (Icc 0 T') f y → ∀ E ≥ (0 : ℝ), (∀ t ∈ Icc 0 T', M.ent y f t ≤ ENNReal.ofReal E) →
        ENNReal.ofReal (ε ^ 2) * (∫⁻ t in Icc 0 T', ∫⁻ x in {x : ℝ | |y t x| ≤ C₀ / ε},
          ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v)))) ≤
        ENNReal.ofReal K + ENNReal.ofReal (K * ε) * (∫⁻ t in Icc 0 T', M.ent y f t) +
          ENNReal.ofReal (K * (ε * E / Real.log (1 / ε)) ^ 2) +
          ENNReal.ofReal (K * (ε + ε * E / Real.log (1 / ε)) ^ 2) * totalProd f 0 T' := by
  obtain ⟨B, hB⟩ : ∃ B, B = C * Real.exp C := ⟨_, rfl⟩
  have hC0 : 0 < C := by linarith
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith [Real.one_le_exp hC0.le]
  have hB0 : 0 < B := by linarith
  have hm : 0 < B⁻¹ := inv_pos.mpr hB0
  obtain ⟨κ₀, hκ, Kn, hKn, hnear⟩ := near_params (B := B) hm
  have hKn0 : 0 < Kn := by linarith
  obtain ⟨Kl, hKl, hlen⟩ := near_length (κ₀ := κ₀) hC hC₀ ⟨Kn, hKn, fun S hS g hg he => by
    rw [← hB] at hS; exact (hnear S hS g hg he).1.1⟩
  obtain ⟨Kf, hKf, Λ₀, hΛ₀, hfar⟩ := far_dense (B := B) hm hκ.1
  have hKl0 : 0 < Kl := by linarith
  have hKf0 : 0 < Kf := by linarith
  have hΛ00 : 0 < Λ₀ := by linarith
  set K := Kn ^ 3 * Kl * (|T| + 1) + 4 * Kf * B ^ 2 with hK
  have hK1 : 4 * Kf * B ^ 2 ≤ K := by rw [hK]; have : 0 ≤ Kn ^ 3 * Kl * (|T| + 1) := by positivity
                                      linarith
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hε₀ : (Λ₀ ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; nlinarith
  refine ⟨K, by nlinarith, (Λ₀ ^ 2)⁻¹, ⟨by positivity, by linarith⟩, fun ε hε p T' x₀ M f f₀ y hM hp hT' hf hy E hE hent => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := by linarith [hε.2]
  -- the level
  obtain ⟨Λ, hΛd⟩ : ∃ Λ, Λ = Real.sqrt ε⁻¹ := ⟨_, rfl⟩
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hΛ0 : 0 < Λ := by rw [hΛd]; exact Real.sqrt_pos.mpr hεi
  have hΛs : Λ ^ 2 = ε⁻¹ := by rw [hΛd]; exact Real.sq_sqrt hεi.le
  have hΛ : Λ₀ ≤ Λ := by
    rw [hΛd]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_inv_comm₀ (by positivity) hε0]; exact hε.2
  have hlogΛ : Real.log Λ = Real.log (1 / ε) / 2 := by
    rw [hΛd, Real.log_sqrt hεi.le, one_div]
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log (1 / ε) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hT0 : 0 ≤ T := by
    have h1 := hT'.1.trans hT'.2
    by_contra h2
    push Not at h2
    have := div_neg_of_neg_of_pos h2 hε0
    linarith
  have hTi : ∀ t ∈ Icc 0 T', t ∈ Icc 0 (T / ε) := fun t ht => ⟨ht.1, ht.2.trans hT'.2⟩
  obtain ⟨S, hSm, hSe⟩ := mix_state_field hM hT'.2 hy.cont
  have hrel : ∀ t ∈ Icc 0 T', relEnt (f t) (fun z => (S t z.1).gas z.2) ≤ ENNReal.ofReal B * M.ent y f t := by
    intro t ht
    have h1 : (fun z : Phase => (S t z.1).gas z.2) = M.gas y t := by funext z; rw [hSe t ht]; rfl
    rw [h1, hB]; exact relEnt_le_mixEnt hM (hTi t ht) y f
  have hF := hfar Λ hΛ p 0 T' f f₀ S hp hf hSm (fun t ht x => by rw [hSe t ht, hB]; exact hM.box (hTi t ht) x _) (B * E)
    (by positivity) (fun t ht => (hrel t ht).trans (by
      rw [ENNReal.ofReal_mul hB0.le]; exact mul_le_mul_right (hent t ht) _))
  set F : ℝ → ℝ → ℝ≥0∞ := fun t x => ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v))) with hFd
  set I := ∫⁻ t in Icc 0 T', M.ent y f t with hI
  set P := totalProd f 0 T' with hP
  -- the gas near the reference
  have hnr : ∀ t ∈ Icc 0 T', (∫⁻ x in {x : ℝ | |y t x| ≤ C₀ / ε}, F t x) ≤ ENNReal.ofReal (Kn ^ 3 * (Kl / ε)) +
      ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas}, F t x := by
    intro t ht
    obtain ⟨-, -, -, hv⟩ := sol_dens hp hT'.1 hf ht
    set N := {x : ℝ | |y t x| ≤ C₀ / ε ∧ velEnt (fun v => f t (x, v)) (M.state t x (y t x)).gas < κ₀} with hN
    have hsub : {x : ℝ | |y t x| ≤ C₀ / ε} ⊆ N ∪ {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas} := by
      intro x hx
      rcases lt_or_ge (velEnt (fun v => f t (x, v)) (M.state t x (y t x)).gas) κ₀ with h1 | h1
      · exact Or.inl ⟨hx, h1⟩
      · refine Or.inr ?_
        change κ₀ ≤ velEnt _ (S t x).gas
        rw [hSe t ht]; exact h1
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add_left ?_ _))
    have hNm : MeasurableSet N := by
      have h1 : Measurable (y t) := (ec_slice_cont hy.cont ht).measurable
      have h3 : Measurable fun x : ℝ => velEnt (fun v => f t (x, v)) (S t x).gas := by
        have h4 : Measurable fun z : Phase => relDensity (f t z) ((S t z.1).gas z.2) :=
          EntAux.relDensity_meas (ec_meas_slice hf.meas t) (hSm.comp (measurable_const.prodMk measurable_id))
        exact (h4.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
      have h5 : N = {x : ℝ | |y t x| ≤ C₀ / ε} ∩ {x : ℝ | velEnt (fun v => f t (x, v)) (S t x).gas < κ₀} := by
        rw [hN]; ext x; simp only [mem_setOf_eq, mem_inter_iff, hSe t ht]
      rw [h5]
      exact (measurableSet_le (continuous_abs.measurable.comp h1) measurable_const).inter (measurableSet_lt h3 measurable_const)
    calc (∫⁻ x in N, F t x) ≤ ∫⁻ _ in N, ENNReal.ofReal (Kn ^ 3) := by
          refine setLIntegral_mono_ae' hNm ?_
          filter_upwards [hv] with x hx hxN
          have h6 := hnear _ (by rw [hB]; exact hM.box (hTi t ht) x (y t x)) _ hx hxN.2
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ Kn ^ 2 * Kn := mul_le_mul (pow_le_pow_left₀ (tb_dens_nonneg hx.nonneg) h6.1.2 2) h6.2.1.2
                (bulkRadius_nonneg _) (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (Kn ^ 3) * volume N := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (Kn ^ 3) * ENNReal.ofReal (Kl / ε) := by
          gcongr; exact hlen ε (T / ε) p T' x₀ M f f₀ y hM hp hT' hf hy t ht
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  -- the integral over the time
  have hsum : (∫⁻ t in Icc 0 T', ∫⁻ x in {x : ℝ | |y t x| ≤ C₀ / ε}, F t x) ≤ ENNReal.ofReal (Kn ^ 3 * (Kl / ε) * T') +
      (ENNReal.ofReal (Kf * Λ) * (ENNReal.ofReal B * I) + ENNReal.ofReal Kf * (ENNReal.ofReal ((B * E / Real.log Λ) ^ 2) +
        ENNReal.ofReal ((1 + B * E / Real.log Λ) ^ 2) * P)) := by
    calc _ ≤ ∫⁻ t in Icc 0 T', (ENNReal.ofReal (Kn ^ 3 * (Kl / ε)) +
          ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas}, F t x) := setLIntegral_mono' measurableSet_Icc hnr
      _ = ENNReal.ofReal (Kn ^ 3 * (Kl / ε) * T') +
          ∫⁻ t in Icc 0 T', ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (S t x).gas}, F t x := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine add_le_add_right (hF.trans (add_le_add_left ?_ _)) _
          gcongr
          rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_mono' measurableSet_Icc hrel
  -- the factors
  have hεΛ : ε ^ 2 * Λ ≤ ε := by
    have h1 : ε * Λ ≤ 1 := by
      have h2 : (ε * Λ) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, hΛs, one_pow]
        have : ε ^ 2 * ε⁻¹ = ε := by field_simp
        rw [this]; exact hε1.le
      exact le_of_sq_le_sq h2 zero_le_one
    nlinarith
  have hq : B * E / Real.log Λ = 2 * B * (E / l) := by rw [hlogΛ, ← hl]; field_simp
  have hEl : 0 ≤ E / l := by positivity
  rw [← hl]
  calc _ ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (Kn ^ 3 * (Kl / ε) * T') +
      (ENNReal.ofReal (Kf * Λ) * (ENNReal.ofReal B * I) + ENNReal.ofReal Kf * (ENNReal.ofReal ((B * E / Real.log Λ) ^ 2) +
        ENNReal.ofReal ((1 + B * E / Real.log Λ) ^ 2) * P))) := mul_le_mul_right hsum _
    _ = ENNReal.ofReal (ε ^ 2 * (Kn ^ 3 * (Kl / ε) * T')) + (ENNReal.ofReal (ε ^ 2 * (Kf * Λ) * B) * I +
        (ENNReal.ofReal (ε ^ 2 * Kf * (B * E / Real.log Λ) ^ 2) +
          ENNReal.ofReal (ε ^ 2 * Kf * (1 + B * E / Real.log Λ) ^ 2) * P)) := by
        have hε2 : 0 ≤ ε ^ 2 := by positivity
        rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := Kn ^ 3 * (Kl / ε) * T') hε2,
          ENNReal.ofReal_mul (p := ε ^ 2 * (Kf * Λ)) (by positivity), ENNReal.ofReal_mul (p := ε ^ 2) (q := Kf * Λ) hε2,
          ENNReal.ofReal_mul (p := ε ^ 2 * Kf) (by positivity), ENNReal.ofReal_mul (p := ε ^ 2 * Kf) (by positivity),
          ENNReal.ofReal_mul (p := ε ^ 2) (q := Kf) hε2]
        ring
    _ ≤ ENNReal.ofReal K + (ENNReal.ofReal (K * ε) * I + (ENNReal.ofReal (K * (ε * E / l) ^ 2) +
        ENNReal.ofReal (K * (ε + ε * E / l) ^ 2) * P)) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (add_le_add ?_ (add_le_add (ENNReal.ofReal_le_ofReal ?_) ?_))
        · have h1 : ε * T' ≤ T := by have := (le_div_iff₀ hε0).mp hT'.2; linarith
          calc ε ^ 2 * (Kn ^ 3 * (Kl / ε) * T') = Kn ^ 3 * Kl * (ε * T') := by field_simp
            _ ≤ Kn ^ 3 * Kl * (|T| + 1) := by gcongr; linarith [le_abs_self T]
            _ ≤ K := by rw [hK]; have : 0 ≤ 4 * Kf * B ^ 2 := by positivity
                        linarith
        · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          calc ε ^ 2 * (Kf * Λ) * B = Kf * B * (ε ^ 2 * Λ) := by ring
            _ ≤ Kf * B ^ 2 * ε := by gcongr
            _ ≤ K * ε := by
                refine mul_le_mul_of_nonneg_right (le_trans ?_ hK1) hε0.le
                nlinarith [mul_pos hKf0 (pow_pos hB0 2)]
        · rw [hq]
          calc ε ^ 2 * Kf * (2 * B * (E / l)) ^ 2 = 4 * Kf * B ^ 2 * (ε * E / l) ^ 2 := by field_simp; ring
            _ ≤ _ := by gcongr
        · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          rw [hq]
          calc ε ^ 2 * Kf * (1 + 2 * B * (E / l)) ^ 2 ≤ ε ^ 2 * Kf * (2 * B * (1 + E / l)) ^ 2 := by
                gcongr; nlinarith
            _ = 4 * Kf * B ^ 2 * (ε + ε * E / l) ^ 2 := by field_simp; ring
            _ ≤ _ := by gcongr
    _ = _ := by ring

end GasFollowsEuler

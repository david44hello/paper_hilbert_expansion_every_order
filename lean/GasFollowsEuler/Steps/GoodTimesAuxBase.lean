-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.GoodTimesAuxLib

@[expose] public section

/-!
# Basic facts for Lemma 5.3

The norm of a function on the phase space, the free flow, and bounds for the Maxwellians of the states in a box.
-/

namespace GasFollowsEuler.GoodTimesAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The norm -/

lemma phaseNorm_le_iff {p W : ℝ} (hW : 0 ≤ W) {g : Phase → ℝ} :
    phaseNorm p g ≤ ENNReal.ofReal W ↔ ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g z| ≤ W := by
  unfold phaseNorm
  constructor
  · intro h
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))] with z hz
    exact (ENNReal.ofReal_le_ofReal_iff hW).mp (hz.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with z hz
    exact ENNReal.ofReal_le_ofReal hz

/-! ### The free flow -/

/-- The free flow `(x, v) ↦ (x + t v₁, v)`. -/
def sh (t : ℝ) (z : Phase) : Phase := (z.1 + t * z.2 0, z.2)

lemma sh_fst (t : ℝ) (z : Phase) : (sh t z).1 = z.1 + t * z.2 0 := rfl

lemma sh_snd (t : ℝ) (z : Phase) : (sh t z).2 = z.2 := rfl

lemma sh_add (s t : ℝ) (z : Phase) : sh t (sh s z) = sh (s + t) z := by
  unfold sh
  ext1
  · simp only; ring
  · rfl

lemma sh_zero (z : Phase) : sh 0 z = z := by
  unfold sh; simp

lemma measurable_coord0 : Measurable (fun v : Vec3 => v 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable

lemma measurable_sh_uncurry : Measurable (fun q : ℝ × Phase => sh q.1 q.2) := by
  unfold sh
  exact ((measurable_snd.fst).add (measurable_fst.mul (measurable_coord0.comp measurable_snd.snd))).prodMk
    measurable_snd.snd

lemma measurable_sh (t : ℝ) : Measurable (sh t) :=
  measurable_sh_uncurry.comp (measurable_const.prodMk measurable_id)

lemma sh_mp (t : ℝ) : MeasurePreserving (sh t) (volume : Measure Phase) volume := by
  refine ⟨measurable_sh t, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_sh t) hS]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurable_sh t hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun v => ?_
  have : (fun x : ℝ => (x, v)) ⁻¹' (sh t ⁻¹' S) = (fun x : ℝ => x + t * v 0) ⁻¹' ((fun x : ℝ => (x, v)) ⁻¹' S) := rfl
  rw [this]
  exact (measurePreserving_add_right (volume : Measure ℝ) (t * v 0)).measure_preimage
    (hS.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

/-- A property that holds almost everywhere also holds along the flow. -/
lemma ae_sh {P : Phase → Prop} (t : ℝ) (h : ∀ᵐ z : Phase ∂volume, P z) : ∀ᵐ z : Phase ∂volume, P (sh t z) :=
  (sh_mp t).quasiMeasurePreserving.ae h

lemma ae_of_sh {P : Phase → Prop} (t : ℝ) (h : ∀ᵐ z : Phase ∂volume, P (sh t z)) : ∀ᵐ z : Phase ∂volume, P z := by
  have h' := ae_sh (-t) h
  filter_upwards [h'] with z hz
  rwa [sh_add, neg_add_cancel, sh_zero] at hz

/-! ### Collision frequency -/

lemma measurable_ang' : Measurable ang := core_ang_meas

lemma norm_e1 : ‖e1‖ = 1 := by
  unfold e1 stdBasis; simp

/-- A function that is at least `ε` on the unit ball has a collision frequency that grows like `⟨v⟩`. -/
lemma nu_lower : ∃ c₁ > (0 : ℝ), ∀ (g : Vec3 → ℝ) (ε : ℝ), 0 ≤ ε → (∀ w, 0 ≤ g w) →
    (∀ v, Integrable (fun w : Vec3 => ‖v - w‖ * g w)) → (∀ᵐ w : Vec3 ∂volume, ‖w‖ ≤ 1 → ε ≤ g w) →
      ∀ v : Vec3, ε * c₁ * ang v ≤ nu g v := by
  let E : Set Vec3 := {w | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hEm : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hEfin : volume E < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Vec3) 1) fun w hw => ?_)
      measure_closedBall_lt_top
    simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
  have hEpos : 0 < volume E := by
    have hopen : IsOpen {w : Vec3 | 1 / 2 < ‖w‖ ∧ ‖w‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hne : ({w : Vec3 | 1 / 2 < ‖w‖ ∧ ‖w‖ < 1}).Nonempty := by
      have h34 : ‖(3 / 4 : ℝ) • e1‖ = 3 / 4 := by rw [norm_smul, norm_e1]; norm_num
      refine ⟨(3 / 4 : ℝ) • e1, ?_⟩
      simp only [mem_setOf_eq, h34]
      constructor <;> norm_num
    exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono fun w hw => ⟨hw.1.le, hw.2.le⟩)
  have hV : 0 < (volume E).toReal := ENNReal.toReal_pos hEpos.ne' hEfin.ne
  refine ⟨(volume E).toReal / 4, by positivity, fun g ε hε hg0 hgi hge v => ?_⟩
  let h : Vec3 → ℝ := E.indicator (fun w => ‖v - w‖)
  have hh_int : Integrable h := by
    rw [integrable_indicator_iff hEm]
    refine Measure.integrableOn_of_bounded (M := ‖v‖ + 1) hEfin.ne
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hEm] with w hw
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [hw.2])
  have hh_neg : (∫ w, h (-w)) = ∫ w, h w := integral_neg_eq_self h volume
  have hhn_int : Integrable (fun w => h (-w)) := hh_int.comp_neg
  have hlow : (volume E).toReal / 4 * ang v ≤ ∫ w, h w := by
    have h2 : (∫ w, E.indicator (fun _ => ang v / 2) w) ≤ ∫ w, (h w + h (-w)) := by
      refine integral_mono ((integrable_indicator_iff hEm).2 (integrableOn_const hEfin.ne)) (hh_int.add hhn_int) ?_
      intro w
      by_cases hw : w ∈ E
      · have hw' : -w ∈ E := by simpa [E] using hw
        simp only [h, indicator_of_mem hw, indicator_of_mem hw', sub_neg_eq_add]
        have h3 : 2 * ‖v‖ ≤ ‖v - w‖ + ‖v + w‖ := by
          calc 2 * ‖v‖ = ‖(v - w) + (v + w)‖ := by
                rw [show (v - w) + (v + w) = (2 : ℝ) • v by rw [two_smul]; abel, norm_smul]; norm_num
            _ ≤ _ := norm_add_le _ _
        have h4 : 2 * ‖w‖ ≤ ‖v - w‖ + ‖v + w‖ := by
          calc 2 * ‖w‖ = ‖(v + w) - (v - w)‖ := by
                rw [show (v + w) - (v - w) = (2 : ℝ) • w by rw [two_smul]; abel, norm_smul]; norm_num
            _ ≤ ‖v + w‖ + ‖v - w‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        have h5 := core_ang_le v
        have h6 := hw.1
        linarith
      · have hw' : -w ∉ E := by simpa [E] using hw
        simp [h, indicator_of_notMem hw, indicator_of_notMem hw']
    rw [integral_add hh_int hhn_int, hh_neg, integral_indicator hEm, setIntegral_const, smul_eq_mul,
      measureReal_def] at h2
    linarith
  calc ε * ((volume E).toReal / 4) * ang v = ε * ((volume E).toReal / 4 * ang v) := by ring
    _ ≤ ε * ∫ w, h w := mul_le_mul_of_nonneg_left hlow hε
    _ = ∫ w, ε * h w := (integral_const_mul _ _).symm
    _ ≤ nu g v := by
      refine integral_mono_ae (hh_int.const_mul ε) (hgi v) ?_
      filter_upwards [hge] with w hw
      by_cases hwE : w ∈ E
      · simp only [h, indicator_of_mem hwE]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hw hwE.2) (norm_nonneg _)
      · simp only [h, indicator_of_notMem hwE, mul_zero]
        exact mul_nonneg (norm_nonneg _) (hg0 w)

lemma norm_vel {B u : ℝ} (hu : |u| ≤ B) : ‖u • e1‖ ≤ B := by
  rw [norm_smul, norm_e1, mul_one]; exact hu

/-! ### Maxwellians with parameters in a box -/

lemma gas_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (hm.trans_le hS.1) (hm.trans_le hS.2.2.2.1) _ v

lemma measurable_gas (S : State) : Measurable S.gas := core_M_meas _ _ _

/-- All these Maxwellians are below one multiple of a Gaussian. -/
lemma gas_le_gauss {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, S.gas v ≤ C * maxwellian 1 0 (2 * B) v := by
  have hpi := Real.pi_pos
  have hB0 : 0 < B := by linarith
  let k : ℝ := (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2)
  have hk : 0 < k := by positivity
  refine ⟨B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2) / k, by positivity, fun S hS v => ?_⟩
  obtain ⟨hρ, hρ', hu, hθ, hθ'⟩ := hS
  have hθ0 : 0 < S.θ := hm.trans_le hθ
  have h1 : (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
  have h2 : Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) ≤ Real.exp (B / 2) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * B))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : ‖v‖ ≤ ‖v - S.u • e1‖ + B := by
      calc ‖v‖ = ‖(v - S.u • e1) + S.u • e1‖ := by simp
        _ ≤ _ := (norm_add_le _ _).trans (by linarith [norm_vel hu])
    have h4 : ‖v‖ ^ 2 ≤ 2 * ‖v - S.u • e1‖ ^ 2 + 2 * B ^ 2 := by
      nlinarith [norm_nonneg v, norm_nonneg (v - S.u • e1), sq_nonneg (‖v - S.u • e1‖ - B)]
    have h5 : ‖v - S.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    have h6 : ‖v‖ ^ 2 / (2 * (2 * B)) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B) + B / 2 := by
      rw [div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hB0.le]
    rw [neg_div, neg_div]
    linarith
  unfold State.gas maxwellian
  simp only [sub_zero, one_mul]
  change _ ≤ _ / k * (k * _)
  calc S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ))
      ≤ B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * (Real.exp (B / 2) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * B)))) := by
        gcongr
    _ = _ := by field_simp

lemma gas_weight {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ v, ang v ^ p * S.gas v ≤ C := by
  obtain ⟨C, hC, hg⟩ := gas_le_gauss hm hB
  obtain ⟨K, hK, hk⟩ := maxwellian_weighted_bound p 1 (2 * B) 0 hp one_pos (by linarith)
  refine ⟨max 1 (C * K), le_max_left _ _, fun S hS v => le_trans ?_ (le_max_right _ _)⟩
  have ha : 0 ≤ ang v ^ p := Real.rpow_nonneg (ang_pos v).le _
  calc ang v ^ p * S.gas v ≤ ang v ^ p * (C * maxwellian 1 0 (2 * B) v) :=
        mul_le_mul_of_nonneg_left (hg S hS v) ha
    _ = C * (ang v ^ p * maxwellian 1 0 (2 * B) v) := by ring
    _ ≤ C * K := mul_le_mul_of_nonneg_left (hk v) hC.le

/-- They are bounded below on the unit ball. -/
lemma gas_lower {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, ‖v‖ ≤ 1 → c ≤ S.gas v := by
  have hpi := Real.pi_pos
  have hB0 : 0 < B := by linarith
  refine ⟨m * (2 * Real.pi * B) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 + B) ^ 2 / (2 * m)), by positivity,
    fun S hS v hv => ?_⟩
  obtain ⟨hρ, hρ', hu, hθ, hθ'⟩ := hS
  have hθ0 : 0 < S.θ := hm.trans_le hθ
  have h1 : (2 * Real.pi * B) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
  have h2 : Real.exp (-(1 + B) ^ 2 / (2 * m)) ≤ Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) := by
    apply Real.exp_le_exp.mpr
    have h3 : ‖v - S.u • e1‖ ≤ 1 + B := (norm_sub_le _ _).trans (by linarith [norm_vel hu])
    have h4 : ‖v - S.u • e1‖ ^ 2 ≤ (1 + B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div₀ (sq_nonneg _) h4 (by linarith) (by linarith)
  unfold State.gas maxwellian
  have h5 : 0 < S.ρ := hm.trans_le hρ
  gcongr

/-- The Maxwellian depends continuously on the state, uniformly in the velocity. -/
lemma gas_uniform {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (p : ℝ) (hp : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → stateDist S S' ≤ δ →
      ∀ v, ang v ^ p * |S.gas v - S'.gas v| ≤ ε := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hw⟩ := gas_weight hm hB (p + 1) (by linarith)
  let R : ℝ := 2 * C / ε
  let K : Set ((ℝ × ℝ × ℝ) × Vec3) :=
    (Icc m B ×ˢ Icc (-B) B ×ˢ Icc m B) ×ˢ Metric.closedBall (0 : Vec3) R
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_closedBall _ _)
  let Φ : (ℝ × ℝ × ℝ) × Vec3 → ℝ := fun q => ang q.2 ^ p * maxwellian q.1.1 (q.1.2.1 • e1) q.1.2.2 q.2
  have hΦ : ContinuousOn Φ K := by
    have hang : Continuous ang := by unfold ang angR; fun_prop
    refine ContinuousOn.mul ?_ ?_
    · exact ((hang.comp continuous_snd).rpow_const fun q => Or.inl (ang_pos q.2).ne').continuousOn
    · unfold maxwellian
      refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) ?_
      · refine ContinuousOn.rpow_const (by fun_prop) fun q hq => Or.inl ?_
        have : 0 < q.1.2.2 := hm.trans_le hq.1.2.2.1
        positivity
      · refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => ?_)
        have : 0 < q.1.2.2 := hm.trans_le hq.1.2.2.1
        positivity
  have hunif := hK.uniformContinuousOn_of_continuous hΦ
  rw [Metric.uniformContinuousOn_iff_le] at hunif
  obtain ⟨δ, hδ, hd⟩ := hunif ε hε
  refine ⟨δ, hδ, fun S S' hS hS' hSS v => ?_⟩
  have ha : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) _
  by_cases hv : ‖v‖ ≤ R
  · have hmem : ∀ S₀ : State, S₀.InBox m B → (((S₀.ρ, S₀.u, S₀.θ), v) : (ℝ × ℝ × ℝ) × Vec3) ∈ K := by
      intro S₀ h
      exact ⟨⟨⟨h.1, h.2.1⟩, abs_le.mp h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, by simpa using hv⟩
    have hdist : dist (((S.ρ, S.u, S.θ), v) : (ℝ × ℝ × ℝ) × Vec3) ((S'.ρ, S'.u, S'.θ), v) ≤ δ := by
      unfold stateDist at hSS
      have h1 := abs_nonneg (S.ρ - S'.ρ)
      have h2 := abs_nonneg (S.u - S'.u)
      have h3 := abs_nonneg (S.θ - S'.θ)
      simp only [Prod.dist_eq, Real.dist_eq, dist_self]
      refine max_le (max_le (by linarith) (max_le (by linarith) (by linarith))) hδ.le
    have h := hd _ (hmem S hS) _ (hmem S' hS') hdist
    rw [Real.dist_eq] at h
    rw [← abs_of_pos ha, ← abs_mul, mul_sub]
    exact h
  · push Not at hv
    have h1 : R ≤ ang v := hv.le.trans (norm_le_ang v)
    have hb : ∀ S₀ : State, S₀.InBox m B → ang v ^ p * S₀.gas v ≤ ε / 2 := by
      intro S₀ h
      have h2 := hw S₀ h v
      rw [Real.rpow_add (ang_pos v), Real.rpow_one] at h2
      have h3 : 0 ≤ ang v ^ p * S₀.gas v := mul_nonneg ha.le (gas_pos hm h v).le
      have h4 : R * (ang v ^ p * S₀.gas v) ≤ C := by
        calc R * (ang v ^ p * S₀.gas v) ≤ ang v * (ang v ^ p * S₀.gas v) := mul_le_mul_of_nonneg_right h1 h3
          _ = ang v ^ p * ang v * S₀.gas v := by ring
          _ ≤ C := h2
      have h5 : R * (ε / 2) = C := by unfold R; field_simp
      have hR : 0 < R := by unfold R; positivity
      exact le_of_mul_le_mul_left (h4.trans h5.ge) hR
    have hSp := (gas_pos hm hS v).le
    have hSp' := (gas_pos hm hS' v).le
    have h6 : |S.gas v - S'.gas v| ≤ S.gas v + S'.gas v := abs_le.mpr ⟨by linarith, by linarith⟩
    calc ang v ^ p * |S.gas v - S'.gas v| ≤ ang v ^ p * (S.gas v + S'.gas v) :=
          mul_le_mul_of_nonneg_left h6 ha.le
      _ = ang v ^ p * S.gas v + ang v ^ p * S'.gas v := mul_add _ _ _
      _ ≤ ε := by linarith [hb S hS, hb S' hS']

lemma gas_int {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) {S : State} (hS : S.InBox m B) (v : Vec3) :
    Integrable (fun w : Vec3 => ‖v - w‖ * S.gas w) := by
  obtain ⟨C, hC, h⟩ := gas_weight hm hB 6 (by norm_num)
  refine (core_nu_envelope (q := 6) (A := C) (by norm_num) (by linarith) (measurable_gas S)
    (fun w => (gas_pos hm hS w).le) (Eventually.of_forall fun w => ?_) v).1
  have h1 := h S hS w
  rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) _)]
  linarith

/-- The collision frequency of these Maxwellians is at least `c ⟨v⟩`. -/
lemma gas_nu {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, c * ang v ≤ nu S.gas v := by
  obtain ⟨c₁, hc₁, h₁⟩ := nu_lower
  obtain ⟨c, hc, h⟩ := gas_lower hm hB
  refine ⟨c * c₁, mul_pos hc hc₁, fun S hS v => ?_⟩
  exact h₁ S.gas c hc.le (fun w => (gas_pos hm hS w).le) (gas_int hm hB hS)
    (Eventually.of_forall fun w hw => h S hS w hw) v

end GasFollowsEuler.GoodTimesAux

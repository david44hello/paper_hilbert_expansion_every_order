-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalanceAuxC

public import GasFollowsEuler.Steps.TestBalance

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the balance with a cut-off function
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- What is used of the correction. -/
structure CB (F : Ref) (A : ℝ → ℝ → ℝ) (t₀ T : ℝ) (χ₁ χ₄ : Vec3 → ℝ) (β K : ℝ) : Prop where
  c₁ : Continuous χ₁
  c₄ : Continuous χ₄
  nonneg : 0 ≤ K
  diff : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, ContDiffAt ℝ 1 (fun q : ℝ × ℝ => corr F χ₁ χ₄ β t₀ q.1 q.2 v) (t, y')
  bA : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |corr F χ₁ χ₄ β t₀ t y' v| ≤ K * A t y'
  b : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |corr F χ₁ χ₄ β t₀ t y' v| ≤ K
  bt : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |deriv (fun s => corr F χ₁ χ₄ β t₀ s y' v) t| ≤ K
  by' : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |deriv (fun y'' => corr F χ₁ χ₄ β t₀ t y'' v) y'| ≤ K

lemma growthExp_bounds (hp : 6 < p) : 2 < growthExp p ∧ growthExp p ≤ 3 :=
  ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩

lemma cb_exists (hc : c.Good) (hp : 6 < p) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution (growthExp p) zeta₁ χ₁)
    (h₄ : IsLinSolution (growthExp p) zeta₄ χ₄) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 20) (ht₀ : 1 ≤ t₀)
    (hF : IsRef c t₀ T F A r) : ∃ K, CB F A t₀ T χ₁ χ₄ β K := by
  obtain ⟨C, hC, κ, -, hb⟩ := corr_bounds hc (growthExp_bounds hp).1 (growthExp_bounds hp).2 h₁ h₄
  have hb' := hb β t₀ T F A r hβ hβ1 ht₀ hF
  have ht₀0 : 0 < t₀ := by linarith
  have hcC := hc.one_le_C
  set m := growthExp p with hm
  have hm0 : 0 ≤ m := by have := (growthExp_bounds hp).1; linarith
  set R : ℝ := t₀ ^ β * Real.exp (β * (T - t₀)) with hR
  have hR0 : 0 < R := mul_pos (Real.rpow_pos_of_pos ht₀0 _) (Real.exp_pos _)
  have hRm : 0 ≤ R ^ m := Real.rpow_nonneg hR0.le _
  have hmin : ∀ t ∈ Icc t₀ T, ∀ v : Vec3, 0 ≤ min (ang v) (cutRadius β t₀ t) ^ m ∧
      min (ang v) (cutRadius β t₀ t) ^ m ≤ R ^ m := by
    intro t ht v
    have h1 : 0 < cutRadius β t₀ t := mul_pos (Real.rpow_pos_of_pos ht₀0 _) (Real.exp_pos _)
    have h2 : 0 ≤ min (ang v) (cutRadius β t₀ t) := le_min (ang_pos v).le h1.le
    refine ⟨Real.rpow_nonneg h2 _, Real.rpow_le_rpow h2 ((min_le_right _ _).trans ?_) hm0⟩
    unfold cutRadius
    rw [hR]
    have h3 : Real.exp (β * (t - t₀)) ≤ Real.exp (β * (T - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hβ.le)
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht₀0.le _)
  have hA : ∀ t ∈ Icc t₀ T, ∀ y', 0 ≤ A t y' ∧ A t y' ≤ c.C := fun t ht y' =>
    ⟨hF.A_nonneg t ht y', (hF.A_le t ht y').trans (div_le_self (by linarith) (ht₀.trans ht.1))⟩
  have hbA : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |corr F χ₁ χ₄ β t₀ t y' v| ≤ C * R ^ m * A t y' := by
    intro t ht y' v
    obtain ⟨h0, h1⟩ := hmin t ht v
    calc _ ≤ C * A t y' * min (ang v) (cutRadius β t₀ t) ^ m := (hb' t ht y' v).2.1
      _ ≤ C * A t y' * R ^ m := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) (hA t ht y').1)
      _ = _ := by ring
  have hbd : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |deriv (fun s => corr F χ₁ χ₄ β t₀ s y' v) t| +
      |deriv (fun y'' => corr F χ₁ χ₄ β t₀ t y'' v) y'| ≤ 2 * (C * R ^ m * c.C) := by
    intro t ht y' v
    obtain ⟨h0, h1⟩ := hmin t ht v
    have hr0 := r_nonneg hF ht y'
    have e1 : C * r t y' * min (ang v) (cutRadius β t₀ t) ^ m ≤ C * R ^ m * c.C := by
      calc _ ≤ C * c.C * R ^ m := mul_le_mul (mul_le_mul_of_nonneg_left (hF.r_le t ht y') (by linarith)) h1 h0 (by positivity)
        _ = _ := by ring
    have e2 : C * A t y' * min (ang v) (cutRadius β t₀ t) ^ m ≤ C * R ^ m * c.C := by
      calc _ ≤ C * c.C * R ^ m := mul_le_mul (mul_le_mul_of_nonneg_left (hA t ht y').2 (by linarith)) h1 h0 (by positivity)
        _ = _ := by ring
    have e3 : 0 ≤ C * R ^ m * c.C := by positivity
    refine (hb' t ht y' v).2.2.trans ?_
    split_ifs <;> linarith
  refine ⟨2 * (C * R ^ m * c.C), h₁.smooth.continuous, h₄.smooth.continuous, by positivity,
    fun t ht y' v => (hb' t ht y' v).1, fun t ht y' v => ?_, fun t ht y' v => ?_, fun t ht y' v => ?_, fun t ht y' v => ?_⟩
  · refine (hbA t ht y' v).trans (mul_le_mul_of_nonneg_right ?_ (hA t ht y').1)
    have : 0 ≤ C * R ^ m := by positivity
    nlinarith
  · refine (hbA t ht y' v).trans ?_
    have e1 : 0 ≤ C * R ^ m := by positivity
    have e2 := mul_le_mul_of_nonneg_left (hA t ht y').2 e1
    have e3 : 0 ≤ C * R ^ m * c.C := by positivity
    linarith
  · linarith [hbd t ht y' v, abs_nonneg (deriv (fun y'' => corr F χ₁ χ₄ β t₀ t y'' v) y')]
  · linarith [hbd t ht y' v, abs_nonneg (deriv (fun s => corr F χ₁ χ₄ β t₀ s y' v) t)]

/-! ### Fubini -/

lemma phase_fub {H : ℝ × Vec3 → ℝ} (hH : Measurable H) {J K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ᵐ x : ℝ, (∫⁻ v, ENNReal.ofReal |H (x, v)|) ≤ (Icc (-J) J).indicator (fun _ => ENNReal.ofReal K) x) :
    Integrable H (volume : Measure Phase) ∧ (∫ z : Phase, H z) = ∫ x : ℝ, ∫ v : Vec3, H (x, v) := by
  have hm : Measurable fun z : ℝ × Vec3 => ENNReal.ofReal |H z| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH)
  have hi : Integrable H ((volume : Measure ℝ).prod (volume : Measure Vec3)) := by
    refine ⟨hH.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_mono_ae hb).trans_lt ?_
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨by rw [Measure.volume_eq_prod]; exact hi, ?_⟩
  rw [Measure.volume_eq_prod]
  exact integral_prod H hi

lemma duo {G : ℝ × ℝ → ℝ} (hG : Measurable G) {J K s t : ℝ} (hst : s ≤ t)
    (hb : ∀ q ∈ Icc s t, ∀ᵐ x : ℝ, ENNReal.ofReal |G (q, x)| ≤ (Icc (-J) J).indicator (fun _ => ENNReal.ofReal K) x) :
    Integrable G ((volume.restrict (Icc s t)).prod (volume : Measure ℝ)) ∧
      (∫ q in s..t, ∫ x, G (q, x)) = ∫ q, G q ∂((volume.restrict (Icc s t)).prod (volume : Measure ℝ)) ∧
      IntervalIntegrable (fun q => ∫ x, G (q, x)) volume s t := by
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal |G z| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hG)
  have hi : Integrable G ((volume.restrict (Icc s t)).prod (volume : Measure ℝ)) := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    rw [lintegral_prod _ hm.aemeasurable]
    have h1 : (∫⁻ q in Icc s t, ∫⁻ x, ENNReal.ofReal |G (q, x)|) ≤
        ∫⁻ _ in Icc s t, ENNReal.ofReal K * ENNReal.ofReal (J - -J) := by
      refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
      refine (lintegral_mono_ae (hb q hq)).trans ?_
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    refine h1.trans_lt ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  refine ⟨hi, ?_, ?_⟩
  · rw [integral_prod G hi, intervalIntegral.integral_of_le hst, restrict_Ioc_eq_restrict_Icc]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
    exact hi.integral_prod_left

lemma ofReal_abs_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    ENNReal.ofReal |∫ a, g a ∂μ| ≤ ∫⁻ a, ENNReal.ofReal |g a| ∂μ := by
  have h := enorm_integral_le_lintegral_enorm (μ := μ) g
  simpa [Real.enorm_eq_ofReal_abs] using h

lemma tri {H : (ℝ × ℝ) × Vec3 → ℝ} (hH : Measurable H) {J K s t : ℝ} (hst : s ≤ t) (hK : 0 ≤ K)
    (hb : ∀ q ∈ Icc s t, ∀ᵐ x : ℝ, (∫⁻ v, ENNReal.ofReal |H ((q, x), v)|) ≤
      (Icc (-J) J).indicator (fun _ => ENNReal.ofReal K) x) :
    (∀ q ∈ Icc s t, Integrable (fun z : Phase => H ((q, z.1), z.2)) ∧
      (∫ z : Phase, H ((q, z.1), z.2)) = ∫ x : ℝ, ∫ v : Vec3, H ((q, x), v)) ∧
    Integrable (fun q : ℝ × ℝ => ∫ v, H (q, v)) ((volume.restrict (Icc s t)).prod (volume : Measure ℝ)) ∧
      (∫ q in s..t, ∫ x, ∫ v, H ((q, x), v)) =
        ∫ q, (∫ v, H (q, v)) ∂((volume.restrict (Icc s t)).prod (volume : Measure ℝ)) ∧
      IntervalIntegrable (fun q => ∫ x, ∫ v, H ((q, x), v)) volume s t := by
  refine ⟨fun q hq => ?_, ?_⟩
  · have hm : Measurable fun z : ℝ × Vec3 => H ((q, z.1), z.2) := hH.comp (by fun_prop)
    exact phase_fub hm hK (hb q hq)
  · refine duo (int_joint hH) (J := J) (K := K) hst fun q hq => ?_
    filter_upwards [hb q hq] with x hx
    exact (ofReal_abs_integral_le _).trans hx

/-! ### Bounds for the integrals over the velocity -/

lemma Q_vel (hp : 6 < p) (hW : 0 ≤ W) : ∃ K ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → Measurable (Q g) →
    (∫⁻ v, ENNReal.ofReal |Q g v|) ≤ ENNReal.ofReal K := by
  set I : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3))) with hI
  have hIf : I < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  set S : ℝ≥0∞ := ENNReal.ofReal (2 * 1 * W * W) * I * I with hS
  have hSf : S ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIf) hIf).ne
  refine ⟨(S + S).toReal, ENNReal.toReal_nonneg, fun g hg hQm => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hSf, hSf⟩)]
  obtain ⟨h1, h2, h3, h4⟩ := integrable_mul_Qplus_and_loss (ψ := fun _ => (1 : ℝ)) hp hW hW zero_le_one hg.meas hg.meas
    measurable_const hg.nonneg hg.nonneg hg.bound hg.bound (fun v => by simpa using one_le_ang_sq v)
  simp only [abs_one, one_mul] at h3 h4
  have hnn1 : ∀ v, 0 ≤ Qplus g g v := fun v => integral_nonneg fun w => integral_nonneg fun σ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))
  have hnn2 : ∀ v, 0 ≤ g v * nu g v := fun v => mul_nonneg (hg.nonneg v) (integral_nonneg fun w =>
    mul_nonneg (norm_nonneg _) (hg.nonneg _))
  have hm2 : Measurable fun v => g v * nu g v := by
    have h5 : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * g q.2 :=
      (measurable_fst.sub measurable_snd).norm.mul (hg.meas.comp measurable_snd)
    exact hg.meas.mul h5.stronglyMeasurable.integral_prod_right'.measurable
  calc (∫⁻ v, ENNReal.ofReal |Q g v|) ≤ ∫⁻ v, (ENNReal.ofReal (Qplus g g v) + ENNReal.ofReal (g v * nu g v)) := by
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_add (hnn1 v) (hnn2 v)]
        apply ENNReal.ofReal_le_ofReal
        unfold Q
        have := hnn1 v
        have := hnn2 v
        rw [abs_le]
        constructor <;> linarith
    _ = (∫⁻ v, ENNReal.ofReal (Qplus g g v)) + ∫⁻ v, ENNReal.ofReal (g v * nu g v) :=
        lintegral_add_right _ (ENNReal.measurable_ofReal.comp hm2)
    _ ≤ _ := add_le_add h3 h4

lemma ang_vel (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    (∫⁻ v, ENNReal.ofReal (ang v * g v)) ≤ ENNReal.ofReal (W * angInt (p - 2)) := by
  have h1 := adm_moment hp hW hg (k := ang) (K := 1) zero_le_one ang_meas (fun v => by
    rw [abs_of_pos (ang_pos v), one_mul]; exact ang_le_ang_sq v)
  rw [← ofReal_integral_eq_lintegral_ofReal h1.1 (Eventually.of_forall fun v => mul_nonneg (ang_pos v).le (hg.nonneg v))]
  apply ENNReal.ofReal_le_ofReal
  have := (le_abs_self _).trans h1.2
  rwa [one_mul] at this

/-- The terms with the correction in the balance, at `(q, x)`. -/
noncomputable def corrTerm (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ T : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (q : (ℝ × ℝ) × Vec3) : ℝ :=
  Q (fun w => f q.1.1 (q.1.2, w)) q.2 * corr F χ₁ χ₄ β t₀ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2 +
    f q.1.1 (q.1.2, q.2) * corrDeriv F χ₁ χ₄ β t₀ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2)
      (fun v => v 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) q.2

lemma corrTerm_meas (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K) :
    Measurable (corrTerm F χ₁ χ₄ β t₀ T y f) :=
  ((Q_joint h.sol.meas).mul (corr_joint h hcb.c₁ hcb.c₄ β)).add
    ((f_joint h.sol.meas).mul (corrDeriv_joint h hcb.c₁ hcb.c₄ hcb.diff))

lemma term_vel (hp : 6 < p) (hW : 0 ≤ W) {K K₂ : ℝ} (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) :
    ∃ K' ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → Measurable (Q g) → ∀ φ ψ : Vec3 → ℝ, Measurable φ → Measurable ψ →
      (∀ v, |φ v| ≤ K) → (∀ v, |ψ v| ≤ K₂ * ang v) →
      (∫⁻ v, ENNReal.ofReal |Q g v * φ v + g v * ψ v|) ≤ ENNReal.ofReal K' ∧
      Integrable (fun v => Q g v * φ v) ∧ Integrable (fun v => g v * ψ v) := by
  obtain ⟨KQ, hKQ, hQ⟩ := Q_vel hp hW
  set D : ℝ := W * angInt (p - 2) with hD
  have hD0 : 0 ≤ D := mul_nonneg hW (angInt_nonneg _)
  refine ⟨K * KQ + K₂ * D, by positivity, fun g hg hQm φ ψ hφ hψ hφb hψb => ?_⟩
  have hm1 : Measurable fun v => ENNReal.ofReal |Q g v * φ v| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hQm.mul hφ))
  have i1 : (∫⁻ v, ENNReal.ofReal |Q g v * φ v|) ≤ ENNReal.ofReal (K * KQ) := by
    calc _ ≤ ∫⁻ v, ENNReal.ofReal K * ENNReal.ofReal |Q g v| := by
          refine lintegral_mono fun v => ?_
          rw [abs_mul, mul_comm, ← ENNReal.ofReal_mul hK]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hφb v) (abs_nonneg _))
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK]
          exact mul_le_mul' le_rfl (hQ _ hg hQm)
  have i2 : (∫⁻ v, ENNReal.ofReal |g v * ψ v|) ≤ ENNReal.ofReal (K₂ * D) := by
    calc _ ≤ ∫⁻ v, ENNReal.ofReal K₂ * ENNReal.ofReal (ang v * g v) := by
          refine lintegral_mono fun v => ?_
          rw [abs_mul, abs_of_nonneg (hg.nonneg v), ← ENNReal.ofReal_mul hK₂]
          apply ENNReal.ofReal_le_ofReal
          calc _ ≤ g v * (K₂ * ang v) := mul_le_mul_of_nonneg_left (hψb v) (hg.nonneg v)
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK₂]
          exact mul_le_mul' le_rfl (ang_vel hp hW hg)
  refine ⟨?_, ⟨(hQm.mul hφ).aestronglyMeasurable, ?_⟩, ⟨(hg.meas.mul hψ).aestronglyMeasurable, ?_⟩⟩
  · calc _ ≤ ∫⁻ v, (ENNReal.ofReal |Q g v * φ v| + ENNReal.ofReal |g v * ψ v|) := by
          refine lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ ≤ _ := by
          rw [lintegral_add_left hm1, ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add i1 i2
  · rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact i1.trans_lt ENNReal.ofReal_lt_top
  · rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact i2.trans_lt ENNReal.ofReal_lt_top

lemma corrDeriv_bound {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K) {D d m : ℝ} (hd0 : 0 ≤ d)
    (hdD : d ≤ D) (hm : |m| ≤ D) {t : ℝ} (ht : t ∈ Icc t₀ T) (y' : ℝ) (v : Vec3) :
    |corrDeriv F χ₁ χ₄ β t₀ t y' (fun v => v 0 * d - m) v| ≤ K * (1 + 2 * D) * ang v := by
  have hK := hcb.nonneg
  have hD0 : 0 ≤ D := hd0.trans hdD
  have hav := one_le_ang v
  have e1 : |v 0 * d - m| ≤ 2 * D * ang v := by
    calc _ ≤ |v 0 * d| + |m| := abs_sub _ _
      _ ≤ ang v * D + D * ang v := by
          rw [abs_mul, abs_of_nonneg hd0]
          exact add_le_add (mul_le_mul (abs_v0_le v) hdD hd0 (ang_pos v).le) (hm.trans (by nlinarith))
      _ = _ := by ring
  unfold corrDeriv
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have e2 := mul_le_mul e1 (hcb.by' t ht y' v) (abs_nonneg _) (by positivity)
  have e3 := hcb.bt t ht y' v
  calc _ ≤ K * ang v + 2 * D * ang v * K := add_le_add (e3.trans (by nlinarith)) e2
    _ = _ := by ring

end EntAux

end GasFollowsEuler

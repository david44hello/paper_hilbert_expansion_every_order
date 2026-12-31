-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalanceAuxD

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the balance of the correction with a cut-off function
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

lemma s_Q (hf : Measurable (Function.uncurry f)) (q x : ℝ) : Measurable (Q fun w => f q (x, w)) := by
  have h1 := (Q_joint hf).comp (measurable_prodMk_left (x := (q, x)))
  exact h1

lemma s_corr (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K) (q x : ℝ) :
   Measurable fun v => corr F χ₁ χ₄ β t₀ (pj t₀ T q) (y (pj t₀ T q) x) v :=
    (corr_joint h hcb.c₁ hcb.c₄ β).comp (measurable_prodMk_left (x := (q, x)))

lemma s_corrD (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K) (q x : ℝ) :
   Measurable fun v => corrDeriv F χ₁ χ₄ β t₀ (pj t₀ T q) (y (pj t₀ T q) x)
      (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v :=
    (corrDeriv_joint h hcb.c₁ hcb.c₄ hcb.diff).comp (measurable_prodMk_left (x := (q, x)))

lemma corrTerm_bound (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K) :
    ∃ K' ≥ (0 : ℝ), ∀ q ∈ Icc t₀ T, ∀ᵐ x : ℝ,
      (∫⁻ v, ENNReal.ofReal |corrTerm F χ₁ χ₄ β t₀ T y f ((q, x), v)|) ≤ ENNReal.ofReal K' ∧
      Integrable (fun v => Q (fun w => f q (x, w)) v * corr F χ₁ χ₄ β t₀ q (y q x) v) ∧
      Integrable (fun v => f q (x, v) * corrDeriv F χ₁ χ₄ β t₀ q (y q x)
        (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v) := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hK := hcb.nonneg
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  obtain ⟨K', hK', hb⟩ := term_vel h.hp hW0 (K := K) (K₂ := K * (1 + 2 * (W * angInt (p - 2)))) hK (by positivity)
  refine ⟨K', hK', fun q hq => ?_⟩
  filter_upwards [slice_adm h hq] with x hx
  have hpjq := pj_eq hq
  have hQm : Measurable (Q fun w => f q (x, w)) := s_Q h.sol.meas q x
  have hcm := s_corr h hcb q x
  have hdm := s_corrD h hcb q x
  obtain ⟨-, hd0, hdD⟩ := adm_int h.hp hW0 hx
  have hfl := (adm_flux h.hp hW0 hx).2
  have hpI : pj t₀ T q ∈ Icc t₀ T := pj_mem h.hT q
  have h2 := hb (fun v => f q (x, v)) hx hQm (fun v => corr F χ₁ χ₄ β t₀ (pj t₀ T q) (y (pj t₀ T q) x) v)
    (fun v => corrDeriv F χ₁ χ₄ β t₀ (pj t₀ T q) (y (pj t₀ T q) x)
      (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v) hcm hdm (hcb.b _ hpI _)
    (corrDeriv_bound hcb hd0 hdD hfl hpI _)
  refine ⟨h2.1, ?_, ?_⟩
  · have h3 := h2.2.1
    simp only [hpjq] at h3
    exact h3
  · have h3 := h2.2.2
    simp only [hpjq] at h3
    exact h3

/-- The integral `∫∫ χ f φ dv dx`. -/
noncomputable def corrInt (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ z : Phase, χ z.1 * (f t z * corr F χ₁ χ₄ β t₀ t (y t z.1) z.2)

/-- The flux of `f φ` through the region where the cut-off function varies. -/
noncomputable def corrFlux (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ T : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (q : (ℝ × ℝ) × Vec3) : ℝ :=
  q.2 0 * deriv χ q.1.2 * (f q.1.1 (q.1.2, q.2) * corr F χ₁ χ₄ β t₀ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2)

lemma corrFlux_meas (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K)
    (χ : ℝ → ℝ) : Measurable (corrFlux F χ₁ χ₄ β t₀ T y f χ) :=
  (snd0.mul ((measurable_deriv χ).comp measurable_fst.snd)).mul ((f_joint h.sol.meas).mul (corr_joint h hcb.c₁ hcb.c₄ β))

lemma corrFlux_vel (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K)
    {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) {q : ℝ} (hq : q ∈ Icc t₀ T) : ∀ᵐ x : ℝ,
      (∫⁻ v, ENNReal.ofReal |corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v)|) ≤
        ENNReal.ofReal (Cχ / L * (K * (W * angInt (p - 2)))) * ENNReal.ofReal (A q (y q x)) ∧
      (∫⁻ v, ENNReal.ofReal |corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v)|) ≤
        (Icc (-(2 * L)) (2 * L)).indicator (fun _ => ENNReal.ofReal (Cχ / L * (K * (W * angInt (p - 2))))) x := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hK := hcb.nonneg
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  have hCL : 0 ≤ Cχ / L := (abs_nonneg _).trans (hχ.deriv_le 0)
  filter_upwards [slice_adm h hq] with x hx
  have hv := ang_vel h.hp hW0 hx
  have key : ∀ a : ℝ, 0 ≤ a → (∀ v, |corr F χ₁ χ₄ β t₀ q (y q x) v| ≤ a) →
      (∫⁻ v, ENNReal.ofReal |corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v)|) ≤
        ENNReal.ofReal (|deriv χ x| * a) * ENNReal.ofReal (W * angInt (p - 2)) := by
    intro a ha hab
    have h0 : 0 ≤ |deriv χ x| * a := by positivity
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (|deriv χ x| * a) * ENNReal.ofReal (ang v * f q (x, v)) := by
          refine lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_mul h0]
          apply ENNReal.ofReal_le_ofReal
          simp only [corrFlux, pj_eq hq]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hx.nonneg v)]
          have hfv := hx.nonneg v
          have hav := (ang_pos v).le
          calc |v 0| * |deriv χ x| * (f q (x, v) * |corr F χ₁ χ₄ β t₀ q (y q x) v|) ≤
                ang v * |deriv χ x| * (f q (x, v) * a) := by
                have := abs_v0_le v
                have := hab v
                gcongr
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
  constructor
  · have hA0 := h.ref.A_nonneg q hq (y q x)
    refine (key (K * A q (y q x)) (by positivity) (hcb.bA q hq _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc _ = |deriv χ x| * (K * (W * angInt (p - 2)) * A q (y q x)) := by ring
      _ ≤ Cχ / L * (K * (W * angInt (p - 2)) * A q (y q x)) := by
          have := hχ.deriv_le x
          gcongr
      _ = _ := by ring
  · refine (key K hK (hcb.b q hq _)).trans ?_
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc _ = |deriv χ x| * (K * (W * angInt (p - 2))) := by ring
        _ ≤ _ := by
          have := hχ.deriv_le x
          gcongr
    · rw [hχ.deriv_zero x hxJ]; simp

/-- The balance of `∫∫ χ f φ dv dx`. -/
lemma corr_balance (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K)
    {Cχ L : ℝ} (hL : 1 ≤ L) {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    corrInt F χ₁ χ₄ β t₀ y f χ t - corrInt F χ₁ χ₄ β t₀ y f χ s =
      (∫ q, χ q.2 * (∫ v, corrTerm F χ₁ χ₄ β t₀ T y f (q, v)) ∂((volume.restrict (Icc s t)).prod (volume : Measure ℝ))) +
      ∫ q, (∫ v, corrFlux F χ₁ χ₄ β t₀ T y f χ (q, v)) ∂((volume.restrict (Icc s t)).prod (volume : Measure ℝ)) := by
  have hsub : ∀ q ∈ Icc s t, q ∈ Icc t₀ T := fun q hq => ⟨hs.trans hq.1, hq.2.trans ht⟩
  have hmem : ∀ q ∈ Icc t₀ T, ∀ y', (q, y') ∈ smoothSet F := fun q hq y' => mem_smoothSet h.ref hq y'
  have hK := hcb.nonneg
  have hang : ∀ v : Vec3, K ≤ K * ang v ^ 2 := fun v => by nlinarith [one_le_ang_sq v]
  have h1 := test_balance (k := corrG F χ₁ χ₄ β t₀) h.hp h.hT h.sol h.coord hχ.smooth hχ.comp
    (corrG_meas hcb.c₁ hcb.c₄ β t₀)
    (fun q hq y' v => (hcb.diff q hq y' v).congr_of_eventuallyEq (corrG_ev (hmem q hq y') v))
    (Ck := K) (fun q hq y' v => by
      have h2 := corrG_deriv (χ₁ := χ₁) (χ₄ := χ₄) (β := β) (t₀ := t₀) (hmem q hq y') v
      rw [h2.1, h2.2, show corrG F χ₁ χ₄ β t₀ q y' v = _ from corrG_eq (hmem q hq y') v]
      exact ⟨(hcb.b q hq y' v).trans (hang v), (hcb.bt q hq y' v).trans (hang v), (hcb.by' q hq y' v).trans (hang v)⟩)
    hs hst ht
  have hl : ∀ q ∈ Icc t₀ T, (∫ z : Phase, χ z.1 * (f q z * corrG F χ₁ χ₄ β t₀ q (y q z.1) z.2)) =
      corrInt F χ₁ χ₄ β t₀ y f χ q := by
    intro q hq
    unfold corrInt
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [show corrG F χ₁ χ₄ β t₀ q (y q z.1) z.2 = _ from corrG_eq (hmem q hq (y q z.1)) z.2]
  rw [hl t ⟨hs.trans hst, ht⟩, hl s ⟨hs, hst.trans ht⟩] at h1
  rw [h1]
  obtain ⟨K', hK', hK'b⟩ := corrTerm_bound h hcb
  set H₂ : (ℝ × ℝ) × Vec3 → ℝ := fun q => χ q.1.2 * corrTerm F χ₁ χ₄ β t₀ T y f q with hH₂
  have hH₂m : Measurable H₂ := (hχ.smooth.continuous.measurable.comp measurable_fst.snd).mul (corrTerm_meas h hcb)
  have t2 := tri (H := H₂) hH₂m (J := 2 * L) (K := K') hst hK' (fun q hq => by
    filter_upwards [hK'b q (hsub q hq)] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ]
      refine le_trans (lintegral_mono fun v => ?_) hx.1
      apply ENNReal.ofReal_le_ofReal
      simp only [hH₂]
      rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
      have := hχ.le_one x
      have := hχ.nonneg x
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one x)
    · simp [hH₂, hχ.eq_zero x hxJ])
  have hCL : 0 ≤ Cχ / L := (abs_nonneg _).trans (hχ.deriv_le 0)
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg (by linarith [h.hW]) (angInt_nonneg _)
  have t3 := tri (H := corrFlux F χ₁ χ₄ β t₀ T y f χ) (corrFlux_meas h hcb χ) (J := 2 * L)
    (K := Cχ / L * (K * (W * angInt (p - 2)))) hst (by positivity) (fun q hq => by
      filter_upwards [corrFlux_vel h hcb hχ (hsub q hq)] with x hx using hx.2)
  have hin : ∀ q ∈ Icc s t, (∫ z : Phase, (χ z.1 * (Q (fun w => f q (z.1, w)) z.2 * corrG F χ₁ χ₄ β t₀ q (y q z.1) z.2 +
            f q z * (deriv (fun s' => corrG F χ₁ χ₄ β t₀ s' (y q z.1) z.2) q +
              (z.2 0 * dens (fun v => f q (z.1, v)) - massFlux (fun v => f q (z.1, v))) *
                deriv (fun y' => corrG F χ₁ χ₄ β t₀ q y' z.2) (y q z.1))) +
          z.2 0 * deriv χ z.1 * (f q z * corrG F χ₁ χ₄ β t₀ q (y q z.1) z.2))) =
      (∫ x, ∫ v, H₂ ((q, x), v)) + ∫ x, ∫ v, corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v) := by
    intro q hq
    have hqI := hsub q hq
    rw [← (t2.1 q hq).2, ← (t3.1 q hq).2, ← integral_add (t2.1 q hq).1 (t3.1 q hq).1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h2 := corrG_deriv (χ₁ := χ₁) (χ₄ := χ₄) (β := β) (t₀ := t₀) (hmem q hqI (y q z.1)) z.2
    simp only
    rw [h2.1, h2.2, show corrG F χ₁ χ₄ β t₀ q (y q z.1) z.2 = _ from corrG_eq (hmem q hqI (y q z.1)) z.2]
    simp only [hH₂, corrTerm, corrFlux, pj_eq hqI, corrDeriv]
  rw [intervalIntegral.integral_congr (g := fun q => (∫ x, ∫ v, H₂ ((q, x), v)) +
    ∫ x, ∫ v, corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v)) (fun q hq => hin q (by rwa [uIcc_of_le hst] at hq)),
    intervalIntegral.integral_add t2.2.2.2 t3.2.2.2, t2.2.2.1, t3.2.2.1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [hH₂]
  rw [integral_const_mul]

end EntAux

end GasFollowsEuler

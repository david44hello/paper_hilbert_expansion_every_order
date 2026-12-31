-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalanceAuxE

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the balance of `𝓔 - 𝓒` with a cut-off function
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

lemma enn_split {a b b₁ d e : ℝ} (hb : 0 ≤ b) (h : a + b ≤ b₁ + d + e) :
    ENNReal.ofReal a + ENNReal.ofReal b ≤ ENNReal.ofReal (-a) + ENNReal.ofReal b₁ + ENNReal.ofReal d + ENNReal.ofReal e := by
  have hsum : ∀ u₁ u₂ u₃ u₄ : ℝ, ENNReal.ofReal (u₁ + u₂ + u₃ + u₄) ≤
      ENNReal.ofReal u₁ + ENNReal.ofReal u₂ + ENNReal.ofReal u₃ + ENNReal.ofReal u₄ := fun u₁ u₂ u₃ u₄ =>
    ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)) le_rfl)
  rcases le_total 0 a with ha | ha
  · rw [← ENNReal.ofReal_add ha hb]
    calc ENNReal.ofReal (a + b) ≤ ENNReal.ofReal (0 + b₁ + d + e) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := (hsum _ _ _ _).trans (by
          rw [ENNReal.ofReal_zero, zero_add]
          exact add_le_add (add_le_add le_add_self le_rfl) le_rfl)
  · rw [ENNReal.ofReal_of_nonpos ha, zero_add]
    calc ENNReal.ofReal b ≤ ENNReal.ofReal (-a + b₁ + d + e) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := hsum _ _ _ _

lemma final_arith {Es Et Cs Ct X Yr e₂ pp pm : ℝ} {I Φ Er Sd : ℝ≥0∞} (hEs : 0 ≤ Es) (hEt : 0 ≤ Et) (hpp : 0 ≤ pp)
    (hpm : 0 ≤ pm) (hX : X = pp - pm + (Ct - Cs - e₂)) (hP : 0 ≤ Es - Et + X + Yr)
    (hI : I ≤ ENNReal.ofReal (Es - Et + X + Yr))
    (hmain : ENNReal.ofReal pp + Φ ≤ ENNReal.ofReal pm + I + Er + Sd) :
    ENNReal.ofReal Et + Φ ≤ ENNReal.ofReal Es + ENNReal.ofReal |Cs| + ENNReal.ofReal |Ct| + Er + Sd +
      ENNReal.ofReal Yr + ENNReal.ofReal |e₂| := by
  refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := pp))).mp ?_
  calc ENNReal.ofReal pp + (ENNReal.ofReal Et + Φ) = (ENNReal.ofReal pp + Φ) + ENNReal.ofReal Et := by ring
    _ ≤ (ENNReal.ofReal pm + ENNReal.ofReal (Es - Et + X + Yr) + Er + Sd) + ENNReal.ofReal Et := by
        refine add_le_add (hmain.trans ?_) le_rfl
        exact add_le_add (add_le_add (add_le_add le_rfl hI) le_rfl) le_rfl
    _ = (ENNReal.ofReal pm + ENNReal.ofReal (Es - Et + X + Yr) + ENNReal.ofReal Et) + (Er + Sd) := by ring
    _ = ENNReal.ofReal (pm + (Es - Et + X + Yr) + Et) + (Er + Sd) := by
        rw [ENNReal.ofReal_add (by linarith) hEt, ENNReal.ofReal_add hpm hP]
    _ ≤ ENNReal.ofReal (pp + Es + |Cs| + |Ct| + max Yr 0 + |e₂|) + (Er + Sd) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [hX]
        linarith [le_abs_self Ct, neg_abs_le Cs, neg_abs_le e₂, le_max_left Yr 0]
    _ = _ := by
        have h0 := le_max_right Yr 0
        rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (by positivity) h0,
          ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add hpp hEs]
        have : ENNReal.ofReal (max Yr 0) = ENNReal.ofReal Yr := by
          rcases le_total Yr 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left h]
        rw [this]; ring

/-- The entropy production with the completed square at `(q, x)`. -/
noncomputable def dφ (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (q x : ℝ) : ℝ≥0∞ :=
  entProdCorr (F.θ q (y q x)) (corr F χ₁ χ₄ β t₀ q (y q x)) fun v => f q (x, v)

set_option maxHeartbeats 1000000 in
/-- The balance of `𝓔 - 𝓒` with a cut-off function. -/
lemma cut_level (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K)
    {Cχ L : ℝ} (hL : 1 ≤ L) {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hDfin : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, entProd (fun v => f q (x, v))) < ⊤) {m' : ℝ} (hm' : 0 ≤ m')
    {er : ℝ × ℝ → ℝ} (her : Measurable er) {sd : ℝ × ℝ → ℝ}
    (hpt : ∀ q ∈ Icc s t, ∀ᵐ x : ℝ, entProd (fun v => f q (x, v)) ≠ ⊤ → dφ F χ₁ χ₄ β t₀ y f q x ≠ ⊤ ∧
      -(F.θ q (y q x) * (entProd (fun v => f q (x, v))).toReal) + balance F q (y q x) (fun v => f q (x, v))
        - (∫ v, Q (fun v => f q (x, v)) v * corr F χ₁ χ₄ β t₀ q (y q x) v)
        - (∫ v, f q (x, v) * corrDeriv F χ₁ χ₄ β t₀ q (y q x)
            (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v) ≤
        -(m' * (dφ F χ₁ χ₄ β t₀ y f q x).toReal) + sd (q, x) + er (q, x))
    {Y Y₂ : ℝ → ℝ≥0∞}
    (hY : ∀ q ∈ Icc s t, (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f q z)) ≤ Y q)
    (hY₂ : ∀ q ∈ Icc s t, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal |corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v)|) ≤ Y₂ q) :
    entW F y f (wt χ) t + (∫⁻ q in Icc s t, ∫⁻ x : ℝ, wt χ x * (ENNReal.ofReal m' * dφ F χ₁ χ₄ β t₀ y f q x)) ≤
      entW F y f (wt χ) s + ENNReal.ofReal |corrInt F χ₁ χ₄ β t₀ y f χ s| + ENNReal.ofReal |corrInt F χ₁ χ₄ β t₀ y f χ t| +
        (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (er (q, x))) +
        (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (sd (q, x))) +
        (∫⁻ q in Icc s t, Y q) + ∫⁻ q in Icc s t, Y₂ q := by
  have hsub : ∀ q ∈ Icc s t, q ∈ Icc t₀ T := fun q hq => ⟨hs.trans hq.1, hq.2.trans ht⟩
  have hsI : s ∈ Icc t₀ T := ⟨hs, hst.trans ht⟩
  have htI : t ∈ Icc t₀ T := ⟨hs.trans hst, ht⟩
  have hcC := h.good.one_le_C
  obtain ⟨K₁, hK₁, h₁⟩ := balance_bound h.good h.hp h.hW
  obtain ⟨K', hK', hK'b⟩ := corrTerm_bound h hcb
  obtain ⟨-, hs0, hsE⟩ := entW_real h hχ hsI
  obtain ⟨-, ht0, htE⟩ := entW_real h hχ htI
  set μ : Measure (ℝ × ℝ) := (volume.restrict (Icc s t)).prod (volume : Measure ℝ) with hμ
  set Bal : ℝ × ℝ → ℝ := fun q => balance F (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) fun v => f q.1 (q.2, v) with hBal
  set M₂ : ℝ × ℝ → ℝ := fun q => ∫ v, corrTerm F χ₁ χ₄ β t₀ T y f (q, v) with hM₂
  have hχm : Measurable fun q : ℝ × ℝ => χ q.2 := hχ.smooth.continuous.measurable.comp measurable_snd
  have hBalm : Measurable Bal := balance_joint h
  have hM₂m : Measurable M₂ := int_joint (corrTerm_meas h hcb)
  -- the two parts are integrable
  have d₁ := duo (G := fun q => χ q.2 * Bal q) (hχm.mul hBalm) (J := 2 * L) (K := K₁ * c.C) hst (fun q hq => by
    filter_upwards [slice_adm h (hsub q hq)] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ]
      apply ENNReal.ofReal_le_ofReal
      simp only [hBal, pj_eq (hsub q hq)]
      have h2 := (h₁ t₀ T F A r h.ref q (hsub q hq) (y q x) _ hx).1
      have h3 : A q (y q x) ≤ c.C :=
        (h.ref.A_le q (hsub q hq) _).trans (div_le_self (by linarith) (h.ht₀.trans (hsub q hq).1))
      rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
      calc _ ≤ 1 * (K₁ * A q (y q x)) := mul_le_mul (hχ.le_one x) h2 (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
    · simp [hχ.eq_zero x hxJ])
  have d₂ := duo (G := fun q => χ q.2 * M₂ q) (hχm.mul hM₂m) (J := 2 * L) (K := K') hst (fun q hq => by
    filter_upwards [hK'b q (hsub q hq)] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ]
      refine le_trans ?_ ((ofReal_abs_integral_le _).trans hx.1)
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one x)
    · simp [hχ.eq_zero x hxJ])
  set G : ℝ × ℝ → ℝ := fun q => χ q.2 * Bal q - χ q.2 * M₂ q with hG
  have hGm : Measurable G := (hχm.mul hBalm).sub (hχm.mul hM₂m)
  have hGi : Integrable G μ := d₁.1.sub d₂.1
  have hGint : (∫ q, G q ∂μ) = (∫ q, χ q.2 * Bal q ∂μ) - ∫ q, χ q.2 * M₂ q ∂μ := integral_sub d₁.1 d₂.1
  have hGsplit := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGi
  have hPf : (∫⁻ q, ENNReal.ofReal (G q) ∂μ) ≠ ⊤ := hGi.lintegral_lt_top.ne
  have hNf : (∫⁻ q, ENNReal.ofReal (-G q) ∂μ) ≠ ⊤ := hGi.neg.lintegral_lt_top.ne
  -- the balance of the entropy and of the correction
  have hX : (∫ q in s..t, ∫ x : ℝ, χ x * balance F q (y q x) (fun v => f q (x, v))) = ∫ q, χ q.2 * Bal q ∂μ := by
    rw [← d₁.2.1]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le hst] at hq
    simp only [hBal, pj_eq (hsub q hq)]
  have hbal := corr_balance h hcb hL hχ hs hst ht
  have h2 := entropy_cutoff h.good h.hp h.ht₀ h.hT h.ref h.sol h.coord hχ.smooth hχ.comp hχ.nonneg hs hst ht
  have h3 := entropy_cutoff_nonneg h.good h.hp h.ht₀ h.hT h.ref h.sol h.coord hχ.smooth hχ.comp hχ.nonneg hs hst ht
  rw [hX] at h2 h3
  -- the inequality at a point
  set Dθ : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (χ q.2 * F.θ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)) *
    entProd (fun v => f q.1 (q.2, v)) with hDθ
  have hDθm : Measurable Dθ := (ENNReal.measurable_ofReal.comp (hχm.mul (θ_gl h))).mul (entProd_meas h.sol.meas)
  have hI : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ q (y q x)) * entProd (fun v => f q (x, v))) =
      ∫⁻ q in Icc s t, ∫⁻ x : ℝ, Dθ (q, x) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun q hq => ?_
    simp only [hDθ, pj_eq (hsub q hq)]
  have m₁ : Measurable fun q => ENNReal.ofReal (G q) := ENNReal.measurable_ofReal.comp hGm
  have m₂ : Measurable fun q => ENNReal.ofReal (-G q) := ENNReal.measurable_ofReal.comp hGm.neg
  have m₃ : Measurable fun q => ENNReal.ofReal (er q) := ENNReal.measurable_ofReal.comp her
  have hDq : ∀ᵐ q ∂(volume.restrict (Icc s t)), (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) < ⊤ :=
    ae_lt_top ((entProd_meas h.sol.meas).lintegral_prod_right') hDfin.ne
  have hq1 : ∀ᵐ q ∂(volume.restrict (Icc s t)),
      (∫⁻ x, ENNReal.ofReal (G (q, x))) + (∫⁻ x : ℝ, wt χ x * (ENNReal.ofReal m' * dφ F χ₁ χ₄ β t₀ y f q x)) ≤
      (∫⁻ x, ENNReal.ofReal (-G (q, x))) + (∫⁻ x, Dθ (q, x)) + (∫⁻ x, ENNReal.ofReal (er (q, x))) +
        ∫⁻ x, ENNReal.ofReal (sd (q, x)) := by
    filter_upwards [hDq, ae_restrict_mem measurableSet_Icc] with q hqD hq
    have hqI := hsub q hq
    have hpr : Measurable fun x : ℝ => (q, x) := measurable_prodMk_left
    have n₁ : Measurable fun x : ℝ => ENNReal.ofReal (G (q, x)) := m₁.comp hpr
    have n₂ : Measurable fun x : ℝ => ENNReal.ofReal (-G (q, x)) := m₂.comp hpr
    have n₃ : Measurable fun x : ℝ => ENNReal.ofReal (er (q, x)) := m₃.comp hpr
    have n₄ : Measurable fun x : ℝ => Dθ (q, x) := hDθm.comp hpr
    rw [← lint_add4 n₂ n₄ n₃, ← lintegral_add_left n₁]
    have hDx : ∀ᵐ x : ℝ, entProd (fun v => f q (x, v)) < ⊤ :=
      ae_lt_top ((entProd_meas h.sol.meas).comp hpr) hqD.ne
    refine lintegral_mono_ae ?_
    filter_upwards [hDx, hpt q hq, hK'b q hqI] with x hxD hx hxb
    obtain ⟨hfin, hineq⟩ := hx hxD.ne
    have hM : M₂ (q, x) = (∫ v, Q (fun v => f q (x, v)) v * corr F χ₁ χ₄ β t₀ q (y q x) v) +
        ∫ v, f q (x, v) * corrDeriv F χ₁ χ₄ β t₀ q (y q x)
            (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v := by
      rw [← integral_add hxb.2.1 hxb.2.2]
      simp only [hM₂, corrTerm, pj_eq hqI]
    have hB : Bal (q, x) = balance F q (y q x) fun v => f q (x, v) := by simp only [hBal, pj_eq hqI]
    have hθ0 := θ_pos h hqI (y q x)
    have hχ0 := hχ.nonneg x
    have hχ1 := hχ.le_one x
    set D := (entProd (fun v => f q (x, v))).toReal with hD
    set E := (dφ F χ₁ χ₄ β t₀ y f q x).toReal with hE
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
    have e₁ : Dθ (q, x) = ENNReal.ofReal (χ x * F.θ q (y q x) * D) := by
      simp only [hDθ, pj_eq hqI]
      rw [ENNReal.ofReal_mul (p := χ x * F.θ q (y q x)) (by positivity), hD, ENNReal.ofReal_toReal hxD.ne]
    have e₂ : wt χ x * (ENNReal.ofReal m' * dφ F χ₁ χ₄ β t₀ y f q x) = ENNReal.ofReal (χ x * (m' * E)) := by
      rw [ENNReal.ofReal_mul hχ0, ENNReal.ofReal_mul hm', hE, ENNReal.ofReal_toReal hfin]; rfl
    rw [e₁, e₂]
    have hle : G (q, x) + χ x * (m' * E) ≤ χ x * F.θ q (y q x) * D + χ x * er (q, x) + χ x * sd (q, x) := by
      simp only [hG]
      rw [hM, hB]
      have := mul_le_mul_of_nonneg_left hineq hχ0
      nlinarith
    refine (enn_split (by positivity) hle).trans ?_
    have hcut : ∀ u : ℝ, ENNReal.ofReal (χ x * u) ≤ ENNReal.ofReal u := fun u => by
      rw [ENNReal.ofReal_mul hχ0]
      calc _ ≤ 1 * ENNReal.ofReal u := by
            gcongr
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hχ1
        _ = _ := one_mul _
    exact add_le_add (add_le_add le_rfl (hcut _)) (hcut _)
  have hmain : (∫⁻ q, ENNReal.ofReal (G q) ∂μ) +
      (∫⁻ q in Icc s t, ∫⁻ x : ℝ, wt χ x * (ENNReal.ofReal m' * dφ F χ₁ χ₄ β t₀ y f q x)) ≤
      (∫⁻ q, ENNReal.ofReal (-G q) ∂μ) + (∫⁻ q in Icc s t, ∫⁻ x : ℝ, Dθ (q, x)) +
        (∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (er (q, x))) + ∫⁻ q in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (sd (q, x)) := by
    rw [hμ, lintegral_prod _ m₁.aemeasurable, lintegral_prod _ m₂.aemeasurable,
      ← lintegral_add_left m₁.lintegral_prod_right',
      ← lint_add4 m₂.lintegral_prod_right' hDθm.lintegral_prod_right' m₃.lintegral_prod_right']
    exact lintegral_mono_ae hq1
  rw [← ENNReal.ofReal_toReal hPf, ← ENNReal.ofReal_toReal hNf] at hmain
  rw [hI] at h2
  have hfa := final_arith (Cs := corrInt F χ₁ χ₄ β t₀ y f χ s) (Ct := corrInt F χ₁ χ₄ β t₀ y f χ t)
    (e₂ := ∫ q, (∫ v, corrFlux F χ₁ χ₄ β t₀ T y f χ (q, v)) ∂μ) hs0 ht0 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (by rw [← hGsplit, hGint, hbal]; ring) h3 h2 hmain
  rw [hsE, htE] at hfa
  refine hfa.trans (add_le_add (add_le_add le_rfl (ofReal_interval_le hst hY)) ?_)
  refine (ofReal_abs_integral_le _).trans ?_
  have m₄ : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |∫ v, corrFlux F χ₁ χ₄ β t₀ T y f χ (q, v)| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (int_joint (corrFlux_meas h hcb χ)))
  rw [hμ, lintegral_prod _ m₄.aemeasurable]
  refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
  exact (lintegral_mono fun x => ofReal_abs_integral_le _).trans (hY₂ q hq)

end EntAux

end GasFollowsEuler

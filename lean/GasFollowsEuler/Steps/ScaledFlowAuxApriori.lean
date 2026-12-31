-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.NormBound

public import GasFollowsEuler.Steps.Tail

public import GasFollowsEuler.Steps.LinInverse

public import GasFollowsEuler.Steps.GoodTimes

public import GasFollowsEuler.Steps.ScaledFlowAuxTime

public import GasFollowsEuler.Steps.ScaledFlowAuxEnt

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Theorem 1.2: the bounds as long as the norm is at most `W`
-/

namespace GasFollowsEuler

namespace SFlow

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

theorem two_lt_growthExp {p : ℝ} (hp : 6 < p) : 2 < growthExp (min p 13) := by
  have h : 6 < min p 13 := lt_min hp (by norm_num)
  exact lt_min (by norm_num) (by linarith)

theorem phaseNorm_mono_exp {q q' : ℝ} (hq : q' ≤ q) (g : Phase → ℝ) : phaseNorm q' g ≤ phaseNorm q g := by
  refine essSup_mono_ae (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
  have h1 := one_le_ang z.2
  gcongr

theorem tailSplit_weaken {p q q' W W' γ t₀ T : ℝ} {f : ℝ → Phase → ℝ} (hq : q' ≤ q) (hW : W ≤ W')
    (h : TailSplit p q W γ t₀ T f) : TailSplit p q' W' γ t₀ T f := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hpos, h⟩ := h
  refine ⟨f₁, f₂, hf₁, hf₂, hpos, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h t ht
  exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    (phaseNorm_mono_exp hq _).trans (h3.trans (ENNReal.ofReal_le_ofReal hW))⟩

/-- The last term in the bound for the production. -/
theorem rest_le {C M t₀ s t : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (ht₀ : 0 < t₀) (hs : t₀ ≤ s) (_hst : s ≤ t) {E : ℝ → ℝ≥0∞}
    (hE : ∀ q ∈ Icc s t, E q ≤ ENNReal.ofReal M) :
    ENNReal.ofReal C * ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + E q) ≤
      ENNReal.ofReal (C * (1 + M) * t₀ ^ (-(1 / 2) : ℝ) * (t - s)) := by
  have h1 : ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + E q) ≤
      ∫⁻ _q in Icc s t, ENNReal.ofReal (t₀ ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (1 + M) := by
    refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
    have h2 : (1 : ℝ≥0∞) + E q ≤ ENNReal.ofReal (1 + M) := by
      rw [ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]
      gcongr
      exact hE q hq
    have h3 : q ^ (-(1 / 2) : ℝ) ≤ t₀ ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ht₀ (hs.trans hq.1) (by norm_num)
    gcongr
  have h4 : 0 ≤ t₀ ^ (-(1 / 2) : ℝ) := by positivity
  calc _ ≤ ENNReal.ofReal C * ∫⁻ _q in Icc s t, ENNReal.ofReal (t₀ ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (1 + M) := by
        gcongr
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hC]
        congr 1; ring

/-- All conditions on the first time hold for late times. -/
theorem exists_late {α : ℝ} (hα : 0 < α) (C C' S G' κ δ δ₂ T₁ T₂ μ ts : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) (hδ₂ : 0 < δ₂) (hμ : 0 < μ) :
    ∃ t' ≥ (1 : ℝ), ts ≤ t' ∧ ∀ t₀ ≥ t', C * t₀ ^ (-α) ≤ 1 / 2 ∧ S / t₀ ≤ 1 / 2 ∧ G' / t₀ ≤ μ ∧
      C' * t₀ ^ (-(1 / 2) : ℝ) ≤ κ ∧ C' * t₀ ^ (-(1 / 2) : ℝ) * (2 * T₁) ≤ δ / 2 ∧
      C' * t₀ ^ (-(1 / 2) : ℝ) * T₂ ≤ δ₂ / 2 := by
  have h1 : Tendsto (fun t : ℝ => C * t ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  have h2 : Tendsto (fun t : ℝ => C' * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C'
  have h3 : ∀ X : ℝ, Tendsto (fun t : ℝ => C' * t ^ (-(1 / 2) : ℝ) * X) atTop (𝓝 0) := fun X => by
    simpa using h2.mul_const X
  have h4 : ∀ X : ℝ, Tendsto (fun t : ℝ => X / t) atTop (𝓝 0) := fun X => tendsto_const_nhds.div_atTop tendsto_id
  have h := (h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    (((h4 S).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (((h4 G').eventually_le_const hμ).and
      ((h2.eventually_le_const hκ).and (((h3 (2 * T₁)).eventually_le_const (half_pos hδ)).and
        ((h3 T₂).eventually_le_const (half_pos hδ₂))))))
  obtain ⟨t', ht'⟩ := eventually_atTop.1 h
  exact ⟨max t' (max 1 ts), (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    fun t₀ ht₀ => ht' t₀ ((le_max_left _ _).trans ht₀)⟩

/-- The hypothesis on the entropy from bounds for the weighted entropy and the production. -/
theorem entropyHyp_of_bounds {c : RefConst} {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}
    (hF : FlowFrame c T L K t₀ U F A r X) {t₁ T' e H₁ κ : ℝ} {y : ℝ → ℝ → ℝ} (hy : Measurable (Function.uncurry y))
    {f : ℝ → Phase → ℝ} (ht₁ : t₀ ≤ t₁) (hT' : T' ≤ (1 + T) * t₀) (he : c.m⁻¹ * e ≤ H₁)
    (hE : ∀ t ∈ Icc t₁ T', weightedEnt F y f t ≤ ENNReal.ofReal e)
    (hD : ∀ s t, t₁ ≤ s → s ≤ t → t ≤ T' → totalProd f s t ≤ ENNReal.ofReal (H₁ + κ * (t - s))) :
    EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₁ T' f (fun t x => F.state t (y t x)) := by
  have hs : Icc t₁ T' ⊆ Icc t₀ ((1 + T) * t₀) := Icc_subset_Icc ht₁ hT'
  have hm := hF.good.m_pos
  refine ⟨?_, fun t ht x => hF.box (hs ht) _, ?_, hD⟩
  · have hyp : Measurable fun q : ℝ × Phase => (q.1, y q.1 q.2.1) :=
      measurable_fst.prodMk (hy.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    have h1 : Measurable fun q : ℝ × Phase => (F.state q.1 (y q.1 q.2.1)).ρ := (hF.meas_τ.comp hyp).inv
    have h2 : Measurable fun q : ℝ × Phase => (F.state q.1 (y q.1 q.2.1)).u := hF.meas_u.comp hyp
    have h3 : Measurable fun q : ℝ × Phase => (F.state q.1 (y q.1 q.2.1)).θ := hF.meas_θ.comp hyp
    have h5 : Measurable fun q : ℝ × Phase => ‖q.2.2 - (F.state q.1 (y q.1 q.2.1)).u • e1‖ ^ 2 :=
      (((measurable_snd.comp measurable_snd).sub (h2.smul_const e1)).norm).pow_const 2
    unfold State.gas maxwellian
    exact (h1.mul ((h3.const_mul (2 * Real.pi)).pow_const (-(3 : ℝ) / 2))).mul
      (Real.measurable_exp.comp (h5.neg.div (h3.const_mul 2)))
  · intro t ht
    calc _ ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := relEnt_le_weightedEnt hF y f (hs ht)
      _ ≤ ENNReal.ofReal c.m⁻¹ * ENNReal.ofReal e := by gcongr; exact hE t ht
      _ = ENNReal.ofReal (c.m⁻¹ * e) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal he

/-- What we know about a solution whose norm is at most `W`: the bound `Ψ` for the norm, which does not depend on `W`, the
entropy, the hypotheses of the other propositions, and the production, bounded by the integral of a function `k`. -/
structure Controlled (c : RefConst) (p H₁ κ₁ T₁ Ψ C α t₀ t₁ T' e₁ : ℝ) (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) : Prop where
  norm : ∀ t ∈ Icc t₁ T', phaseNorm p (f t) ≤ ENNReal.ofReal Ψ
  ent : ∀ t ∈ Icc t₁ T', weightedEnt F y f t ≤ ENNReal.ofReal (C * (e₁ + t₀ ^ (-α)))
  hyp : EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ₁ t₁ T' f (fun t x => F.state t (y t x))
  loss : LossBound T₁ (Real.log 8) t₁ T' f
  prod : ∃ k : ℝ → ℝ≥0∞, (∫⁻ q in Icc t₁ T', k q) ≤ ENNReal.ofReal (C * (e₁ + t₀ ^ (-α))) ∧
    ∀ s t, t₁ ≤ s → s ≤ t → t ≤ T' →
      totalProd f s t ≤ 2 * (∫⁻ q in Icc s t, k q) + ENNReal.ofReal (C * t₀ ^ (-(1 / 2) : ℝ) * (t - s))

set_option maxHeartbeats 2000000 in
/-- As long as the norm is at most `W = C₄ Ψ`, it is at most `Ψ`, and the entropy is at most a constant times the entropy at the
beginning, up to a negative power of `t₀`. -/
theorem apriori (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ l₁ > (1 : ℝ), ∀ c : RefConst, c.Good → c.l₀ ≤ l₁ → ∀ T > (0 : ℝ), ∀ L, ∀ K ≥ (1 : ℝ), ∀ h₁ ≥ (0 : ℝ), ∀ P ≥ (1 : ℝ),
      ∀ C₄ ≥ (1 : ℝ), ∃ Ψ ≥ P, ∃ H₁ ≥ (1 : ℝ), ∃ κ₁ ∈ Ioo (0 : ℝ) 1, ∃ T₁ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∃ ts ≥ (1 : ℝ),
        ∃ α ∈ Ioo (0 : ℝ) 1, ∀ (t₀ : ℝ) (U : ℝ → ℝ → State) (F : Ref) (A r X : ℝ → ℝ → ℝ), FlowFrame c T L K t₀ U F A r X →
          ts ≤ t₀ → ∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀), ∀ T' ∈ Icc t₁ ((1 + T) * t₀),
          ∀ (x₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), IsSolution 1 p t₁ (Icc t₁ T') f f₀ →
          (∀ t ∈ Icc t₁ T', phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ)) → IsMassCoord t₁ x₀ (Icc t₁ T') f y →
          Measurable (Function.uncurry y) → phaseNorm p f₀ ≤ ENNReal.ofReal P → ∀ e₁ ∈ Icc 0 h₁,
          weightedEnt F y f t₁ ≤ ENNReal.ofReal e₁ → Controlled c p H₁ κ₁ T₁ Ψ C α t₀ t₁ T' e₁ F y f := by
  obtain ⟨l₁, hl₁, hEB⟩ := entropy_balance H hp
  refine ⟨l₁, hl₁, fun c hc hcl T hT L K hK h₁ hh₁ P hP C₄ hC₄ => ?_⟩
  obtain ⟨χ₁, χ₄, hχ₁, hχ₄⟩ := exists_linSolutions H (two_lt_growthExp hp)
  obtain ⟨C₀, hC₀, hEB⟩ := hEB c hc hcl
  obtain ⟨κ₀, hκ₀, C₅, hC₅, hmac5, hmac6⟩ := macroP_le_velEnt hc hp
  have hm := hc.m_pos
  have hcC := hc.one_le_C
  -- the numbers that do not depend on `W`
  set lam₀ : ℝ := (C₀ / 2 + c.C * C₅) * K * c.m⁻¹ with hlam₀
  have hlam₀0 : 0 < lam₀ := by positivity
  set G : ℝ := growFactor (T * lam₀) with hG
  have hG1 : 1 ≤ G := growFactor_ge (by positivity)
  set μ : ℝ := c.m / 2 with hμ
  have hμ0 : 0 < μ := by positivity
  set h₂ : ℝ := 2 * G * (2 * h₁ + 1) with hh₂
  set φ₂ : ℝ := 2 / μ * G * (2 * h₁ + 1) with hφ₂
  have hh₂0 : 0 ≤ h₂ := by positivity
  have hφ₂0 : 0 ≤ φ₂ := by positivity
  have hh₁₂ : h₁ ≤ h₂ := by
    rw [hh₂]; nlinarith only [hG1, hh₁, mul_nonneg (sub_nonneg.2 hG1) hh₁]
  set a : ℝ := 2 * φ₂ with ha
  have ha0 : 0 ≤ a := by positivity
  set M : ℝ := 2 * h₂ + 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set H₁ : ℝ := a + 1 + c.m⁻¹ * M with hH₁
  have hH₁a : a + 1 ≤ H₁ := by
    have : 0 ≤ c.m⁻¹ * M := by positivity
    linarith
  have hBm : 0 < min c.m c.B⁻¹ := lt_min hm (inv_pos.2 (zero_lt_one.trans_le hc.one_le_B))
  have hBB : 1 ≤ max c.B c.m⁻¹ := hc.one_le_B.trans (le_max_left _ _)
  obtain ⟨κ, hκ, δ, hδ, T₁, hT₁, Γ, hΓ, hNB⟩ := norm_bound H (m := min c.m c.B⁻¹) (B := max c.B c.m⁻¹) (H₁ := H₁) hp
    hBm hBB (by linarith)
  set n : ℕ := ⌊4 * a / δ⌋₊ with hn
  set Ψ : ℝ := Γ ^ (n + 2) * (P + 1) with hΨ
  have hPΨ : P ≤ Ψ := by
    have : 1 ≤ Γ ^ (n + 2) := one_le_pow₀ hΓ
    calc P ≤ 1 * (P + 1) := by linarith
      _ ≤ _ := by rw [hΨ]; gcongr
  -- the numbers that depend on `W`
  set W : ℝ := C₄ * Ψ with hWdef
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hC₄ (hP.trans hPΨ)
  have hW0 : 0 ≤ W := by linarith
  obtain ⟨γ, hγ, Ct, hCt, hTS⟩ := tail_split H (q := max p 13) hp (le_max_left _ _) hW hT₁
  obtain ⟨C, hC, ts, hts, α, hα, β, hβ, hEB⟩ := hEB χ₁ χ₄ hχ₁ hχ₄ (max W Ct) (hW.trans (le_max_left _ _)) γ hγ
  obtain ⟨Cc, hCc, hcrude⟩ := entropy_crude hc hp hW
  obtain ⟨C₆, hC₆, hmac6⟩ := hmac6 W hW
  set Ip : ℝ := ∫ v : Vec3, ang v ^ (-(p - 2)) with hIp
  have hIp0 : 0 ≤ Ip := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  set κg : ℝ := κ₀ / (Ip + 1) with hκg
  have hκg0 : 0 < κg := by positivity
  have hκgI : κg * Ip ≤ κ₀ := by
    rw [hκg, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only) hκ₀.le
  obtain ⟨T₂, hT₂, δ₂, hδ₂, t₂, ht₂, hgood⟩ := good_times H hc (m := min c.m c.B⁻¹) (B := max c.B c.m⁻¹) (H₁ := H₁)
    (κ₁ := κ) (T₁ := T₁) (W := W) (κ := κg) hp hBm hBB (by linarith) hκ.1 hκ.2 hT₁ hW hκg0
  have hT₂0 : 0 < T₂ := by linarith
  set S₁ : ℝ := (C₀ / 2 + c.C * C₆) * K * c.m⁻¹ * M with hS₁
  have hS₁0 : 0 ≤ S₁ := by positivity
  obtain ⟨t', ht'1, ht'ts, hlate⟩ := exists_late hα.1 (C * (2 + M)) (C * (1 + M)) (2 * S₁ * T₂)
    (G * (4 * S₁ * T₂ / (δ₂ / 4))) κ δ δ₂ T₁ T₂ (μ / 2) (max ts t₂) hκ.1 hδ.1 hδ₂ (by positivity)
  set Cs : ℝ := C * (2 + M) + 2 * S₁ * T₂ with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set Cf : ℝ := 2 * G * (2 + Cs) + 2 / μ * G * (2 + Cs) + C * (1 + M) with hCf
  have hCfa : 0 ≤ 2 * G * (2 + Cs) := by positivity
  have hCfb : 0 ≤ 2 / μ * G * (2 + Cs) := by positivity
  have hCfc : 1 ≤ C * (1 + M) := one_le_mul_of_one_le_of_one_le hC (by linarith)
  refine ⟨Ψ, hPΨ, H₁, by linarith, κ, hκ, T₁, hT₁, Cf, by linarith, t', ht'1, α, hα, ?_⟩
  intro t₀ U F A r X hF ht₀ t₁ ht₁ T' hT' x₀ f f₀ y hf hfn hy hym hf₀ e₁ he₁ hE₁
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := hlate t₀ ht₀
  have ht₀1 : 1 ≤ t₀ := ht'1.trans ht₀
  have ht0 : 0 < t₀ := by linarith
  have ht₁0 : 0 < t₁ := ht0.trans_le ht₁.1
  have ht₁' : t₁ ≤ T' := hT'.1
  have hE₁' : weightedEnt F y f t₁ < ⊤ := hE₁.trans_lt ENNReal.ofReal_lt_top
  have hFref := hF.isRef t₁ ht₁
  set ε : ℝ := C * t₀ ^ (-α) with hε
  have hε0 : 0 ≤ ε := by positivity
  set s₁ : ℝ := S₁ / t₀ with hs₁
  have hs₁0 : 0 ≤ s₁ := by positivity
  set s : ℝ := ε * (2 + M) + 2 * s₁ * T₂ with hsdef
  have hs1 : s ≤ 1 := by
    have e1 : ε * (2 + M) = C * (2 + M) * t₀ ^ (-α) := by rw [hε]; ring
    have e2 : 2 * s₁ * T₂ = 2 * S₁ * T₂ / t₀ := by rw [hs₁]; ring
    rw [hsdef, e1, e2]; linarith
  have hε1 : ε ≤ 1 := by
    have h1 : 0 ≤ 2 * s₁ * T₂ := by positivity
    have h2 : ε ≤ ε * (2 + M) := le_mul_of_one_le_right hε0 (by linarith only [hM0])
    linarith only [h1, h2, hs1, hsdef]
  have hsC : s ≤ Cs * t₀ ^ (-α) := by
    have h1 : t₀⁻¹ ≤ t₀ ^ (-α) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ht₀1 (by linarith [hα.2])
    have h2 : 2 * s₁ * T₂ ≤ 2 * S₁ * T₂ * t₀ ^ (-α) := by
      calc 2 * s₁ * T₂ = 2 * S₁ * T₂ * t₀⁻¹ := by rw [hs₁]; field_simp
        _ ≤ _ := by gcongr
    rw [hsdef, hCs, hε]; linarith
  -- the consequences of the hypothesis on the entropy
  have hcons : ∀ T'' ∈ Icc t₁ T', (∀ t ∈ Icc t₁ T'', weightedEnt F y f t ≤ ENNReal.ofReal M) →
      (∀ s t, t₁ ≤ s → s ≤ t → t ≤ T'' → totalProd f s t ≤ ENNReal.ofReal (a + 1 + κ * (t - s))) →
        EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₁ T'' f (fun t x => F.state t (y t x)) ∧
        (∀ t ∈ Icc t₁ T'', weightedEnt F y f t ≤ ENNReal.ofReal (2 * G * (2 * e₁ + s))) ∧
        corrProd F χ₁ χ₄ β t₁ y f t₁ T'' ≤ ENNReal.ofReal (2 / μ * G * (2 * e₁ + s)) ∧
        ∀ s t, t₁ ≤ s → s ≤ t → t ≤ T'' → totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₁ y f s t +
          ENNReal.ofReal (C * (1 + M) * t₀ ^ (-(1 / 2) : ℝ) * (t - s)) := by
    intro T'' hT'' hE hD
    have hsub : Icc t₁ T'' ⊆ Icc t₁ T' := Icc_subset_Icc_right hT''.2
    have hT''e : T'' ≤ (1 + T) * t₀ := hT''.2.trans hT'.2
    have hIcc : ∀ t ∈ Icc t₁ T'', t ∈ Icc t₀ ((1 + T) * t₀) := fun t ht => ⟨ht₁.1.trans ht.1, ht.2.trans hT''e⟩
    have hyp : EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₁ T'' f (fun t x => F.state t (y t x)) := by
      refine entropyHyp_of_bounds hF hym ht₁.1 hT''e (e := M) (by linarith) hE
        fun s' t h1 h2 h3 => (hD s' t h1 h2 h3).trans ?_
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hf' := isSolution_mono hsub hf
    have hfn' : ∀ t ∈ Icc t₁ T'', phaseNorm p (f t) ≤ ENNReal.ofReal W := fun t ht => hfn t (hsub ht)
    have hloss := (hNB t₁ T'' f f₀ _ hT''.1 hf' hyp).1
    have htail := tailSplit_weaken (le_max_right p 13) (le_max_right W Ct) (hTS t₁ T'' f f₀ hT''.1 hf' hfn' hloss)
    have hFr := isRef_mono hT''e hFref
    have hy' := isMassCoord_mono hsub hy
    have ht₁s : max ts t₂ ≤ t₁ := (ht'ts.trans ht₀).trans ht₁.1
    obtain ⟨⟨g, hgm, hgi, hb1⟩, hb2⟩ := hEB t₁ T'' x₀ F A r f f₀ y ((le_max_left _ _).trans ht₁s) hT''.1 hFr hf'
      (fun t ht => (hfn' t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) htail hy' hE₁'
    have hεt : C * t₁ ^ (-α) ≤ ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht0 ht₁.1 (by linarith [hα.1])) (by linarith)
    have hprod' : ∀ s' t, t₁ ≤ s' → s' ≤ t → t ≤ T'' → totalProd f s' t ≤ 2 * corrProd F χ₁ χ₄ β t₁ y f s' t +
        ENNReal.ofReal (C * (1 + M) * t₀ ^ (-(1 / 2) : ℝ) * (t - s')) := fun s' t h1 h2 h3 =>
      (hb2 s' t h1 h2 h3).trans (add_le_add le_rfl (rest_le (by linarith) hM0 ht0 (ht₁.1.trans h1) h2
        fun q hq => hE q ⟨h1.trans hq.1, hq.2.trans h3⟩))
    have hfm : ∀ t, Measurable (f t) := fun t => hf.meas.comp measurable_prodMk_left
    have hymt : ∀ t, Measurable (y t) := fun t => hym.comp measurable_prodMk_left
    have hsd : ∀ q ∈ Icc t₁ T'', signDefect C₀ F A y f q ≤ ENNReal.ofReal s₁ ∧
        (phaseNorm p (fun z => f q z - refGas F y q z) ≤ ENNReal.ofReal κg →
          signDefect C₀ F A y f q ≤ ENNReal.ofReal (lam₀ / t₀) * weightedEnt F y f q) := by
      intro q hq
      have h := macro_ae hF (y := y) (f := f) hp hW0 hκg0.le hκgI hmac5 hmac6 (hIcc q hq) (hfm q)
        (hf.nonneg q (hsub hq)) (hfn' q hq)
      constructor
      · refine (signDefect_le hF hp hW0 (by linarith) (by linarith) (hIcc q hq) (hfm q) (hf.nonneg q (hsub hq))
          (hfn' q hq) (hymt q) h.1).trans ?_
        calc _ ≤ ENNReal.ofReal ((C₀ / 2 + c.C * C₆) * K * c.m⁻¹ / t₀) * ENNReal.ofReal M := by gcongr; exact hE q hq
          _ = ENNReal.ofReal s₁ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [hs₁, hS₁]; ring
      · intro hn
        exact signDefect_le hF hp hW0 (by linarith) (by linarith) (hIcc q hq) (hfm q) (hf.nonneg q (hsub hq))
          (hfn' q hq) (hymt q) (h.2 hn)
    have hcl := close_balance (E := weightedEnt F y f) (SD := signDefect C₀ F A y f)
      (k := fun q => ∫⁻ x : ℝ, entProdCorr (F.θ q (y q x)) (corr F χ₁ χ₄ β t₁ q (y q x)) (fun v => f q (x, v)))
      (g := g) (a := t₁) (b := T'') (μ := μ) (ε := ε) (M := M) (e₁ := e₁) (s₁ := s₁) (lam := lam₀ / t₀) (Λ := T * lam₀)
      (τ := T₂) (δ := δ₂ / 4) hT''.1 hμ0 hε0 hε1 hM0 he₁.1 hs₁0 (by positivity)
      (by
        have h1 : T'' - t₁ ≤ T * t₀ := by linarith [ht₁.1]
        calc lam₀ / t₀ * (T'' - t₁) ≤ lam₀ / t₀ * (T * t₀) := by gcongr
          _ = T * lam₀ := by field_simp)
      hT₂0 (by positivity)
      (fun t ht => (hb1 t ht).trans (add_le_add (add_le_add (add_le_add
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) (ENNReal.ofReal_le_ofReal hεt))
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)) le_rfl))
      hE hE₁ (hgi.trans (ENNReal.ofReal_le_ofReal hεt)) (fun q hq => (hsd q hq).1)
      (by
        intro Φ hΦ0 hΦ
        obtain ⟨Bad, hB1, hB2, hB3⟩ := exists_bad hT₂0 (by positivity : 0 < δ₂ / 4) hΦ0 hΦ
          (fun t => ¬ totalProd f (t - T₂) t ≤ ENNReal.ofReal δ₂) (by
            intro t ht hPt
            by_contra hlt
            rw [not_le] at hlt
            refine hPt ((hprod' (t - T₂) t (by linarith [ht.1]) (by linarith) ht.2).trans ?_)
            have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            have h9 : C * (1 + M) * t₀ ^ (-(1 / 2) : ℝ) * (t - (t - T₂)) ≤ δ₂ / 2 := by
              rwa [sub_sub_cancel]
            calc _ ≤ 2 * ENNReal.ofReal (δ₂ / 4) + ENNReal.ofReal (δ₂ / 2) := by
                  gcongr
                  exact hlt.le
              _ = ENNReal.ofReal δ₂ := by
                rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring)
        refine ⟨Bad, hB1, hB2, fun q hq hqB => (hsd q hq).2 ?_⟩
        obtain ⟨h1, h2⟩ := hB3 q hq hqB
        exact hgood t₁ T'' x₀ F A r f f₀ y ((le_max_right _ _).trans ht₁s) hT''.1 hFr hf' hfn' hy' hyp hloss q h1 hq.2
          (not_not.1 h2))
      (by
        refine le_trans (le_of_eq ?_) hl3
        rw [hs₁, ← hG]
        field_simp)
    exact ⟨hyp, hcl.1, hcl.2, hprod'⟩
  have hx1 : 2 * e₁ + s ≤ 2 * h₁ + 1 := by linarith [he₁.2]
  have hx0 : 0 ≤ 2 * e₁ + s := by have := he₁.1; positivity
  -- the continuity argument
  obtain ⟨⟨A₀, hA₀⟩, hgrow⟩ := hcrude t₁ T' x₀ F A r f f₀ y (ht₀1.trans ht₁.1) ht₁' (isRef_mono hT'.2 hFref) hf hfn hy hE₁'
  have hfin : totalProd f t₁ T' ≠ ⊤ := by
    refine lintegral_Icc_ne_top ht₁' (D := ENNReal.ofReal Cc *
      (ENNReal.ofReal A₀ + ENNReal.ofReal Cc * (1 + ENNReal.ofReal A₀))) ?_ ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)⟩)
    · intro s t h1 h2 h3 h4
      change totalProd f s t ≤ _
      have h5 := le_add_self.trans (hgrow s t h1 h2 h3 h4)
      have h6 : ENNReal.ofReal Cc * ENNReal.ofReal Cc⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
      have h7 := hA₀ s ⟨h1, h2.trans h4⟩
      have h8 : Cc * (t - s) ≤ Cc := mul_le_of_le_one_right (by linarith only [hCc]) (by linarith only [h3])
      calc totalProd f s t = ENNReal.ofReal Cc * (ENNReal.ofReal Cc⁻¹ * totalProd f s t) := by
            rw [← mul_assoc, h6, one_mul]
        _ ≤ ENNReal.ofReal Cc * (weightedEnt F y f s + ENNReal.ofReal (Cc * (t - s)) * (1 + weightedEnt F y f s)) := by
            gcongr
        _ ≤ _ := by gcongr
  obtain ⟨η, hη, hshort⟩ := lintegral_Icc_small hfin
  have hstrong := bootstrap (h₁ := h₂) (a := a) (κ := κ) (C := Cc) ht₁' hh₂0 ha0 hκ.1.le (by linarith) hη
    (E := fun t => weightedEnt F y f t) (D := fun s t => totalProd f s t)
    (hE₁.trans (ENNReal.ofReal_le_ofReal (he₁.2.trans hh₁₂)))
    (fun s t h1 h2 h3 h4 => le_self_add.trans (hgrow s t h1 h2 h3 h4)) hshort
    (fun s q t => lintegral_Icc_split _ s q t) (by
      intro T'' hT'' hE hD
      obtain ⟨-, h1, h2, h3⟩ := hcons T'' hT'' hE hD
      refine ⟨fun t ht => (h1 t ht).trans (ENNReal.ofReal_le_ofReal ?_), fun s' t hs hst ht => (h3 s' t hs hst ht).trans ?_⟩
      · have : 2 * G * (2 * e₁ + s) ≤ h₂ := by rw [hh₂]; gcongr
        linarith
      have h4 : corrProd F χ₁ χ₄ β t₁ y f s' t ≤ ENNReal.ofReal φ₂ :=
        ((lintegral_Icc_mono _ hs ht).trans h2).trans (ENNReal.ofReal_le_ofReal (by rw [hφ₂]; gcongr))
      have h5 : C * (1 + M) * t₀ ^ (-(1 / 2) : ℝ) * (t - s') ≤ κ * (t - s') :=
        mul_le_mul_of_nonneg_right hl4 (by linarith)
      have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      have h9 : 0 ≤ κ * (t - s') := mul_nonneg hκ.1.le (by linarith)
      calc _ ≤ 2 * ENNReal.ofReal φ₂ + ENNReal.ofReal (κ * (t - s')) := by gcongr
        _ = _ := by rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ha0 h9])
  obtain ⟨hE, hD⟩ := hstrong
  obtain ⟨hyp, hent, hcorr, hprod⟩ := hcons T' ⟨ht₁', le_rfl⟩
    (fun t ht => (hE t ht).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (fun s t h1 h2 h3 => (hD s t h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hrp : 0 ≤ t₀ ^ (-α) := by positivity
  have hfac : 2 * e₁ + s ≤ (2 + Cs) * (e₁ + t₀ ^ (-α)) := by
    have h1 := mul_nonneg hCs0 he₁.1
    linarith only [h1, hsC, hrp]
  have hNB' := hNB t₁ T' f f₀ _ ht₁' hf hyp
  refine ⟨?_, ?_, hyp, hNB'.1, fun q => ∫⁻ x : ℝ,
      entProdCorr (F.θ q (y q x)) (corr F χ₁ χ₄ β t₁ q (y q x)) (fun v => f q (x, v)), ?_, ?_⟩
  · -- the number of the time intervals with a large production
    have hT₁0 : 0 < T₁ := by linarith
    classical
    let J : Finset ℕ := (Finset.range (⌊(T' - t₁) / T₁⌋₊ + 1)).filter fun k =>
      ENNReal.ofReal δ < totalProd f (t₁ + k * T₁) (min T' (t₁ + (k + 2) * T₁))
    have hJcard : J.card ≤ n := by
      have h1 := card_mul_le (g := fun r => ∫⁻ x : ℝ,
        entProdCorr (F.θ r (y r x)) (corr F χ₁ χ₄ β t₁ r (y r x)) (fun v => f r (x, v))) (t₀ := t₁) (T := T') hT₁0 J
        (ε := ENNReal.ofReal (δ / 4)) (by
          intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
          have hk0 : 0 ≤ (k : ℝ) * T₁ := by positivity
          have hkT : t₁ + k * T₁ ≤ T' := by
            have h3 : k ≤ ⌊(T' - t₁) / T₁⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1)
            have h4 : (k : ℝ) ≤ (T' - t₁) / T₁ :=
              (Nat.le_floor_iff (div_nonneg (by linarith) hT₁0.le)).1 h3
            rw [le_div_iff₀ hT₁0] at h4
            linarith
          have hkm : t₁ + k * T₁ ≤ min T' (t₁ + (k + 2) * T₁) := le_min hkT (by linarith only [hT₁0])
          have h5 := hprod (t₁ + k * T₁) (min T' (t₁ + (k + 2) * T₁)) (by linarith) hkm (min_le_left _ _)
          have h6 : C * (1 + M) * t₀ ^ (-(1 / 2) : ℝ) *
              (min T' (t₁ + (k + 2) * T₁) - (t₁ + k * T₁)) ≤ δ / 2 := by
            refine le_trans ?_ hl5
            have h8 : min T' (t₁ + (k + 2) * T₁) - (t₁ + k * T₁) ≤ 2 * T₁ := by
              have := min_le_right T' (t₁ + ((k : ℝ) + 2) * T₁)
              linarith
            gcongr
          change ENNReal.ofReal (δ / 4) ≤ corrProd F χ₁ χ₄ β t₁ y f (t₁ + k * T₁) (min T' (t₁ + (k + 2) * T₁))
          by_contra hlt
          rw [not_le] at hlt
          refine absurd hk2 (not_lt.2 (h5.trans ?_))
          have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
          have hδ0 := hδ.1
          calc _ ≤ 2 * ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) := by gcongr
            _ = ENNReal.ofReal δ := by
              rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring)
      have h2 : (J.card : ℝ≥0∞) * ENNReal.ofReal (δ / 4) ≤ ENNReal.ofReal a := by
        refine h1.trans ?_
        have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        calc _ ≤ 2 * ENNReal.ofReal φ₂ := by
              gcongr
              exact hcorr.trans (ENNReal.ofReal_le_ofReal (by rw [hφ₂]; gcongr))
          _ = _ := by rw [h8, ← ENNReal.ofReal_mul (by norm_num)]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff ha0] at h2
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hδ.1]
      linarith
    refine hNB'.2 n J hJcard ?_ P hP hf₀
    intro k hk hkT
    by_contra hlt
    refine hk (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_), not_le.1 hlt⟩)
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hT₁0]
    linarith
  · intro t ht
    refine (hent t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ e₁ + t₀ ^ (-α) := by have := he₁.1; positivity
    calc 2 * G * (2 * e₁ + s) ≤ 2 * G * ((2 + Cs) * (e₁ + t₀ ^ (-α))) := by gcongr
      _ = 2 * G * (2 + Cs) * (e₁ + t₀ ^ (-α)) := by ring
      _ ≤ Cf * (e₁ + t₀ ^ (-α)) := mul_le_mul_of_nonneg_right (by linarith) h1
  · refine hcorr.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ e₁ + t₀ ^ (-α) := by have := he₁.1; positivity
    calc 2 / μ * G * (2 * e₁ + s) ≤ 2 / μ * G * ((2 + Cs) * (e₁ + t₀ ^ (-α))) := by gcongr
      _ = 2 / μ * G * (2 + Cs) * (e₁ + t₀ ^ (-α)) := by ring
      _ ≤ Cf * (e₁ + t₀ ^ (-α)) := mul_le_mul_of_nonneg_right (by linarith) h1
  · intro s' t h1 h2 h3
    refine (hprod s' t h1 h2 h3).trans ?_
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h4 : 0 ≤ t - s' := by linarith
    have h5 : C * (1 + M) ≤ Cf := by linarith
    gcongr

end SFlow

end GasFollowsEuler

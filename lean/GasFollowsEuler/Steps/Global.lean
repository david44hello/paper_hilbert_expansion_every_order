-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBound

public import GasFollowsEuler.Steps.NormBound

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.Start

public import GasFollowsEuler.Steps.Tail

public import GasFollowsEuler.Steps.LinInverse

public import GasFollowsEuler.Steps.GlobalAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- A solution for all times `t ≥ t₀` that stays near a rarefaction wave: what the first part of the proof of Theorem 1.4
(Proposition 4.4) gives, together with the reference and the mass coordinate of the gas. -/
structure TracksWave (c : RefConst) (m B K p W H₂ t₀ : ℝ) (L R : State) (F : Ref) (y : ℝ → ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  t₀_ge : 1 ≤ t₀
  good : c.Good
  conn : RarefactionConnected L R
  boxL : L.InBox m B
  boxR : R.InBox m B
  boxM : (midState L R).InBox m B
  sol : IsSolution 1 p t₀ (Ici t₀) f f₀
  norm : ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W
  ref : ∃ r : ℝ → ℝ → ℝ, ∀ T ≥ t₀, IsRef c t₀ T F F.a r
  near : ∃ d : ℝ → ℝ → ℝ, Measurable (Function.uncurry d) ∧
    (∀ t ≥ t₀, ∀ y', stateDist (F.state t y') (massWave L R (y' / t)) ≤ d t y') ∧
    (∀ t ≥ t₀, ∀ y', d t y' ≤ K * t ^ (-(1 / 3) : ℝ)) ∧
    (∀ t ≥ t₀, (∫⁻ y', ENNReal.ofReal (d t y' ^ 2)) ≤ ENNReal.ofReal K) ∧
    (∀ t ≥ t₀, |F.u t 0 - (massWave L R 0).u| ≤ K * t₀ ^ (1 / 3 : ℝ) / t)
  coord : IsMassCoord t₀ (t₀ * (massWave L R 0).u) (Ici t₀) f y
  ent : ∀ t ≥ t₀, weightedEnt F y f t ≤ ENNReal.ofReal H₂
  prod : ∀ ℓ > 0, Tendsto (fun t => totalProd f t (t + ℓ)) atTop (𝓝 0)

/-! ### The states of the reference in the gas -/

/-- The states of the reference at the mass coordinate of the gas, continued as constants outside of the time interval. -/
private noncomputable def gasState (F : Ref) (y : ℝ → ℝ → ℝ) (t₀ T t x : ℝ) : State :=
  F.state (max t₀ (min t T)) (y (max t₀ (min t T)) x)

private theorem gasState_eq {F : Ref} {y : ℝ → ℝ → ℝ} {t₀ T t x : ℝ} (ht : t ∈ Icc t₀ T) :
    gasState F y t₀ T t x = F.state t (y t x) := by
  simp only [gasState, min_eq_left ht.2, max_eq_right ht.1]

private theorem measurable_gasState {c : RefConst} {t₀ T : ℝ} (hT : t₀ ≤ T) {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) {y : ℝ → ℝ → ℝ} (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ)) :
    Measurable (fun q : ℝ × Phase => (gasState F y t₀ T q.1 q.2.1).gas q.2.2) := by
  have hσm : ∀ t, max t₀ (min t T) ∈ Icc t₀ T := fun t => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hψ : Continuous fun q : ℝ × Phase => (max t₀ (min q.1 T), y (max t₀ (min q.1 T)) q.2.1) := by
    refine Continuous.prodMk (by fun_prop) ?_
    exact hy.comp_continuous (f := fun q : ℝ × Phase => (max t₀ (min q.1 T), q.2.1)) (by fun_prop)
      (fun q => ⟨hσm _, mem_univ _⟩)
  have comp : ∀ k : ℝ → ℝ → ℝ, (∀ t ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 2 (Function.uncurry k) (t, y')) →
      Measurable fun q : ℝ × Phase => k (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1) := fun k hk =>
    (continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (g := Function.uncurry k) (hk _ (hσm _) _).continuousAt hψ.continuousAt).measurable
  have h1 := comp F.τ hF.smooth_τ
  have h2 := comp F.u hF.smooth_u
  have h3 := comp F.θ hF.smooth_θ
  change Measurable fun q : ℝ × Phase =>
    (F.τ (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1))⁻¹ *
      (2 * Real.pi * F.θ (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-‖q.2.2 - F.u (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1) • e1‖ ^ 2 /
        (2 * F.θ (max t₀ (min q.1 T)) (y (max t₀ (min q.1 T)) q.2.1)))
  fun_prop

private theorem relEnt_le_weightedEnt {c : RefConst} (hc : c.Good) {t₀ T t : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (ht : t ∈ Icc t₀ T) :
    relEnt (f t) (fun z => (gasState F y t₀ T t z.1).gas z.2) ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := by
  have hm := hc.m_pos
  unfold relEnt weightedEnt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  beta_reduce
  rw [gasState_eq ht, ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (relDensity (f t z) (refGas F y t z)) ≤ _
  set k := relDensity (f t z) (refGas F y t z)
  rcases le_total k 0 with hk | hk
  · rw [ENNReal.ofReal_of_nonpos hk]
    exact bot_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hF.box_θ t ht (y t z.1)).1
    calc k = c.m⁻¹ * (c.m * k) := by field_simp
      _ ≤ c.m⁻¹ * (F.θ t (y t z.1) * k) := by gcongr

private theorem entropyHyp_of_bounds {c : RefConst} (hc : c.Good) {t₀ T T' e H₁ κ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) {y : ℝ → ℝ → ℝ} (hy : ContinuousOn (Function.uncurry y) (Icc t₀ T ×ˢ univ))
    {f : ℝ → Phase → ℝ} (hT' : T' ∈ Icc t₀ T) (he : c.m⁻¹ * e ≤ H₁)
    (hE : ∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal e)
    (hD : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → totalProd f s t ≤ ENNReal.ofReal (H₁ + κ * (t - s))) :
    EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₀ T' f (gasState F y t₀ T) := by
  have hs : Icc t₀ T' ⊆ Icc t₀ T := Icc_subset_Icc_right hT'.2
  have hm := hc.m_pos
  refine ⟨measurable_gasState (hT'.1.trans hT'.2) hF hy, ?_, ?_, hD⟩
  · intro t ht x
    rw [gasState_eq (hs ht)]
    obtain ⟨h1, h2⟩ := hF.box_τ t (hs ht) (y t x)
    obtain ⟨h3, h4⟩ := hF.box_θ t (hs ht) (y t x)
    exact ⟨(min_le_right _ _).trans (inv_anti₀ (hm.trans_le h1) h2), (inv_anti₀ hm h1).trans (le_max_right _ _),
      (hF.box_u t (hs ht) (y t x)).trans (le_max_left _ _), (min_le_left _ _).trans h3, h4.trans (le_max_left _ _)⟩
  · intro t ht
    calc relEnt (f t) (fun z => (gasState F y t₀ T t z.1).gas z.2)
        ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := relEnt_le_weightedEnt hc hF y f (hs ht)
      _ ≤ ENNReal.ofReal c.m⁻¹ * ENNReal.ofReal e := by gcongr; exact hE t ht
      _ = ENNReal.ofReal (c.m⁻¹ * e) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal he

/-! ### Small lemmas -/

private theorem two_lt_growthExp {p : ℝ} (hp : 6 < p) : 2 < growthExp (min p 13) := by
  have h : 6 < min p 13 := lt_min hp (by norm_num)
  exact lt_min (by norm_num) (by linarith)

private theorem phaseNorm_mono_exp {q q' : ℝ} (hq : q' ≤ q) (g : Phase → ℝ) : phaseNorm q' g ≤ phaseNorm q g := by
  refine essSup_mono_ae (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
  have h1 := one_le_ang z.2
  gcongr

private theorem tailSplit_weaken {p q q' W W' γ t₀ T : ℝ} {f : ℝ → Phase → ℝ} (hq : q' ≤ q) (hW : W ≤ W')
    (h : TailSplit p q W γ t₀ T f) : TailSplit p q' W' γ t₀ T f := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hpos, h⟩ := h
  refine ⟨f₁, f₂, hf₁, hf₂, hpos, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h t ht
  exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    (phaseNorm_mono_exp hq _).trans (h3.trans (ENNReal.ofReal_le_ofReal hW))⟩

/-- The last term in the bound for the production. -/
private theorem rest_le {C h₁ s t : ℝ} (hC : 0 ≤ C) (hh₁ : 0 ≤ h₁) (hs : 0 < s) (hst : s ≤ t) {E : ℝ → ℝ≥0∞}
    (hE : ∀ q ∈ Icc s t, E q ≤ ENNReal.ofReal (2 * h₁ + 1)) :
    ENNReal.ofReal C * ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + E q) ≤
      ENNReal.ofReal (C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) * (t - s)) := by
  have h1 : ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + E q) ≤
      ∫⁻ _q in Icc s t, ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (2 * h₁ + 2) := by
    refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
    have h2 : (1 : ℝ≥0∞) + E q ≤ ENNReal.ofReal (2 * h₁ + 2) := by
      calc (1 : ℝ≥0∞) + E q ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * h₁ + 1) := by
            rw [ENNReal.ofReal_one]; gcongr; exact hE q hq
        _ = ENNReal.ofReal (2 * h₁ + 2) := by
            rw [← ENNReal.ofReal_add zero_le_one (by linarith)]; congr 1; ring
    have h3 : q ^ (-(1 / 2) : ℝ) ≤ s ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hs hq.1 (by norm_num)
    gcongr
  have h4 : 0 ≤ s ^ (-(1 / 2) : ℝ) := by positivity
  calc _ ≤ ENNReal.ofReal C * ∫⁻ _q in Icc s t, ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (2 * h₁ + 2) := by
        gcongr
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hC]
        congr 1; ring

/-- All conditions on the first time hold for late times. -/
private theorem exists_late {α : ℝ} (hα : 0 < α) (C C' κ δ T₁ ts : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ t' ≥ (1 : ℝ), ts ≤ t' ∧ ∀ t₀ ≥ t', C * t₀ ^ (-α) ≤ 1 ∧ C' * t₀ ^ (-(1 / 2) : ℝ) ≤ κ ∧
      C' * t₀ ^ (-(1 / 2) : ℝ) * (2 * T₁) ≤ δ / 2 := by
  have h1 : Tendsto (fun t : ℝ => C * t ^ (-α)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hα).const_mul C
  have h2 : Tendsto (fun t : ℝ => C' * t ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C'
  have h3 : Tendsto (fun t : ℝ => C' * t ^ (-(1 / 2) : ℝ) * (2 * T₁)) atTop (𝓝 0) := by
    simpa using h2.mul_const (2 * T₁)
  have h := (h1.eventually_le_const zero_lt_one).and
    ((h2.eventually_le_const hκ).and (h3.eventually_le_const (half_pos hδ)))
  obtain ⟨t', ht'⟩ := eventually_atTop.1 h
  exact ⟨max t' (max 1 ts), (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
    fun t₀ ht₀ => ht' t₀ ((le_max_left _ _).trans ht₀)⟩

/-! ### The bounds as long as the norm is at most `W` -/

/-- As long as the norm is at most `W = C₄ Ψ`, it is at most `Ψ`, and the entropy and its production are bounded by numbers
that depend only on the entropy at the beginning. -/
private theorem apriori (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ l₁ > (1 : ℝ), ∀ c : RefConst, c.Good → c.l₀ ≤ l₁ → ∀ h₁ ≥ (0 : ℝ), ∀ P ≥ (1 : ℝ), ∀ C₄ ≥ (1 : ℝ),
      ∃ Ψ ≥ P, ∃ (χ₁ χ₄ : Vec3 → ℝ) (β C ts : ℝ), 1 ≤ ts ∧
        ∀ (t₀ T x₀ : ℝ) (F : Ref) (r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
          ts ≤ t₀ → t₀ ≤ T → IsRef c t₀ T F F.a r → IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
          (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ)) → IsMassCoord t₀ x₀ (Icc t₀ T) f y →
          weightedEnt F y f t₀ ≤ ENNReal.ofReal h₁ → phaseNorm p f₀ ≤ ENNReal.ofReal P →
            (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal Ψ) ∧
            (∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 1)) ∧
            corrProd F χ₁ χ₄ β t₀ y f t₀ T ≤ ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) ∧
            ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₀ y f s t +
              ENNReal.ofReal (C * s ^ (-(1 / 2) : ℝ) * (t - s)) := by
  obtain ⟨l₁, hl₁, hEB⟩ := entropy_bound H hp
  refine ⟨l₁, hl₁, fun c hc hcl h₁ hh₁ P hP C₄ hC₄ => ?_⟩
  obtain ⟨χ₁, χ₄, hχ₁, hχ₄⟩ := exists_linSolutions H (two_lt_growthExp hp)
  have hm := hc.m_pos
  -- the numbers
  set a : ℝ := 2 * ((2 * h₁ + 1) * (2 / c.m)) with ha
  have ha0 : 0 ≤ a := by positivity
  set H₁ : ℝ := a + 1 + c.m⁻¹ * (2 * h₁ + 2) with hH₁
  have hH₁a : a + 1 ≤ H₁ := by
    have : 0 ≤ c.m⁻¹ * (2 * h₁ + 2) := by positivity
    linarith
  obtain ⟨κ, hκ, δ, hδ, T₁, hT₁, Γ, hΓ, hNB⟩ := norm_bound H (m := min c.m c.B⁻¹) (B := max c.B c.m⁻¹) (H₁ := H₁) hp
    (lt_min hm (inv_pos.2 (zero_lt_one.trans_le hc.one_le_B))) (hc.one_le_B.trans (le_max_left _ _)) (by linarith)
  set n : ℕ := ⌊4 * a / δ⌋₊ with hn
  set Ψ : ℝ := Γ ^ (n + 2) * (P + 1) with hΨ
  have hPΨ : P ≤ Ψ := by
    have : 1 ≤ Γ ^ (n + 2) := one_le_pow₀ hΓ
    calc P ≤ 1 * (P + 1) := by linarith
      _ ≤ _ := by rw [hΨ]; gcongr
  have hW : 1 ≤ C₄ * Ψ := one_le_mul_of_one_le_of_one_le hC₄ (hP.trans hPΨ)
  obtain ⟨γ, hγ, Ct, hCt, hTS⟩ := tail_split H (q := max p 13) hp (le_max_left _ _) hW hT₁
  obtain ⟨C, hC, ts, hts, α, hα, β, hβ, hEB⟩ := hEB c hc hcl χ₁ χ₄ hχ₁ hχ₄ (max (C₄ * Ψ) Ct)
    (hW.trans (le_max_left _ _)) γ hγ
  obtain ⟨Cc, hCc, hcrude⟩ := entropy_crude hc hp hW
  obtain ⟨t', ht'1, ht'ts, hlate⟩ := exists_late hα.1 C (C * (2 * h₁ + 2)) κ δ T₁ ts hκ.1 hδ.1
  refine ⟨Ψ, hPΨ, χ₁, χ₄, β, C * (2 * h₁ + 2), t', ht'1, ?_⟩
  intro t₀ T x₀ F r f f₀ y ht₀ hT hF hf hfn hy hE₀ hf₀
  obtain ⟨hl1, hl2, hl3⟩ := hlate t₀ ht₀
  have ht₀1 : 1 ≤ t₀ := ht'1.trans ht₀
  have hE₀' : weightedEnt F y f t₀ < ⊤ := hE₀.trans_lt ENNReal.ofReal_lt_top
  have hCpos : 0 ≤ C * t₀ ^ (-α) := by positivity
  -- the consequences of the hypothesis on the entropy
  have hcons : ∀ T' ∈ Icc t₀ T, (∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 2)) →
      (∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → totalProd f s t ≤ ENNReal.ofReal (a + 1 + κ * (t - s))) →
        EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₀ T' f (gasState F y t₀ T) ∧
        (∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 1)) ∧
        corrProd F χ₁ χ₄ β t₀ y f t₀ T' ≤ ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) ∧
        ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T' → totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₀ y f s t +
          ENNReal.ofReal (C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) * (t - s)) := by
    intro T' hT' hE hD
    have hs : Icc t₀ T' ⊆ Icc t₀ T := Icc_subset_Icc_right hT'.2
    have hyp : EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ t₀ T' f (gasState F y t₀ T) := by
      refine entropyHyp_of_bounds hc hF hy.cont hT' (by linarith) hE fun s t h1 h2 h3 => (hD s t h1 h2 h3).trans ?_
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hf' := Global.isSolution_mono hs hf
    have hfn' : ∀ t ∈ Icc t₀ T', phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ) := fun t ht => hfn t (hs ht)
    have hloss := (hNB t₀ T' f f₀ _ hT'.1 hf' hyp).1
    have htail := tailSplit_weaken (le_max_right p 13) (le_max_right (C₄ * Ψ) Ct) (hTS t₀ T' f f₀ hT'.1 hf' hfn' hloss)
    obtain ⟨hb1, hb2⟩ := hEB t₀ T' x₀ F r f f₀ y (ht'ts.trans ht₀) hT'.1 (Global.isRef_mono hT'.2 hF) hf'
      (fun t ht => (hfn' t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) htail
      (Global.isMassCoord_mono hs hy) hE₀'
    have hsum : ENNReal.ofReal (1 + C * t₀ ^ (-α)) * weightedEnt F y f t₀ + ENNReal.ofReal (C * t₀ ^ (-α)) ≤
        ENNReal.ofReal (2 * h₁ + 1) := by
      calc _ ≤ ENNReal.ofReal (1 + C * t₀ ^ (-α)) * ENNReal.ofReal h₁ + ENNReal.ofReal (C * t₀ ^ (-α)) := by gcongr
        _ = ENNReal.ofReal ((1 + C * t₀ ^ (-α)) * h₁ + C * t₀ ^ (-α)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hCpos]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith
    have hE1 : ∀ t ∈ Icc t₀ T', weightedEnt F y f t ≤ ENNReal.ofReal (2 * h₁ + 1) := fun t ht =>
      (le_self_add.trans (hb1 t ht)).trans hsum
    refine ⟨hyp, hE1, ?_, ?_⟩
    · have h1 := (le_add_self.trans (hb1 T' ⟨hT'.1, le_rfl⟩)).trans hsum
      have h2 : ENNReal.ofReal (2 / c.m) * ENNReal.ofReal (c.m / 2) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1; field_simp
      calc corrProd F χ₁ χ₄ β t₀ y f t₀ T'
          = ENNReal.ofReal (2 / c.m) * (ENNReal.ofReal (c.m / 2) * corrProd F χ₁ χ₄ β t₀ y f t₀ T') := by
            rw [← mul_assoc, h2, one_mul]
        _ ≤ ENNReal.ofReal (2 / c.m) * ENNReal.ofReal (2 * h₁ + 1) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    · intro s t h1 h2 h3
      refine (hb2 s t h1 h2 h3).trans ?_
      gcongr
      exact rest_le (by linarith) hh₁ (by linarith) h2 fun q hq => hE1 q ⟨h1.trans hq.1, hq.2.trans h3⟩
  -- the continuity argument
  obtain ⟨⟨A₀, hA₀⟩, hgrow⟩ := hcrude t₀ T x₀ F F.a r f f₀ y ht₀1 hT hF hf hfn hy hE₀'
  have hfin : totalProd f t₀ T ≠ ⊤ := by
    refine Global.lintegral_Icc_ne_top hT (D := ENNReal.ofReal Cc *
      (ENNReal.ofReal A₀ + ENNReal.ofReal Cc * (1 + ENNReal.ofReal A₀))) ?_ ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)⟩)
    · intro s t h1 h2 h3 h4
      change totalProd f s t ≤ _
      have h5 := le_add_self.trans (hgrow s t h1 h2 h3 h4)
      have h6 : ENNReal.ofReal Cc * ENNReal.ofReal Cc⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
      have h7 := hA₀ s ⟨h1, h2.trans h4⟩
      have h8 : Cc * (t - s) ≤ Cc := by nlinarith
      calc totalProd f s t = ENNReal.ofReal Cc * (ENNReal.ofReal Cc⁻¹ * totalProd f s t) := by
            rw [← mul_assoc, h6, one_mul]
        _ ≤ ENNReal.ofReal Cc * (weightedEnt F y f s + ENNReal.ofReal (Cc * (t - s)) * (1 + weightedEnt F y f s)) := by
            gcongr
        _ ≤ _ := by gcongr
  obtain ⟨η, hη, hshort⟩ := Global.lintegral_Icc_small hfin
  have hstrong := Global.bootstrap (a := a) (κ := κ) (C := Cc) hT hh₁ ha0 hκ.1.le (by linarith) hη
    (E := fun t => weightedEnt F y f t) (D := fun s t => totalProd f s t) hE₀
    (fun s t h1 h2 h3 h4 => le_self_add.trans (hgrow s t h1 h2 h3 h4)) hshort
    (fun s q t => Global.lintegral_Icc_split _ s q t) (by
      intro T' hT' hE hD
      obtain ⟨-, h1, h2, h3⟩ := hcons T' hT' hE hD
      refine ⟨h1, fun s t hs hst ht => (h3 s t hs hst ht).trans ?_⟩
      have h4 : corrProd F χ₁ χ₄ β t₀ y f s t ≤ ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) :=
        (Global.lintegral_Icc_mono _ hs ht).trans h2
      have h5 : C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) * (t - s) ≤ κ * (t - s) := by
        have h6 : s ^ (-(1 / 2) : ℝ) ≤ t₀ ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hs (by norm_num)
        have h7 : C * (2 * h₁ + 2) * s ^ (-(1 / 2) : ℝ) ≤ C * (2 * h₁ + 2) * t₀ ^ (-(1 / 2) : ℝ) := by gcongr
        exact mul_le_mul_of_nonneg_right (h7.trans hl2) (by linarith)
      have h8 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      have h9 : 0 ≤ κ * (t - s) := mul_nonneg hκ.1.le (by linarith)
      calc _ ≤ 2 * ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) + ENNReal.ofReal (κ * (t - s)) := by gcongr
        _ = _ := by rw [h8, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ha0 h9])
  obtain ⟨hE, hD⟩ := hstrong
  obtain ⟨hyp, -, hcorr, hprod⟩ := hcons T ⟨hT, le_rfl⟩
    (fun t ht => (hE t ht).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (fun s t h1 h2 h3 => (hD s t h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  refine ⟨?_, hE, hcorr, hprod⟩
  -- the number of the time intervals with a large production
  have hT₁0 : 0 < T₁ := by linarith
  classical
  let J : Finset ℕ := (Finset.range (⌊(T - t₀) / T₁⌋₊ + 1)).filter fun k =>
    ENNReal.ofReal δ < totalProd f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁))
  have hJcard : J.card ≤ n := by
    have h1 := Global.card_mul_le (g := fun r => ∫⁻ x : ℝ,
      entProdCorr (F.θ r (y r x)) (corr F χ₁ χ₄ β t₀ r (y r x)) (fun v => f r (x, v))) (t₀ := t₀) (T := T) hT₁0 J
      (ε := ENNReal.ofReal (δ / 4)) (by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        have hk0 : 0 ≤ (k : ℝ) * T₁ := by positivity
        have hkT : t₀ + k * T₁ ≤ T := by
          have h3 : k ≤ ⌊(T - t₀) / T₁⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk1)
          have h4 : (k : ℝ) ≤ (T - t₀) / T₁ :=
            (Nat.le_floor_iff (div_nonneg (by linarith) hT₁0.le)).1 h3
          rw [le_div_iff₀ hT₁0] at h4
          linarith
        have hkm : t₀ + k * T₁ ≤ min T (t₀ + (k + 2) * T₁) := le_min hkT (by nlinarith)
        have h5 := hprod (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁)) (by linarith) hkm (min_le_left _ _)
        have h6 : C * (2 * h₁ + 2) * (t₀ + k * T₁) ^ (-(1 / 2) : ℝ) *
            (min T (t₀ + (k + 2) * T₁) - (t₀ + k * T₁)) ≤ δ / 2 := by
          refine le_trans ?_ hl3
          have h7 : (t₀ + k * T₁) ^ (-(1 / 2) : ℝ) ≤ t₀ ^ (-(1 / 2) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
          have h8 : min T (t₀ + (k + 2) * T₁) - (t₀ + k * T₁) ≤ 2 * T₁ := by
            have := min_le_right T (t₀ + ((k : ℝ) + 2) * T₁)
            linarith
          have h9 : 0 ≤ min T (t₀ + (k + 2) * T₁) - (t₀ + k * T₁) := by linarith
          have h10 : 0 ≤ (t₀ + k * T₁) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
          gcongr
        change ENNReal.ofReal (δ / 4) ≤ corrProd F χ₁ χ₄ β t₀ y f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁))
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
      calc _ ≤ 2 * ENNReal.ofReal ((2 * h₁ + 1) * (2 / c.m)) := by gcongr; exact hcorr
        _ = _ := by rw [h8, ← ENNReal.ofReal_mul (by norm_num)]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff ha0] at h2
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ.1]
    linarith
  refine (hNB t₀ T f f₀ _ hT hf hyp).2 n J hJcard ?_ P hP hf₀
  intro k hk hkT
  by_contra hlt
  refine hk (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_), not_le.1 hlt⟩)
  refine Nat.le_floor ?_
  rw [le_div_iff₀ hT₁0]
  linarith

end GasFollowsEuler

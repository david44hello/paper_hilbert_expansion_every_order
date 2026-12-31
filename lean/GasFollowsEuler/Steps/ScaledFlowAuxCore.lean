-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

public import GasFollowsEuler.Steps.ScaledFlowAuxSpace

public import GasFollowsEuler.Steps.ScaledFlowAuxApriori

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Theorem 1.2: existence on the whole time interval and the comparison with the flow
-/

namespace GasFollowsEuler

namespace SFlow

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

theorem ae_le_phaseNorm (p : ℝ) (g : Phase → ℝ) :
    ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ phaseNorm p g := by
  unfold phaseNorm
  exact ae_le_essSup ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩

theorem phaseNorm_congr {p : ℝ} {f g : Phase → ℝ} (h : f =ᵐ[volume] g) : phaseNorm p f = phaseNorm p g := by
  unfold phaseNorm
  exact essSup_congr_ae (h.mono fun z hz => by beta_reduce; rw [hz])

theorem relEnt_congr {f g M : Phase → ℝ} (h : f =ᵐ[volume] g) : relEnt f M = relEnt g M := by
  unfold relEnt
  exact lintegral_congr_ae (h.mono fun z hz => by beta_reduce; rw [hz])

/-- A mass coordinate that is measurable everywhere. -/
theorem exists_measCoord {p t₁ T' : ℝ} (x₀ : ℝ) (hp : 6 < p) (hT : t₁ ≤ T') {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₁ (Icc t₁ T') f f₀) :
    ∃ y : ℝ → ℝ → ℝ, IsMassCoord t₁ x₀ (Icc t₁ T') f y ∧ Measurable (Function.uncurry y) := by
  classical
  obtain ⟨y, hy⟩ := exists_massCoord (x₀ := x₀) hp hT hf
  have ht₁ : t₁ ∈ Icc t₁ T' := ⟨le_rfl, hT⟩
  let y' : ℝ → ℝ → ℝ := fun t x => if t ∈ Icc t₁ T' then y t x else 0
  have e : ∀ t ∈ Icc t₁ T', ∀ x, y' t x = y t x := fun t ht x => ite_eq_left ht
  refine ⟨y', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e t₁ ht₁]; exact hy.base
  · intro t ht x x'
    rw [e t ht, e t ht]; exact hy.space t ht x x'
  · filter_upwards [hy.time] with x hx t ht
    rw [e t ht, e t₁ ht₁]; exact hx t ht
  · exact hy.cont.congr fun q hq => e q.1 hq.1 q.2
  · have h1 : Measurable ((Icc t₁ T' ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry y) fun _ => (0 : ℝ)) :=
      ContinuousOn.measurable_piecewise hy.cont continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
    convert h1 using 1
    funext q
    by_cases hq : q.1 ∈ Icc t₁ T'
    · rw [piecewise_eq_of_mem _ _ _ (⟨hq, mem_univ _⟩ : q ∈ Icc t₁ T' ×ˢ (univ : Set ℝ))]
      exact ite_eq_left hq
    · rw [piecewise_eq_of_notMem _ _ _ (fun h : q ∈ Icc t₁ T' ×ˢ (univ : Set ℝ) => hq h.1)]
      exact ite_eq_right hq

/-- A solution whose norm does not grow can be continued up to the end of the time interval. -/
theorem exists_upto {p Ψ W τ t₁ Te : ℝ} (hp : 6 < p) (hτ : 0 < τ) (hTe : t₁ ≤ Te) {f₀ : Phase → ℝ} (hm₀ : Measurable f₀)
    (hpos : ∀ z, 0 ≤ f₀ z) (hn₀ : phaseNorm p f₀ ≤ ENNReal.ofReal Ψ)
    (hloc : ∀ (s : ℝ) (g₀ : Phase → ℝ), Measurable g₀ → (∀ z, 0 ≤ g₀ z) → phaseNorm p g₀ ≤ ENNReal.ofReal Ψ →
      ∃ g : ℝ → Phase → ℝ, IsSolution 1 p s (Icc s (s + τ)) g g₀ ∧
        ∀ t ∈ Icc s (s + τ), phaseNorm p (g t) ≤ ENNReal.ofReal W)
    (hap : ∀ T ∈ Icc t₁ Te, ∀ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ T) f f₀ →
      (∀ t ∈ Icc t₁ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
        ∀ t ∈ Icc t₁ T, phaseNorm p (f t) ≤ ENNReal.ofReal Ψ) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ Te) f f₀ ∧ ∀ t ∈ Icc t₁ Te, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  have key : ∀ N : ℕ, ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ (min Te (t₁ + N * τ))) f f₀ ∧
      ∀ t ∈ Icc t₁ (min Te (t₁ + N * τ)), phaseNorm p (f t) ≤ ENNReal.ofReal W := by
    intro N
    induction N with
    | zero =>
      obtain ⟨g, hg, hgn⟩ := hloc t₁ f₀ hm₀ hpos hn₀
      have hsub : Icc t₁ (min Te (t₁ + ((0 : ℕ) : ℝ) * τ)) ⊆ Icc t₁ (t₁ + τ) := by
        refine Icc_subset_Icc_right ((min_le_right _ _).trans ?_)
        simp [hτ.le]
      exact ⟨g, isSolution_mono hsub hg, fun t ht => hgn t (hsub ht)⟩
    | succ N ih =>
      obtain ⟨f, hf, hfn⟩ := ih
      set S := min Te (t₁ + (N : ℝ) * τ) with hS
      set S' := min Te (t₁ + ((N + 1 : ℕ) : ℝ) * τ) with hS'
      have h0 : 0 ≤ (N : ℝ) * τ := by positivity
      have hS1 : t₁ ≤ S := le_min hTe (by linarith)
      have hSS : S ≤ S' := min_le_min_left _ (by push_cast; nlinarith)
      have hS2 : S' ≤ S + τ := by
        rw [hS, hS']
        rcases le_total Te (t₁ + (N : ℝ) * τ) with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h]; exact (min_le_right _ _).trans (by push_cast; linarith)
      obtain ⟨g, hg, hgn⟩ := hloc S (f S) (hf.meas.comp measurable_prodMk_left) (hf.nonneg _ ⟨hS1, le_rfl⟩)
        (hap S ⟨hS1, min_le_left _ _⟩ f hf hfn S ⟨hS1, le_rfl⟩)
      refine ⟨fun t => if t ≤ S then f t else g t,
        solution_glue hp hS1 hSS hf (isSolution_mono (Icc_subset_Icc_right hS2) hg), ?_⟩
      intro t ht
      by_cases h : t ≤ S
      · simpa only [h, ite_true] using hfn t ⟨ht.1, h⟩
      · simpa only [h, ite_false] using hgn t ⟨(not_le.1 h).le, ht.2.trans hS2⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((Te - t₁) / τ)
  rw [div_le_iff₀ hτ] at hN
  have h := key N
  rwa [min_eq_left (by linarith : Te ≤ t₁ + N * τ)] at h

theorem dispBound_mono {e e' t₀ : ℝ} (h : e ≤ e') (ht₀ : 0 ≤ t₀) (x : ℝ) : dispBound e t₀ x ≤ dispBound e' t₀ x := by
  unfold dispBound
  gcongr

/-- What we know about a solution on the whole time interval. -/
structure Tracked (c : RefConst) (p H₁ κ₁ T₁ W C α t₀ t₁ Te h' : ℝ) (U : ℝ → ℝ → State) (F : Ref) (A r : ℝ → ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (x₀ : ℝ) (y : ℝ → ℝ → ℝ) : Prop where
  isRef : IsRef c t₁ Te F A r
  norm : ∀ t ∈ Icc t₁ Te, phaseNorm p (f t) ≤ ENNReal.ofReal W
  coord : IsMassCoord t₁ x₀ (Icc t₁ Te) f y
  hyp : EntropyHyp (min c.m c.B⁻¹) (max c.B c.m⁻¹) H₁ κ₁ t₁ Te f (fun t x => F.state t (y t x))
  loss : LossBound T₁ (Real.log 8) t₁ Te f
  prod : ∃ k : ℝ → ℝ≥0∞, (∫⁻ q in Icc t₁ Te, k q) ≤ ENNReal.ofReal (C * (h' + t₀ ^ (-α))) ∧
    ∀ s t, t₁ ≤ s → s ≤ t → t ≤ Te →
      totalProd f s t ≤ 2 * (∫⁻ q in Icc s t, k q) + ENNReal.ofReal (C * t₀ ^ (-(1 / 2) : ℝ) * (t - s))
  ent : ∀ t ∈ Icc t₁ Te, relEnt (f t) (fun z => (U (t / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal (C * (h' + t₀ ^ (-α)))
  near : ∀ t ∈ Icc t₁ Te, phaseNorm p (fun z => refGas F y t z - (U (t / t₀ - 1) (z.1 / t₀)).gas z.2) ≤
    ENNReal.ofReal (C * t₀ ^ (-(1 / 2) : ℝ))

set_option maxHeartbeats 4000000 in
/-- Existence, and all bounds for all solutions. -/
theorem core (H : CitedInputs) {p P h T L₀ : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hP : 1 ≤ P) (hh : 0 ≤ h)
    (hU : IsSmoothFlow T L₀ U) :
    ∃ c : RefConst, c.Good ∧ ∃ H₁ ≥ (1 : ℝ), ∃ κ₁ ∈ Ioo (0 : ℝ) 1, ∃ T₁ ≥ (1 : ℝ), ∃ W ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ),
      ∃ ts ≥ (1 : ℝ), ∃ α ∈ Ioo (0 : ℝ) 1, ∀ t₀ ≥ ts, ∃ (F : Ref) (A r : ℝ → ℝ → ℝ), ∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀),
        ∀ h' ∈ Icc 0 h, ∀ f₀ : Phase → ℝ, phaseNorm p f₀ ≤ ENNReal.ofReal P →
          relEnt f₀ (fun z => (U (t₁ / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal h' →
            (Measurable f₀ → (∀ z, 0 ≤ f₀ z) → ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ ((1 + T) * t₀)) f f₀) ∧
            ∀ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ ((1 + T) * t₀)) f f₀ →
              ∃ x₀ y, Tracked c p H₁ κ₁ T₁ W C α t₀ t₁ ((1 + T) * t₀) h' U F A r f f₀ x₀ y := by
  have hT := hU.T_pos
  obtain ⟨l₁, hl₁, hap⟩ := apriori H hp
  obtain ⟨c, hc, hcl, K, hK, L, hL, hfr⟩ := exists_flowFrame hU hl₁
  have hm := hc.m_pos
  obtain ⟨C₁, hC₁, Cst, hCst, hstart⟩ := start_bound (T := T) (L := L) (K := K) (E := h + 1) hc hp hT (by linarith)
  -- `local_existence` with or without the hypothesis `H`
  first
    | obtain ⟨C₄, hC₄, hloc⟩ := local_existence H hp
    | obtain ⟨C₄, hC₄, hloc⟩ := local_existence hp
  obtain ⟨Ψ, hΨ, H₁, hH₁, κ₁, hκ₁, T₁, hT₁, Ca, hCa, ts, hts, α, hα, hap⟩ :=
    hap c hc hcl T hT L K hK (Cst * (h + 1)) (by positivity) P hP C₄ hC₄
  obtain ⟨τ, hτ, hloc⟩ := hloc Ψ (hP.trans hΨ)
  -- the constants for the comparison with the flow
  set b := (c.m⁻¹ + 1) * Ca * (Cst + 1) with hb
  have hb1 : 1 ≤ b := by
    have h1 : 0 < c.m⁻¹ := by positivity
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hCa) (by linarith)
  obtain ⟨C₂, hC₂, hdisp⟩ := disp_bound (T := T) (L := L) (K := K) hc hp hT hC₁
  obtain ⟨C₃, hC₃, hflow⟩ := flow_entropy hc T (L := L) (K := K) hC₂ (by positivity : 0 ≤ b * (2 * (h + 1)))
  obtain ⟨C₅, hC₅, hdist⟩ := dist_of_disp hc T (L := L) (K := K) hC₂ (by positivity : 0 ≤ b * (2 * (h + 1)))
  obtain ⟨C₆, hC₆, hgas⟩ := box_gas_dist (box_m_pos hc) (box_B_ge hc) p (by linarith)
  have hC₅0 : 0 ≤ C₅ * (b * (2 * (h + 1))) := by positivity
  set Cx := Ca * (Cst + 1) + C₃ * b + C₆ * Real.sqrt (C₅ * (b * (2 * (h + 1)))) with hCx
  have hx1 : 1 ≤ Ca * (Cst + 1) := one_le_mul_of_one_le_of_one_le hCa (by linarith)
  have hx2 : 0 ≤ C₃ * b := by positivity
  have hx3 : 0 ≤ C₆ * Real.sqrt (C₅ * (b * (2 * (h + 1)))) := by positivity
  refine ⟨c, hc, H₁, hH₁, κ₁, hκ₁, T₁, hT₁, C₄ * Ψ, one_le_mul_of_one_le_of_one_le hC₄ (hP.trans hΨ), Cx, by linarith,
    ts, hts, α, hα, fun t₀ ht₀ => ?_⟩
  have ht₀1 : 1 ≤ t₀ := hts.trans ht₀
  have ht0 : 0 < t₀ := by linarith
  obtain ⟨F, A, r, X, hF⟩ := hfr t₀ ht₀1
  refine ⟨F, A, r, fun t₁ ht₁ h' hh' f₀ hf₀P hf₀h => ?_⟩
  have ht₁e : t₁ ≤ (1 + T) * t₀ := ht₁.2.trans (by nlinarith)
  have ht₁I : t₁ ∈ Icc t₀ ((1 + T) * t₀) := ⟨ht₁.1, ht₁e⟩
  have hinv : t₀⁻¹ ≤ t₀ ^ (-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht₀1 (by linarith [hα.2])
  have hpow1 : t₀ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht₀1 (by linarith [hα.1])
  have hpow0 : 0 < t₀ ^ (-α) := by positivity
  have hinv0 : 0 < t₀⁻¹ := by positivity
  set e := h' + t₀⁻¹ with he
  have he0 : 0 < e := by have := hh'.1; positivity
  have heE : e ≤ h + 1 := by linarith [hh'.2]
  have hex : e ≤ h' + t₀ ^ (-α) := by linarith
  have he₁ : Cst * e ∈ Icc 0 (Cst * (h + 1)) := ⟨by positivity, by gcongr⟩
  -- the bounds as long as the norm is at most `W`
  have hctl : ∀ g₀ : Phase → ℝ, phaseNorm p g₀ ≤ ENNReal.ofReal P →
      relEnt g₀ (fun z => (U (t₁ / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal h' →
      ∀ T' ∈ Icc t₁ ((1 + T) * t₀), ∀ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ T') f g₀ →
      (∀ t ∈ Icc t₁ T', phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ)) →
        ∃ y, IsMassCoord t₁ (X t₁ 0) (Icc t₁ T') f y ∧ Measurable (Function.uncurry y) ∧
          Controlled c p H₁ κ₁ T₁ Ψ Ca α t₀ t₁ T' (Cst * e) F y f ∧
          ∀ x, |X t₁ (y t₁ x) - x| ≤ C₁ * dispBound e t₀ x := by
    intro g₀ hf₀P hf₀h T' hT' f hf hfn
    obtain ⟨y, hy, hym⟩ := exists_measCoord (X t₁ 0) hp hT'.1 hf
    have ht₁m : t₁ ∈ Icc t₁ T' := ⟨le_rfl, hT'.1⟩
    obtain ⟨hs1, hs2⟩ := hstart t₀ U F A r X hF t₁ ht₁I (f t₁) (y t₁) P e (hf.meas.comp measurable_prodMk_left)
      (hf.nonneg t₁ ht₁m) (by linarith) (by rw [phaseNorm_congr hf.init]; exact hf₀P)
      (hym.comp measurable_prodMk_left) hy.base (hy.space t₁ ht₁m) he0 heE
      (by rw [relEnt_congr hf.init]; exact hf₀h.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    exact ⟨y, hy, hym, hap t₀ U F A r X hF ht₀ t₁ ht₁ T' hT' _ f g₀ y hf hfn hy hym hf₀P _ he₁ hs2, hs1⟩
  have hex' : ∀ g₀ : Phase → ℝ, phaseNorm p g₀ ≤ ENNReal.ofReal P →
      relEnt g₀ (fun z => (U (t₁ / t₀ - 1) (z.1 / t₀)).gas z.2) ≤ ENNReal.ofReal h' →
      Measurable g₀ → (∀ z, 0 ≤ g₀ z) → ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₁ (Icc t₁ ((1 + T) * t₀)) f g₀ ∧
      ∀ t ∈ Icc t₁ ((1 + T) * t₀), phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ) := fun g₀ hg₀P hg₀h hm₀ hpos =>
    exists_upto hp hτ ht₁e hm₀ hpos (hg₀P.trans (ENNReal.ofReal_le_ofReal hΨ)) hloc fun T' hT' f hf hfn => by
      obtain ⟨y, -, -, hC, -⟩ := hctl g₀ hg₀P hg₀h T' hT' f hf hfn
      exact hC.norm
  refine ⟨fun hm₀ hpos => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf, -⟩ := hex' f₀ hf₀P hf₀h hm₀ hpos
    exact ⟨f, hf⟩
  -- the norm of each solution, by uniqueness
  have ht₁m : t₁ ∈ Icc t₁ ((1 + T) * t₀) := ⟨le_rfl, ht₁e⟩
  have hf₁ : IsSolution 1 p t₁ (Icc t₁ ((1 + T) * t₀)) f (f t₁) :=
    ⟨hf.meas, hf.nonneg, hf.bounded, EventuallyEq.rfl, hf.mild⟩
  have hfm : ∀ t, Measurable (f t) := fun t => hf.meas.comp measurable_prodMk_left
  obtain ⟨f', hf', hfn'⟩ := hex' (f t₁) (by rw [phaseNorm_congr hf.init]; exact hf₀P)
    (by rw [relEnt_congr hf.init]; exact hf₀h) (hfm t₁) (hf.nonneg t₁ ht₁m)
  have hfn : ∀ t ∈ Icc t₁ ((1 + T) * t₀), phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * Ψ) := fun t ht => by
    rw [phaseNorm_congr (solution_unique hp ht₁e hf₁ hf' t ht)]; exact hfn' t ht
  obtain ⟨y, hy, hym, hctl, hdisp₁⟩ := hctl f₀ hf₀P hf₀h _ ⟨ht₁e, le_rfl⟩ f hf hfn
  have hymt : ∀ t, Measurable (y t) := fun t => hym.comp measurable_prodMk_left
  have hIcc : ∀ t ∈ Icc t₁ ((1 + T) * t₀), t ∈ Icc t₀ ((1 + T) * t₀) := fun t ht => ⟨ht₁.1.trans ht.1, ht.2⟩
  set q := h' + t₀ ^ (-α) with hq
  have hq0 : 0 < q := by have := hh'.1; positivity
  have hq2 : q ≤ 2 * (h + 1) := by linarith [hh'.2]
  have hCq : Ca * (Cst * e + t₀ ^ (-α)) ≤ Ca * (Cst + 1) * q := by
    have h1 : Cst * e + t₀ ^ (-α) ≤ (Cst + 1) * q := by
      have h2 : Cst * e ≤ Cst * q := by gcongr
      have h3 : t₀ ^ (-α) ≤ q := by linarith [hh'.1]
      linarith
    calc _ ≤ Ca * ((Cst + 1) * q) := by gcongr
      _ = _ := by ring
  -- the entropy relative to the reference
  have hent : ∀ t ∈ Icc t₁ ((1 + T) * t₀), relEnt (f t) (refGas F y t) ≤ ENNReal.ofReal (b * q) := by
    intro t ht
    calc relEnt (f t) (refGas F y t) ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := relEnt_le_weightedEnt hF y f (hIcc t ht)
      _ ≤ ENNReal.ofReal c.m⁻¹ * ENNReal.ofReal (Ca * (Cst * e + t₀ ^ (-α))) := by gcongr; exact hctl.ent t ht
      _ = ENNReal.ofReal (c.m⁻¹ * (Ca * (Cst * e + t₀ ^ (-α)))) := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc c.m⁻¹ * (Ca * (Cst * e + t₀ ^ (-α))) ≤ (c.m⁻¹ + 1) * (Ca * (Cst + 1) * q) :=
                mul_le_mul (by linarith) hCq (by positivity) (by positivity)
            _ = b * q := by rw [hb]; ring
  have hbq0 : 0 < b * q := by positivity
  have hbqE : b * q ≤ b * (2 * (h + 1)) := by gcongr
  have hebq : e ≤ b * q := hex.trans (le_mul_of_one_le_left hq0.le hb1)
  have hd := hdisp t₀ U F A r X hF t₁ _ (X t₁ 0) (b * q) f f₀ y ht₁.1 ht₁e le_rfl hf hy hym hbq0 hent
    fun x => (hdisp₁ x).trans (mul_le_mul_of_nonneg_left (dispBound_mono hebq ht0.le x) (by linarith))
  refine ⟨X t₁ 0, y, ?_⟩
  exact
    { isRef := hF.isRef t₁ ht₁
      norm := hfn
      coord := hy
      hyp := hctl.hyp
      loss := hctl.loss
      prod := by
        obtain ⟨k, hk1, hk2⟩ := hctl.prod
        refine ⟨k, hk1.trans (ENNReal.ofReal_le_ofReal (hCq.trans ?_)), fun s t h1 h2 h3 => (hk2 s t h1 h2 h3).trans ?_⟩
        · exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
        · refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          have h4 : 0 ≤ t - s := by linarith
          have h5 : Ca ≤ Cx := by nlinarith
          gcongr
      ent := fun t ht => by
        refine (hflow t₀ U F A r X hF t (hIcc t ht) (f t) (y t) (b * q) (hfm t) (hf.nonneg t ht) (hymt t) hbq0 hbqE
          (hd t ht) (hent t ht)).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
      near := fun t ht => by
        have hds := (hdist t₀ U F A r X hF t (hIcc t ht) (y t) (b * q) hbq0 hbqE (hd t ht)).1
        refine essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
        refine (hgas _ _ (hF.box (hIcc t ht) (y t z.1)) (hF.flow_box (hIcc t ht) z.1) z.2).trans ?_
        have h1 : stateDist (F.state t (y t z.1)) (U (t / t₀ - 1) (z.1 / t₀)) ≤
            Real.sqrt (C₅ * (b * (2 * (h + 1)))) * t₀ ^ (-(1 / 2) : ℝ) := by
          have h2 : stateDist (F.state t (y t z.1)) (U (t / t₀ - 1) (z.1 / t₀)) ≤
              Real.sqrt (C₅ * (b * (2 * (h + 1))) / t₀) := by
            refine Real.le_sqrt_of_sq_le ((hds z.1).trans ?_)
            gcongr
          rw [Real.sqrt_div hC₅0] at h2
          refine h2.trans (le_of_eq ?_)
          rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
        calc _ ≤ C₆ * (Real.sqrt (C₅ * (b * (2 * (h + 1)))) * t₀ ^ (-(1 / 2) : ℝ)) := by gcongr
          _ = C₆ * Real.sqrt (C₅ * (b * (2 * (h + 1)))) * t₀ ^ (-(1 / 2) : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity) }

end SFlow

end GasFollowsEuler

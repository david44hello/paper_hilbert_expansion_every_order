-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

import Mathlib.Tactic

@[expose] public section

/-!
# The setting for the bound of the entropy production
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Facts that are read off from the definitions of the project -/

/-- The mixed reference of a smooth flow, with constants that do not depend on `ε`. -/
private lemma ls_mix {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ C ≥ (1 : ℝ), ∃ C₀ > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ M : MixRef, IsFlowMix C C₀ ε T U M := by
  exact exists_flowMix hU

private lemma ls_T {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) : 0 ≤ T :=
  hU.T_pos.le

/-- The fields of the flow are continuous on the strip. -/
private lemma ls_cont {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).ρ) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).u) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).θ) (Icc 0 T ×ˢ univ) :=
  ⟨hU.smooth_ρ.continuousOn, hU.smooth_u.continuousOn, hU.smooth_θ.continuousOn⟩

private lemma ls_pos {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 < (U t x).ρ ∧ 0 < (U t x).θ :=
  hU.pos

/-- The flow is equal to constant states for large `|x|`. -/
private lemma ls_out {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ R : ℝ, ∃ Sl Sr : State, ∀ t ∈ Icc 0 T, ∀ x,
      (x ≤ -R → U t x = Sl) ∧ (R ≤ x → U t x = Sr) := by
  obtain ⟨Sl, hl⟩ := hU.left
  obtain ⟨Sr, hr⟩ := hU.right
  exact ⟨L₀, Sl, Sr, fun t ht x => ⟨fun h => hl t ht x h, fun h => hr t ht x h⟩⟩

private lemma ls_scale (ε : ℝ) (U : ℝ → ℝ → State) (t x : ℝ) :
    scaleFlow ε U t x = U (ε * t) (ε * x) := by
  first
    | rfl
    | simp [scaleFlow]

private lemma ls_inBox {m B : ℝ} {S : State} (hm : 0 < m) (h1 : m ≤ S.ρ) (h2 : S.ρ ≤ B)
    (h3 : |S.u| ≤ B) (h4 : m ≤ S.θ) (h5 : S.θ ≤ B) : S.InBox m B := by
  obtain ⟨h6, h7⟩ := abs_le.mp h3
  first
    | exact ⟨h1, h2, h3, h4, h5⟩
    | exact ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩⟩
    | (simp only [State.InBox, Set.mem_Icc, abs_le]
       constructorm* _ ∧ _ <;> first | assumption | linarith)
    | (constructor <;> first | assumption | exact ⟨h1, h2⟩ | exact ⟨h4, h5⟩ | linarith)

/-- The Maxwellian is measurable in its parameters and in the velocity. -/
private lemma ls_gas_meas {α : Type*} [MeasurableSpace α] {S : α → State}
    {v : α → Vec3} (hρ : Measurable (fun q => (S q).ρ))
    (hu : Measurable (fun q => (S q).u)) (hθ : Measurable (fun q => (S q).θ))
    (hv : Measurable v) : Measurable (fun q => (S q).gas (v q)) := by
  first
    | (unfold State.gas; fun_prop)
    | (unfold State.gas maxwellian; fun_prop)
    | (unfold State.gas Maxwellian; fun_prop)
    | (simp only [State.gas, maxwellian]; fun_prop)

/-! ### The box -/

private lemma ls_upper {T r : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (Icc 0 T ×ˢ univ)) :
    ∃ b : ℝ, ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (-r) r, |g t y| ≤ b := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-r) r) := isCompact_Icc.prod isCompact_Icc
  have hg' : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (Icc (0 : ℝ) T ×ˢ Icc (-r) r) :=
    hg.mono (Set.prod_mono subset_rfl (subset_univ _))
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hg'
  refine ⟨b, fun t ht y hy => ?_⟩
  have h : ‖g t y‖ ≤ b := hb (t, y) (Set.mk_mem_prod ht hy)
  rwa [Real.norm_eq_abs] at h

private lemma ls_lower {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (Icc 0 T ×ˢ univ))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, 0 < g t x) :
    ∃ m > (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (-r) r, m ≤ g t y := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-r) r) := isCompact_Icc.prod isCompact_Icc
  have hg' : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (Icc (0 : ℝ) T ×ˢ Icc (-r) r) :=
    hg.mono (Set.prod_mono subset_rfl (subset_univ _))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h0' : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨((0 : ℝ), (0 : ℝ)), Set.mk_mem_prod h0 h0'⟩ hg'
  refine ⟨g q.1 q.2, hpos q.1 (Set.mem_prod.mp hq).1 q.2, fun t ht y hy => ?_⟩
  exact isMinOn_iff.mp hmin (t, y) (Set.mk_mem_prod ht hy)

/-- All states of the flow are equal to states over a bounded interval. -/
private lemma ls_reduce {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ r ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, ∃ y ∈ Icc (-r) r, U t x = U t y := by
  obtain ⟨R, Sl, Sr, ho⟩ := ls_out hU
  obtain ⟨r, hr0, hrR⟩ : ∃ r : ℝ, 0 ≤ r ∧ R ≤ r := ⟨|R|, abs_nonneg R, le_abs_self R⟩
  refine ⟨r, hr0, fun t ht x => ?_⟩
  by_cases h1 : x < -r
  · refine ⟨-r, ⟨le_rfl, by linarith⟩, ?_⟩
    exact ((ho t ht x).1 (by linarith)).trans ((ho t ht (-r)).1 (by linarith)).symm
  · by_cases h2 : r < x
    · refine ⟨r, ⟨by linarith, le_rfl⟩, ?_⟩
      exact ((ho t ht x).2 (by linarith)).trans ((ho t ht r).2 hrR).symm
    · exact ⟨x, ⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩

private lemma ls_box {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ m > (0 : ℝ), ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ x, (U t x).InBox m B := by
  have hT := ls_T hU
  obtain ⟨hρ, hu, hθ⟩ := ls_cont hU
  have hp := ls_pos hU
  obtain ⟨r, hr, hred⟩ := ls_reduce hU
  obtain ⟨m₁, hm₁, h₁⟩ := ls_lower (g := fun t x => (U t x).ρ) hT hr hρ
    (fun t ht x => (hp t ht x).1)
  obtain ⟨m₂, hm₂, h₂⟩ := ls_lower (g := fun t x => (U t x).θ) hT hr hθ
    (fun t ht x => (hp t ht x).2)
  obtain ⟨b₁, k₁⟩ := ls_upper (r := r) (g := fun t x => (U t x).ρ) hρ
  obtain ⟨b₂, k₂⟩ := ls_upper (r := r) (g := fun t x => (U t x).u) hu
  obtain ⟨b₃, k₃⟩ := ls_upper (r := r) (g := fun t x => (U t x).θ) hθ
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, max b₁ (max b₂ b₃), fun t ht x => ?_⟩
  obtain ⟨y, hy, he⟩ := hred t ht x
  rw [he]
  have a₁ : m₁ ≤ (U t y).ρ := h₁ t ht y hy
  have a₂ : m₂ ≤ (U t y).θ := h₂ t ht y hy
  have c₁ : |(U t y).ρ| ≤ b₁ := k₁ t ht y hy
  have c₂ : |(U t y).u| ≤ b₂ := k₂ t ht y hy
  have c₃ : |(U t y).θ| ≤ b₃ := k₃ t ht y hy
  exact ls_inBox (lt_min hm₁ hm₂) ((min_le_left _ _).trans a₁)
    ((le_abs_self _).trans (c₁.trans (le_max_left _ _)))
    (c₂.trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((min_le_right _ _).trans a₂)
    ((le_abs_self _).trans (c₃.trans ((le_max_right _ _).trans (le_max_right _ _))))

/-! ### The states with the time cut off -/

private lemma ls_time {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 (T / ε)) : ε * t ∈ Icc 0 T := by
  refine ⟨mul_nonneg hε.le ht.1, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hε).mp ht.2

private lemma ls_clamp {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : max 0 (min t a) ∈ Icc 0 a :=
  ⟨le_max_left _ _, max_le ha (min_le_right _ _)⟩

/-- A continuous function on the strip, in other units and with the time cut off. -/
private lemma ls_field {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) (Icc 0 T ×ˢ univ)) :
    Measurable (fun q : ℝ × Phase => g (ε * max 0 (min q.1 (T / ε))) (ε * q.2.1)) := by
  have hc : Continuous (fun q : ℝ × ℝ => ((ε * max 0 (min q.1 (T / ε)), ε * q.2) : ℝ × ℝ)) := by
    fun_prop
  have hm : ∀ q : ℝ × ℝ,
      ((ε * max 0 (min q.1 (T / ε)), ε * q.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) :=
    fun q => Set.mk_mem_prod (ls_time hε (ls_clamp (div_nonneg hT hε.le) q.1)) (Set.mem_univ _)
  have h1 : Continuous (fun q : ℝ × ℝ => g (ε * max 0 (min q.1 (T / ε))) (ε * q.2)) :=
    hg.comp_continuous hc hm
  have h2 : Measurable (fun q : ℝ × Phase => ((q.1, q.2.1) : ℝ × ℝ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact h1.measurable.comp h2

private lemma ls_state {T L₀ ε : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (hε : 0 < ε) :
    Measurable (fun q : ℝ × Phase =>
      (scaleFlow ε U (max 0 (min q.1 (T / ε))) q.2.1).gas q.2.2) := by
  have hT := ls_T hU
  obtain ⟨hρ, hu, hθ⟩ := ls_cont hU
  simp only [ls_scale]
  exact ls_gas_meas (S := fun q : ℝ × Phase => U (ε * max 0 (min q.1 (T / ε))) (ε * q.2.1))
    (v := fun q : ℝ × Phase => q.2.2)
    (ls_field (g := fun t x => (U t x).ρ) hT hε hρ)
    (ls_field (g := fun t x => (U t x).u) hT hε hu)
    (ls_field (g := fun t x => (U t x).θ) hT hε hθ)
    (measurable_snd.comp measurable_snd)

/-- The mixed reference and the mass coordinate for the bound of the entropy production, and the states of the flow as a measurable function. -/
theorem lower_setting {T L₀ : ℝ} {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U) :
    ∃ C ≥ (1 : ℝ), ∃ C₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∃ B : ℝ,
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p > (6 : ℝ),
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
      IsSolution 1 p 0 (Icc 0 (T / ε)) f f₀ →
      (∃ M : MixRef, ∃ y : ℝ → ℝ → ℝ, FlowSetting C C₀ ε T p (T / ε) U M f f₀ y) ∧
      ∃ S : ℝ → ℝ → State,
        Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2) ∧
        (∀ t ∈ Icc 0 (T / ε), S t = scaleFlow ε U t) ∧
        (∀ t ∈ Icc 0 (T / ε), ∀ x, (S t x).InBox m B) := by
  obtain ⟨C, hC, C₀, hC₀, hmix⟩ := ls_mix hU
  obtain ⟨m, hm, B, hbox⟩ := ls_box hU
  have hT := ls_T hU
  refine ⟨C, hC, C₀, hC₀, m, hm, B, ?_⟩
  intro ε hε p hp f f₀ _ _ _ hf
  have hT' : 0 ≤ T / ε := div_nonneg hT hε.1.le
  constructor
  · obtain ⟨M, hM⟩ := hmix ε hε
    obtain ⟨y, hy⟩ := exists_massCoord (x₀ := 0) hp hT' hf
    exact ⟨M, y,
      { mix := hM
        ε_le := hε.2
        hp := hp
        hT' := ⟨hT', le_rfl⟩
        sol := hf
        coord := hy }⟩
  · refine ⟨fun t => scaleFlow ε U (max 0 (min t (T / ε))), ls_state hU hε.1, ?_, ?_⟩
    · intro t ht
      show scaleFlow ε U (max 0 (min t (T / ε))) = scaleFlow ε U t
      rw [min_eq_left ht.2, max_eq_right ht.1]
    · intro t _ x
      show (scaleFlow ε U (max 0 (min t (T / ε))) x).InBox m B
      rw [ls_scale]
      exact hbox _ (ls_time hε.1 (ls_clamp hT' t)) _

end HilbertExpansion

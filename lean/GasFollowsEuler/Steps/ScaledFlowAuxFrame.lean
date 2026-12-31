-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.FlowRef

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Theorem 1.2: the flow in its mass coordinate

The reference of `flow_reference` with functions that are measurable everywhere, its Lipschitz bounds, and the distance
between the reference at a mass coordinate and the flow at a point.
-/

namespace GasFollowsEuler

namespace SFlow

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Germs -/

theorem germ_dy {k k' : ℝ → ℝ → ℝ} {q₀ : ℝ × ℝ} (h : (fun q : ℝ × ℝ => k q.1 q.2) =ᶠ[𝓝 q₀] fun q => k' q.1 q.2) :
    (fun q : ℝ × ℝ => deriv (k q.1) q.2) =ᶠ[𝓝 q₀] fun q => deriv (k' q.1) q.2 := by
  filter_upwards [h.eventuallyEq_nhds] with q hq
  have h1 : Tendsto (fun y : ℝ => (q.1, y)) (𝓝 q.2) (𝓝 q) := by
    have : Continuous fun y : ℝ => (q.1, y) := by fun_prop
    exact this.tendsto q.2
  exact (hq.comp_tendsto h1).deriv_eq

theorem germ_dt {k k' : ℝ → ℝ → ℝ} {q₀ : ℝ × ℝ} (h : (fun q : ℝ × ℝ => k q.1 q.2) =ᶠ[𝓝 q₀] fun q => k' q.1 q.2) :
    (fun q : ℝ × ℝ => deriv (fun s => k s q.2) q.1) =ᶠ[𝓝 q₀] fun q => deriv (fun s => k' s q.2) q.1 := by
  filter_upwards [h.eventuallyEq_nhds] with q hq
  have h1 : Tendsto (fun s : ℝ => (s, q.2)) (𝓝 q.1) (𝓝 q) := by
    have : Continuous fun s : ℝ => (s, q.2) := by fun_prop
    exact this.tendsto q.1
  exact (hq.comp_tendsto h1).deriv_eq

theorem germ_second {k k' : ℝ → ℝ → ℝ} {t y : ℝ} (h : (fun q : ℝ × ℝ => k q.1 q.2) =ᶠ[𝓝 (t, y)] fun q => k' q.1 q.2) :
    Ref.second k t y = Ref.second k' t y := by
  have h1 := (germ_dt (k := fun s y => deriv (fun s' => k s' y) s) (k' := fun s y => deriv (fun s' => k' s' y) s)
    (germ_dt h)).eq_of_nhds
  have h2 := (germ_dt (k := fun s y => deriv (k s) y) (k' := fun s y => deriv (k' s) y) (germ_dy h)).eq_of_nhds
  have h3 := (germ_dy (k := fun s y => deriv (k s) y) (k' := fun s y => deriv (k' s) y) (germ_dy h)).eq_of_nhds
  unfold Ref.second
  simp only at h1 h2 h3
  rw [h1, h2]
  congr 2

/-- Two references with the same germs at all points of the strip. -/
def SameGerm (t₀ T : ℝ) (F F' : Ref) : Prop :=
  ∀ t ∈ Icc t₀ T, ∀ y, ((fun q : ℝ × ℝ => F.τ q.1 q.2) =ᶠ[𝓝 (t, y)] fun q => F'.τ q.1 q.2) ∧
    ((fun q : ℝ × ℝ => F.u q.1 q.2) =ᶠ[𝓝 (t, y)] fun q => F'.u q.1 q.2) ∧
    ((fun q : ℝ × ℝ => F.θ q.1 q.2) =ᶠ[𝓝 (t, y)] fun q => F'.θ q.1 q.2)

theorem isRef_congr {c : RefConst} {t₀ T : ℝ} {F F' : Ref} {A r : ℝ → ℝ → ℝ} (h : SameGerm t₀ T F F')
    (hF : IsRef c t₀ T F A r) : IsRef c t₀ T F' A r := by
  have eτ : ∀ t ∈ Icc t₀ T, ∀ y, F'.τ t y = F.τ t y := fun t ht y => (h t ht y).1.eq_of_nhds.symm
  have eu : ∀ t ∈ Icc t₀ T, ∀ y, F'.u t y = F.u t y := fun t ht y => (h t ht y).2.1.eq_of_nhds.symm
  have eθ : ∀ t ∈ Icc t₀ T, ∀ y, F'.θ t y = F.θ t y := fun t ht y => (h t ht y).2.2.eq_of_nhds.symm
  have ea : ∀ t ∈ Icc t₀ T, ∀ y, F'.a t y = F.a t y := fun t ht y => (germ_dy (h t ht y).2.1).eq_of_nhds.symm
  have eb : ∀ t ∈ Icc t₀ T, ∀ y, F'.b t y = F.b t y := fun t ht y => (germ_dy (h t ht y).2.2).eq_of_nhds.symm
  have ep : ∀ t ∈ Icc t₀ T, ∀ y, F'.pres t y = F.pres t y := fun t ht y => by
    unfold Ref.pres; rw [eτ t ht, eθ t ht]
  have er : ∀ t ∈ Icc t₀ T, ∀ y, F'.r₀ t y = F.r₀ t y := fun t ht y => by
    have h1 := (germ_dt (h t ht y).2.1).eq_of_nhds.symm
    have h2 : (fun q : ℝ × ℝ => F.pres q.1 q.2) =ᶠ[𝓝 (t, y)] fun q => F'.pres q.1 q.2 := by
      filter_upwards [(h t ht y).1, (h t ht y).2.2] with q h3 h4
      unfold Ref.pres
      rw [h3, h4]
    have h5 := (germ_dy h2).eq_of_nhds.symm
    unfold Ref.r₀
    simp only at h1 h5
    rw [h1]
    exact congrArg _ h5
  obtain ⟨g, hg, hg1, hg2⟩ := hF.r_sup
  exact
    { smooth_τ := fun t ht y => (hF.smooth_τ t ht y).congr_of_eventuallyEq (h t ht y).1.symm
      smooth_u := fun t ht y => (hF.smooth_u t ht y).congr_of_eventuallyEq (h t ht y).2.1.symm
      smooth_θ := fun t ht y => (hF.smooth_θ t ht y).congr_of_eventuallyEq (h t ht y).2.2.symm
      box_τ := fun t ht y => by rw [eτ t ht]; exact hF.box_τ t ht y
      box_u := fun t ht y => by rw [eu t ht]; exact hF.box_u t ht y
      box_θ := fun t ht y => by rw [eθ t ht]; exact hF.box_θ t ht y
      mass := fun t ht y => by
        rw [ea t ht, ← hF.mass t ht y]
        exact (germ_dt (h t ht y).1).eq_of_nhds.symm
      energy := fun t ht y => by
        rw [ea t ht, ep t ht, ← hF.energy t ht y]
        exact (germ_dt (h t ht y).2.2).eq_of_nhds.symm
      A_meas := hF.A_meas
      A_nonneg := hF.A_nonneg
      slopes := fun t ht y => by
        rw [ea t ht, eb t ht, show deriv (F'.τ t) y = deriv (F.τ t) y from (germ_dy (h t ht y).1).eq_of_nhds.symm]
        exact hF.slopes t ht y
      A_le := hF.A_le
      A_int := hF.A_int
      r_meas := hF.r_meas
      r_lower := fun t ht y => by
        rw [er t ht, ← germ_second (h t ht y).1, ← germ_second (h t ht y).2.1, ← germ_second (h t ht y).2.2]
        exact hF.r_lower t ht y
      r₀_le := fun t ht y => by rw [er t ht]; exact hF.r₀_le t ht y
      r_le := hF.r_le
      r_int₁ := hF.r_int₁
      r_sup := ⟨g, hg, hg1, hg2⟩
      r_int := hF.r_int }

/-- The set of all points near which a reference is smooth. -/
def smoothSet (F : Ref) : Set (ℝ × ℝ) :=
  {q | ContDiffAt ℝ 2 (Function.uncurry F.τ) q ∧ ContDiffAt ℝ 2 (Function.uncurry F.u) q ∧
    ContDiffAt ℝ 2 (Function.uncurry F.θ) q}

theorem isOpen_smoothSet (F : Ref) : IsOpen (smoothSet F) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨h1, h2, h3⟩
  filter_upwards [h1.eventually (by simp), h2.eventually (by simp), h3.eventually (by simp)] with q' h1' h2' h3'
  exact ⟨h1', h2', h3'⟩

open Classical in
/-- The reference, continued by constants where it is not smooth. -/
noncomputable def measRef (F : Ref) : Ref where
  τ := fun t y => if (t, y) ∈ smoothSet F then F.τ t y else 1
  u := fun t y => if (t, y) ∈ smoothSet F then F.u t y else 1
  θ := fun t y => if (t, y) ∈ smoothSet F then F.θ t y else 1

open Classical in
private theorem meas_ite {F : Ref} {k : ℝ → ℝ → ℝ} (hk : ∀ q ∈ smoothSet F, ContDiffAt ℝ 2 (Function.uncurry k) q) :
    Measurable (Function.uncurry fun t y => if (t, y) ∈ smoothSet F then k t y else (1 : ℝ)) := by
  have h1 : Measurable ((smoothSet F).piecewise (Function.uncurry k) fun _ => (1 : ℝ)) :=
    ContinuousOn.measurable_piecewise (fun q hq => (hk q hq).continuousAt.continuousWithinAt) continuousOn_const
      (isOpen_smoothSet F).measurableSet
  exact h1

theorem measRef_meas (F : Ref) : Measurable (Function.uncurry (measRef F).τ) ∧ Measurable (Function.uncurry (measRef F).u) ∧
    Measurable (Function.uncurry (measRef F).θ) :=
  ⟨meas_ite fun _ hq => hq.1, meas_ite fun _ hq => hq.2.1, meas_ite fun _ hq => hq.2.2⟩

theorem sameGerm_measRef {c : RefConst} {t₀ T : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} (hF : IsRef c t₀ T F A r) :
    SameGerm t₀ T F (measRef F) := by
  intro t ht y
  have hO : ∀ᶠ q in 𝓝 (t, y), q ∈ smoothSet F :=
    (isOpen_smoothSet F).mem_nhds ⟨hF.smooth_τ t ht y, hF.smooth_u t ht y, hF.smooth_θ t ht y⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · filter_upwards [hO] with q hq
    simp only [measRef, Prod.mk.eta, hq, ite_true]

/-! ### The frame -/

/-- The flow in its mass coordinate and in the units of the mean free path, with all properties that we use. -/
structure FlowFrame (c : RefConst) (T L K t₀ : ℝ) (U : ℝ → ℝ → State) (F : Ref) (A r X : ℝ → ℝ → ℝ) : Prop where
  good : c.Good
  T_pos : 0 < T
  L_ge : 1 ≤ L
  K_ge : 1 ≤ K
  t₀_ge : 1 ≤ t₀
  isRef : ∀ t₁ ∈ Icc t₀ ((1 + T / 2) * t₀), IsRef c t₁ ((1 + T) * t₀) F A r
  A_le : ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, A t y ≤ K / t₀
  X_zero : X t₀ 0 = 0
  X_y : ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, HasDerivAt (X t) (F.τ t y) y
  X_t : ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, HasDerivWithinAt (fun s => X s y) (F.u t y) (Icc t₀ ((1 + T) * t₀)) t
  state : ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, F.state t y = U (t / t₀ - 1) (X t y / t₀)
  meas_τ : Measurable (Function.uncurry F.τ)
  meas_u : Measurable (Function.uncurry F.u)
  meas_θ : Measurable (Function.uncurry F.θ)
  left : ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x ≤ -L, U t x = S
  right : ∃ S : State, ∀ t ∈ Icc 0 T, ∀ x ≥ L, U t x = S

theorem exists_flowFrame {T L₀ l₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (hl₀ : 1 < l₀) :
    ∃ c : RefConst, c.Good ∧ c.l₀ ≤ l₀ ∧ ∃ K ≥ (1 : ℝ), ∃ L ≥ (1 : ℝ), ∀ t₀ ≥ (1 : ℝ),
      ∃ (F : Ref) (A r X : ℝ → ℝ → ℝ), FlowFrame c T L K t₀ U F A r X := by
  obtain ⟨c, hc, hcl, K, hK, h⟩ := flow_reference hU hl₀
  refine ⟨c, hc, hcl, K, hK, max L₀ 1, le_max_right _ _, fun t₀ ht₀ => ?_⟩
  obtain ⟨F, A, r, X, hF, hA, hX0, hX⟩ := h t₀ ht₀
  have hT := hU.T_pos
  have hF0 := hF t₀ ⟨le_rfl, by nlinarith⟩
  have hs := sameGerm_measRef hF0
  have hm := measRef_meas F
  have eτ : ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, (measRef F).τ t y = F.τ t y := fun t ht y => (hs t ht y).1.eq_of_nhds.symm
  have eu : ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, (measRef F).u t y = F.u t y := fun t ht y =>
    (hs t ht y).2.1.eq_of_nhds.symm
  have eθ : ∀ t ∈ Icc t₀ ((1 + T) * t₀), ∀ y, (measRef F).θ t y = F.θ t y := fun t ht y =>
    (hs t ht y).2.2.eq_of_nhds.symm
  obtain ⟨S₁, hS₁⟩ := hU.left
  obtain ⟨S₂, hS₂⟩ := hU.right
  exact ⟨measRef F, A, r, X,
    { good := hc
      T_pos := hT
      L_ge := le_max_right _ _
      K_ge := hK
      t₀_ge := ht₀
      isRef := fun t₁ ht₁ => isRef_congr (fun t ht y => hs t ⟨ht₁.1.trans ht.1, ht.2⟩ y) (hF t₁ ht₁)
      A_le := hA
      X_zero := hX0
      X_y := fun t ht y => by rw [eτ t ht]; exact (hX t ht y).1
      X_t := fun t ht y => by rw [eu t ht]; exact (hX t ht y).2.1
      state := fun t ht y => by
        rw [← (hX t ht y).2.2]
        unfold Ref.state
        rw [eτ t ht, eu t ht, eθ t ht]
      meas_τ := hm.1
      meas_u := hm.2.1
      meas_θ := hm.2.2
      left := ⟨S₁, fun t ht x hx => hS₁ t ht x (hx.trans (neg_le_neg (le_max_left _ _)))⟩
      right := ⟨S₂, fun t ht x hx => hS₂ t ht x ((le_max_left _ _).trans hx)⟩ }⟩

namespace FlowFrame

variable {c : RefConst} {T L K t₀ : ℝ} {U : ℝ → ℝ → State} {F : Ref} {A r X : ℝ → ℝ → ℝ}

theorem ref₀ (h : FlowFrame c T L K t₀ U F A r X) : IsRef c t₀ ((1 + T) * t₀) F A r :=
  h.isRef t₀ ⟨le_rfl, by have := h.t₀_ge; have := h.T_pos; nlinarith⟩

theorem box (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (y : ℝ) :
    (F.state t y).InBox (min c.m c.B⁻¹) (max c.B c.m⁻¹) := by
  have hm := h.good.m_pos
  obtain ⟨h1, h2⟩ := h.ref₀.box_τ t ht y
  obtain ⟨h3, h4⟩ := h.ref₀.box_θ t ht y
  exact ⟨(min_le_right _ _).trans (inv_anti₀ (hm.trans_le h1) h2), (inv_anti₀ hm h1).trans (le_max_right _ _),
    (h.ref₀.box_u t ht y).trans (le_max_left _ _), (min_le_left _ _).trans h3, h4.trans (le_max_left _ _)⟩

/-- The point `X(t, y)` as a function of the mass coordinate: the distance of two points. -/
theorem X_dist (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (y y' : ℝ) :
    c.m * |y - y'| ≤ |X t y - X t y'| ∧ |X t y - X t y'| ≤ c.B * |y - y'| := by
  have key : ∀ a b : ℝ, a ≤ b → c.m * (b - a) ≤ X t b - X t a ∧ X t b - X t a ≤ c.B * (b - a) := by
    intro a b hab
    have hd : Differentiable ℝ (X t) := fun y => (h.X_y t ht y).differentiableAt
    constructor
    · exact mul_sub_le_image_sub_of_le_deriv hd
        (fun y => by rw [(h.X_y t ht y).deriv]; exact (h.ref₀.box_τ t ht y).1) hab
    · exact image_sub_le_mul_sub_of_deriv_le hd
        (fun y => by rw [(h.X_y t ht y).deriv]; exact (h.ref₀.box_τ t ht y).2) hab
  have hm := h.good.m_pos
  rcases le_total y y' with hy | hy
  · obtain ⟨h1, h2⟩ := key y y' hy
    have h3 : 0 ≤ c.m * (y' - y) := mul_nonneg hm.le (by linarith)
    rw [abs_sub_comm y, abs_sub_comm (X t y), abs_of_nonneg (by linarith : 0 ≤ y' - y),
      abs_of_nonneg (by linarith : 0 ≤ X t y' - X t y)]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := key y' y hy
    have h3 : 0 ≤ c.m * (y - y') := mul_nonneg hm.le (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ y - y'), abs_of_nonneg (by linarith : 0 ≤ X t y - X t y')]
    exact ⟨h1, h2⟩

theorem X_continuous (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) : Continuous (X t) :=
  continuous_iff_continuousAt.2 fun y => (h.X_y t ht y).continuousAt

theorem X_surjective (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) :
    Function.Surjective (X t) := by
  have hm := h.good.m_pos
  have hd : Differentiable ℝ (X t) := fun y => (h.X_y t ht y).differentiableAt
  have key : ∀ a b : ℝ, a ≤ b → c.m * (b - a) ≤ X t b - X t a := fun a b hab =>
    mul_sub_le_image_sub_of_le_deriv hd (fun y => by rw [(h.X_y t ht y).deriv]; exact (h.ref₀.box_τ t ht y).1) hab
  intro x
  have h1 : ∃ a, X t a ≤ x := ⟨-(|X t 0 - x| / c.m), by
    have h2 := key (-(|X t 0 - x| / c.m)) 0 (by have : 0 ≤ |X t 0 - x| / c.m := by positivity
                                                linarith)
    have h3 : c.m * (0 - -(|X t 0 - x| / c.m)) = |X t 0 - x| := by field_simp; ring
    rw [h3] at h2
    linarith [le_abs_self (X t 0 - x)]⟩
  have h1' : ∃ b, x ≤ X t b := ⟨|X t 0 - x| / c.m, by
    have h2 := key 0 (|X t 0 - x| / c.m) (by positivity)
    have h3 : c.m * (|X t 0 - x| / c.m - 0) = |X t 0 - x| := by field_simp; ring
    rw [h3] at h2
    linarith [neg_abs_le (X t 0 - x)]⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h1'
  exact mem_range_of_exists_le_of_exists_ge (h.X_continuous ht) ⟨a, ha⟩ ⟨b, hb⟩

/-- The states of the reference are Lipschitz continuous with a constant of the order `1/t₀`. -/
theorem state_lip (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (y y' : ℝ) :
    stateDist (F.state t y) (F.state t y') ≤ (c.m⁻¹ ^ 2 + 2) * (c.C * K) / t₀ * |y - y'| := by
  have hm := h.good.m_pos
  have ht0 : 0 < t₀ := by have := h.t₀_ge; linarith
  have hC : 0 ≤ c.C := by have := h.good.one_le_C; linarith
  set D := c.C * K / t₀ with hD
  have hsl : ∀ y, |F.a t y| + |deriv (F.τ t) y| + |F.b t y| ≤ D := fun y => by
    refine (h.ref₀.slopes t ht y).trans ?_
    rw [hD, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.A_le t ht y) hC
  have hline : ∀ y : ℝ, ContDiffAt ℝ 2 (fun y : ℝ => (t, y)) y := fun y => by fun_prop
  have lip : ∀ k : ℝ → ℝ → ℝ, (∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) → (∀ y, |deriv (k t) y| ≤ D) →
      |k t y - k t y'| ≤ D * |y - y'| := by
    intro k hk hk'
    have hd : ∀ y, DifferentiableAt ℝ (k t) y := fun y =>
      ((hk y).comp y (hline y)).differentiableAt (by norm_num)
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := k t) (s := univ) (C := D) (fun y _ => hd y)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hk' y) convex_univ (mem_univ y') (mem_univ y)
    simpa only [Real.norm_eq_abs] using this
  have h1 := lip F.τ (h.ref₀.smooth_τ t ht) fun y => by
    linarith [hsl y, abs_nonneg (F.a t y), abs_nonneg (F.b t y)]
  have h2 := lip F.u (h.ref₀.smooth_u t ht) fun y => by
    have := hsl y
    unfold Ref.a at this
    linarith [abs_nonneg (deriv (F.τ t) y), abs_nonneg (F.b t y)]
  have h3 := lip F.θ (h.ref₀.smooth_θ t ht) fun y => by
    have := hsl y
    unfold Ref.b at this
    linarith [abs_nonneg (deriv (F.τ t) y), abs_nonneg (F.a t y)]
  have h4 : |(F.τ t y)⁻¹ - (F.τ t y')⁻¹| ≤ c.m⁻¹ ^ 2 * (D * |y - y'|) := by
    have g1 := (h.ref₀.box_τ t ht y).1
    have g2 := (h.ref₀.box_τ t ht y').1
    have p1 : 0 < F.τ t y := hm.trans_le g1
    have p2 : 0 < F.τ t y' := hm.trans_le g2
    have e : (F.τ t y)⁻¹ - (F.τ t y')⁻¹ = (F.τ t y)⁻¹ * (F.τ t y')⁻¹ * (F.τ t y' - F.τ t y) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
    rw [sq]
    exact mul_le_mul (inv_anti₀ hm g1) (inv_anti₀ hm g2) (by positivity) (by positivity)
  unfold stateDist Ref.state
  calc _ ≤ c.m⁻¹ ^ 2 * (D * |y - y'|) + D * |y - y'| + D * |y - y'| := by
        exact add_le_add (add_le_add h4 h2) h3
    _ = _ := by rw [hD]; ring

/-- The state of the flow at the point `x`. -/
theorem flow_state (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (x : ℝ) :
    ∃ y, X t y = x ∧ F.state t y = U (t / t₀ - 1) (x / t₀) := by
  obtain ⟨y, hy⟩ := h.X_surjective ht x
  exact ⟨y, hy, by rw [h.state t ht y, hy]⟩

theorem flow_box (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (x : ℝ) :
    (U (t / t₀ - 1) (x / t₀)).InBox (min c.m c.B⁻¹) (max c.B c.m⁻¹) := by
  obtain ⟨y, -, hy⟩ := h.flow_state ht x
  rw [← hy]
  exact h.box ht y

/-- The distance between the reference at the mass coordinate `y` and the flow at the point `x`. -/
theorem dist_flow (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) (x y : ℝ) :
    stateDist (F.state t y) (U (t / t₀ - 1) (x / t₀)) ≤ (c.m⁻¹ ^ 2 + 2) * (c.C * K) * c.m⁻¹ / t₀ * |X t y - x| := by
  have hm := h.good.m_pos
  have ht0 : 0 < t₀ := by have := h.t₀_ge; linarith
  have hC : 0 ≤ c.C := by have := h.good.one_le_C; linarith
  have hK : 0 ≤ K := by have := h.K_ge; linarith
  obtain ⟨y', hy', hs⟩ := h.flow_state ht x
  rw [← hs, ← hy']
  refine (h.state_lip ht y y').trans ?_
  have h1 := (h.X_dist ht y y').1
  have h2 : |y - y'| ≤ c.m⁻¹ * |X t y - X t y'| := by
    rw [← div_eq_inv_mul, le_div_iff₀ hm]; linarith
  calc _ ≤ (c.m⁻¹ ^ 2 + 2) * (c.C * K) / t₀ * (c.m⁻¹ * |X t y - X t y'|) := by gcongr
    _ = _ := by ring

/-- Outside of a bounded set the distance is zero. -/
theorem dist_flow_zero (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) {x y : ℝ}
    (hx : 2 * L * t₀ ≤ |x|) (hy : |X t y - x| ≤ |x| / 2) :
    stateDist (F.state t y) (U (t / t₀ - 1) (x / t₀)) = 0 := by
  have ht0 : 0 < t₀ := by have := h.t₀_ge; linarith
  have hL := h.L_ge
  have hs : t / t₀ - 1 ∈ Icc 0 T := by
    constructor
    · rw [sub_nonneg, le_div_iff₀ ht0]; linarith [ht.1]
    · rw [sub_le_iff_le_add, div_le_iff₀ ht0]; linarith [ht.2]
  have hLt : 0 < L * t₀ := by positivity
  have h0 : ∀ S : State, stateDist S S = 0 := fun S => by simp [stateDist]
  rw [h.state t ht y]
  have h1 := abs_le.1 hy
  rcases le_total 0 x with hx0 | hx0
  · obtain ⟨S, hS⟩ := h.right
    rw [abs_of_nonneg hx0] at hx h1
    rw [hS _ hs _ (by rw [ge_iff_le, le_div_iff₀ ht0]; linarith), hS _ hs _ (by rw [ge_iff_le, le_div_iff₀ ht0]; linarith)]
    exact h0 S
  · obtain ⟨S, hS⟩ := h.left
    rw [abs_of_nonpos hx0] at hx h1
    rw [hS _ hs _ (by rw [div_le_iff₀ ht0]; linarith), hS _ hs _ (by rw [div_le_iff₀ ht0]; linarith)]
    exact h0 S

/-- The state of the flow is a measurable function of `x`. -/
theorem state_meas (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (fun x => (F.state t (k x)).ρ) ∧ Measurable (fun x => (F.state t (k x)).u) ∧
      Measurable (fun x => (F.state t (k x)).θ) := by
  have hp : Measurable fun x : ℝ => (t, k x) := measurable_const.prodMk hk
  exact ⟨(h.meas_τ.comp hp).inv, h.meas_u.comp hp, h.meas_θ.comp hp⟩

/-- The inverse function of `X(t, ·)`, that is, the mass coordinate of the flow. -/
theorem exists_inverse (h : FlowFrame c T L K t₀ U F A r X) {t : ℝ} (ht : t ∈ Icc t₀ ((1 + T) * t₀)) :
    ∃ Y : ℝ → ℝ, (∀ x, X t (Y x) = x) ∧ (∀ y, Y (X t y) = y) ∧ Continuous Y ∧
      (∀ x, HasDerivAt Y (F.τ t (Y x))⁻¹ x) ∧ ∀ x, F.state t (Y x) = U (t / t₀ - 1) (x / t₀) := by
  have hm := h.good.m_pos
  choose Y hY using h.X_surjective ht
  have hinj : ∀ y, Y (X t y) = y := fun y => by
    have h1 := (h.X_dist ht (Y (X t y)) y).1
    rw [hY, sub_self, abs_zero] at h1
    have h2 : |Y (X t y) - y| ≤ 0 := by
      by_contra h3
      push Not at h3
      nlinarith
    linarith [abs_nonpos_iff.1 h2]
  have hlip : ∀ x x', |Y x - Y x'| ≤ c.m⁻¹ * |x - x'| := fun x x' => by
    have h1 := (h.X_dist ht (Y x) (Y x')).1
    rw [hY, hY] at h1
    rw [← div_eq_inv_mul, le_div_iff₀ hm]; linarith
  have hcont : Continuous Y := by
    have : LipschitzWith (Real.toNNReal c.m⁻¹) Y := LipschitzWith.of_dist_le_mul fun x x' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact hlip x x'
    exact this.continuous
  refine ⟨Y, hY, hinj, hcont, fun x => ?_, fun x => ?_⟩
  · exact HasDerivAt.of_local_left_inverse hcont.continuousAt (h.X_y t ht (Y x))
      (hm.trans_le (h.ref₀.box_τ t ht _).1).ne' (Eventually.of_forall hY)
  · rw [h.state t ht, hY]

end FlowFrame

end SFlow

end GasFollowsEuler

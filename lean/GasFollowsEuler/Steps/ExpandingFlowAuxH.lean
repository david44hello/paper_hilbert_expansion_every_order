-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxG

@[expose] public section

/-!
# The flow as a function of `x`: the equations of Euler and the comparison with the centered wave
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- `X(t, y)` is the point with the mass coordinate `y`, and `Y(t, ·)` is its inverse function. -/
structure XSol (K₀ δ : ℝ) (r s X Y : ℝ → ℝ → ℝ) : Prop where
  base : X 0 0 = 0
  sX : SmO δ X
  sY : SmO δ Y
  Xt : ∀ t > -δ, ∀ y, HasDerivAt (fun t' => X t' y) ((expRef K₀ r s).u t y) t
  Xy : ∀ t > -δ, ∀ y, HasDerivAt (X t) ((expRef K₀ r s).τ t y) y
  XY : ∀ t > -δ, ∀ x, X t (Y t x) = x
  YX : ∀ t > -δ, ∀ y, Y t (X t y) = y
  Yx : ∀ t > -δ, ∀ x, HasDerivAt (Y t) ((expRef K₀ r s).τ t (Y t x))⁻¹ x

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ} {A B : State}

theorem ExpSol.τ_bounds (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    (K₀ * b ^ 3)⁻¹ ≤ (expRef K₀ r s).τ t y ∧ (expRef K₀ r s).τ t y ≤ (K₀ * a ^ 3)⁻¹ := by
  have hc := h.rangeT t ht y
  have ha := h.a_pos
  have hK := h.K_pos
  have hc0 := ha.trans hc.1
  have h1 := hc.1.le
  have h2 := hc.2.le
  simp only [expRef]
  constructor <;> gcongr

theorem ExpSol.b_pos (h : ExpSol F c₀ V K₀ a b L δ r s) : 0 < b := h.a_pos.trans ((h.range 0 0).1.trans (h.range 0 0).2)

/-- The flow as a function of `x`. -/
noncomputable def flowU (K₀ : ℝ) (r s Y : ℝ → ℝ → ℝ) (t x : ℝ) : State := (expRef K₀ r s).state t (Y t x)

theorem XSol.Yt {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) {t : ℝ} (ht : t > -δ) (x : ℝ) :
    HasDerivAt (fun t' => Y t' x) (-((expRef K₀ r s).u t (Y t x)) / (expRef K₀ r s).τ t (Y t x)) t := by
  have h1 := hX.sY.hasDerivAt_t ht x
  have h2 := hX.sX.chain ht h1
  rw [(hX.Xt t ht _).deriv, (hX.Xy t ht _).deriv] at h2
  have h3 : HasDerivAt (fun t' => X t' (Y t' x)) 0 t := by
    refine (hasDerivAt_const t x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with t' ht' using hX.XY t' ht' x
  have h4 := h2.unique h3
  have hb := h.b_pos
  have hK := h.K_pos
  have hτ : 0 < (expRef K₀ r s).τ t (Y t x) := lt_of_lt_of_le (by positivity) (h.τ_bounds ht (Y t x)).1
  have h5 : deriv (fun t' => Y t' x) t = -((expRef K₀ r s).u t (Y t x)) / (expRef K₀ r s).τ t (Y t x) := by
    rw [eq_div_iff hτ.ne']; linarith
  rw [← h5]; exact h1

theorem ExpSol.rs_bounded (h : ExpSol F c₀ V K₀ a b L δ r s) : ∃ N : ℝ, 0 ≤ N ∧ (∀ t ≥ 0, ∀ y, |r t y| ≤ N ∧ |s t y| ≤ N) := by
  obtain ⟨A₁, h1, h2⟩ := flat_bounded (h.smooth_slice le_rfl) fun y hy => (h.flat y hy).1
  obtain ⟨A₂, h3, h4⟩ := flat_bounded (h.mirror.smooth_slice le_rfl) fun y hy => (h.mirror.flat y hy).1
  refine ⟨A₁ + A₂, by positivity, fun t ht y => ?_⟩
  obtain ⟨x₁, -, -, e₁, -⟩ := h.foot_r ht y
  obtain ⟨x₂, -, -, e₂, -⟩ := h.foot_s ht y
  have := (h4 (-x₂)).1
  simp only [neg_neg, abs_neg] at this
  rw [e₁, e₂]
  exact ⟨(h2 _).1.trans (by linarith), this.trans (by linarith)⟩

/-- The state is constant on the outer sides of the waves. -/
theorem ExpSol.state_right (h : ExpSol F c₀ V K₀ a b L δ r s) (e : Ends K₀ L r s A B) {t y : ℝ} (ht : 0 ≤ t)
    (hy : L + V * t ≤ y) : (expRef K₀ r s).state t y = B := by
  have h1 := mul_nonneg h.speed.pos.le ht
  have h2 := mul_nonneg h.speed.V_pos.le ht
  rw [expRef_state, h.right_r ht hy, h.right_s ht (by linarith), e.rB, e.sB]
  refine Eq.trans ?_ e.hB.symm
  congr 1 <;> ring

theorem ExpSol.state_left (h : ExpSol F c₀ V K₀ a b L δ r s) (e : Ends K₀ L r s A B) {t y : ℝ} (ht : 0 ≤ t)
    (hy : y ≤ -(L + V * t)) : (expRef K₀ r s).state t y = A := by
  have h1 := mul_nonneg h.speed.pos.le ht
  have h2 := mul_nonneg h.speed.V_pos.le ht
  rw [expRef_state, h.left_r ht (by linarith), h.left_s ht hy, e.rA, e.sA]
  refine Eq.trans ?_ e.hA.symm
  congr 1 <;> ring

theorem XSol.X_bound {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ≥ 0, ∀ y, |X t y| ≤ N * (t + |y|) := by
  obtain ⟨N, hN0, hN⟩ := h.rs_bounded
  have ha := h.a_pos
  have hK := h.K_pos
  have hb := h.b_pos
  have hI : 0 ≤ (K₀ * a ^ 3)⁻¹ := by positivity
  refine ⟨N + (K₀ * a ^ 3)⁻¹, by positivity, fun t ht y => ?_⟩
  have h1 : |X t 0 - X 0 0| ≤ N * |t - 0| :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => X t 0)
      (fun x hx => (hX.Xt x (h.neg_lt hx) 0).hasDerivWithinAt)
      (fun x hx => by
        have h2 := hN x hx 0
        simp only [expRef, Real.norm_eq_abs, abs_div]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_add_le (r x 0) (s x 0)
        linarith) (mem_Ici.2 le_rfl) (mem_Ici.2 ht)
  have h2 : |X t y - X t 0| ≤ (K₀ * a ^ 3)⁻¹ * |y - 0| :=
    (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := X t)
      (fun x _ => (hX.Xy t (h.neg_lt ht) x).hasDerivWithinAt)
      (fun x _ => by
        have h3 := h.τ_bounds (h.neg_lt ht) x
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) h3.1)]
        exact h3.2) (mem_univ _) (mem_univ _)
  rw [hX.base, sub_zero, sub_zero, abs_of_nonneg ht] at h1
  rw [sub_zero] at h2
  have h3 : |X t y| ≤ |X t y - X t 0| + |X t 0| := by
    have := abs_add_le (X t y - X t 0) (X t 0)
    rwa [sub_add_cancel] at this
  have h4 : 0 ≤ N * |y| := by positivity
  have h5 : 0 ≤ (K₀ * a ^ 3)⁻¹ * t := by positivity
  linarith

theorem XSol.strictMono {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) {t : ℝ}
    (ht : t > -δ) : StrictMono (X t) := by
  have hb := h.b_pos
  have hK := h.K_pos
  exact strictMono_of_deriv_pos fun y => by
    rw [(hX.Xy t ht y).deriv]; exact lt_of_lt_of_le (by positivity) (h.τ_bounds ht y).1

/-- The flow is constant for large `|x|`. -/
theorem XSol.far {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) (e : Ends K₀ L r s A B) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ≥ 0, (∀ x ≥ N * (1 + t), flowU K₀ r s Y t x = B) ∧ ∀ x ≤ -(N * (1 + t)), flowU K₀ r s Y t x = A := by
  obtain ⟨N, hN0, hN⟩ := hX.X_bound h
  have hV := h.speed.V_pos.le
  have hL := h.L_nonneg
  refine ⟨N * (1 + L + V), by positivity, fun t ht => ?_⟩
  have h0 : 0 ≤ L + V * t := by positivity
  have hle : N * (t + |L + V * t|) ≤ N * (1 + L + V) * (1 + t) := by
    rw [abs_of_nonneg h0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hN0
    nlinarith [mul_nonneg hL ht, mul_nonneg hV ht]
  have hmono := hX.strictMono h (h.neg_lt ht)
  constructor
  · intro x hx
    refine h.state_right e ht ?_
    by_contra hcon
    have h1 := hmono (not_le.1 hcon)
    rw [hX.XY t (h.neg_lt ht)] at h1
    have h2 := (le_abs_self _).trans (hN t ht (L + V * t))
    linarith
  · intro x hx
    refine h.state_left e ht ?_
    by_contra hcon
    have h1 := hmono (not_le.1 hcon)
    rw [hX.XY t (h.neg_lt ht)] at h1
    have h2 := (neg_le_abs _).trans (hN t ht (-(L + V * t)))
    rw [abs_neg] at h2
    linarith

end

end GasFollowsEuler.XFlow

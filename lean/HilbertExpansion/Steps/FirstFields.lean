-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Raw

public import HilbertExpansion.Steps.FirstPass

public import GasFollowsEuler.Steps.FlowRefAux

import Mathlib.Tactic

@[expose] public section

/-!
# The fields of a smooth flow in its mass coordinate
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### What the definitions say -/

private lemma ff_a (G : Ref) (t y : ℝ) : G.a t y = deriv (G.u t) y := by
  first | rfl | simp [Ref.a]

private lemma ff_b (G : Ref) (t y : ℝ) : G.b t y = deriv (G.θ t) y := by
  first | rfl | simp [Ref.b]

private lemma ff_comp {G : Ref} {t y : ℝ} {S : State} (h : G.state t y = S) :
    (G.τ t y)⁻¹ = S.ρ ∧ G.u t y = S.u ∧ G.θ t y = S.θ := by
  subst h
  first | exact ⟨rfl, rfl, rfl⟩ | simp [Ref.state]

private lemma ff_state {F : Approx} {t y : ℝ} {S : State} (h1 : F.ρ t y = S.ρ) (h2 : F.u t y = S.u) (h3 : F.θ t y = S.θ) :
    F.state t y = S := by
  calc F.state t y = ⟨F.ρ t y, F.u t y, F.θ t y⟩ := rfl
    _ = ⟨S.ρ, S.u, S.θ⟩ := by rw [h1, h2, h3]
    _ = S := rfl

private lemma ff_lin (a b c d : ℝ) :
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (c, d) = a * c + b * d := by
  simp

/-! ### Units -/

private lemma ff_time {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 (T / ε)) : ε * t ∈ Icc 0 T := by
  obtain ⟨h0, h1⟩ := mem_Icc.1 ht
  have hne : ε ≠ 0 := hε.ne'
  have h2 : ε * (T / ε) = T := by field_simp
  have h3 : ε * t ≤ ε * (T / ε) := mul_le_mul_of_nonneg_left h1 hε.le
  exact mem_Icc.2 ⟨mul_nonneg hε.le h0, by linarith only [h2, h3]⟩

private lemma ff_ge {A C ε x : ℝ} (hε : 0 < ε) (hAC : A ≤ C) (hx : C / ε ≤ x) : A ≤ ε * x := by
  have hne : ε ≠ 0 := hε.ne'
  have h2 : ε * (C / ε) = C := by field_simp
  have h3 : ε * (C / ε) ≤ ε * x := mul_le_mul_of_nonneg_left hx hε.le
  linarith only [h2, h3, hAC]

private lemma ff_le {A C ε x : ℝ} (hε : 0 < ε) (hAC : A ≤ C) (hx : x ≤ -(C / ε)) : ε * x ≤ -A := by
  have h1 : A ≤ ε * -x := ff_ge hε hAC (by linarith only [hx])
  have h2 : ε * -x = -(ε * x) := by ring
  linarith only [h1, h2]

private lemma ff_sc {ε d K : ℝ} (hε : 0 ≤ ε) (h : |d| ≤ K) : |ε * d| ≤ K * ε := by
  rw [abs_mul, abs_of_nonneg hε, mul_comm]
  exact mul_le_mul_of_nonneg_right h hε

private lemma ff_smooth {k : ℝ → ℝ → ℝ} {ε t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (ε * t, ε * y)) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => k (ε * q.1) (ε * q.2)) (t, y) := by
  have hf : ContDiff ℝ 2 (fun q : ℝ × ℝ => (ε * q.1, ε * q.2)) := by fun_prop
  exact ContDiffAt.comp (t, y) (g := Function.uncurry k) (f := fun q : ℝ × ℝ => (ε * q.1, ε * q.2)) h hf.contDiffAt

private lemma ff_dt (k : ℝ → ℝ → ℝ) (ε t y : ℝ) :
    deriv (fun s => k (ε * s) (ε * y)) t = ε * deriv (fun s => k s (ε * y)) (ε * t) :=
  deriv_comp_mul_left ε (fun s => k s (ε * y)) t

private lemma ff_dy (k : ℝ → ℝ → ℝ) (ε t y : ℝ) :
    deriv (fun z => k (ε * t) (ε * z)) y = ε * deriv (k (ε * t)) (ε * y) :=
  deriv_comp_mul_left ε (k (ε * t)) y

private lemma ff_abs_sq (ε a : ℝ) : |ε * (ε * a)| = ε ^ 2 * |a| := by
  rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_self_nonneg ε)]
  ring

private lemma ff_second {k : ℝ → ℝ → ℝ} {ε t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (ε * t, ε * y)) :
    Ref.second (fun t y => k (ε * t) (ε * y)) t y = ε ^ 2 * Ref.second k (ε * t) (ε * y) := by
  have e1 := flowAux_second_eq (g := fun q : ℝ × ℝ => k (ε * q.1) (ε * q.2)) (t := t) (y := y) (ff_smooth h)
  have e2 : Ref.second k (ε * t) (ε * y) = _ := flowAux_second_eq (g := Function.uncurry k) h
  have D1 : fderiv ℝ (fun q : ℝ × ℝ => k (ε * q.1) (ε * q.2)) =
      ε • (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry k) (ε • p)) := by
    funext p
    exact fderiv_comp_smul (f := Function.uncurry k) (x := p) ε
  have D2 : fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => k (ε * q.1) (ε * q.2))) (t, y) =
      ε • (ε • fderiv ℝ (fderiv ℝ (Function.uncurry k)) (ε * t, ε * y)) := by
    rw [D1, fderiv_const_smul_field]
    exact congrArg (fun A => ε • A) (fderiv_comp_smul (f := fderiv ℝ (Function.uncurry k)) (x := ((t, y) : ℝ × ℝ)) ε)
  have D3 : ∀ v w : ℝ × ℝ, fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => k (ε * q.1) (ε * q.2))) (t, y) v w =
      ε * (ε * fderiv ℝ (fderiv ℝ (Function.uncurry k)) (ε * t, ε * y) v w) := by
    intro v w
    rw [D2]
    rfl
  refine e1.trans ?_
  rw [e2, D3, D3, D3, ff_abs_sq, ff_abs_sq, ff_abs_sq]
  ring

private lemma ff_second_nonneg {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    0 ≤ Ref.second k t y := by
  have e2 : Ref.second k t y = _ := flowAux_second_eq (g := Function.uncurry k) h
  rw [e2]
  positivity

private lemma ff_second_le {k : ℝ → ℝ → ℝ} {ε t y K : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (ε * t, ε * y))
    (hK : Ref.second k (ε * t) (ε * y) ≤ K) : Ref.second (fun t y => k (ε * t) (ε * y)) t y ≤ K * ε ^ 2 := by
  rw [ff_second h, mul_comm]
  exact mul_le_mul_of_nonneg_right hK (sq_nonneg ε)

/-! ### The derivatives of the mass coordinate -/

private lemma ff_eq {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {Y : ℝ × ℝ → ℝ} (h0 : Y (0, 0) = 0)
    (hs : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun z => Y (t, z)) (U t x).ρ x)
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => Y (s, x)) (-((U t x).ρ * (U t x).u)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : flowMass U t x = Y (t, x) := by
  obtain ⟨ht0, htT⟩ := mem_Icc.1 ht
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs' =>
    mem_Icc.2 ⟨(mem_Icc.1 hs').1, le_trans (mem_Icc.1 hs').2 htT⟩
  have c1 : Continuous fun z : ℝ => (U t z).ρ :=
    ContinuousOn.comp_continuous (g := fun q : ℝ × ℝ => (U q.1 q.2).ρ) (f := fun z : ℝ => (t, z)) hU.smooth_ρ.continuousOn (by fun_prop)
      (fun z => mk_mem_prod ht (mem_univ z))
  have s1 : ∫ z in (0 : ℝ)..x, (U t z).ρ = Y (t, x) - Y (t, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => Y (t, z)) (fun z _ => hs t ht z) (c1.intervalIntegrable 0 x)
  have c2 : ContinuousOn (fun s : ℝ => (U s 0).ρ) (Icc 0 t) :=
    ContinuousOn.comp (g := fun q : ℝ × ℝ => (U q.1 q.2).ρ) (f := fun s : ℝ => (s, (0 : ℝ)))
      hU.smooth_ρ.continuousOn (by fun_prop)
      (fun s hs' => mk_mem_prod (hsub s hs') (mem_univ _))
  have c3 : ContinuousOn (fun s : ℝ => (U s 0).u) (Icc 0 t) :=
    ContinuousOn.comp (g := fun q : ℝ × ℝ => (U q.1 q.2).u) (f := fun s : ℝ => (s, (0 : ℝ)))
      hU.smooth_u.continuousOn (by fun_prop)
      (fun s hs' => mk_mem_prod (hsub s hs') (mem_univ _))
  have c4 : ContinuousOn (fun s : ℝ => -((U s 0).ρ * (U s 0).u)) (Icc 0 t) := (c2.mul c3).neg
  have c5 : ContinuousOn (fun s : ℝ => Y (s, 0)) (Icc 0 t) := fun s hs' =>
    ((hd s (hsub s hs') 0).continuousWithinAt).mono (fun r hr => hsub r hr)
  have s2 : ∫ s in (0 : ℝ)..t, -((U s 0).ρ * (U s 0).u) = Y (t, 0) - Y (0, 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => Y (s, 0)) ht0 c5 (fun s hs' => ?_)
      (c4.intervalIntegrable_of_Icc ht0)
    obtain ⟨h1, h2⟩ := mem_Ioo.1 hs'
    exact (hd s (mem_Icc.2 ⟨h1.le, le_trans h2.le htT⟩) 0).hasDerivAt (Icc_mem_nhds h1 (lt_of_lt_of_le h2 htT))
  rw [intervalIntegral.integral_neg] at s2
  unfold flowMass
  linarith only [s1, s2, h0]

/-- The derivatives of `flowMass`, as partial derivatives and as the derivative of a function of two variables. -/
private lemma ff_deriv {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (flowMass U t) (U t x).ρ x ∧
      HasDerivWithinAt (fun s => flowMass U s x) (-((U t x).ρ * (U t x).u)) (Icc 0 T) t ∧
      HasFDerivWithinAt (fun q : ℝ × ℝ => flowMass U q.1 q.2)
        ((-((U t x).ρ * (U t x).u)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (U t x).ρ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Icc 0 T ×ˢ univ) (t, x) := by
  obtain ⟨Y, h0, hY⟩ := flowAux_massCoord hU
  have hs : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun z => Y (t, z)) (U t x).ρ x := by
    intro t ht x
    have h := (flowAux_partials ht (hY t ht x)).2
    rw [ff_lin] at h
    simpa only [mul_zero, mul_one, zero_add] using h
  have hd : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => Y (s, x)) (-((U t x).ρ * (U t x).u)) (Icc 0 T) t := by
    intro t ht x
    have h := (flowAux_partials ht (hY t ht x)).1
    rw [ff_lin] at h
    simpa only [mul_zero, mul_one, add_zero] using h
  have key : ∀ t ∈ Icc 0 T, ∀ x, flowMass U t x = Y (t, x) := fun t ht x => ff_eq hU h0 hs hd ht x
  refine ⟨?_, ?_, ?_⟩
  · have e : flowMass U t = fun z => Y (t, z) := funext fun z => key t ht z
    rw [e]
    exact hs t ht x
  · exact (hd t ht x).congr (fun s hs' => key s hs' x) (key t ht x)
  · exact (hY t ht x).congr (fun q hq => key q.1 (mem_prod.1 hq).1 q.2) (key t ht x)

private lemma ff_zero (U : ℝ → ℝ → State) : flowMass U 0 0 = 0 := by simp [flowMass]

/-- `flowMass` is a left inverse of `X`. -/
private lemma ff_id {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U)
    (hG : FlowUnit T m B K U G X) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : flowMass U t (X t y) = y := by
  have hT0 : (0 : ℝ) ∈ Icc 0 T := mem_Icc.2 ⟨le_refl _, hG.T_pos.le⟩
  -- the derivative in `y`
  have h1 : ∀ z, HasDerivAt (fun z => flowMass U t (X t z) - z) 0 z := by
    intro z
    have hc : HasDerivAt (flowMass U t ∘ X t) ((U t (X t z)).ρ * G.τ t z) z :=
      HasDerivAt.comp z (ff_deriv hU ht (X t z)).1 (hG.space t ht z)
    have hτ : G.τ t z ≠ 0 := (lt_of_lt_of_le hG.m_pos (hG.box_τ t ht z).1).ne'
    have e : (U t (X t z)).ρ * G.τ t z = 1 := by
      rw [← (ff_comp (hG.state t ht z)).1]
      exact inv_mul_cancel₀ hτ
    rw [e] at hc
    have hs := hc.sub (hasDerivAt_id z)
    rw [sub_self] at hs
    exact hs
  have h2 : flowMass U t (X t y) - y = flowMass U t (X t 0) - 0 :=
    is_const_of_deriv_eq_zero (f := fun z => flowMass U t (X t z) - z) (fun z => (h1 z).differentiableAt)
      (fun z => (h1 z).deriv) y 0
  -- the derivative in the time
  have h3 : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => flowMass U s (X s 0)) 0 (Icc 0 T) s := by
    intro s hs
    have hp : HasDerivWithinAt (fun r : ℝ => (r, X r 0)) ((1 : ℝ), G.u s 0) (Icc 0 T) s :=
      (hasDerivWithinAt_id _ _).prodMk (hG.time s hs 0)
    have hc := HasFDerivWithinAt.comp_hasDerivWithinAt s (f := fun r : ℝ => (r, X r 0)) (ff_deriv hU hs (X s 0)).2.2 hp
      (fun r hr => mk_mem_prod hr (mem_univ _))
    rw [ff_lin] at hc
    have e : -((U s (X s 0)).ρ * (U s (X s 0)).u) * 1 + (U s (X s 0)).ρ * G.u s 0 = 0 := by
      rw [(ff_comp (hG.state s hs 0)).2.1]
      ring
    rw [e] at hc
    exact hc
  have h4 : ‖flowMass U t (X t 0) - flowMass U 0 (X 0 0)‖ ≤ 0 * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => flowMass U s (X s 0)) (f' := fun _ => (0 : ℝ)) h3
      (fun s _ => by simp) (convex_Icc 0 T) hT0 ht
  have h5 : flowMass U t (X t 0) - flowMass U 0 (X 0 0) = 0 := by
    rw [zero_mul] at h4
    exact norm_le_zero_iff.1 h4
  rw [hG.base, ff_zero] at h5
  linarith only [h2, h5]

/-- The mass coordinate of a smooth flow, as the inverse of the function `X` in `FlowUnit`. -/
theorem first_mass {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U) (hG : FlowUnit T m B K U G X) :
    ∀ t ∈ Icc 0 T, ∀ x, X t (flowMass U t x) = x ∧ G.state t (flowMass U t x) = U t x := by
  intro t ht x
  have hm : StrictMono (flowMass U t) := by
    refine strictMono_of_deriv_pos (fun z => ?_)
    rw [(ff_deriv hU ht z).1.deriv]
    exact (hU.pos t ht z).1
  have h : X t (flowMass U t x) = x := hm.injective (ff_id hU hG ht (flowMass U t x))
  refine ⟨h, ?_⟩
  rw [hG.state t ht, h]

/-! ### The mass coordinate in the units of the mean free path -/

private lemma ff_scale (U : ℝ → ℝ → State) {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    flowMass (scaleFlow ε U) t x = ε⁻¹ * flowMass U (ε * t) (ε * x) := by
  have h1 : ∫ s in (0 : ℝ)..t, (scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u =
      ε⁻¹ * ∫ s in (0 : ℝ)..(ε * t), (U s 0).ρ * (U s 0).u := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) (fun s => (U s 0).ρ * (U s 0).u) hε.ne'
    simp only [mul_zero, smul_eq_mul] at h
    simp only [scaleFlow, mul_zero]
    exact h
  have h2 : ∫ z in (0 : ℝ)..x, (scaleFlow ε U t z).ρ = ε⁻¹ * ∫ z in (0 : ℝ)..(ε * x), (U (ε * t) z).ρ := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (fun z => (U (ε * t) z).ρ) hε.ne'
    simp only [mul_zero, smul_eq_mul] at h
    simp only [scaleFlow]
    exact h
  unfold flowMass
  rw [h1, h2]
  ring

/-- The fields at the mass coordinate of the point `x` are the state of the flow at `x`. -/
private lemma ff_at {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U)
    (hG : FlowUnit T m B K U G X) (χ₁ χ₄ : Vec3 → ℝ) {ε : ℝ} (hε : 0 < ε) (Rs : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x : ℝ) :
    (firstApprox G χ₁ χ₄ ε Rs).ρ t (flowMass (scaleFlow ε U) t x) = (scaleFlow ε U t x).ρ ∧
      (firstApprox G χ₁ χ₄ ε Rs).u t (flowMass (scaleFlow ε U) t x) = (scaleFlow ε U t x).u ∧
      (firstApprox G χ₁ χ₄ ε Rs).θ t (flowMass (scaleFlow ε U) t x) = (scaleFlow ε U t x).θ := by
  have hne : ε ≠ 0 := hε.ne'
  have e : flowMass U (ε * t) (ε * x) = ε * flowMass (scaleFlow ε U) t x := by
    rw [ff_scale U hε, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have h := ff_comp (first_mass hU hG (ε * t) (ff_time hε ht) (ε * x)).2
  rw [e] at h
  exact h

/-! ### Bounds and the constant states -/

/-- The derivative in the time is bounded, if the function does not depend on the time for large `|y|`. -/
private lemma ff_bdd {T C : ℝ} (hT : 0 < T) {k : ℝ → ℝ → ℝ}
    (hk : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y))
    (hc : ∀ y, C ≤ |y| → ∃ c, ∀ s ∈ Icc 0 T, k s y = c) :
    ∃ M ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => k s y) t| ≤ M := by
  have h2 : (((1 + 1 : ℕ) : ℕ) : WithTop ℕ∞) ≤ 2 := by
    first
      | exact le_of_eq (by norm_num)
      | exact le_of_eq rfl
      | exact le_of_eq (by norm_cast)
  refine mix_bounded (L := C) (k := fun t y => deriv (fun s => k s y) t) (fun t ht y => ?_) (fun t ht y hy => ?_)
  · exact (mix_partials (n := 1) ((hk t ht y).of_le h2)).1.continuousAt
  · obtain ⟨c, hcy⟩ := hc y hy
    have hdiff : DifferentiableAt ℝ (Function.uncurry k) (t, y) := (hk t ht y).differentiableAt (by norm_num)
    exact mix_time_unique hT ht (mix_sections hdiff).1 hcy (hasDerivWithinAt_const _ _ _)

/-- Outside of a bounded interval of `x` and of `y` both functions are the constant states of the flow. -/
private lemma ff_far {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U)
    (hG : FlowUnit T m B K U G X) : ∃ C ≥ K + 1,
      (∃ S : State, ∀ t ∈ Icc 0 T, (∀ x ≤ -C, U t x = S) ∧ ∀ y ≤ -C, G.state t y = S) ∧
      ∃ S : State, ∀ t ∈ Icc 0 T, (∀ x ≥ C, U t x = S) ∧ ∀ y ≥ C, G.state t y = S := by
  obtain ⟨SL, hL⟩ := hU.left
  obtain ⟨SR, hR⟩ := hU.right
  have hm := hG.m_pos
  have hT0 : (0 : ℝ) ∈ Icc 0 T := mem_Icc.2 ⟨le_refl _, hG.T_pos.le⟩
  have hB : 0 ≤ B := le_trans zero_le_one hG.one_le_B
  have hK : 0 ≤ K := le_trans zero_le_one hG.one_le_K
  have hBT : 0 ≤ B * T := mul_nonneg hB hG.T_pos.le
  have hL0 := abs_nonneg L₀
  have hL1 := le_abs_self L₀
  obtain ⟨D, hD0, hDm⟩ : ∃ D : ℝ, 0 ≤ D ∧ m * D = |L₀| + B * T := by
    refine ⟨(|L₀| + B * T) / m, div_nonneg (add_nonneg hL0 hBT) hm.le, ?_⟩
    have hne : m ≠ 0 := hm.ne'
    field_simp
  -- the position of the point `y = 0`
  have hX0 : ∀ t ∈ Icc 0 T, |X t 0| ≤ B * T := by
    intro t ht
    have h : ‖X t 0 - X 0 0‖ ≤ B * ‖t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => X s 0) (f' := fun s => G.u s 0)
        (fun s hs => hG.time s hs 0) (fun s hs => by rw [Real.norm_eq_abs]; exact hG.box_u s hs 0) (convex_Icc 0 T) hT0 ht
    rw [hG.base, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mem_Icc.1 ht).1] at h
    exact le_trans h (mul_le_mul_of_nonneg_left (mem_Icc.1 ht).2 hB)
  have hsl : ∀ t ∈ Icc 0 T, ∀ y z, y ≤ z → m * (z - y) ≤ X t z - X t y := by
    intro t ht y z hyz
    refine mul_sub_le_image_sub_of_le_deriv (f := X t) (fun w => (hG.space t ht w).differentiableAt) (fun w => ?_) hyz
    rw [(hG.space t ht w).deriv]
    exact (hG.box_τ t ht w).1
  refine ⟨K + 1 + |L₀| + D, by linarith only [hL0, hD0], ⟨SL, fun t ht => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩,
    ⟨SR, fun t ht => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩⟩
  · exact hL t ht x (by linarith only [hx, hL1, hD0, hK])
  · rw [hG.state t ht y]
    refine hL t ht _ ?_
    have h1 := hsl t ht y 0 (by linarith only [hy, hL0, hD0, hK])
    have h2 := (abs_le.1 (hX0 t ht)).2
    have h3 : m * D ≤ m * (0 - y) := mul_le_mul_of_nonneg_left (by linarith only [hy, hL0, hK]) hm.le
    linarith only [h1, h2, h3, hDm, hL1]
  · exact hR t ht x (by linarith only [hx, hL1, hD0, hK])
  · rw [hG.state t ht y]
    refine hR t ht _ ?_
    have h1 := hsl t ht 0 y (by linarith only [hy, hL0, hD0, hK])
    have h2 := (abs_le.1 (hX0 t ht)).1
    have h3 : m * D ≤ m * (y - 0) := mul_le_mul_of_nonneg_left (by linarith only [hy, hL0, hK]) hm.le
    linarith only [h1, h2, h3, hDm, hL1]

private lemma ff_inv {m K : ℝ} (hm : 0 < m) (h : m⁻¹ ≤ K) : K⁻¹ ≤ m := by
  have h1 : 0 < m⁻¹ := inv_pos.2 hm
  have hK : 0 < K := lt_of_lt_of_le h1 h
  have h2 : 1 ≤ m * K := by
    have h3 : m * m⁻¹ ≤ m * K := mul_le_mul_of_nonneg_left h hm.le
    rwa [mul_inv_cancel₀ hm.ne'] at h3
  have h4 : 1 * K⁻¹ ≤ m * K * K⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_pos.2 hK).le
  rwa [one_mul, mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at h4

private lemma ff_three {a b c K K' : ℝ} (h : |a| + |b| + |c| ≤ K) (hK : K ≤ K') : |a| ≤ K' ∧ |b| ≤ K' ∧ |c| ≤ K' := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  exact ⟨by linarith only [ha, hb, hc, h, hK], by linarith only [ha, hb, hc, h, hK], by linarith only [ha, hb, hc, h, hK]⟩

/-- (A1) for the flow itself in its mass coordinate, in the units of the mean free path. -/
theorem first_fields {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U) (hG : FlowUnit T m B K U G X)
    (χ₁ χ₄ : Vec3 → ℝ) :
    ∃ K₁ ≥ (1 : ℝ), ∃ C₁ ≥ K + 1, ∀ K' ≥ K₁, ∀ C₀ ≥ C₁, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Rs, IsFields K' C₀ T ε U (firstApprox G χ₁ χ₄ ε Rs) := by
  obtain ⟨C₁, hC₁, ⟨SL, hL⟩, ⟨SR, hR⟩⟩ := ff_far hU hG
  have hcu : ∀ y, C₁ ≤ |y| → ∃ c, ∀ s ∈ Icc 0 T, G.u s y = c := by
    intro y hy
    rcases le_abs.1 hy with h | h
    · exact ⟨SR.u, fun s hs => (ff_comp ((hR s hs).2 y h)).2.1⟩
    · exact ⟨SL.u, fun s hs => (ff_comp ((hL s hs).2 y (by linarith only [h]))).2.1⟩
  have hcθ : ∀ y, C₁ ≤ |y| → ∃ c, ∀ s ∈ Icc 0 T, G.θ s y = c := by
    intro y hy
    rcases le_abs.1 hy with h | h
    · exact ⟨SR.θ, fun s hs => (ff_comp ((hR s hs).2 y h)).2.2⟩
    · exact ⟨SL.θ, fun s hs => (ff_comp ((hL s hs).2 y (by linarith only [h]))).2.2⟩
  obtain ⟨Mu, hMu1, hMu⟩ := ff_bdd hG.T_pos hG.smooth_u hcu
  obtain ⟨Mθ, hMθ1, hMθ⟩ := ff_bdd hG.T_pos hG.smooth_θ hcθ
  have hK1 := hG.one_le_K
  have hB1 := hG.one_le_B
  have hmi : 0 < m⁻¹ := inv_pos.2 hG.m_pos
  refine ⟨K + B + m⁻¹ + Mu + Mθ, by linarith only [hK1, hB1, hmi, hMu1, hMθ1], C₁, hC₁, ?_⟩
  intro K' hK' C₀ hC₀ ε hεI Rs
  have hε : 0 < ε := (mem_Ioc.1 hεI).1
  have kK : K ≤ K' := by linarith only [hK', hK1, hB1, hmi, hMu1, hMθ1]
  have kB : B ≤ K' := by linarith only [hK', hK1, hB1, hmi, hMu1, hMθ1]
  have km : m⁻¹ ≤ K' := by linarith only [hK', hK1, hB1, hmi, hMu1, hMθ1]
  have ku : Mu ≤ K' := by linarith only [hK', hK1, hB1, hmi, hMu1, hMθ1]
  have kθ : Mθ ≤ K' := by linarith only [hK', hK1, hB1, hmi, hMu1, hMθ1]
  have km' : K'⁻¹ ≤ m := ff_inv hG.m_pos km
  have hKε : 0 ≤ K' * ε := mul_nonneg (by linarith only [kK, hK1]) hε.le
  -- the first derivatives in the units of the flow
  have dyτ : ∀ t ∈ Icc 0 T, ∀ y, |deriv (G.τ t) y| ≤ K' := fun t ht y => (ff_three (hG.slopes t ht y) kK).2.1
  have dyu : ∀ t ∈ Icc 0 T, ∀ y, |deriv (G.u t) y| ≤ K' := by
    intro t ht y
    rw [← ff_a]
    exact (ff_three (hG.slopes t ht y) kK).1
  have dyθ : ∀ t ∈ Icc 0 T, ∀ y, |deriv (G.θ t) y| ≤ K' := by
    intro t ht y
    rw [← ff_b]
    exact (ff_three (hG.slopes t ht y) kK).2.2
  have dtτ : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => G.τ s y) t| ≤ K' := by
    intro t ht y
    rw [hG.mass t ht y]
    exact (ff_three (hG.slopes t ht y) kK).1
  have dtu : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => G.u s y) t| ≤ K' := fun t ht y => le_trans (hMu t ht y) ku
  have dtθ : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun s => G.θ s y) t| ≤ K' := fun t ht y => le_trans (hMθ t ht y) kθ
  have hsec : ∀ t ∈ Icc 0 T, ∀ y, Ref.second G.τ t y ≤ K' ∧ Ref.second G.u t y ≤ K' ∧ Ref.second G.θ t y ≤ K' := by
    intro t ht y
    have h := hG.second t ht y
    have h1 := ff_second_nonneg (hG.smooth_τ t ht y)
    have h2 := ff_second_nonneg (hG.smooth_u t ht y)
    have h3 := ff_second_nonneg (hG.smooth_θ t ht y)
    exact ⟨by linarith only [h, h1, h2, h3, kK], by linarith only [h, h1, h2, h3, kK], by linarith only [h, h1, h2, h3, kK]⟩
  refine
    { smooth_τ := fun t ht y => ff_smooth (hG.smooth_τ _ (ff_time hε ht) _)
      smooth_u := fun t ht y => ff_smooth (hG.smooth_u _ (ff_time hε ht) _)
      smooth_θ := fun t ht y => ff_smooth (hG.smooth_θ _ (ff_time hε ht) _)
      mass := ?_
      box_τ := fun t ht y => ⟨le_trans km' (hG.box_τ _ (ff_time hε ht) _).1, le_trans (hG.box_τ _ (ff_time hε ht) _).2 kB⟩
      box_u := fun t ht y => le_trans (hG.box_u _ (ff_time hε ht) _) kB
      box_θ := fun t ht y => ⟨le_trans km' (hG.box_θ _ (ff_time hε ht) _).1, le_trans (hG.box_θ _ (ff_time hε ht) _).2 kB⟩
      near := ?_
      first_τ := ?_
      first_u := ?_
      first_θ := ?_
      second := ?_
      left := ?_
      right := ?_ }
  · intro t ht y
    have h1 := ff_dt G.τ ε t y
    have h2 := ff_dy G.u ε t y
    rw [hG.mass _ (ff_time hε ht) _, ff_a] at h1
    exact h1.trans h2.symm
  · intro t ht x
    obtain ⟨h1, h2, h3⟩ := ff_at hU hG χ₁ χ₄ hε Rs ht x
    rw [h1, h2, h3, sub_self, sub_self, sub_self, abs_zero]
    exact ⟨hKε, hKε, hKε⟩
  · intro t ht y
    have h1 := ff_sc hε.le (dtτ _ (ff_time hε ht) (ε * y))
    have h2 := ff_sc hε.le (dyτ _ (ff_time hε ht) (ε * y))
    rw [← ff_dt] at h1
    rw [← ff_dy] at h2
    exact ⟨h1, h2⟩
  · intro t ht y
    have h1 := ff_sc hε.le (dtu _ (ff_time hε ht) (ε * y))
    have h2 := ff_sc hε.le (dyu _ (ff_time hε ht) (ε * y))
    rw [← ff_dt] at h1
    rw [← ff_dy] at h2
    exact ⟨h1, h2⟩
  · intro t ht y
    have h1 := ff_sc hε.le (dtθ _ (ff_time hε ht) (ε * y))
    have h2 := ff_sc hε.le (dyθ _ (ff_time hε ht) (ε * y))
    rw [← ff_dt] at h1
    rw [← ff_dy] at h2
    exact ⟨h1, h2⟩
  · intro t ht y
    obtain ⟨h1, h2, h3⟩ := hsec _ (ff_time hε ht) (ε * y)
    exact ⟨ff_second_le (hG.smooth_τ _ (ff_time hε ht) _) h1, ff_second_le (hG.smooth_u _ (ff_time hε ht) _) h2,
      ff_second_le (hG.smooth_θ _ (ff_time hε ht) _) h3⟩
  · refine ⟨SL, fun t ht => ⟨fun x hx => (hL _ (ff_time hε ht)).1 _ (ff_le hε hC₀ hx), fun y hy => ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := ff_comp ((hL _ (ff_time hε ht)).2 _ (ff_le hε hC₀ hy))
    exact ff_state h1 h2 h3
  · refine ⟨SR, fun t ht => ⟨fun x hx => (hR _ (ff_time hε ht)).1 _ (ff_ge hε hC₀ hx), fun y hy => ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := ff_comp ((hR _ (ff_time hε ht)).2 _ (ff_ge hε hC₀ hy))
    exact ff_state h1 h2 h3

/-- The function of the order zero is the local Maxwellian of the flow: `flowMass` is the mass coordinate that belongs to its fields. -/
theorem first_map {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U) (hG : FlowUnit T m B K U G X)
    (χ₁ χ₄ : Vec3 → ℝ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (Rs : ℝ) :
    IsMassMap (firstApprox G χ₁ χ₄ ε Rs) (T / ε) (flowMass (scaleFlow ε U)) := by
  have h0 : 0 < ε := (mem_Ioc.1 hε).1
  have e : ∀ r : ℝ, ε⁻¹ * (r * ε) = r := by
    intro r
    rw [mul_comm r ε, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]
  refine ⟨ff_zero _, fun t ht x => ?_, fun t ht x => ?_⟩
  · rw [(ff_at hU hG χ₁ χ₄ h0 Rs ht x).1]
    have hf : flowMass (scaleFlow ε U) t = fun x => ε⁻¹ * flowMass U (ε * t) (ε * x) := funext fun x => ff_scale U h0 t x
    rw [hf]
    have d1 : HasDerivAt (fun z => flowMass U (ε * t) (ε * z)) ((U (ε * t) (ε * x)).ρ * ε) x :=
      HasDerivAt.comp x (h := fun z => ε * z) (ff_deriv hU (ff_time h0 ht) (ε * x)).1 (hasDerivAt_const_mul ε)
    have d2 := d1.const_mul ε⁻¹
    rw [e] at d2
    exact d2
  · obtain ⟨h1, h2, -⟩ := ff_at hU hG χ₁ χ₄ h0 Rs ht x
    rw [h1, h2]
    have hf : (fun s => flowMass (scaleFlow ε U) s x) = fun s => ε⁻¹ * flowMass U (ε * s) (ε * x) :=
      funext fun s => ff_scale U h0 s x
    rw [hf]
    have d1 : HasDerivWithinAt (fun s => flowMass U (ε * s) (ε * x))
        (-((U (ε * t) (ε * x)).ρ * (U (ε * t) (ε * x)).u) * ε) (Icc 0 (T / ε)) t :=
      HasDerivWithinAt.comp t (h := fun s => ε * s) (h₂ := fun s => flowMass U s (ε * x))
        (ff_deriv hU (ff_time h0 ht) (ε * x)).2.1 (hasDerivAt_const_mul ε).hasDerivWithinAt (fun s hs => ff_time h0 hs)
    have d2 := d1.const_mul ε⁻¹
    rw [e] at d2
    exact d2

end HilbertExpansion

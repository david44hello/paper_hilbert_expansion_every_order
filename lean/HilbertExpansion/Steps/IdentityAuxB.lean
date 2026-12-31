-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.IdentityAuxA

public import HilbertExpansion.Steps.PointForms

public import HilbertExpansion.Steps.DisplaceAux

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for Lemma 4.1, part B: the test function `𝗄 + ½|c|² - φ`, and the algebra at one point

`θ̄ h[f | F̂] = θ̄ f log f + f (𝗄 + ½|c|² - φ) + θ̄ F̂` with `𝗄 = θ̄ (-log ρ̄ + (3/2) log (2π θ̄) - 1)`, `φ = θ̄ ψ` and `c = v - u^A e₁`.
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- `𝗄 = θ̄ (-log ρ̄ + (3/2) log (2π θ̄) - 1)`. -/
noncomputable def idA (F : Approx) (t y : ℝ) : ℝ := F.θ t y * (-Real.log (F.ρ t y) + 3 / 2 * Real.log (2 * Real.pi * F.θ t y) - 1)

/-- `φ = θ̄ ψ`. -/
noncomputable def idφ (F : Approx) (t y : ℝ) (c : Vec3) : ℝ := F.θ t y * F.ψ t y c

/-- `𝗄 + ½|v - w e₁|² - φ(v - w e₁)`. -/
noncomputable def idK (F : Approx) (w t y' : ℝ) (v : Vec3) : ℝ := idA F t y' + w ^ 2 / 2 - w * v 0 + ‖v‖ ^ 2 / 2 - idφ F t y' (v - w • e1)

/-- `𝖺^A + c₁ 𝖻^A`. -/
noncomputable def idw (F : Approx) (Y : ℝ → ℝ → ℝ) (t x : ℝ) (v : Vec3) : ℝ :=
  F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)

/-- The derivative of `φ` along a free path for a fixed mass coordinate. -/
noncomputable def idP (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (v : Vec3) : ℝ :=
  deriv (fun s => F.θ s y' * F.ψ s y' (v - F.u t (Y t x) • e1)) t
    - idw F Y t x v * F.θ t y' * fderiv ℝ (F.ψ t y') (v - F.u t (Y t x) • e1) e1

/-- The derivative of the test function along a free path for a fixed mass coordinate. -/
noncomputable def idKt (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (v : Vec3) : ℝ :=
  deriv (fun s => idA F s y') t - (v 0 - F.u t (Y t x)) * idw F Y t x v - idP F Y t x y' v

/-- The derivative of the test function with respect to the mass coordinate. -/
noncomputable def idKy (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (v : Vec3) : ℝ :=
  deriv (idA F t) y' - deriv (fun y => F.θ t y * F.ψ t y (v - F.u t (Y t x) • e1)) y'

/-! ### The balance for a smooth test function -/

/-- `id_test_gen` for a function that is continuously differentiable in all variables near the strip. -/
theorem id_test_smooth {p T' x₀ : ℝ} (hp : 6 < p) (hT0 : 0 ≤ T') {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T') f f₀) {y : ℝ → ℝ → ℝ} (hy : IsMassCoord 0 x₀ (Icc 0 T') f y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T') {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    {k kt ky : ℝ → ℝ → ℝ → Vec3 → ℝ}
    (hkd : ∀ t ∈ Icc 0 T', ∀ x y' v, ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => k q.1.1 q.1.2.1 q.1.2.2 q.2) ((t, x, y'), v))
    (hkt : ∀ t ∈ Icc 0 T', ∀ x y' (v : Vec3), deriv (fun s => k s (x + (s - t) * v 0) y' v) t = kt t x y' v)
    (hky : ∀ t ∈ Icc 0 T', ∀ x y' v, deriv (fun y'' => k t x y'' v) y' = ky t x y' v)
    {Ck : ℝ} (hkb : ∀ t ∈ Icc 0 T', ∀ x y' v, |k t x y' v| ≤ Ck * ang v ^ 2 ∧ |kt t x y' v| ≤ Ck * ang v ^ 2 ∧
      |ky t x y' v| ≤ Ck * ang v ^ 2) :
    (∀ r ∈ Icc 0 T', Integrable (fun z : Phase => χ z.1 * (f r z * k r z.1 (y r z.1) z.2)) volume) ∧
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × Phase => χ q.2.1 * (f q.1 q.2 *
      (kt q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * ky q.1 q.2.1 (y q.1 q.2.1) q.2.2)))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    Integrable (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2))
      ((volume.restrict (Ioc s t)).prod volume) ∧
    (∫ z : Phase, χ z.1 * (f t z * k t z.1 (y t z.1) z.2)) - (∫ z : Phase, χ z.1 * (f s z * k s z.1 (y s z.1) z.2)) =
      (∫ q, χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2)
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      (∫ q, χ q.2.1 * (f q.1 q.2 *
        (kt q.1 q.2.1 (y q.1 q.2.1) q.2.2 + ecV f q.1 q.2 * ky q.1 q.2.1 (y q.1 q.2.1) q.2.2))
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase))) +
      ∫ q, q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2)
          ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)) := by
  obtain ⟨g, hgm, hg⟩ := id_fix (S := {q : (ℝ × ℝ × ℝ) × Vec3 | q.1.1 ∈ Icc 0 T'})
    (g := fun q => k q.1.1 q.1.2.1 q.1.2.2 q.2) fun q hq => hkd q.1.1 hq q.1.2.1 q.1.2.2 q.2
  obtain ⟨k', hk'⟩ : ∃ k' : ℝ → ℝ → ℝ → Vec3 → ℝ, k' = fun t x y' v => g ((t, x, y'), v) := ⟨_, rfl⟩
  have hnear : ∀ r ∈ Icc 0 T', ∀ x y' v, (fun q : (ℝ × ℝ × ℝ) × Vec3 => k' q.1.1 q.1.2.1 q.1.2.2 q.2) =ᶠ[𝓝 ((r, x, y'), v)]
      fun q => k q.1.1 q.1.2.1 q.1.2.2 q.2 := fun r hr x y' v => by rw [hk']; exact hg ((r, x, y'), v) hr
  have heq : ∀ r ∈ Icc 0 T', ∀ x y' v, k' r x y' v = k r x y' v := fun r hr x y' v => (hnear r hr x y' v).eq_of_nhds
  have hkm : Measurable fun q : (ℝ × ℝ) × Phase => k' q.1.1 q.2.1 q.1.2 q.2.2 := by
    rw [hk']
    exact hgm.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Phase => (((q.1.1, q.2.1, q.1.2), q.2.2) : (ℝ × ℝ × ℝ) × Vec3))
  have H := id_test_gen (k := k') (kt := kt) (ky := ky) (Ck := Ck) hp hT0 hf hy hs hst ht hχ hχs hkm
    (fun r hr x y' v => by
      have h1 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => k' q.1.1 q.1.2.1 q.1.2.2 q.2) ((r, x, y'), v) :=
        (hkd r hr x y' v).congr_of_eventuallyEq (hnear r hr x y' v)
      exact ContDiffAt.comp (g := fun q : (ℝ × ℝ × ℝ) × Vec3 => k' q.1.1 q.1.2.1 q.1.2.2 q.2)
        (f := fun q : ℝ × ℝ × ℝ => (q, v)) (r, x, y') h1 (by fun_prop))
    (fun r hr x y' v => by
      rw [← hkt r hr x y' v]
      have hc : ContinuousAt (fun s : ℝ => (((s, x + (s - r) * v 0, y'), v) : (ℝ × ℝ × ℝ) × Vec3)) r := by fun_prop
      have h1 : Tendsto (fun s : ℝ => (((s, x + (s - r) * v 0, y'), v) : (ℝ × ℝ × ℝ) × Vec3)) (𝓝 r) (𝓝 ((r, x, y'), v)) := by
        have h2 := hc.tendsto
        simpa only [sub_self, zero_mul, add_zero] using h2
      have h2 : (fun s => k' s (x + (s - r) * v 0) y' v) =ᶠ[𝓝 r] fun s => k s (x + (s - r) * v 0) y' v := h1.eventually (hnear r hr x y' v)
      exact h2.deriv_eq)
    (fun r hr x y' v => by
      rw [← hky r hr x y' v]
      have hc : ContinuousAt (fun s : ℝ => (((r, x, s), v) : (ℝ × ℝ × ℝ) × Vec3)) y' := by fun_prop
      have h2 : (fun s => k' r x s v) =ᶠ[𝓝 y'] fun s => k r x s v := hc.tendsto.eventually (hnear r hr x y' v)
      exact h2.deriv_eq)
    (fun r hr x y' v => by rw [heq r hr]; exact hkb r hr x y' v)
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hae : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), q.1 ∈ Icc 0 T' := by
    have h1 : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure Phase)), q.1 ∈ Ioc s t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with q hq using hsubI (Ioc_subset_Icc_self hq)
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have a2 : (fun q : ℝ × Phase => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k' q.1 q.2.1 (y q.1 q.2.1) q.2.2))
      =ᵐ[(volume.restrict (Ioc s t)).prod (volume : Measure Phase)]
      fun q => χ q.2.1 * (Q (fun w => f q.1 (q.2.1, w)) q.2.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2) := by
    filter_upwards [hae] with q hq; rw [heq q.1 hq]
  have a4 : (fun q : ℝ × Phase => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k' q.1 q.2.1 (y q.1 q.2.1) q.2.2))
      =ᵐ[(volume.restrict (Ioc s t)).prod (volume : Measure Phase)]
      fun q => q.2.2 0 * deriv χ q.2.1 * (f q.1 q.2 * k q.1 q.2.1 (y q.1 q.2.1) q.2.2) := by
    filter_upwards [hae] with q hq; rw [heq q.1 hq]
  refine ⟨fun r hr => ?_, h2.congr a2, h3, h4.congr a4, ?_⟩
  · have := h1 r hr
    simpa only [heq r hr] using this
  · rw [← integral_congr_ae a2, ← integral_congr_ae a4, ← h5]
    simp only [heq t ⟨hs.trans hst, ht⟩, heq s ⟨hs, hst.trans ht⟩]

section

variable {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}

/-! ### Smoothness -/

theorem id_ψ_smooth (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Vec3 => F.ψ q.1.1 q.1.2 q.2) ((t, y), c) := by
  have hR : 0 < F.Rs := by
    rw [hF.radius]; exact mul_pos hF.good.δ_pos (by unfold Consts.R; exact Real.rpow_pos_of_pos hF.ε_pos _)
  have h1 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Vec3 => Real.smoothTransition (2 - ‖q.2‖ / F.Rs)) ((t, y), c) := by
    by_cases hc : c = 0
    · subst hc
      have h2 : (fun q : (ℝ × ℝ) × Vec3 => Real.smoothTransition (2 - ‖q.2‖ / F.Rs)) =ᶠ[𝓝 ((t, y), (0 : Vec3))] fun _ => (1 : ℝ) := by
        have h3 : Tendsto (fun q : (ℝ × ℝ) × Vec3 => ‖q.2‖) (𝓝 ((t, y), (0 : Vec3))) (𝓝 0) := by
          have h4 : Continuous fun q : (ℝ × ℝ) × Vec3 => ‖q.2‖ := continuous_snd.norm
          have h5 := h4.tendsto ((t, y), (0 : Vec3))
          simpa using h5
        filter_upwards [h3.eventually (gt_mem_nhds hR)] with q hq
        refine Real.smoothTransition.one_of_one_le ?_
        have : ‖q.2‖ / F.Rs ≤ 1 := (div_le_one hR).2 (le_of_lt hq)
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq h2
    · have h2 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Vec3 => 2 - ‖q.2‖ / F.Rs) ((t, y), c) :=
        contDiffAt_const.sub ((ContDiffAt.norm ℝ contDiffAt_snd hc).div_const _)
      exact ContDiffAt.comp (g := Real.smoothTransition) ((t, y), c) (Real.smoothTransition.contDiff (n := 1)).contDiffAt h2
  exact h1.mul (hF.smooth_ψ t ht y c)

theorem idφ_smooth (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Vec3 => idφ F q.1.1 q.1.2 q.2) ((t, y), c) := by
  have h1 : ContDiffAt ℝ 1 (Function.uncurry F.θ) (t, y) := (hF.smooth_θ t ht y).of_le (by norm_num)
  exact (ContDiffAt.comp (g := Function.uncurry F.θ) (f := fun q : (ℝ × ℝ) × Vec3 => q.1) ((t, y), c) h1 contDiffAt_fst).mul
    (id_ψ_smooth hF ht y c)

theorem idA_smooth (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (idA F)) (t, y) := by
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr (by linarith [hF.good.one_le_K])
  have h0 : F.ρ t y ≠ 0 := (hKi.trans_le (approx_ρ_box hF ht y).1).ne'
  have h0' : 0 < F.θ t y := hKi.trans_le (hF.box_θ t ht y).1
  have h1 : ContDiffAt ℝ 1 (Function.uncurry F.ρ) (t, y) := (id_fields hF ht y).1.of_le (by norm_num)
  have h2 : ContDiffAt ℝ 1 (Function.uncurry F.θ) (t, y) := (hF.smooth_θ t ht y).of_le (by norm_num)
  have h3 : 2 * Real.pi * F.θ t y ≠ 0 := by positivity
  exact h2.mul (((h1.log h0).neg.add (contDiffAt_const.mul ((contDiffAt_const.mul h2).log h3))).sub contDiffAt_const)

/-- The test function is continuously differentiable in all variables near the strip. -/
theorem idK_smooth (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) (v : Vec3) :
    ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => idK F (uA F Y (T / ε) q.1.1 q.1.2.1) q.1.1 q.1.2.2 q.2) ((t, x, y'), v) := by
  have h1 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => idA F q.1.1 q.1.2.2) ((t, x, y'), v) :=
    ContDiffAt.comp (g := Function.uncurry (idA F)) (f := fun q : (ℝ × ℝ × ℝ) × Vec3 => (q.1.1, q.1.2.2)) ((t, x, y'), v)
      (idA_smooth hF ht y') (by fun_prop)
  have h2 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => uA F Y (T / ε) q.1.1 q.1.2.1) ((t, x, y'), v) :=
    ContDiffAt.comp (g := Function.uncurry (uA F Y (T / ε))) (f := fun q : (ℝ × ℝ × ℝ) × Vec3 => (q.1.1, q.1.2.1)) ((t, x, y'), v)
      (uA_smooth hF hY ht x) (by fun_prop)
  have h3 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => q.2 0) ((t, x, y'), v) :=
    ContDiffAt.comp (g := fun w : Vec3 => w 0) (f := fun q : (ℝ × ℝ × ℝ) × Vec3 => q.2) ((t, x, y'), v)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt contDiffAt_snd
  have h4 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => ‖q.2‖ ^ 2) ((t, x, y'), v) := contDiffAt_snd.norm_sq ℝ
  have h5 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => idφ F q.1.1 q.1.2.2 (q.2 - uA F Y (T / ε) q.1.1 q.1.2.1 • e1)) ((t, x, y'), v) :=
    ContDiffAt.comp (g := fun q : (ℝ × ℝ) × Vec3 => idφ F q.1.1 q.1.2 q.2)
      (f := fun q : (ℝ × ℝ × ℝ) × Vec3 => ((q.1.1, q.1.2.2), q.2 - uA F Y (T / ε) q.1.1 q.1.2.1 • e1)) ((t, x, y'), v)
      (idφ_smooth hF ht y' _) ((by fun_prop : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ × ℝ) × Vec3 => (q.1.1, q.1.2.2)) ((t, x, y'), v)).prodMk
        (contDiffAt_snd.sub (h2.smul contDiffAt_const)))
  exact (((h1.add ((h2.pow 2).div_const 2)).sub (h2.mul h3)).add (h4.div_const 2)).sub h5

/-! ### The derivatives -/

/-- `u^A` along a free path. -/
theorem uA_path (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x : ℝ) (v : Vec3) :
    HasDerivAt (fun s => uA F Y (T / ε) s (x + (s - t) * v 0)) (idw F Y t x v) t := by
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt (Function.uncurry (uA F Y (T / ε))) L (t, x) :=
    ⟨_, ((uA_smooth hF hY ht x).differentiableAt one_ne_zero).hasFDerivAt⟩
  obtain ⟨d1, d2⟩ := uA_deriv hF hY ht x
  have e1' : deriv (fun s => uA F Y (T / ε) s x) t = L (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, x) : ℝ × ℝ)) t hL ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).deriv
  have e2' : deriv (uA F Y (T / ε) t) x = L (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((t, x) : ℝ × ℝ)) x hL ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
  have h2 : HasDerivAt (fun s : ℝ => x + (s - t) * v 0) (v 0) t := by
    have h3 := (((hasDerivAt_id' t).sub_const t).mul_const (v 0)).const_add x
    simpa using h3
  have h4 := HasFDerivAt.comp_hasDerivAt_of_eq t hL ((hasDerivAt_id' t).prodMk h2) (by simp)
  refine h4.congr_deriv ?_
  rw [flowAux_clm _ (1, v 0), ← e1', ← e2', d1, d2]; unfold idw; ring

theorem idK_t (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) (v : Vec3) :
    deriv (fun s => idK F (uA F Y (T / ε) s (x + (s - t) * v 0)) s y' v) t = idKt F Y t x y' v := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s => uA F Y (T / ε) s (x + (s - t) * v 0) := ⟨_, rfl⟩
  have hd := uA_path hF hY ht x v
  rw [← hw] at hd
  have hw0 : w t = F.u t (Y t x) := by rw [hw]; simp only [sub_self, zero_mul, add_zero]; exact uA_eq ht x
  obtain ⟨c, hc⟩ : ∃ c, c = v - F.u t (Y t x) • e1 := ⟨_, rfl⟩
  have hA : HasDerivAt (fun s => idA F s y') (deriv (fun s => idA F s y') t) t :=
    (mix_sections ((idA_smooth hF ht y').differentiableAt one_ne_zero)).1.hasDerivAt
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt (fun q : (ℝ × ℝ) × Vec3 => idφ F q.1.1 q.1.2 q.2) L ((t, y'), c) :=
    ⟨_, ((idφ_smooth hF ht y' c).differentiableAt one_ne_zero).hasFDerivAt⟩
  have hφ : HasDerivAt (fun s => idφ F s y' (v - w s • e1)) (L ((1, 0), -(idw F Y t x v • e1))) t :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => (((s, y'), v - w s • e1) : (ℝ × ℝ) × Vec3)) t hL
      (((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)).prodMk ((hd.smul_const e1).const_sub v)) (by simp only [hw0, hc])
  have q1 : deriv (fun s => F.θ s y' * F.ψ s y' c) t = L ((1, 0), 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (((s, y'), c) : (ℝ × ℝ) × Vec3)) t hL
      (((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _))).deriv
  have q2 : F.θ t y' * fderiv ℝ (F.ψ t y') c e1 = L ((0, 0), e1) := by
    have h1 : DifferentiableAt ℝ (F.ψ t y') c :=
      DifferentiableAt.comp (g := fun q : (ℝ × ℝ) × Vec3 => F.ψ q.1.1 q.1.2 q.2) (f := fun c : Vec3 => ((t, y'), c)) c
        ((id_ψ_smooth hF ht y' c).differentiableAt one_ne_zero) (by fun_prop)
    have h2 := h1.hasFDerivAt.const_mul (F.θ t y')
    have h3 : HasFDerivAt (fun c' : Vec3 => F.θ t y' * F.ψ t y' c') (L.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Vec3)) c :=
      HasFDerivAt.comp (g := fun q : (ℝ × ℝ) × Vec3 => idφ F q.1.1 q.1.2 q.2) c hL (hasFDerivAt_prodMk_right (𝕜 := ℝ) (t, y') c)
    have h4 := congrArg (fun M : Vec3 →L[ℝ] ℝ => M e1) (h2.unique h3)
    rw [show L ((0, 0), e1) = L (0, e1) from rfl]
    simpa using h4
  have q3 : L ((1, 0), -(idw F Y t x v • e1)) = L ((1, 0), 0) - idw F Y t x v * L ((0, 0), e1) := by
    have h1 : (((1, 0), -(idw F Y t x v • e1)) : (ℝ × ℝ) × Vec3) = ((1, 0), 0) - idw F Y t x v • ((0, 0), e1) := by
      ext <;> simp
    rw [h1, map_sub, map_smul, smul_eq_mul]
  have hall := (((hA.add ((hd.pow 2).div_const 2)).sub (hd.mul_const (v 0))).add_const (‖v‖ ^ 2 / 2)).sub hφ
  have h9 : HasDerivAt (fun s => idK F (w s) s y' v) _ t := hall
  have h10 : (fun s => idK F (uA F Y (T / ε) s (x + (s - t) * v 0)) s y' v) = fun s => idK F (w s) s y' v := by rw [hw]
  rw [h10, h9.deriv, q3, ← q1, ← q2, hw0]
  unfold idKt idP
  rw [← hc]; push_cast; ring

theorem idK_y (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) (v : Vec3) :
    deriv (fun y'' => idK F (uA F Y (T / ε) t x) t y'' v) y' = idKy F Y t x y' v := by
  rw [uA_eq ht]
  have hA : HasDerivAt (idA F t) (deriv (idA F t) y') y' :=
    (mix_sections ((idA_smooth hF ht y').differentiableAt one_ne_zero)).2.hasDerivAt
  have hφ : DifferentiableAt ℝ (fun y => F.θ t y * F.ψ t y (v - F.u t (Y t x) • e1)) y' :=
    DifferentiableAt.comp (g := fun q : (ℝ × ℝ) × Vec3 => idφ F q.1.1 q.1.2 q.2)
      (f := fun y : ℝ => ((t, y), v - F.u t (Y t x) • e1)) y' ((idφ_smooth hF ht y' _).differentiableAt one_ne_zero) (by fun_prop)
  exact ((((hA.add_const (F.u t (Y t x) ^ 2 / 2)).sub_const (F.u t (Y t x) * v 0)).add_const (‖v‖ ^ 2 / 2)).sub hφ.hasDerivAt).deriv

/-! ### Bounds -/

private lemma id_A_bound {K : ℝ} (hK : 1 ≤ K) : ∃ B ≥ (1 : ℝ), ∀ (τ θ : ℝ → ℝ) (s : ℝ), DifferentiableAt ℝ τ s → DifferentiableAt ℝ θ s →
    K⁻¹ ≤ τ s → τ s ≤ K → K⁻¹ ≤ θ s → θ s ≤ K → |deriv τ s| ≤ K → |deriv θ s| ≤ K →
      |θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)| ≤ B ∧
      |deriv (fun s => θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)) s| ≤ B := by
  have hK0 : 0 < K := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog : ∀ a, K⁻¹ ≤ a → a ≤ K → |Real.log a| ≤ Real.log K := fun a h1 h2 => by
    have ha : 0 < a := (inv_pos.mpr hK0).trans_le h1
    refine abs_le.2 ⟨?_, Real.log_le_log ha h2⟩
    rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hK0) h1
  obtain ⟨G, hG⟩ : ∃ G, G = Real.log K + 3 / 2 * (|Real.log (2 * Real.pi)| + Real.log K) + 1 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨1 + K * G + (K * G + K * K * K + 3 / 2 * K), by nlinarith [mul_nonneg hK0.le hG0, mul_pos (mul_pos hK0 hK0) hK0], ?_⟩
  intro τ θ s dτ dθ h1 h2 h3 h4 h5 h6
  have hτ0 : 0 < τ s := (inv_pos.mpr hK0).trans_le h1
  have hθ0 : 0 < θ s := (inv_pos.mpr hK0).trans_le h3
  have hpi : 0 < 2 * Real.pi := by positivity
  have hin : |-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1| ≤ G := by
    rw [Real.log_inv, neg_neg, Real.log_mul hpi.ne' hθ0.ne', hG]
    calc _ ≤ |Real.log (τ s) + 3 / 2 * (Real.log (2 * Real.pi) + Real.log (θ s))| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ |Real.log (τ s)| + |3 / 2 * (Real.log (2 * Real.pi) + Real.log (θ s))| + 1 := by rw [abs_one]; gcongr; exact abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
          have := abs_add_le (Real.log (2 * Real.pi)) (Real.log (θ s))
          linarith [hlog _ h1 h2, hlog _ h3 h4]
  have a1 : 0 ≤ K * G := mul_nonneg hK0.le hG0
  have a2 : 0 ≤ K * K * K := by positivity
  constructor
  · rw [abs_mul, abs_of_pos hθ0]
    have := mul_le_mul h4 hin (abs_nonneg _) hK0.le
    linarith
  · have d1 : HasDerivAt (fun s => θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1))
        (deriv θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1) + (θ s * (τ s)⁻¹ * deriv τ s + 3 / 2 * deriv θ s)) s := by
      have e1' := (dτ.hasDerivAt.inv hτ0.ne').log (inv_pos.mpr hτ0).ne'
      have e2' := ((dθ.hasDerivAt.const_mul (2 * Real.pi)).log (by positivity : 2 * Real.pi * θ s ≠ 0)).const_mul (3 / 2)
      refine (dθ.hasDerivAt.mul ((e1'.neg.add e2').sub_const 1)).congr_deriv ?_
      simp only [Pi.inv_apply, Pi.neg_apply, Pi.add_apply]
      field_simp
      try ring
    rw [d1.deriv]
    have b1 : |θ s * (τ s)⁻¹ * deriv τ s| ≤ K * K * K := by
      rw [abs_mul, abs_mul, abs_of_pos hθ0, abs_of_pos (inv_pos.mpr hτ0)]
      have : (τ s)⁻¹ ≤ K := (inv_anti₀ (inv_pos.mpr hK0) h1).trans (le_of_eq (inv_inv _))
      gcongr
    have b2 : |deriv θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)| ≤ K * G := by
      rw [abs_mul]; exact mul_le_mul h6 hin (abs_nonneg _) hK0.le
    have b3 : |3 / 2 * deriv θ s| ≤ 3 / 2 * K := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
    have b4 := abs_add_le (deriv θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1))
      (θ s * (τ s)⁻¹ * deriv τ s + 3 / 2 * deriv θ s)
    have b5 := abs_add_le (θ s * (τ s)⁻¹ * deriv τ s) (3 / 2 * deriv θ s)
    linarith

/-- All coefficients of the test function are bounded on the strip. -/
theorem id_bounds (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) : ∃ B ≥ (1 : ℝ), ∀ t ∈ Icc 0 (T / ε), ∀ y' : ℝ,
    (|idA F t y'| ≤ B ∧ |deriv (fun s => idA F s y') t| ≤ B ∧ |deriv (idA F t) y'| ≤ B) ∧
      (|F.u t y'| ≤ B ∧ |F.acc t y'| ≤ B ∧ |F.ux t y'| ≤ B) ∧
      (∀ c, |idφ F t y' c| ≤ B ∧ |deriv (fun y => F.θ t y * F.ψ t y c) y'| ≤ B) ∧
      ∀ (Y : ℝ → ℝ → ℝ) (x : ℝ) (v : Vec3), |idP F Y t x y' v| ≤ B * ang v := by
  have hK1 := hF.good.one_le_K
  have hK : 0 < k.K := by linarith
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr hK
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hKε : k.K * ε ≤ k.K := mul_le_of_le_one_right hK.le hε1
  obtain ⟨B₀, hB₀, hA⟩ := id_A_bound hK1
  obtain ⟨C, hC, hφ⟩ := phiRate_le k.K k.c k.C₀ k.q k.K₀ hF.good.δ_pos
  obtain ⟨P, hP⟩ : ∃ P, P = (ε ^ (-k.b)) ^ k.q := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = k.K * 3 ^ k.q := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  refine ⟨B₀ + k.K + k.K * k.K + k.K * S + S * k.K + (C * P * 2 + C * P), by
    have : 0 ≤ k.K * k.K := by positivity
    have : 0 ≤ k.K * S := by positivity
    have : 0 ≤ S * k.K := by positivity
    have : 0 ≤ C * P := by positivity
    linarith, ?_⟩
  have a1 : 0 ≤ k.K * k.K := by positivity
  have a2 : 0 ≤ k.K * S := by positivity
  have a3 : 0 ≤ S * k.K := by positivity
  have a4 : 0 ≤ C * P := by positivity
  intro t ht y'
  have sτ := mix_sections ((hF.smooth_τ t ht y').differentiableAt two_ne_zero)
  have sθ := mix_sections ((hF.smooth_θ t ht y').differentiableAt two_ne_zero)
  obtain ⟨t1, t2⟩ := hF.first_τ t ht y'
  obtain ⟨t3, t4⟩ := hF.first_θ t ht y'
  obtain ⟨u1, u2⟩ := hF.first_u t ht y'
  obtain ⟨b1, b2⟩ := hF.box_τ t ht y'
  obtain ⟨b3, b4⟩ := hF.box_θ t ht y'
  have hA1 := hA (fun s => F.τ s y') (fun s => F.θ s y') t sτ.1 sθ.1 b1 b2 b3 b4 (t1.trans hKε) (t3.trans hKε)
  have hA2 := hA (F.τ t) (F.θ t) y' sτ.2 sθ.2 b1 b2 b3 b4 (t2.trans hKε) (t4.trans hKε)
  have hψ : ∀ z c, |F.ψ t z c| ≤ S := fun z c => by rw [hS]; exact (approx_ψ hF hbq ht z z c).1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun c => ⟨?_, ?_⟩, fun Y x v => ?_⟩
  · have : |idA F t y'| ≤ B₀ := hA1.1
    linarith
  · have : |deriv (fun s => idA F s y') t| ≤ B₀ := hA1.2
    linarith
  · have : |deriv (idA F t) y'| ≤ B₀ := hA2.2
    linarith
  · have := hF.box_u t ht y'
    linarith
  · have : |F.acc t y'| ≤ k.K := u1.trans hKε
    linarith
  · have : |F.ux t y'| ≤ k.K * k.K := by
      unfold Approx.ux
      obtain ⟨r1, r2⟩ := approx_ρ_box hF ht y'
      rw [abs_mul, abs_of_pos (hKi.trans_le r1)]
      exact mul_le_mul r2 (u2.trans hKε) (abs_nonneg _) hK.le
    linarith
  · have : |idφ F t y' c| ≤ k.K * S := by
      unfold idφ; rw [abs_mul, abs_of_pos (hKi.trans_le b3)]; exact mul_le_mul b4 (hψ y' c) (abs_nonneg _) hK.le
    linarith
  · have hL : LipschitzWith (Real.toNNReal (k.K * S + S * k.K)) (fun y => F.θ t y * F.ψ t y c) := by
      refine LipschitzWith.of_dist_le_mul fun z z' => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have h1 := (approx_lip hF ht z z').2
      have h2 := (approx_ψ hF hbq ht z z' c).2
      rw [← hS] at h2
      obtain ⟨c1, c2⟩ := hF.box_θ t ht z
      have hz := abs_nonneg (z - z')
      have h3 : ε * |z - z'| ≤ |z - z'| := mul_le_of_le_one_left hz hε1
      calc |F.θ t z * F.ψ t z c - F.θ t z' * F.ψ t z' c| =
            |F.θ t z * (F.ψ t z c - F.ψ t z' c) + (F.θ t z - F.θ t z') * F.ψ t z' c| := by congr 1; ring
        _ ≤ |F.θ t z| * |F.ψ t z c - F.ψ t z' c| + |F.θ t z - F.θ t z'| * |F.ψ t z' c| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ k.K * (S * |z - z'|) + k.K * |z - z'| * S := by
            rw [abs_of_pos (hKi.trans_le c1)]
            refine add_le_add (mul_le_mul c2 (h2.trans (mul_le_mul_of_nonneg_left h3 hS0)) (abs_nonneg _) hK.le) ?_
            exact mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right hKε hz)) (hψ z' c) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h1 := norm_deriv_le_of_lipschitz (x₀ := y') hL
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at h1
    linarith
  · have h1 := hφ k.b T ε U F r Y hF t ht x y' (fun _ => 0) v
    have d0 : dens (fun _ : Vec3 => (0 : ℝ)) = 0 := by simp [dens]
    have m0 : massFlux (fun _ : Vec3 => (0 : ℝ)) = 0 := by simp [massFlux]
    have h2 : F.phiRate Y t x y' (fun _ => 0) v = idP F Y t x y' v := by
      unfold Approx.phiRate idP idw; rw [d0, m0]; ring
    rw [h2, d0, m0, mul_zero, sub_zero, abs_zero, add_zero, ← hP] at h1
    have ha := one_le_ang v
    have hexp : Real.exp (-(k.c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hF.good.c_pos.le ht.1])
    have h3 : C * ε * P * (ε + Real.exp (-(k.c * t))) ≤ C * P * 2 := by
      calc _ ≤ C * 1 * P * (1 + 1) := by gcongr
        _ = _ := by ring
    have h4 : C * ε ^ 2 * P * ang v ≤ C * P * ang v := by
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
      calc _ ≤ C * 1 * P * ang v := by gcongr
        _ = _ := by ring
    have h5 : C * P * 2 ≤ C * P * 2 * ang v := le_mul_of_one_le_right (by positivity) ha
    have h6 : 0 ≤ (B₀ + k.K + k.K * k.K + k.K * S + S * k.K) * ang v := mul_nonneg (by linarith) (ang_pos v).le
    calc _ ≤ C * P * 2 * ang v + C * P * ang v := by linarith
      _ ≤ _ := by nlinarith

private lemma id_alg_K {A w x n φ B V : ℝ} (hB : 1 ≤ B) (hV : 1 ≤ V) (hA : |A| ≤ B) (hw : |w| ≤ B) (hx : |x| ≤ V) (hn0 : 0 ≤ n) (hn : n ≤ V ^ 2)
    (hφ : |φ| ≤ B) : |A + w ^ 2 / 2 - w * x + n / 2 - φ| ≤ (4 * B ^ 2 + 1) * V ^ 2 := by
  have hV2 : V ≤ V ^ 2 := by nlinarith
  have h1V : 1 ≤ V ^ 2 := by nlinarith
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have h1 : |w ^ 2 / 2| ≤ B ^ 2 := by
    rw [abs_of_nonneg (by positivity), ← sq_abs]; nlinarith [abs_nonneg w]
  have h2 : |w * x| ≤ B ^ 2 * V ^ 2 := by
    rw [abs_mul]; exact mul_le_mul (hw.trans hB2) (hx.trans hV2) (abs_nonneg _) (by positivity)
  have h3 : B ^ 2 ≤ B ^ 2 * V ^ 2 := le_mul_of_one_le_right (by positivity) h1V
  rw [abs_le] at *
  constructor <;> nlinarith

private lemma id_alg_Kt {A x w a b P B V : ℝ} (hB : 1 ≤ B) (hV : 1 ≤ V) (hA : |A| ≤ B) (hx : |x| ≤ V) (hw : |w| ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hP : |P| ≤ B * V) : |A - (x - w) * (a + (x - w) * b) - P| ≤ (2 * B + 2 * B * (3 * B ^ 2)) * V ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hV2 : V ≤ V ^ 2 := by nlinarith
  have h1V : 1 ≤ V ^ 2 := by nlinarith
  have h1 : |x - w| ≤ 2 * B * V := by
    refine (abs_sub _ _).trans ?_
    have : V ≤ B * V := le_mul_of_one_le_left hV0 hB
    have : B ≤ B * V := le_mul_of_one_le_right hB0 hV
    linarith
  have h2 : |a + (x - w) * b| ≤ 3 * B ^ 2 * V := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h3 : |x - w| * |b| ≤ 2 * B * V * B := mul_le_mul h1 hb (abs_nonneg _) (by positivity)
    have h4 : B ≤ B ^ 2 * V := by nlinarith [mul_nonneg hB0 hV0]
    nlinarith
  have h3 : |(x - w) * (a + (x - w) * b)| ≤ 2 * B * V * (3 * B ^ 2 * V) := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 : |P| ≤ B * V ^ 2 := hP.trans (mul_le_mul_of_nonneg_left hV2 hB0)
  have h5 : |A| ≤ B * V ^ 2 := hA.trans (le_mul_of_one_le_right hB0 h1V)
  calc _ ≤ |A - (x - w) * (a + (x - w) * b)| + |P| := abs_sub _ _
    _ ≤ |A| + |(x - w) * (a + (x - w) * b)| + |P| := by gcongr; exact abs_sub _ _
    _ ≤ B * V ^ 2 + 2 * B * V * (3 * B ^ 2 * V) + B * V ^ 2 := by linarith
    _ = _ := by ring

/-- The bounds for the test function and its derivatives. -/
theorem idK_bounds (hF : IsApprox k T ε U F r) (hbq : k.b * k.q ≤ 1 / 2) : ∃ C : ℝ, ∀ t ∈ Icc 0 (T / ε), ∀ x y' v,
    |idK F (uA F Y (T / ε) t x) t y' v| ≤ C * ang v ^ 2 ∧ |idKt F Y t x y' v| ≤ C * ang v ^ 2 ∧ |idKy F Y t x y' v| ≤ C * ang v ^ 2 := by
  obtain ⟨B, hB, h⟩ := id_bounds hF hbq
  have hB0 : 0 < B := by linarith
  refine ⟨(4 * B ^ 2 + 1) + (2 * B + 2 * B * (3 * B ^ 2)), fun t ht x y' v => ?_⟩
  rw [uA_eq ht]
  obtain ⟨⟨a1, a2, a3⟩, -, a4, a5⟩ := h t ht y'
  obtain ⟨-, ⟨b1, b2, b3⟩, -, -⟩ := h t ht (Y t x)
  have hV := one_le_ang v
  have h1V : 1 ≤ ang v ^ 2 := one_le_ang_sq v
  have hn : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [ang_sq]; linarith
  have c1 : 0 ≤ (4 * B ^ 2 + 1) * ang v ^ 2 := by positivity
  have c2 : 0 ≤ (2 * B + 2 * B * (3 * B ^ 2)) * ang v ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have := id_alg_K hB hV a1 b1 (ec_coord_le v 0) (sq_nonneg ‖v‖) hn (a4 (v - F.u t (Y t x) • e1)).1
    unfold idK; linarith
  · have := id_alg_Kt hB hV a2 (ec_coord_le v 0) b1 b2 b3 (a5 Y x v)
    unfold idKt
    change |_ - (v 0 - F.u t (Y t x)) * (F.acc t (Y t x) + (v 0 - F.u t (Y t x)) * F.ux t (Y t x)) - _| ≤ _
    linarith
  · have h1 : |idKy F Y t x y' v| ≤ B + B := (abs_sub _ _).trans (add_le_add a3 (a4 _).2)
    have h2 : 2 * B ≤ (2 * B + 2 * B * (3 * B ^ 2)) * ang v ^ 2 := by
      have : 0 ≤ 2 * B * (3 * B ^ 2) := by positivity
      calc 2 * B ≤ (2 * B + 2 * B * (3 * B ^ 2)) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h1V (by linarith)
    linarith

end

end HilbertExpansion

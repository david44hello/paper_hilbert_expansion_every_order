-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointForms

public import GasFollowsEuler.Steps.TwoFluxBound

import Mathlib.Tactic

import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-!
# The pointwise bound outside of the set `S` and for much dissipation (Proposition 4.2)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Facts that are read off from `HilbertExpansion/Defs.lean` -/

/-- DEFS (A1): the box for `ū` and `θ̄`. -/
private lemma df_box {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) : |F.u t y| ≤ k.K ∧ k.K⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ k.K := by
  first
    | exact ⟨hF.box_u t ht y, hF.box_θ t ht y⟩
    | exact ⟨abs_le.mpr (hF.box_u t ht y), hF.box_θ t ht y⟩

/-- DEFS (A1): the bounds for the first derivatives. -/
private lemma df_deriv {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    (|deriv (fun s => F.τ s y) t| ≤ k.K * ε ∧ |deriv (fun s => F.u s y) t| ≤ k.K * ε ∧
      |deriv (fun s => F.θ s y) t| ≤ k.K * ε) ∧
    (|deriv (F.τ t) y| ≤ k.K * ε ∧ |deriv (F.u t) y| ≤ k.K * ε ∧ |deriv (F.θ t) y| ≤ k.K * ε) := by
  obtain ⟨a1, a2⟩ := hF.first_τ t ht y
  obtain ⟨b1, b2⟩ := hF.first_u t ht y
  obtain ⟨c1, c2⟩ := hF.first_θ t ht y
  exact ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩

/-- DEFS (A1): the fields are constant far away on the right side. -/
private lemma df_right {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r) :
    ∃ a b d : ℝ, ∀ y, k.C₀ / ε < y → ∀ t ∈ Icc 0 (T / ε), F.τ t y = a ∧ F.u t y = b ∧ F.θ t y = d := by
  obtain ⟨S, hS⟩ := hF.right
  refine ⟨S.ρ⁻¹, S.u, S.θ, fun y hy t ht => ?_⟩
  have h : F.state t y = S := (hS t ht).2 y hy.le
  have h1 : (F.τ t y)⁻¹ = S.ρ := congrArg (fun s : State => s.ρ) h
  have h2 : F.u t y = S.u := congrArg (fun s : State => s.u) h
  have h3 : F.θ t y = S.θ := congrArg (fun s : State => s.θ) h
  exact ⟨by rw [← h1, inv_inv], h2, h3⟩

/-- DEFS (A1): the fields are constant far away on the left side. -/
private lemma df_left {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r) :
    ∃ a b d : ℝ, ∀ y, y < -(k.C₀ / ε) → ∀ t ∈ Icc 0 (T / ε), F.τ t y = a ∧ F.u t y = b ∧ F.θ t y = d := by
  obtain ⟨S, hS⟩ := hF.left
  refine ⟨S.ρ⁻¹, S.u, S.θ, fun y hy t ht => ?_⟩
  have h : F.state t y = S := (hS t ht).2 y hy.le
  have h1 : (F.τ t y)⁻¹ = S.ρ := congrArg (fun s : State => s.ρ) h
  have h2 : F.u t y = S.u := congrArg (fun s : State => s.u) h
  have h3 : F.θ t y = S.θ := congrArg (fun s : State => s.θ) h
  exact ⟨by rw [← h1, inv_inv], h2, h3⟩

/-- DEFS (A2): `ψ⁰ = 0` far away. -/
private lemma df_psi {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (hF : IsApprox k T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {y : ℝ} (hy : k.C₀ / ε < |y|) (w : Vec3) : F.ψ₀ t y w = 0 := by
  first
    | exact hF.ψ_far t ht y hy.le w
    | exact hF.ψ_far t ht y w hy.le
    | exact hF.ψ_far t ht y hy w
    | exact hF.ψ_far t ht y w hy

/-- DEFS: the mass coordinate grows at least like `x / K`, and `|Y t 0| ≤ K² T/ε`. -/
private lemma df_map {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hF : IsApprox k T ε U F r) (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) :
    |Y t 0| ≤ k.K ^ 2 * (T / ε) ∧ ∀ x x' : ℝ, x ≤ x' → k.K⁻¹ * (x' - x) ≤ Y t x' - Y t x := by
  have hK : 1 ≤ k.K := hF.good.one_le_K
  have hK0 : 0 < k.K := by linarith
  have hρ : ∀ s ∈ Icc 0 (T / ε), ∀ y, k.K⁻¹ ≤ F.ρ s y ∧ |F.ρ s y| ≤ k.K := fun s hs y => by
    obtain ⟨h1, h2⟩ := hF.box_τ s hs y
    have hi : 0 < k.K⁻¹ := inv_pos.mpr hK0
    have ht0 : 0 < F.τ s y := hi.trans_le h1
    have a1 : k.K⁻¹ ≤ (F.τ s y)⁻¹ := inv_anti₀ ht0 h2
    have a2 : (F.τ s y)⁻¹ ≤ k.K⁻¹⁻¹ := inv_anti₀ hi h1
    rw [inv_inv] at a2
    have a3 : |(F.τ s y)⁻¹| ≤ k.K := by
      rw [abs_of_pos (inv_pos.mpr ht0)]
      exact a2
    exact ⟨a1, a3⟩
  refine ⟨?_, fun x x' hx => ?_⟩
  · have h0 : (0 : ℝ) ∈ Icc 0 (T / ε) := ⟨le_refl _, ht.1.trans ht.2⟩
    have hb : ∀ s ∈ Icc 0 (T / ε), ‖-(F.ρ s (Y s 0) * F.u s (Y s 0))‖ ≤ k.K ^ 2 := fun s hs => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hρ s hs _).2 (hF.box_u s hs _) (abs_nonneg _) hK0.le
    have h : ‖Y t 0 - Y 0 0‖ ≤ k.K ^ 2 * ‖t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Y s 0)
        (f' := fun s => -(F.ρ s (Y s 0) * F.u s (Y s 0))) (fun s hs => hY.time s hs 0) hb
        (convex_Icc 0 (T / ε)) h0 ht
    rw [hY.zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
  · have hd : Differentiable ℝ (Y t) := fun z => (hY.space t ht z).differentiableAt
    have hl : ∀ z, k.K⁻¹ ≤ deriv (Y t) z := fun z => by
      rw [(hY.space t ht z).deriv]
      exact (hρ t ht _).1
    exact mul_sub_le_image_sub_of_le_deriv hd hl hx

/-- DEFS: outside of `S` both points are far away on the same side. -/
private lemma df_near {C ε x y' : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (h : ¬ MixNear C ε x y') :
    (C / ε ≤ x ∧ C / ε ≤ y') ∨ (x ≤ -(C / ε) ∧ y' ≤ -(C / ε)) := by
  have hX : 0 ≤ C / ε := div_nonneg hC hε.le
  have key : ((C / ε < x ∧ C / ε < y') ∨ (x < -(C / ε) ∧ y' < -(C / ε))) →
      (C / ε ≤ x ∧ C / ε ≤ y') ∨ (x ≤ -(C / ε) ∧ y' ≤ -(C / ε)) := by
    rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · exact Or.inl ⟨a1.le, a2.le⟩
    · exact Or.inr ⟨a1.le, a2.le⟩
  have a1 := abs_cases x
  have a2 := abs_cases y'
  have s1 : 0 < x → y' < 0 → x * y' < 0 := mul_neg_of_pos_of_neg
  have s2 : x < 0 → 0 < y' → x * y' < 0 := mul_neg_of_neg_of_pos
  first
    | exact key (not_not.mp h)
    | exact not_not.mp h
    | (apply key; unfold MixNear at h; clear a1 a2 s1 s2 key; tauto)
    | (apply key
       unfold MixNear at h
       clear a1 a2 s1 s2 key
       simp only [not_or, not_and, not_and_or, not_not, not_le, not_lt] at h
       tauto)
    | (unfold MixNear at h; clear key; grind)
    | (unfold MixNear at h; clear key; simp only [neg_div] at h; grind)

/-- DEFS: the box and the measurability in `Loc.Adm`. -/
private lemma df_adm {m B K : ℝ} {q : ℕ} {b δ ε : ℝ} {P : Loc} (hP : P.Adm m B K q b δ ε) :
    P.S.InBox m B ∧ Measurable P.ψ := by
  constructor
  · first
      | exact hP.box
      | exact hP.1
      | (cases hP; assumption)
  · first
      | exact hP.meas
      | exact hP.2.1
      | (cases hP; assumption)

/-- The Maxwellians of a box have a common bound, up to a set of measure zero. -/
private lemma pm_gas_le {m B : ℝ} (hm : 0 < m) :
    ∃ W > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ᵐ v : Vec3, S.gas v ≤ W := by
  obtain ⟨s₀, hs, θ₂, hθ, A, hA, h⟩ := gauss_bound (B := B) hm 0
  obtain ⟨W, hW, hb⟩ := (tb_maxw_velFin (one_pos : (0 : ℝ) < 1) hθ 0).ae_le
  refine ⟨A * W, mul_pos hA hW, fun S hS => ?_⟩
  filter_upwards [hb] with v hv
  have h1 := h S hS v
  rw [pow_zero, one_mul] at h1
  have h2 : 1 ≤ Real.exp (s₀ * ang v ^ 2) := Real.one_le_exp (mul_nonneg hs.1.le (sq_nonneg _))
  have h3 : 0 ≤ S.gas v := (gas_nonneg hm hS v).le
  have h4 : S.gas v ≤ Real.exp (s₀ * ang v ^ 2) * S.gas v := le_mul_of_one_le_left h3 h2
  exact (h4.trans h1).trans (mul_le_mul_of_nonneg_left hv hA.le)

/-! ### Derivatives -/

private lemma po_deriv_t {f : ℝ → ℝ} {S t a : ℝ} (hS : 0 < S) (ht : t ∈ Icc 0 S) (hd : DifferentiableAt ℝ f t)
    (hc : ∀ s ∈ Icc 0 S, f s = a) : deriv f t = 0 := by
  have h1 : HasDerivWithinAt f (deriv f t) (Icc 0 S) t := hd.hasDerivAt.hasDerivWithinAt
  have h0 : HasDerivWithinAt (fun _ : ℝ => a) 0 (Icc 0 S) t := hasDerivWithinAt_const _ _ _
  have h2 : HasDerivWithinAt f 0 (Icc 0 S) t := h0.congr hc (hc t ht)
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hS t ht) h1 h2

private lemma po_diff_t {f : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) :
    DifferentiableAt ℝ (fun s => f s y) t := by
  have h1 : DifferentiableAt ℝ (Function.uncurry f) (t, y) := h.differentiableAt two_ne_zero
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, y)) t := differentiableAt_id.prodMk (differentiableAt_const y)
  exact DifferentiableAt.comp (g := Function.uncurry f) (f := fun s : ℝ => (s, y)) t h1 h2

private lemma po_diff_y {f : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) :
    DifferentiableAt ℝ (f t) y := by
  have h1 : DifferentiableAt ℝ (Function.uncurry f) (t, y) := h.differentiableAt two_ne_zero
  have h2 : DifferentiableAt ℝ (fun z : ℝ => (t, z)) y := (differentiableAt_const t).prodMk differentiableAt_id
  exact DifferentiableAt.comp (g := Function.uncurry f) (f := fun z : ℝ => (t, z)) y h1 h2

/-- A function that is constant near `z` for the times in the interval has no derivatives at `(t, z)`. -/
private lemma po_two {f : ℝ → ℝ → ℝ} {S t z a : ℝ} (hS : 0 < S) (ht : t ∈ Icc 0 S)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, z)) (hc : ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc 0 S, f s y = a) :
    deriv (fun s => f s z) t = 0 ∧ deriv (f t) z = 0 := by
  have hz : ∀ s ∈ Icc 0 S, f s z = a := hc.self_of_nhds
  have hE : f t =ᶠ[𝓝 z] (fun _ => a) := hc.mono fun y hy => hy t ht
  refine ⟨po_deriv_t hS ht (po_diff_t hf) hz, ?_⟩
  rw [hE.deriv_eq]
  exact deriv_const _ _

/-- The temperature has no derivatives far away. -/
private lemma po_theta {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {z : ℝ}
    (hz : k.C₀ / ε < z ∨ z < -(k.C₀ / ε)) : deriv (fun s => F.θ s z) t = 0 ∧ deriv (F.θ t) z = 0 := by
  have hS : 0 < T / ε := div_pos hF.T_pos hF.ε_pos
  rcases hz with hz | hz
  · obtain ⟨a, b, d, hc⟩ := df_right hF
    exact po_two (a := d) hS ht (hF.smooth_θ t ht z)
      ((eventually_gt_nhds hz).mono fun y hy s hs => (hc y hy s hs).2.2)
  · obtain ⟨a, b, d, hc⟩ := df_left hF
    exact po_two (a := d) hS ht (hF.smooth_θ t ht z)
      ((eventually_lt_nhds hz).mono fun y hy s hs => (hc y hy s hs).2.2)

private lemma po_mul {a b X B : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ B) : |a * b| ≤ X * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma po_inv {x K : ℝ} (hK : 1 ≤ K) (h : K⁻¹ ≤ x) : 0 < x ∧ 0 < x⁻¹ ∧ x⁻¹ ≤ K := by
  have hK0 : 0 < K := by linarith
  have hx : 0 < x := (inv_pos.mpr hK0).trans_le h
  have hi : 0 < x⁻¹ := inv_pos.mpr hx
  have p : K * K⁻¹ ≤ K * x := mul_le_mul_of_nonneg_left h hK0.le
  rw [mul_inv_cancel₀ hK0.ne'] at p
  have p2 : x⁻¹ * 1 ≤ x⁻¹ * (K * x) := mul_le_mul_of_nonneg_left p hi.le
  have p3 : x⁻¹ * (K * x) = K * (x⁻¹ * x) := by ring
  rw [p3, inv_mul_cancel₀ hx.ne'] at p2
  exact ⟨hx, hi, by linarith⟩

private lemma po_log {x K : ℝ} (hK : 1 ≤ K) (h : K⁻¹ ≤ x) (h' : x ≤ K) : |Real.log x| ≤ K := by
  obtain ⟨h1, h2, h3⟩ := po_inv hK h
  have a := Real.log_le_sub_one_of_pos h1
  have b := Real.log_le_sub_one_of_pos h2
  rw [Real.log_inv] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The derivative of the pressure along a line. -/
private lemma pm_deriv_p {τ θ : ℝ → ℝ} {t a b K e : ℝ} (hK : 1 ≤ K) (hτ : HasDerivAt τ a t) (hθ : HasDerivAt θ b t)
    (h1 : K⁻¹ ≤ τ t) (h2 : K⁻¹ ≤ θ t) (h3 : θ t ≤ K) (ha : |a| ≤ e) (hb : |b| ≤ e) :
    |deriv (fun s => (τ s)⁻¹ * θ s) t| ≤ (K ^ 3 + K) * e := by
  obtain ⟨t0, i0, iK⟩ := po_inv hK h1
  obtain ⟨θ0, _, _⟩ := po_inv hK h2
  have hd : HasDerivAt (fun s => (τ s)⁻¹ * θ s) (-a / τ t ^ 2 * θ t + (τ t)⁻¹ * b) t := (hτ.inv t0.ne').mul hθ
  have hv : -a / τ t ^ 2 * θ t + (τ t)⁻¹ * b = -(a * ((τ t)⁻¹ * ((τ t)⁻¹ * θ t))) + b * (τ t)⁻¹ := by ring
  rw [hd.deriv, hv]
  have hi : |(τ t)⁻¹| ≤ K := by rw [abs_of_pos i0]; exact iK
  have ht : |θ t| ≤ K := by rw [abs_of_pos θ0]; exact h3
  obtain ⟨a1, a2⟩ := abs_le.mp (po_mul ha (po_mul hi (po_mul hi ht)))
  obtain ⟨b1, b2⟩ := abs_le.mp (po_mul hb hi)
  have hs : (K ^ 3 + K) * e = e * (K * (K * K)) + e * K := by ring
  rw [hs]
  exact abs_le.mpr ⟨by linarith only [a1, a2, b1, b2], by linarith only [a1, a2, b1, b2]⟩

/-- The derivative of `𝗄` along a line. -/
private lemma pm_deriv_k {τ θ : ℝ → ℝ} {t a b K e : ℝ} (hK : 1 ≤ K) (hτ : HasDerivAt τ a t) (hθ : HasDerivAt θ b t)
    (h1 : K⁻¹ ≤ τ t) (h1' : τ t ≤ K) (h2 : K⁻¹ ≤ θ t) (h3 : θ t ≤ K) (ha : |a| ≤ e) (hb : |b| ≤ e) :
    |deriv (fun s => θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)) t| ≤
      (K + 3 / 2 * (|Real.log (2 * Real.pi)| + K) + 1 + K * K + 3 / 2) * e := by
  obtain ⟨t0, i0, iK⟩ := po_inv hK h1
  obtain ⟨θ0, _, _⟩ := po_inv hK h2
  have hπ : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hf : (fun s => θ s * (-Real.log (τ s)⁻¹ + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)) =
      fun s => θ s * (Real.log (τ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1) := by
    funext s
    rw [Real.log_inv, neg_neg]
  have d1 : HasDerivAt (fun s => Real.log (τ s)) (a / τ t) t := hτ.log t0.ne'
  have d2 : HasDerivAt (fun s => Real.log (2 * Real.pi * θ s)) (2 * Real.pi * b / (2 * Real.pi * θ t)) t :=
    (hθ.const_mul (2 * Real.pi)).log (mul_ne_zero hπ θ0.ne')
  have d3 : HasDerivAt (fun s => 3 / 2 * Real.log (2 * Real.pi * θ s))
      (3 / 2 * (2 * Real.pi * b / (2 * Real.pi * θ t))) t := d2.const_mul (3 / 2)
  have d4 : HasDerivAt (fun s => Real.log (τ s) + 3 / 2 * Real.log (2 * Real.pi * θ s))
      (a / τ t + 3 / 2 * (2 * Real.pi * b / (2 * Real.pi * θ t))) t := d1.add d3
  have d5 : HasDerivAt (fun s => Real.log (τ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1)
      (a / τ t + 3 / 2 * (2 * Real.pi * b / (2 * Real.pi * θ t))) t := d4.sub_const 1
  have d6 : HasDerivAt (fun s => θ s * (Real.log (τ s) + 3 / 2 * Real.log (2 * Real.pi * θ s) - 1))
      (b * (Real.log (τ t) + 3 / 2 * Real.log (2 * Real.pi * θ t) - 1) +
        θ t * (a / τ t + 3 / 2 * (2 * Real.pi * b / (2 * Real.pi * θ t)))) t := hθ.mul d5
  have q1 : 2 * Real.pi * b / (2 * Real.pi * θ t) = b * (θ t)⁻¹ := by
    rw [mul_div_mul_left b (θ t) hπ, div_eq_mul_inv]
  have q2 : (θ t)⁻¹ * θ t = 1 := inv_mul_cancel₀ θ0.ne'
  have q3 : θ t * (a / τ t + 3 / 2 * (b * (θ t)⁻¹)) = a * ((τ t)⁻¹ * θ t) + 3 / 2 * b * ((θ t)⁻¹ * θ t) := by ring
  rw [hf, d6.deriv, q1, q3, q2, mul_one, Real.log_mul hπ θ0.ne']
  have hi : |(τ t)⁻¹| ≤ K := by rw [abs_of_pos i0]; exact iK
  have ht : |θ t| ≤ K := by rw [abs_of_pos θ0]; exact h3
  obtain ⟨u1, u2⟩ := abs_le.mp (po_log hK h1 h1')
  obtain ⟨w1, w2⟩ := abs_le.mp (po_log hK h2 h3)
  obtain ⟨z1, z2⟩ := abs_le.mp (le_refl |Real.log (2 * Real.pi)|)
  have hL : |Real.log (τ t) + 3 / 2 * (Real.log (2 * Real.pi) + Real.log (θ t)) - 1| ≤
      K + 3 / 2 * (|Real.log (2 * Real.pi)| + K) + 1 :=
    abs_le.mpr ⟨by linarith only [u1, w1, z1], by linarith only [u2, w2, z2]⟩
  obtain ⟨a1, a2⟩ := abs_le.mp (po_mul hb hL)
  obtain ⟨b1, b2⟩ := abs_le.mp (po_mul ha (po_mul hi ht))
  obtain ⟨c1, c2⟩ := abs_le.mp hb
  have hs : (K + 3 / 2 * (|Real.log (2 * Real.pi)| + K) + 1 + K * K + 3 / 2) * e =
      e * (K + 3 / 2 * (|Real.log (2 * Real.pi)| + K) + 1) + e * (K * K) + 3 / 2 * e := by ring
  rw [hs]
  exact abs_le.mpr ⟨by linarith only [a1, b1, c1], by linarith only [a2, b2, c2]⟩

/-! ### The steps for the two statements -/

/-- Outside of `S` both mass coordinates are far away on the same side. -/
private lemma po_side {K c C₀ : ℝ} {q K₀ : ℕ} {b δ : ℝ} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    {Y : ℝ → ℝ → ℝ} (hF : IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r)
    (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x y' : ℝ}
    (hS : ¬ MixNear (Consts.C₁ ⟨K, c, C₀, q, K₀, b, δ⟩ T) ε x y') :
    (C₀ / ε < y' ∧ C₀ / ε < Y t x) ∨ (y' < -(C₀ / ε) ∧ Y t x < -(C₀ / ε)) := by
  have hK : 1 ≤ K := hF.good.one_le_K
  have hC0 : 0 < C₀ := hF.good.C₀_pos
  have hε : 0 < ε := hF.ε_pos
  have hT : 0 < T := hF.T_pos
  have hK0 : 0 < K := by linarith
  have hC1 : Consts.C₁ ⟨K, c, C₀, q, K₀, b, δ⟩ T = C₀ + K * (C₀ + K ^ 2 * T) := by
    show C₀ + K * (C₀ + K ^ 2 * |T|) = C₀ + K * (C₀ + K ^ 2 * T)
    rw [abs_of_pos hT]
  rw [hC1] at hS
  have hn : 0 ≤ C₀ + K * (C₀ + K ^ 2 * T) := by positivity
  have hb : |Y t 0| ≤ K ^ 2 * (T / ε) := (df_map hF hY ht).1
  have hmap : ∀ x x' : ℝ, x ≤ x' → K⁻¹ * (x' - x) ≤ Y t x' - Y t x := (df_map hF hY ht).2
  have hX0 : 0 < C₀ / ε := div_pos hC0 hε
  have hZ0 : 0 < T / ε := div_pos hT hε
  have e : (C₀ + K * (C₀ + K ^ 2 * T)) / ε = C₀ / ε + K * (C₀ / ε + K ^ 2 * (T / ε)) := by ring
  have hor := df_near hε hn hS
  rw [e] at hor
  obtain ⟨X, hX⟩ : ∃ X, X = C₀ / ε := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = T / ε := ⟨_, rfl⟩
  rw [← hX, ← hZ] at hor
  rw [← hX] at hX0
  rw [← hZ] at hZ0 hb
  rw [← hX]
  have hp : 0 < K * (X + K ^ 2 * Z) := by positivity
  obtain ⟨b1, b2⟩ := abs_le.mp hb
  have key : ∀ s : ℝ, X + K * (X + K ^ 2 * Z) ≤ s → X + K ^ 2 * Z < K⁻¹ * s := fun s hs => by
    have h1 : K * (X + K ^ 2 * Z) < s := by linarith only [hs, hX0]
    have h2 : K⁻¹ * (K * (X + K ^ 2 * Z)) < K⁻¹ * s := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hK0)
    rwa [← mul_assoc, inv_mul_cancel₀ hK0.ne', one_mul] at h2
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hx : 0 ≤ x := by linarith only [h1, hp, hX0]
    have h3 := hmap 0 x hx
    rw [sub_zero] at h3
    have h4 := key x h1
    exact ⟨by linarith only [h2, hp], by linarith only [h3, h4, b1]⟩
  · right
    have hx : x ≤ 0 := by linarith only [h1, hp, hX0]
    have h3 := hmap x 0 hx
    rw [zero_sub] at h3
    have h4 := key (-x) (by linarith only [h1])
    exact ⟨by linarith only [h2, hp], by linarith only [h3, h4, b2]⟩

/-- A function that is constant on the interval has the derivative zero there. If it is not differentiable at an end, `deriv` is zero. -/
private lemma po_deriv_t0 {f : ℝ → ℝ} {S t a : ℝ} (hS : 0 < S) (ht : t ∈ Icc 0 S)
    (hc : ∀ s ∈ Icc 0 S, f s = a) : deriv f t = 0 := by
  by_cases hd : DifferentiableAt ℝ f t
  · exact po_deriv_t hS ht hd hc
  · exact deriv_zero_of_not_differentiableAt hd

/-- `po_two` without a hypothesis on the smoothness. -/
private lemma po_two0 {f : ℝ → ℝ → ℝ} {S t z a : ℝ} (hS : 0 < S) (ht : t ∈ Icc 0 S)
    (hc : ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc 0 S, f s y = a) :
    deriv (fun s => f s z) t = 0 ∧ deriv (f t) z = 0 := by
  have hz : ∀ s ∈ Icc 0 S, f s z = a := hc.self_of_nhds
  have hE : f t =ᶠ[𝓝 z] (fun _ => a) := hc.mono fun y hy => hy t ht
  refine ⟨po_deriv_t0 hS ht hz, ?_⟩
  rw [hE.deriv_eq]
  exact deriv_const _ _

/-- Far away `F` is the Maxwellian of the constant state. -/
private lemma po_gas_eq {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {z a d : ℝ} (ha : F.τ t z = a) (hd : F.θ t z = d)
    (hz : k.C₀ / ε < |z|) (w : Vec3) : F.gas t z w = maxwellian a⁻¹ 0 d w * Real.exp 0 := by
  have h0 : F.ψ t z w = 0 := by
    unfold Approx.ψ
    rw [df_psi hF ht hz w, mul_zero]
  show maxwellian (F.τ t z)⁻¹ 0 (F.θ t z) w * Real.exp (F.ψ t z w) = maxwellian a⁻¹ 0 d w * Real.exp 0
  rw [h0, ha, hd]

private lemma po_gas_ev {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {z : ℝ} (hz : k.C₀ / ε < z ∨ z < -(k.C₀ / ε)) (w : Vec3) :
    ∃ G : ℝ, ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc 0 (T / ε), F.gas s y w = G := by
  rcases hz with hz | hz
  · obtain ⟨a, b, d, hc⟩ := df_right hF
    refine ⟨maxwellian a⁻¹ 0 d w * Real.exp 0, (eventually_gt_nhds hz).mono fun y hy s hs => ?_⟩
    exact po_gas_eq hF hs (hc y hy s hs).1 (hc y hy s hs).2.2 (hy.trans_le (le_abs_self _)) w
  · obtain ⟨a, b, d, hc⟩ := df_left hF
    refine ⟨maxwellian a⁻¹ 0 d w * Real.exp 0, (eventually_lt_nhds hz).mono fun y hy s hs => ?_⟩
    have h' := neg_le_abs y
    exact po_gas_eq hF hs (hc y hy s hs).1 (hc y hy s hs).2.2 (by linarith only [hy, h']) w

/-- The velocity has no derivatives far away. -/
private lemma po_vel {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {z : ℝ}
    (hz : k.C₀ / ε < z ∨ z < -(k.C₀ / ε)) : deriv (fun s => F.u s z) t = 0 ∧ deriv (F.u t) z = 0 := by
  have hS : 0 < T / ε := div_pos hF.T_pos hF.ε_pos
  rcases hz with hz | hz
  · obtain ⟨a, b, d, hc⟩ := df_right hF
    exact po_two0 (a := b) hS ht ((eventually_gt_nhds hz).mono fun y hy s hs => (hc y hy s hs).2.1)
  · obtain ⟨a, b, d, hc⟩ := df_left hF
    exact po_two0 (a := b) hS ht ((eventually_lt_nhds hz).mono fun y hy s hs => (hc y hy s hs).2.1)

/-- Far away `𝓣 log F̂ = 0`, because all derivatives of the parameters are zero. -/
private lemma df_logRate {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x y' : ℝ}
    (hy : k.C₀ / ε < y' ∨ y' < -(k.C₀ / ε)) (hx : k.C₀ / ε < Y t x ∨ Y t x < -(k.C₀ / ε)) (g : Vec3 → ℝ) (v : Vec3) :
    F.logRate Y t x y' g v = 0 := by
  have hS : 0 < T / ε := div_pos hF.T_pos hF.ε_pos
  obtain ⟨G, hG⟩ := po_gas_ev hF hy (v - F.u t (Y t x) • e1)
  have h := po_two0 (f := fun s y => F.gas s y (v - F.u t (Y t x) • e1)) hS ht hG
  have h1 : deriv (fun s => F.gas s y' (v - F.u t (Y t x) • e1)) t = 0 := h.1
  have h2 : deriv (fun y => F.gas t y (v - F.u t (Y t x) • e1)) y' = 0 := h.2
  obtain ⟨u1, u2⟩ := po_vel hF ht hx
  have h3 : F.acc t (Y t x) = 0 := u1
  have h4 : F.ux t (Y t x) = 0 := by
    show F.ρ t (Y t x) * deriv (F.u t) (Y t x) = 0
    rw [u2, mul_zero]
  unfold Approx.logRate
  rw [h1, h2, h3, h4]
  simp

/-- Far away `𝖩 = 0`. -/
private lemma po_jRate {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x y' : ℝ}
    (hy : k.C₀ / ε < y' ∨ y' < -(k.C₀ / ε)) (hx : k.C₀ / ε < Y t x ∨ Y t x < -(k.C₀ / ε)) (g : Vec3 → ℝ) (v : Vec3) :
    F.jRate Y t x y' g v = 0 := by
  obtain ⟨h1, h2⟩ := po_theta hF ht hy
  have h3 := df_logRate hF ht hy hx g v
  first
    | (simp only [Approx.jRate, h1, h2, h3]; ring)
    | (simp [Approx.jRate, h1, h2, h3]; done)

/-- Far away the function `ψ` of the mixed reference is zero. -/
private lemma po_hat {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (Y : ℝ → ℝ → ℝ)
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x : ℝ) {y' : ℝ}
    (hy : k.C₀ / ε < |y'|) : (F.hat Y t x y').ψ = 0 := by
  have h0 : ∀ w, F.ψ t y' w = 0 := fun w => by
    unfold Approx.ψ
    rw [df_psi hF ht hy w, mul_zero]
  first
    | (funext v; exact h0 _)
    | (funext v; simp [Approx.hat, h0]; done)

/-- Far away on one side all derivatives of the parameters and `ψ` are zero. -/
private lemma po_zero {K c C₀ : ℝ} {q K₀ : ℕ} {b δ : ℝ} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    {Y : ℝ → ℝ → ℝ} (hF : IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r)
    (_hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x y' : ℝ}
    (hfar : (C₀ / ε < y' ∧ C₀ / ε < Y t x) ∨ (y' < -(C₀ / ε) ∧ Y t x < -(C₀ / ε))) (g : Vec3 → ℝ) :
    (∀ v, F.jRate Y t x y' g v = 0) ∧ (F.hat Y t x y').ψ = 0 := by
  have hy : C₀ / ε < y' ∨ y' < -(C₀ / ε) := hfar.imp And.left And.left
  have hx : C₀ / ε < Y t x ∨ Y t x < -(C₀ / ε) := hfar.imp And.right And.right
  have ha : C₀ / ε < |y'| := by
    rcases hy with h | h
    · exact h.trans_le (le_abs_self _)
    · have h' := neg_le_abs y'
      linarith only [h, h']
  exact ⟨fun v => po_jRate hF ht hy hx g v, po_hat Y hF ht x ha⟩

/-- The definition of `𝖨` if `𝖩 = 0` and `ψ = 0`. -/
private lemma po_rate {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ}
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x y' : ℝ} {g : Vec3 → ℝ}
    (hj : ∀ v, F.jRate Y t x y' g v = 0) (hψ : (F.hat Y t x y').ψ = 0) :
    F.iRate Y t x y' g = -(F.θ t y' * (entProd g).toReal) := by
  first
    | (simp [Approx.iRate, hj, hψ]; done)
    | (unfold Approx.iRate; rw [hψ]; simp [hj]; done)

/-- The definition of `𝖨`, as an inequality. -/
private lemma pm_split {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} (Y : ℝ → ℝ → ℝ)
    (hF : IsApprox k T ε U F r) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ}
    (hg : VelFin g) (hD : entProd g ≠ ⊤) :
    F.iRate Y t x y' g ≤ (∫ v, F.jRate Y t x y' g v) - F.θ t y' * (entProd g).toReal
      + F.θ t y' * |∫ v, Q g v * (F.hat Y t x y').ψ v| := by
  have hθ : 0 ≤ F.θ t y' := (po_inv hF.good.one_le_K (df_box hF ht y').2.1).1.le
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (∫ v, Q g v * (F.hat Y t x y').ψ v)) hθ
  have a2 := mul_le_mul_of_nonneg_left (neg_le_abs (∫ v, Q g v * (F.hat Y t x y').ψ v)) hθ
  first
    | (unfold Approx.iRate; linarith only [a1, a2])

/-- The rate `c` in (A2) is not negative. -/
private lemma pm_c {K c C₀ : ℝ} {q K₀ : ℕ} {b δ : ℝ} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    (hF : IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r) : 0 ≤ c := by
  have h : 0 < c := hF.good.c_pos
  exact h.le

/-- The bounds (A1) for the parameters and their first derivatives. -/
private lemma pm_coef (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ m > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (b δ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ x y' : ℝ,
        (m ≤ F.θ t y' ∧ F.θ t y' ≤ C ∧ |F.u t (Y t x)| ≤ C ∧ |F.ρ t y' * F.θ t y'| ≤ C) ∧
        |deriv (F.θ t) y'| ≤ C * ε ∧
        |deriv (fun s => F.θ s y') t| ≤ C * ε ∧
        |deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t| ≤ C * ε ∧
        |F.acc t (Y t x)| ≤ C * ε ∧
        |F.ux t (Y t x)| ≤ C * ε ∧
        |deriv (fun s => F.ρ s y' * F.θ s y') t| ≤ C * ε ∧
        |deriv (fun y => F.ρ t y * F.θ t y) y'| ≤ C * ε := by
  obtain ⟨L, hL, hLK⟩ : ∃ L ≥ (1 : ℝ), 1 ≤ K → K = L := ⟨max K 1, le_max_right _ _, fun h => (max_eq_left h).symm⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = L + 3 / 2 * (|Real.log (2 * Real.pi)| + L) + 1 + L * L + 3 / 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have n1 : 0 ≤ L * L := by positivity
  have n2 : 0 ≤ (L ^ 3 + L) * L := by positivity
  have n3 : 0 ≤ N * L := mul_nonneg hN0 hL0.le
  obtain ⟨C, hC⟩ : ∃ C, C = L + L * L + (L ^ 3 + L) * L + N * L := ⟨_, rfl⟩
  have c1 : L ≤ C := by linarith
  have c2 : L * L ≤ C := by linarith
  have c3 : (L ^ 3 + L) * L ≤ C := by linarith
  have c4 : N * L ≤ C := by linarith
  refine ⟨L⁻¹, inv_pos.mpr hL0, C, by linarith, ?_⟩
  intro b δ T ε U F r Y hF t ht x y'
  have hKL : K = L := hLK hF.good.one_le_K
  have hε : 0 ≤ ε := hF.ε_pos.le
  have bx : ∀ y, |F.u t y| ≤ L ∧ L⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ L := by rw [← hKL]; exact fun y => df_box hF ht y
  have bt : ∀ y, L⁻¹ ≤ F.τ t y ∧ F.τ t y ≤ L := by rw [← hKL]; exact fun y => hF.box_τ t ht y
  have dd : ∀ y, (|deriv (fun s => F.τ s y) t| ≤ L * ε ∧ |deriv (fun s => F.u s y) t| ≤ L * ε ∧
      |deriv (fun s => F.θ s y) t| ≤ L * ε) ∧
      (|deriv (F.τ t) y| ≤ L * ε ∧ |deriv (F.u t) y| ≤ L * ε ∧ |deriv (F.θ t) y| ≤ L * ε) := by
    rw [← hKL]; exact fun y => df_deriv hF ht y
  have up : ∀ {z X : ℝ}, |z| ≤ X * (L * ε) → X * L ≤ C → |z| ≤ C * ε := fun {z X} h h' =>
    calc |z| ≤ X * (L * ε) := h
      _ = X * L * ε := by ring
      _ ≤ C * ε := mul_le_mul_of_nonneg_right h' hε
  have up1 : ∀ {z : ℝ}, |z| ≤ L * ε → |z| ≤ C * ε := fun h => h.trans (mul_le_mul_of_nonneg_right c1 hε)
  have hρ : ∀ y, |F.ρ t y| ≤ L := fun y => by
    obtain ⟨_, i0, iL⟩ := po_inv hL (bt y).1
    show |(F.τ t y)⁻¹| ≤ L
    rw [abs_of_pos i0]
    exact iL
  have hθa : |F.θ t y'| ≤ L := by
    rw [abs_of_pos (po_inv hL (bx y').2.1).1]
    exact (bx y').2.2
  have tτ : HasDerivAt (fun s => F.τ s y') (deriv (fun s => F.τ s y') t) t :=
    (po_diff_t (hF.smooth_τ t ht y')).hasDerivAt
  have tθ : HasDerivAt (fun s => F.θ s y') (deriv (fun s => F.θ s y') t) t :=
    (po_diff_t (hF.smooth_θ t ht y')).hasDerivAt
  have yτ : HasDerivAt (F.τ t) (deriv (F.τ t) y') y' := (po_diff_y (hF.smooth_τ t ht y')).hasDerivAt
  have yθ : HasDerivAt (F.θ t) (deriv (F.θ t) y') y' := (po_diff_y (hF.smooth_θ t ht y')).hasDerivAt
  have k1 : |deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t| ≤
      N * (L * ε) := by
    rw [hN]
    exact pm_deriv_k (τ := fun s => F.τ s y') (θ := fun s => F.θ s y') hL tτ tθ (bt y').1 (bt y').2 (bx y').2.1
      (bx y').2.2 (dd y').1.1 (dd y').1.2.2
  have k2 : |deriv (fun s => F.ρ s y' * F.θ s y') t| ≤ (L ^ 3 + L) * (L * ε) :=
    pm_deriv_p (τ := fun s => F.τ s y') (θ := fun s => F.θ s y') hL tτ tθ (bt y').1 (bx y').2.1 (bx y').2.2
      (dd y').1.1 (dd y').1.2.2
  have k3 : |deriv (fun y => F.ρ t y * F.θ t y) y'| ≤ (L ^ 3 + L) * (L * ε) :=
    pm_deriv_p (τ := F.τ t) (θ := F.θ t) hL yτ yθ (bt y').1 (bx y').2.1 (bx y').2.2 (dd y').2.1 (dd y').2.2.2
  have k4 : |F.ux t (Y t x)| ≤ L * (L * ε) := po_mul (hρ (Y t x)) (dd (Y t x)).2.2.1
  have k5 : |F.acc t (Y t x)| ≤ L * ε := (dd (Y t x)).1.2.1
  exact ⟨⟨(bx y').2.1, (bx y').2.2.trans c1, (bx (Y t x)).1.trans c1, (po_mul (hρ y') hθa).trans c2⟩,
    up1 (dd y').2.2.2, up1 (dd y').1.2.2, up k1 c4, up1 k5, up k4 c2, up k2 c3, up k3 c3⟩

/-! ### Moments -/

private lemma pm_one_le_ang (v : Vec3) : 1 ≤ ang v := (one_le_angCut 1 v).trans (angCut_le_ang 1 v)

private lemma pm_norm_le_ang (v : Vec3) : ‖v‖ ≤ ang v := by
  first
    | exact BoltzmannRelaxation.norm_le_ang v
    | exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg v])

private lemma pm_coord_le (v : Vec3) : |v 0| ≤ ang v := by
  have h := PiLp.norm_apply_le v 0
  rw [Real.norm_eq_abs] at h
  exact h.trans (pm_norm_le_ang v)

private lemma pm_massFlux_eq (g : Vec3 → ℝ) : massFlux g = ∫ v : Vec3, v 0 * g v := by
  first
    | rfl
    | (unfold massFlux; exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _))

private lemma pm_int_sq {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v => ang v ^ 2 * g v := by
  refine hg.integrable_ang_cube.mono' ((tb_ang_meas.pow_const 2).mul hg.meas).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  show ‖ang v ^ 2 * g v‖ ≤ ang v ^ 3 * g v
  have h1 := pm_one_le_ang v
  have h0 := hg.nonneg v
  have h2 : 0 ≤ ang v ^ 2 * g v := mul_nonneg (sq_nonneg _) h0
  rw [Real.norm_eq_abs, abs_of_nonneg h2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) h0

private lemma pm_int_le {g Φ : Vec3 → ℝ} {X : ℝ} (hg : VelFin g) (h : ∀ v, |Φ v| ≤ X * ang v ^ 2) :
    |∫ v, Φ v * g v| ≤ X * ∫ v, ang v ^ 2 * g v := by
  have hb : ∀ v, ‖Φ v * g v‖ ≤ X * (ang v ^ 2 * g v) := fun v => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h v) (hg.nonneg v)
  have h1 : ‖∫ v, Φ v * g v‖ ≤ ∫ v, X * (ang v ^ 2 * g v) :=
    norm_integral_le_of_norm_le ((pm_int_sq hg).const_mul X) (Eventually.of_forall hb)
  rwa [integral_const_mul, Real.norm_eq_abs] at h1

private lemma pm_massFlux {g : Vec3 → ℝ} (hg : VelFin g) : |massFlux g| ≤ ∫ v, ang v ^ 2 * g v := by
  have hp : ∀ v : Vec3, |v 0| ≤ 1 * ang v ^ 2 := fun v => by
    have h1 := pm_one_le_ang v
    have h2 := pm_coord_le v
    nlinarith
  have h : |∫ v : Vec3, v 0 * g v| ≤ 1 * ∫ v, ang v ^ 2 * g v := pm_int_le (Φ := fun v : Vec3 => v 0) hg hp
  rw [pm_massFlux_eq g]
  linarith

/-! ### The integral of `g log g` for near gas -/

private lemma pm_rel_nonneg {a G : ℝ} (ha : 0 ≤ a) (hG : 0 < G) : 0 ≤ relDensity a G := by
  have h := young_rel ha hG (le_refl (0 : ℝ))
  rw [Real.exp_zero, zero_mul] at h
  linarith

private lemma pm_rel_eq {a G : ℝ} (ha : 0 ≤ a) (hG : 0 < G) :
    a * Real.log a = relDensity a G + a * Real.log G + a - G := by
  unfold relDensity
  rcases ha.eq_or_lt with h | h
  · rw [← h]; ring
  · rw [Real.log_div h.ne' hG.ne']; ring

/-- The bound from above needs only a bound of the reference from above. -/
private lemma pm_up_point {a G L w : ℝ} (ha : 0 ≤ a) (hG : 0 < G) (hL : Real.log G ≤ L) (hL0 : 0 ≤ L) (hw : 1 ≤ w) :
    a * Real.log a ≤ relDensity a G + (L + 1) * (w * a) := by
  have e := pm_rel_eq ha hG
  have a1 : a * Real.log G ≤ a * L := mul_le_mul_of_nonneg_left hL ha
  have c1 : a ≤ w * a := le_mul_of_one_le_left ha hw
  have a2 : L * a ≤ L * (w * a) := mul_le_mul_of_nonneg_left c1 hL0
  have a3 : a * L = L * a := mul_comm a L
  have a4 : (L + 1) * (w * a) = L * (w * a) + w * a := by ring
  rw [a4]
  linarith only [e, a1, a2, a3, c1, hG]

/-- The bound from below: Young's inequality with the function `(1 + |v|)^{-4}`. -/
private lemma pm_low_point {a n w : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n) (hw : n ≤ w) :
    -(a * Real.log a) ≤ 4 * (w * a) + (1 + n) ^ (-(4 : ℝ)) := by
  have hp : 0 < 1 + n := by linarith
  have hE : 0 < (1 + n) ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hp _
  have r0 := pm_rel_nonneg ha hE
  have e := pm_rel_eq ha hE
  have l : Real.log ((1 + n) ^ (-(4 : ℝ))) = -(4 : ℝ) * Real.log (1 + n) := Real.log_rpow hp _
  have l2 : Real.log (1 + n) ≤ w := by
    have h := Real.log_le_sub_one_of_pos hp
    linarith
  have p1 : a * Real.log (1 + n) ≤ a * w := mul_le_mul_of_nonneg_left l2 ha
  have p2 : a * (-(4 : ℝ) * Real.log (1 + n)) = -4 * (a * Real.log (1 + n)) := by ring
  have p3 : a * w = w * a := mul_comm a w
  rw [l, p2] at e
  linarith only [e, r0, p1, p3, ha]

/-- `|∫ g log g| ≤ C` for near gas. -/
private lemma pm_log {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) :
    ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε →
      ∀ g : Vec3 → ℝ, VelFin g → velEnt g P.gas < 1 → |∫ v, g v * Real.log (g v)| ≤ C := by
  obtain ⟨C, hC, ε1, hε1, hmo⟩ := loc_moments (B := B) hm K q hb hbq
  obtain ⟨ε2, hε2, hps⟩ := psi_small K q hb hbq (one_pos : (0 : ℝ) < 1)
  obtain ⟨W, hW, hWG⟩ := pm_gas_le (B := B) hm
  have hC0 : 0 ≤ C := by linarith
  have hW0 : 0 < W := hW
  have hW5 : 0 ≤ 3 * W + 5 := by linarith
  have hn : 0 ≤ (3 * W + 5) * (2 * C) := mul_nonneg hW5 (by linarith)
  have h3 : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  have hJ : Integrable fun v : Vec3 => (1 + ‖v‖) ^ (-(4 : ℝ)) :=
    integrable_one_add_norm (by rw [h3]; norm_num)
  have hE0 : ∀ v : Vec3, 0 ≤ (1 + ‖v‖) ^ (-(4 : ℝ)) := fun v =>
    Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg v)) _
  obtain ⟨J, hJe⟩ : ∃ J : ℝ, J = ∫ v : Vec3, (1 + ‖v‖) ^ (-(4 : ℝ)) := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJe]
    exact integral_nonneg fun v => hE0 v
  refine ⟨1 + (3 * W + 5) * (2 * C) + J, by linarith, min ε1 ε2,
    ⟨lt_min hε1.1 hε2.1, (min_le_left _ _).trans_lt hε1.2⟩, ?_⟩
  intro ε hε δ P hP g hg hv
  have hεa : ε ∈ Ioc (0 : ℝ) ε1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεb : ε ∈ Ioc (0 : ℝ) ε2 := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hψ : ∀ v, |P.ψ v| ≤ 1 := (hps ε hεb m B δ P hP).1
  obtain ⟨hS, hψm⟩ := df_adm hP
  obtain ⟨hG, hG0, hGle, _⟩ := loc_gas_facts hm hS hψm hψ
  obtain ⟨hi, _, _, hM, _⟩ := hmo ε hεa δ P hP g hg
  have hsq : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => one_le_pow₀ (pm_one_le_ang v)
  have hnsq : ∀ v : Vec3, ‖v‖ ≤ ang v ^ 2 := fun v => by
    have h1 := pm_norm_le_ang v
    have h2 := pm_one_le_ang v
    nlinarith only [h1, h2]
  have j1 : Integrable fun v => ang v ^ 2 * g v := pm_int_sq hg
  have j3 : Integrable fun v => (3 * W + 5) * (ang v ^ 2 * g v) := j1.const_mul (3 * W + 5)
  have i1 : Integrable fun v => relDensity (g v) (P.gas v) + (3 * W + 5) * (ang v ^ 2 * g v) := hi.add j3
  have i2 : Integrable fun v => relDensity (g v) (P.gas v) + (3 * W + 5) * (ang v ^ 2 * g v) +
      (1 + ‖v‖) ^ (-(4 : ℝ)) := i1.add hJ
  have hpt : ∀ᵐ v : Vec3, ‖g v * Real.log (g v)‖ ≤ relDensity (g v) (P.gas v) + (3 * W + 5) * (ang v ^ 2 * g v) +
      (1 + ‖v‖) ^ (-(4 : ℝ)) := by
    filter_upwards [hWG P.S hS] with v hvW
    have l : Real.log (P.gas v) ≤ 3 * W := by
      have l1 := Real.log_le_sub_one_of_pos (hG0 v)
      have l2 := hGle v
      linarith only [l1, l2, hvW]
    have u := pm_up_point (hg.nonneg v) (hG0 v) l (by linarith only [hW0]) (hsq v)
    have d := pm_low_point (hg.nonneg v) (norm_nonneg v) (hnsq v)
    have r0 := pm_rel_nonneg (hg.nonneg v) (hG0 v)
    have e0 := hE0 v
    have x0 : 0 ≤ ang v ^ 2 * g v := mul_nonneg (sq_nonneg _) (hg.nonneg v)
    have x1 : 0 ≤ (3 * W + 1) * (ang v ^ 2 * g v) := mul_nonneg (by linarith only [hW0]) x0
    have x2 : (3 * W + 5) * (ang v ^ 2 * g v) = (3 * W + 1) * (ang v ^ 2 * g v) + 4 * (ang v ^ 2 * g v) := by ring
    rw [Real.norm_eq_abs, x2]
    exact abs_le.mpr ⟨by linarith only [d, r0, x1], by linarith only [u, e0, x0]⟩
  have hle : ‖∫ v, g v * Real.log (g v)‖ ≤ ∫ v, (relDensity (g v) (P.gas v) + (3 * W + 5) * (ang v ^ 2 * g v) +
      (1 + ‖v‖) ^ (-(4 : ℝ))) := norm_integral_le_of_norm_le i2 hpt
  have hve : (∫ v, relDensity (g v) (P.gas v)) = velEnt g P.gas := rfl
  rw [integral_add i1 hJ, integral_add hi j3, integral_const_mul, hve, ← hJe, Real.norm_eq_abs] at hle
  have M : (∫ v, ang v ^ 2 * g v) ≤ 2 * C := by
    have h := mul_le_mul_of_nonneg_left hv.le hC0
    refine hM.trans ?_
    linarith only [h]
  have M' := mul_le_mul_of_nonneg_left M hW5
  linarith only [hle, hv, M']

/-! ### Real numbers -/

private lemma pm_t {a b X B : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ B) : a * b ≤ X * B ∧ -(a * b) ≤ X * B := by
  have h : |a * b| ≤ X * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  exact ⟨(le_abs_self _).trans h, (neg_le_abs _).trans h⟩

private lemma pm_sq_point {v0 u C a : ℝ} (hv : |v0| ≤ a) (hu : |u| ≤ C) (ha : 1 ≤ a) :
    |(v0 - u) ^ 2| ≤ (1 + C) ^ 2 * a ^ 2 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hu
  obtain ⟨v1, v2⟩ := abs_le.mp hv
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have h : C * 1 ≤ C * a := mul_le_mul_of_nonneg_left ha hC
  rw [abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact sq_le_sq' (by nlinarith only [h, v1, u2]) (by nlinarith only [h, v2, u1])

private lemma pm_phi_point {Cφ ε Rq e a v0 ρ mf Kn Mo x P : ℝ} (hCφ : 0 ≤ Cφ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hR : 0 ≤ Rq) (he1 : e ≤ 1) (ha : 1 ≤ a) (hv : |v0| ≤ a) (hρ : |ρ| ≤ Kn) (hm : |mf| ≤ Mo) (hx : ε * Rq ≤ x)
    (h : P ≤ Cφ * ε * Rq * (ε + e) + Cφ * ε ^ 2 * Rq * (a + |v0 * ρ - mf|)) :
    P ≤ Cφ * (3 + Kn + Mo) * x * a ^ 2 := by
  have hKn : 0 ≤ Kn := (abs_nonneg _).trans hρ
  have hMo : 0 ≤ Mo := (abs_nonneg _).trans hm
  obtain ⟨p1, p2⟩ := pm_t hv hρ
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  have k1 : |v0 * ρ - mf| ≤ a * Kn + Mo := abs_le.mpr ⟨by linarith, by linarith⟩
  have n0 : 0 ≤ a + |v0 * ρ - mf| := add_nonneg (by linarith) (abs_nonneg _)
  have s1 : ε * (a + |v0 * ρ - mf|) ≤ a + (a * Kn + Mo) :=
    (mul_le_of_le_one_left n0 hε1).trans (by linarith)
  have a1 : a ≤ a ^ 2 := by nlinarith only [ha]
  have a2 : 1 ≤ a ^ 2 := ha.trans a1
  have b1 : Kn * a ≤ Kn * a ^ 2 := mul_le_mul_of_nonneg_left a1 hKn
  have b2 : Mo * 1 ≤ Mo * a ^ 2 := mul_le_mul_of_nonneg_left a2 hMo
  have s2 : (ε + e) + ε * (a + |v0 * ρ - mf|) ≤ (3 + Kn + Mo) * a ^ 2 := by
    have s3 : (ε + e) + ε * (a + |v0 * ρ - mf|) ≤ 2 + (a + (a * Kn + Mo)) := by linarith
    refine s3.trans ?_
    nlinarith only [a1, a2, b1, b2]
  calc P ≤ Cφ * (ε * Rq) * ((ε + e) + ε * (a + |v0 * ρ - mf|)) := h.trans (le_of_eq (by ring))
    _ ≤ Cφ * (ε * Rq) * ((3 + Kn + Mo) * a ^ 2) :=
        mul_le_mul_of_nonneg_left s2 (mul_nonneg hCφ (mul_nonneg hε hR))
    _ = (Cφ * ((3 + Kn + Mo) * a ^ 2)) * (ε * Rq) := by ring
    _ ≤ (Cφ * ((3 + Kn + Mo) * a ^ 2)) * x :=
        mul_le_mul_of_nonneg_left hx (mul_nonneg hCφ (mul_nonneg (by linarith) (sq_nonneg _)))
    _ = Cφ * (3 + Kn + Mo) * x * a ^ 2 := by ring

private lemma pm_sum {ρ θy EF θt Lg kt mu ac ux S Φ pt py pr C Cf Cl Kn L3 G V Φc ε x D : ℝ}
    (hC : 0 ≤ C) (hCf : 0 ≤ Cf) (hCl : 0 ≤ Cl) (hKn : 0 ≤ Kn) (hL3 : 0 ≤ L3) (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hΦc : 0 ≤ Φc) (hε : 0 ≤ ε) (hx : ε ≤ x) (hD : 0 ≤ D)
    (h1 : |θy| ≤ C * ε) (h1' : |ρ * EF| ≤ Cf * (D + L3)) (h2 : |θt| ≤ C * ε) (h2' : |Lg| ≤ Cl)
    (h3 : |kt| ≤ C * ε) (h3' : |ρ| ≤ Kn) (h4 : |ac| ≤ C * ε) (h4' : |mu| ≤ G) (h5 : |ux| ≤ C * ε) (h5' : |S| ≤ V)
    (h6 : |Φ| ≤ Φc * x) (h7 : |pt| ≤ C * ε) (h8 : |py| ≤ C * ε) (h9 : |pr| ≤ C) :
    ρ * θy * EF + θt * Lg + ρ * kt - mu * ac - ux * S - Φ + pt - mu * py + pr * ux ≤
      (C * Cf + (C * Cf * L3 + C * Cl + C * Kn + C * G + C * V + C + C * G + C * C) + Φc) * (x * (1 + D)) := by
  have t1 := (pm_t h1 h1').1
  have t2 := (pm_t h2 h2').1
  have t3 := (pm_t h3 h3').1
  have t4 := (pm_t h4 h4').2
  have t5 := (pm_t h5 h5').2
  have t6 : -Φ ≤ Φc * x := (neg_le_abs Φ).trans h6
  have t7 : pt ≤ C * ε := (le_abs_self pt).trans h7
  have t8 := (pm_t h8 h4').2
  have t9 := (pm_t h5 h9).1
  have hx0 : 0 ≤ x := hε.trans hx
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD
  have hεD : ε * D ≤ x * D := mul_le_mul_of_nonneg_right hx hD
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = x * (1 + D) := ⟨_, rfl⟩
  have hZ' : Z = x + x * D := by rw [hZ]; ring
  have z1 : ε ≤ Z := by linarith
  have z2 : ε * D ≤ Z := by linarith
  have z3 : x ≤ Z := by linarith
  have hK1 : 0 ≤ C * Cf * L3 + C * Cl + C * Kn + C * G + C * V + C + C * G + C * C := by positivity
  have u1 := mul_le_mul_of_nonneg_left z2 (mul_nonneg hC hCf)
  have u2 := mul_le_mul_of_nonneg_left z1 hK1
  have u3 := mul_le_mul_of_nonneg_left z3 hΦc
  rw [← hZ]
  nlinarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, u1, u2, u3]

private lemma pm_absorb {x Ra s L D : ℝ} (hx : 0 ≤ x) (hRa : 1 ≤ Ra) (hL : 1 ≤ L) (hD : 0 ≤ D) (hxs : x * Ra ≤ s)
    (h1 : 1 ≤ L * Ra * D) : x ≤ L * s * D ∧ x * D ≤ L * s * D := by
  have hLD : 0 ≤ L * D := mul_nonneg (by linarith) hD
  have a : x ≤ L * s * D := by
    calc x ≤ x * (L * Ra * D) := le_mul_of_one_le_right hx h1
      _ = x * Ra * (L * D) := by ring
      _ ≤ s * (L * D) := mul_le_mul_of_nonneg_right hxs hLD
      _ = L * s * D := by ring
  have c : x ≤ s := (le_mul_of_one_le_right hx hRa).trans hxs
  have d : x * D ≤ s * (L * D) := mul_le_mul c (le_mul_of_one_le_left hD hL) hD (hx.trans c)
  exact ⟨a, d.trans (le_of_eq (by ring))⟩

private lemma pm_final {I J θ m D P E w C1 C2 L Ra s x y : ℝ} (hm : 0 < m) (hθ : m ≤ θ) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hRa : 1 ≤ Ra) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxs : x * Ra ≤ s) (hys : y * Ra ≤ s) (h1 : 1 ≤ L * Ra * D) (hw : w ≤ L)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hs1 : C1 * (2 * L ^ 2) * s ≤ 1 / 8) (hs2 : C2 * (2 * L) * s ≤ m / 4)
    (hI : I ≤ J - θ * D + θ * E) (hJ : J ≤ C2 * (x * (1 + D))) (hE : E ≤ 1 / 8 * D + C1 * (y * (w + D)))
    (hP : P ≤ 3 * D + C1 * (y * (w + D))) : I ≤ -(m / 8 * P) := by
  obtain ⟨a1, a2⟩ := pm_absorb hx hRa hL hD hxs h1
  obtain ⟨b1, b2⟩ := pm_absorb hy hRa hL hD hys h1
  have hL0 : 0 ≤ L := by linarith
  have e1 : y * w ≤ L * (L * s * D) := by
    calc y * w ≤ y * L := mul_le_mul_of_nonneg_left hw hy
      _ = L * y := by ring
      _ ≤ L * (L * s * D) := mul_le_mul_of_nonneg_left b1 hL0
  have e2 : y * D ≤ L * (L * s * D) := b2.trans (le_mul_of_one_le_left (hy.trans b1) hL)
  have k : y * (w + D) ≤ 2 * L ^ 2 * s * D := by nlinarith only [e1, e2]
  have e3 : C1 * (y * (w + D)) ≤ 1 / 8 * D := by
    calc C1 * (y * (w + D)) ≤ C1 * (2 * L ^ 2 * s * D) := mul_le_mul_of_nonneg_left k hC1
      _ = C1 * (2 * L ^ 2) * s * D := by ring
      _ ≤ 1 / 8 * D := mul_le_mul_of_nonneg_right hs1 hD
  have k' : x * (1 + D) ≤ 2 * L * s * D := by nlinarith only [a1, a2]
  have e4 : C2 * (x * (1 + D)) ≤ m / 4 * D := by
    calc C2 * (x * (1 + D)) ≤ C2 * (2 * L * s * D) := mul_le_mul_of_nonneg_left k' hC2
      _ = C2 * (2 * L) * s * D := by ring
      _ ≤ m / 4 * D := mul_le_mul_of_nonneg_right hs2 hD
  have f1 : θ * E ≤ θ * (1 / 4 * D) := mul_le_mul_of_nonneg_left (by linarith) (hm.le.trans hθ)
  have f2 : m * D ≤ θ * D := mul_le_mul_of_nonneg_right hθ hD
  have f3 : m / 8 * P ≤ m / 8 * (4 * D) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith only [hI, hJ, e4, f1, f2, f3]

private lemma pm_eta {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m) :
    ∃ η > (0 : ℝ), η ≤ 1 ∧ a * η ≤ 1 / 8 ∧ b * η ≤ m / 4 := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have h1 : 0 < 1 / 8 / (a + 1) := div_pos (by norm_num) ha1
  have h2 : 0 < m / 4 / (b + 1) := div_pos (by linarith) hb1
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (min (1 / 8 / (a + 1)) (m / 4 / (b + 1))) := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; exact lt_min one_pos (lt_min h1 h2)
  have k0 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have k1 : η ≤ 1 / 8 / (a + 1) := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k2 : η ≤ m / 4 / (b + 1) := by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
  have l1 : η * (a + 1) ≤ 1 / 8 := (le_div_iff₀ ha1).mp k1
  have l2 : η * (b + 1) ≤ m / 4 := (le_div_iff₀ hb1).mp k2
  exact ⟨η, h0, k0, by nlinarith only [l1, h0], by nlinarith only [l2, h0]⟩

private lemma pm_small {b : ℝ} {N : ℕ} (hbN : b * (N : ℝ) ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ε * (ε ^ (-b)) ^ N ≤ η := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨ε₀, h0, h⟩ := eps_small hhalf hη
  refine ⟨ε₀, h0, fun ε hε => ?_⟩
  have h1 := eps_R_pow (b := b) hε.1 1 N
  rw [pow_one, Nat.cast_one] at h1
  have h3 : (1 / 2 : ℝ) ≤ 1 - b * (N : ℝ) := by linarith
  have h2 : ε ^ ((1 : ℝ) - b * (N : ℝ)) ≤ ε ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε.1 (hε.2.trans h0.2.le) h3
  rw [h1]
  exact h2.trans (h ε hε)

private lemma pm_y {ε R : ℝ} (hε : 0 ≤ ε) (hR : 1 ≤ R) (q A : ℕ) (hs : ε * R ^ (q + 1 + A) ≤ 1) :
    ε ^ 2 * R ^ (2 * q) * R ^ A ≤ ε * R ^ (q + 1 + A) := by
  have hR0 : 0 ≤ R := by linarith
  have h0 : 0 ≤ ε * R ^ (q + 1 + A) := mul_nonneg hε (pow_nonneg hR0 _)
  calc ε ^ 2 * R ^ (2 * q) * R ^ A = ε ^ 2 * R ^ (2 * q + A) := by rw [mul_assoc, ← pow_add]
    _ ≤ ε ^ 2 * R ^ (2 * (q + 1 + A)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (sq_nonneg _)
    _ = (ε * R ^ (q + 1 + A)) * (ε * R ^ (q + 1 + A)) := by ring
    _ ≤ 1 * (ε * R ^ (q + 1 + A)) := mul_le_mul_of_nonneg_right hs h0
    _ = ε * R ^ (q + 1 + A) := one_mul _

/-! ### The entropy production and the flux as real numbers -/

private lemma pm_low {Kn X : ℝ} (hKn : 1 ≤ Kn) (hX : 0 < X) {g : Vec3 → ℝ} (hg : VelFin g) (hD : entProd g ≠ ⊤)
    (h1 : Kn⁻¹ ≤ dens g) (h2 : Kn⁻¹ ≤ bulkRadius g) (h : ENNReal.ofReal X⁻¹ ≤ entProd (bulkScale g)) :
    1 ≤ Kn ^ 3 * X * (entProd g).toReal := by
  have hK : 0 < Kn := by linarith
  have hi : 0 < Kn⁻¹ := inv_pos.mpr hK
  have hρ : 0 < dens g := hi.trans_le h1
  have hw : 0 ≤ dens g ^ 2 * bulkRadius g := mul_nonneg (sq_nonneg _) (bulkRadius_nonneg g)
  have e : ENNReal.ofReal (dens g ^ 2 * bulkRadius g * X⁻¹) ≤ entProd g := by
    calc ENNReal.ofReal (dens g ^ 2 * bulkRadius g * X⁻¹)
        = ENNReal.ofReal (dens g ^ 2 * bulkRadius g) * ENNReal.ofReal X⁻¹ := ENNReal.ofReal_mul hw
      _ ≤ ENNReal.ofReal (dens g ^ 2 * bulkRadius g) * entProd (bulkScale g) := mul_le_mul' le_rfl h
      _ = entProd g := (entProd_bulkScale hg hρ).symm
  have e2 : dens g ^ 2 * bulkRadius g * X⁻¹ ≤ (entProd g).toReal := (ENNReal.ofReal_le_iff_le_toReal hD).mp e
  have e3 : Kn⁻¹ ^ 2 * Kn⁻¹ ≤ dens g ^ 2 * bulkRadius g :=
    mul_le_mul (pow_le_pow_left₀ hi.le h1 2) h2 hi.le (sq_nonneg _)
  have e4 : Kn⁻¹ ^ 2 * Kn⁻¹ * X⁻¹ ≤ (entProd g).toReal :=
    (mul_le_mul_of_nonneg_right e3 (inv_nonneg.mpr hX.le)).trans e2
  have a : Kn * Kn⁻¹ = 1 := mul_inv_cancel₀ hK.ne'
  have b : X * X⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have e5 : Kn ^ 3 * X * (Kn⁻¹ ^ 2 * Kn⁻¹ * X⁻¹) = 1 := by
    have e6 : Kn ^ 3 * X * (Kn⁻¹ ^ 2 * Kn⁻¹ * X⁻¹) = (Kn * Kn⁻¹) ^ 3 * (X * X⁻¹) := by ring
    rw [e6, a, b]
    norm_num
  have e7 : 0 ≤ Kn ^ 3 * X := mul_nonneg (pow_nonneg hK.le 3) hX.le
  have e8 := mul_le_mul_of_nonneg_left e4 e7
  rwa [e5] at e8

private lemma pm_flux {C : ℝ} (hC : 1 ≤ C) {g : Vec3 → ℝ} (hD : entProd g ≠ ⊤)
    (h : ENNReal.ofReal (dens g * |entFlux g|) ≤
      ENNReal.ofReal C * (entProd g + ENNReal.ofReal (dens g ^ 2 * bulkRadius g))) :
    dens g * |entFlux g| ≤ C * ((entProd g).toReal + dens g ^ 2 * bulkRadius g) := by
  have hC0 : 0 ≤ C := by linarith
  have hw : 0 ≤ dens g ^ 2 * bulkRadius g := mul_nonneg (sq_nonneg _) (bulkRadius_nonneg g)
  have hD' : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  have e : ENNReal.ofReal C * (entProd g + ENNReal.ofReal (dens g ^ 2 * bulkRadius g)) =
      ENNReal.ofReal (C * ((entProd g).toReal + dens g ^ 2 * bulkRadius g)) := by
    rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_add hD' hw, ENNReal.ofReal_toReal hD]
  rw [e] at h
  have hn : 0 ≤ C * ((entProd g).toReal + dens g ^ 2 * bulkRadius g) := mul_nonneg hC0 (add_nonneg hD' hw)
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp h

/-! ### The integral of `𝖩` for near gas -/

private lemma pm_jint (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) {m B K' : ℝ} (hm : 0 < m) {Kn : ℝ} (hKn : 1 ≤ Kn)
    {b δ : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ)
      (Y : ℝ → ℝ → ℝ), IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ),
        VelFin g → entProd g ≠ ⊤ → (F.hat Y t x y').Adm m B K' q b δ ε → velEnt g (F.hat Y t x y').gas < 1 →
        dens g ≤ Kn → bulkRadius g ≤ Kn →
          (∫ v, F.jRate Y t x y' g v) ≤ C * (ε * (ε ^ (-b)) ^ (q + 1) * (1 + (entProd g).toReal)) := by
  obtain ⟨m1, hm1, C, hC, hco⟩ := pm_coef K c C₀ q K₀
  obtain ⟨Cf, hCf, hfl⟩ := flux_bound H
  obtain ⟨Cφ, hCφ, hph⟩ := phiRate_le K c C₀ q K₀ hδ
  obtain ⟨Cm, hCm, ε1, hε1, hmo⟩ := loc_moments (B := B) hm K' q hb hbq
  obtain ⟨Cl, hCl, ε2, hε2, hlog⟩ := pm_log (B := B) hm K' q hb hbq
  have hC0 : 0 ≤ C := by linarith
  have hCf0 : 0 ≤ Cf := by linarith
  have hCφ0 : 0 ≤ Cφ := by linarith
  have hCm0 : 0 ≤ Cm := by linarith
  have hCl0 : 0 ≤ Cl := by linarith
  have hKn0 : 0 ≤ Kn := by linarith
  have hL3 : 0 ≤ Kn ^ 2 * Kn := by positivity
  have hG : 0 ≤ 2 * Cm + Kn * C := by positivity
  have hV : 0 ≤ (1 + C) ^ 2 * (2 * Cm) := by positivity
  have hΦc : 0 ≤ Cφ * (3 + Kn + 2 * Cm) * (2 * Cm) := by positivity
  refine ⟨C * Cf + (C * Cf * (Kn ^ 2 * Kn) + C * Cl + C * Kn + C * (2 * Cm + Kn * C) + C * ((1 + C) ^ 2 * (2 * Cm)) + C
      + C * (2 * Cm + Kn * C) + C * C) + Cφ * (3 + Kn + 2 * Cm) * (2 * Cm), by positivity, min ε1 ε2,
    ⟨lt_min hε1.1 hε2.1, (min_le_left _ _).trans_lt hε1.2⟩, ?_⟩
  intro ε hε T U F r Y hF t ht x y' g hg hD hA hv hρ hr
  have hεa : ε ∈ Ioc (0 : ℝ) ε1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεb : ε ∈ Ioc (0 : ℝ) ε2 := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have he0 : 0 ≤ ε := hε.1.le
  have he1 : ε ≤ 1 := hεa.2.trans hε1.2.le
  have hR1 : 1 ≤ ε ^ (-b) := one_le_R hb.le ⟨hε.1, he1⟩
  have hR0 : 0 ≤ ε ^ (-b) := by linarith
  obtain ⟨⟨_, _, hu, hpr⟩, hθy, hθt, hkt, hac, hux, hpt, hpy⟩ := hco b δ T ε U F r Y hF t ht x y'
  obtain ⟨_, _, _, hM, _⟩ := hmo ε hεa δ _ hA g hg
  have M : (∫ v, ang v ^ 2 * g v) ≤ 2 * Cm := by
    have h := mul_le_mul_of_nonneg_left hv.le hCm0
    refine hM.trans ?_
    nlinarith only [h]
  have hρ0 : 0 ≤ dens g := tb_dens_nonneg hg.nonneg
  have hρa : |dens g| ≤ Kn := by rw [abs_of_nonneg hρ0]; exact hρ
  have hmf : |massFlux g| ≤ 2 * Cm := (pm_massFlux hg).trans M
  have hmu : |massFlux g - dens g * F.u t (Y t x)| ≤ 2 * Cm + Kn * C := by
    obtain ⟨p1, p2⟩ := pm_t hρa hu
    obtain ⟨n1, n2⟩ := abs_le.mp hmf
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hS : |∫ v : Vec3, (v 0 - F.u t (Y t x)) ^ 2 * g v| ≤ (1 + C) ^ 2 * (2 * Cm) := by
    have h : |∫ v : Vec3, (v 0 - F.u t (Y t x)) ^ 2 * g v| ≤ (1 + C) ^ 2 * ∫ v, ang v ^ 2 * g v :=
      pm_int_le (Φ := fun v : Vec3 => (v 0 - F.u t (Y t x)) ^ 2) hg
        fun v => pm_sq_point (pm_coord_le v) hu (pm_one_le_ang v)
    exact h.trans (mul_le_mul_of_nonneg_left M (sq_nonneg _))
  have hw : dens g ^ 2 * bulkRadius g ≤ Kn ^ 2 * Kn :=
    mul_le_mul (pow_le_pow_left₀ hρ0 hρ 2) hr (bulkRadius_nonneg g) (sq_nonneg _)
  have hfl' : |dens g * entFlux g| ≤ Cf * ((entProd g).toReal + Kn ^ 2 * Kn) := by
    rw [abs_mul, abs_of_nonneg hρ0]
    exact (pm_flux hCf hD (hfl g hg)).trans (mul_le_mul_of_nonneg_left (by linarith only [hw]) hCf0)
  have hct : 0 ≤ c * t := mul_nonneg (pm_c hF) ht.1
  have hexp : Real.exp (-(c * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxq : ε * (ε ^ (-b)) ^ q ≤ ε * (ε ^ (-b)) ^ (q + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (Nat.le_succ q)) he0
  have hx0 : 0 ≤ ε * (ε ^ (-b)) ^ (q + 1) := mul_nonneg he0 (pow_nonneg hR0 _)
  have hεx : ε ≤ ε * (ε ^ (-b)) ^ (q + 1) := le_mul_of_one_le_right he0 (one_le_pow₀ hR1)
  have hΦ : |∫ v, g v * F.phiRate Y t x y' g v| ≤
      Cφ * (3 + Kn + 2 * Cm) * (2 * Cm) * (ε * (ε ^ (-b)) ^ (q + 1)) := by
    have e : (∫ v, g v * F.phiRate Y t x y' g v) = ∫ v, F.phiRate Y t x y' g v * g v :=
      integral_congr_ae (Eventually.of_forall fun v => mul_comm (g v) (F.phiRate Y t x y' g v))
    have hp : ∀ v, |F.phiRate Y t x y' g v| ≤
        Cφ * (3 + Kn + 2 * Cm) * (ε * (ε ^ (-b)) ^ (q + 1)) * ang v ^ 2 := fun v =>
      pm_phi_point hCφ0 he0 he1 (pow_nonneg hR0 q) hexp (pm_one_le_ang v) (pm_coord_le v) hρa hmf hxq
        (hph b T ε U F r Y hF t ht x y' g v)
    have hn : 0 ≤ Cφ * (3 + Kn + 2 * Cm) * (ε * (ε ^ (-b)) ^ (q + 1)) :=
      mul_nonneg (mul_nonneg hCφ0 (by linarith)) hx0
    rw [e]
    calc |∫ v, F.phiRate Y t x y' g v * g v|
        ≤ Cφ * (3 + Kn + 2 * Cm) * (ε * (ε ^ (-b)) ^ (q + 1)) * ∫ v, ang v ^ 2 * g v := pm_int_le hg hp
      _ ≤ Cφ * (3 + Kn + 2 * Cm) * (ε * (ε ^ (-b)) ^ (q + 1)) * (2 * Cm) := mul_le_mul_of_nonneg_left M hn
      _ = Cφ * (3 + Kn + 2 * Cm) * (2 * Cm) * (ε * (ε ^ (-b)) ^ (q + 1)) := by ring
  have hlg : |∫ v, g v * Real.log (g v)| ≤ Cl := hlog ε hεb δ _ hA g hg hv
  obtain ⟨_, _, hint⟩ := jRate_integral (Y := Y) hF ht x y' hg
  rw [hint]
  exact pm_sum hC0 hCf0 hCl0 hKn0 hL3 hG hV hΦc he0 hεx ENNReal.toReal_nonneg hθy hfl' hθt hlg hkt hρa hac hmu hux hS
    hΦ hpt hpy hpr

/-! ### The two statements -/

/-- Outside of the set `S`: there `ψ = 0`, all derivatives of the parameters are zero, and `𝖨 = -θ̄ 𝔇`. -/
theorem point_out {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} (hF : IsApprox k T ε U F r)
    (hY : IsMassMap F (T / ε) Y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x y' : ℝ}
    (hS : ¬ MixNear (k.C₁ T) ε x y') (g : Vec3 → ℝ) :
    F.iRate Y t x y' g = -(F.θ t y' * (entProd g).toReal) ∧ (F.hat Y t x y').ψ = 0 := by
  obtain ⟨K, c, C₀, q, K₀, b, δ⟩ := k
  have hfar := po_side hF hY ht hS
  obtain ⟨hj, hψ⟩ := po_zero hF hY ht hfar g
  exact ⟨po_rate hF ht hj hψ, hψ⟩

/-- Near gas with much dissipation: `𝖾 < κ₀` and `𝔇(g) ≥ R^{-A}` for the normal function `g`. -/
theorem point_much (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ κ₁ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ A : ℕ, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ c₁ > (0 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), VelFin g → entProd g ≠ ⊤ →
          velEnt g (F.hat Y t x y').gas < κ₁ → ENNReal.ofReal ((ε ^ (-b)) ^ A)⁻¹ ≤ entProd (bulkScale g) →
            F.iRate Y t x y' g ≤ -(c₁ * (prodψ (F.hat Y t x y').ψ g).toReal) := by
  obtain ⟨m, hm, B, K', hadm⟩ := hat_adm K c C₀ q K₀
  obtain ⟨κ₀, hκ, δ₀, hδ₀, Kn, hKn, hnear⟩ := loc_near (B := B) hm
  obtain ⟨m1, hm1, Cc, hCc, hco⟩ := pm_coef K c C₀ q K₀
  refine ⟨κ₀, hκ, δ₀, hδ₀, fun A => ?_⟩
  have hN : (0 : ℝ) < ((q + 1 + A : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N : (0 : ℝ) < 2 * ((q + 1 + A : ℕ) : ℝ) := mul_pos two_pos hN
  refine ⟨1 / (2 * ((q + 1 + A : ℕ) : ℝ)), one_div_pos.mpr h2N, fun b hb δ hδ => ?_⟩
  have hbN : b * ((q + 1 + A : ℕ) : ℝ) ≤ 1 / 2 := by
    have h := (le_div_iff₀ h2N).mp hb.2
    linarith
  have hqN : (q : ℝ) ≤ ((q + 1 + A : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hbq : b * (q : ℝ) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hqN hb.1.le).trans hbN
  obtain ⟨εn, hεn, hnear'⟩ := hnear K' q b hb.1 hbq
  obtain ⟨C1, hC1, hcmp⟩ := prod_compare (B := B) hm K' q hb.1 hbq
  obtain ⟨C2, hC2, εj, hεj, hJ⟩ := pm_jint H K c C₀ q K₀ (B := B) (K' := K') hm hKn hb.1 hbq hδ.1
  have hKn0 : 0 ≤ Kn := by linarith
  have hC10 : 0 ≤ C1 := by linarith
  have hC20 : 0 ≤ C2 := hC2
  have hL : 1 ≤ Kn ^ 3 := one_le_pow₀ hKn
  have hL0 : 0 ≤ Kn ^ 3 := pow_nonneg hKn0 3
  have ha0 : 0 ≤ C1 * (2 * (Kn ^ 3) ^ 2) := by positivity
  have hb0 : 0 ≤ C2 * (2 * Kn ^ 3) := by positivity
  obtain ⟨η, hη, hη1, hηa, hηb⟩ := pm_eta ha0 hb0 hm1
  obtain ⟨εs, hεs, hsm⟩ := pm_small hbN hη
  refine ⟨m1 / 8, by linarith, min εn (min εj εs),
    ⟨lt_min hεn.1 (lt_min hεj.1 hεs.1), (min_le_left _ _).trans_lt hεn.2⟩, ?_⟩
  intro ε hε T U F r Y hF t ht x y' g hg hD hv hlow
  have hε1 : ε ∈ Ioc (0 : ℝ) εn := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε2 : ε ∈ Ioc (0 : ℝ) εj := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε3 : ε ∈ Ioc (0 : ℝ) εs := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have he0 : 0 ≤ ε := hε.1.le
  have he1 : ε ≤ 1 := hε1.2.trans hεn.2.le
  have hR1 : 1 ≤ ε ^ (-b) := one_le_R hb.1.le ⟨hε.1, he1⟩
  have hR0 : 0 < ε ^ (-b) := by linarith
  have hA := hadm b δ T ε U F r Y hF t ht x y'
  obtain ⟨⟨r1, r2⟩, ⟨s1, s2⟩, _, _⟩ := hnear' ε hε1 δ hδ _ hA g hg hv
  obtain ⟨_, hP, _, hQ⟩ := hcmp ε ⟨hε.1, he1⟩ δ _ hA g hg hD
  have hj := hJ ε hε2 T U F r Y hF t ht x y' g hg hD hA (hv.trans hκ.2) r2 s2
  obtain ⟨⟨hθ, _, _, _⟩, _⟩ := hco b δ T ε U F r Y hF t ht x y'
  have hI := pm_split Y hF ht x y' hg hD
  have hone := pm_low hKn (pow_pos hR0 A) hg hD r1 s1 hlow
  have hρ0 : 0 ≤ dens g := tb_dens_nonneg hg.nonneg
  have hw : dens g ^ 2 * bulkRadius g ≤ Kn ^ 3 :=
    (mul_le_mul (pow_le_pow_left₀ hρ0 r2 2) s2 (bulkRadius_nonneg g) (sq_nonneg _)).trans (le_of_eq (by ring))
  have hs := hsm ε hε3
  have hxs : ε * (ε ^ (-b)) ^ (q + 1) * (ε ^ (-b)) ^ A ≤ ε * (ε ^ (-b)) ^ (q + 1 + A) := by
    rw [mul_assoc, ← pow_add]
  have hys := pm_y he0 hR1 q A (hs.trans hη1)
  have k1 : C1 * (2 * (Kn ^ 3) ^ 2) * (ε * (ε ^ (-b)) ^ (q + 1 + A)) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hs ha0).trans hηa
  have k2 : C2 * (2 * Kn ^ 3) * (ε * (ε ^ (-b)) ^ (q + 1 + A)) ≤ m1 / 4 :=
    (mul_le_mul_of_nonneg_left hs hb0).trans hηb
  have hQ' : |∫ v, Q g v * (F.hat Y t x y').ψ v| ≤ 1 / 8 * (entProd g).toReal +
      C1 * (ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g + (entProd g).toReal)) :=
    hQ.trans (le_of_eq (by ring))
  have hP' : (prodψ (F.hat Y t x y').ψ g).toReal ≤ 3 * (entProd g).toReal +
      C1 * (ε ^ 2 * (ε ^ (-b)) ^ (2 * q) * (dens g ^ 2 * bulkRadius g + (entProd g).toReal)) :=
    hP.trans (le_of_eq (by ring))
  exact pm_final hm1 hθ ENNReal.toReal_nonneg hL (one_le_pow₀ hR1) (mul_nonneg he0 (pow_nonneg hR0.le _))
    (mul_nonneg (sq_nonneg _) (pow_nonneg hR0.le _)) hxs hys hone hw hC10 hC20 k1 k2 hI hj hQ' hP'

end HilbertExpansion

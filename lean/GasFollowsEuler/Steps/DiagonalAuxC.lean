-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.DiagonalAux

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Helpers for the global diagonal system, part C

The change from the characteristic coordinates `(a, b)`, `a ≤ b`, to `(t, y)`, `t ≥ 0`: it is a bijection, and the inverse
is smooth up to the boundary.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter

open scoped Topology ContDiff

theorem mul_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {C u v : ℝ} (huv : u ≤ v) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ Icc u v, C ≤ f' x) : C * (v - u) ≤ f v - f u := by
  refine (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) u (left_mem_Icc.2 huv) v
    (right_mem_Icc.2 huv) huv
  rw [(hd x).deriv]
  exact hC x (interior_subset hx)

theorem lt_of_hasDerivAt_pos {f f' : ℝ → ℝ} {u v : ℝ} (huv : u < v) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hC : ∀ x ∈ Icc u v, 0 < f' x) : f u < f v := by
  refine strictMonoOn_of_deriv_pos (convex_Icc u v) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv
  rw [(hd x).deriv]
  exact hC x (interior_subset hx)

/-- The time `T` and the place `Y` as functions of the two characteristic labels, with speed `c`. -/
structure CharCoord (c T Y P N : ℝ × ℝ → ℝ) (δ V : ℝ) : Prop where
  smoothT : ContDiff ℝ ∞ T
  smoothY : ContDiff ℝ ∞ Y
  contP : Continuous P
  contN : Continuous N
  contc : Continuous c
  Ta : ∀ a b, HasDerivAt (fun x => T (x, b)) (-N (a, b)) a
  Tb : ∀ a b, HasDerivAt (fun x => T (a, x)) (P (a, b)) b
  Ya : ∀ a b, HasDerivAt (fun x => Y (x, b)) (c (a, b) * N (a, b)) a
  Yb : ∀ a b, HasDerivAt (fun x => Y (a, x)) (c (a, b) * P (a, b)) b
  T0 : ∀ a, T (a, a) = 0
  Y0 : ∀ a, Y (a, a) = a
  δpos : 0 < δ
  cpos : ∀ z, 0 < c z
  cV : ∀ z, c z ≤ V
  Pδ : ∀ a b, a ≤ b → δ ≤ P (a, b)
  Nδ : ∀ a b, a ≤ b → δ ≤ N (a, b)

/-- The derivative of the coordinate change, as an invertible map. -/
noncomputable def charCLE (c p n : ℝ) (hc : 0 < c) (hp : 0 < p) (hn : 0 < n) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse ((lin2 (-n) p).prod (lin2 (c * n) (c * p)))
    ((lin2 (-(1 / (2 * n))) (1 / (2 * c * n))).prod (lin2 (1 / (2 * p)) (1 / (2 * c * p))))
    (fun z => by
      ext
      · simp only [ContinuousLinearMap.prod_apply, lin2_apply]; field_simp; ring
      · simp only [ContinuousLinearMap.prod_apply, lin2_apply]; field_simp; ring)
    (fun z => by
      ext
      · simp only [ContinuousLinearMap.prod_apply, lin2_apply]; field_simp; ring
      · simp only [ContinuousLinearMap.prod_apply, lin2_apply]; field_simp; ring)

namespace CharCoord

variable {c T Y P N : ℝ × ℝ → ℝ} {δ V : ℝ}

theorem T_mono (h : CharCoord c T Y P N δ V) {a b b' : ℝ} (hab : a ≤ b) (hb : b ≤ b') :
    δ * (b' - b) ≤ T (a, b') - T (a, b) :=
  mul_sub_le_of_hasDerivAt (f := fun x => T (a, x)) hb (h.Tb a) fun x hx => h.Pδ a x (hab.trans hx.1)

theorem T_anti (h : CharCoord c T Y P N δ V) {a a' b : ℝ} (ha : a ≤ a') (hab : a' ≤ b) :
    δ * (a' - a) ≤ T (a, b) - T (a', b) := by
  have h1 := mul_sub_le_of_hasDerivAt (f := fun x => -T (x, b)) (f' := fun x => N (x, b)) (C := δ) ha
    (fun x => by simpa using! (h.Ta x b).neg) fun x hx => h.Nδ x b (hx.2.trans hab)
  linarith

theorem T_ge (h : CharCoord c T Y P N δ V) {a b : ℝ} (hab : a ≤ b) : δ * (b - a) ≤ T (a, b) := by
  have h1 := h.T_mono le_rfl hab
  rw [h.T0] at h1
  linarith

theorem T_nonneg (h : CharCoord c T Y P N δ V) {a b : ℝ} (hab : a ≤ b) : 0 ≤ T (a, b) :=
  (mul_nonneg h.δpos.le (sub_nonneg.2 hab)).trans (h.T_ge hab)

theorem Y_lt_right (h : CharCoord c T Y P N δ V) {a b b' : ℝ} (hab : a ≤ b) (hb : b < b') : Y (a, b) < Y (a, b') :=
  lt_of_hasDerivAt_pos (f := fun x => Y (a, x)) hb (h.Yb a) fun x hx =>
    mul_pos (h.cpos _) (h.δpos.trans_le (h.Pδ a x (hab.trans hx.1)))

theorem Y_lt_left (h : CharCoord c T Y P N δ V) {a a' b : ℝ} (ha : a < a') (hab : a' ≤ b) : Y (a, b) < Y (a', b) :=
  lt_of_hasDerivAt_pos (f := fun x => Y (x, b)) ha (fun x => h.Ya x b) fun x hx =>
    mul_pos (h.cpos _) (h.δpos.trans_le (h.Nδ x b (hx.2.trans hab)))

theorem Y_bounds (h : CharCoord c T Y P N δ V) {a b : ℝ} (hab : a ≤ b) :
    a ≤ Y (a, b) ∧ Y (a, b) ≤ a + V * T (a, b) := by
  have hP : ∀ x ∈ Icc a b, 0 ≤ P (a, x) := fun x hx => h.δpos.le.trans (h.Pδ a x hx.1)
  have h1 := mul_sub_le_of_hasDerivAt (f := fun x => Y (a, x)) (C := 0) hab (h.Yb a) fun x hx =>
    mul_nonneg (h.cpos _).le (hP x hx)
  have h2 := mul_sub_le_of_hasDerivAt (f := fun x => V * T (a, x) - Y (a, x)) (C := 0) hab
    (fun x => ((h.Tb a x).const_mul V).sub (h.Yb a x)) fun x hx => by
      have := mul_le_mul_of_nonneg_right (h.cV (a, x)) (hP x hx)
      linarith
  simp only [h.T0, h.Y0] at h1 h2
  constructor <;> linarith

theorem inj_aux (h : CharCoord c T Y P N δ V) {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b') (ha : a < a')
    (hT : T (a, b) = T (a', b')) : Y (a, b) < Y (a', b') := by
  have h1 := h.T_anti ha.le hab'
  have h2 : 0 < δ * (a' - a) := mul_pos h.δpos (sub_pos.2 ha)
  have hb : b < b' := by
    by_contra hcon
    have h3 := h.T_mono (ha.le.trans hab') (not_lt.1 hcon)
    have h4 : 0 ≤ δ * (b - b') := mul_nonneg h.δpos.le (sub_nonneg.2 (not_lt.1 hcon))
    linarith
  exact (h.Y_lt_right hab hb).trans (h.Y_lt_left ha hab')

theorem inj (h : CharCoord c T Y P N δ V) {z z' : ℝ × ℝ} (hz : z.1 ≤ z.2) (hz' : z'.1 ≤ z'.2) (hT : T z = T z')
    (hY : Y z = Y z') : z = z' := by
  obtain ⟨a, b⟩ := z
  obtain ⟨a', b'⟩ := z'
  simp only at hz hz'
  rcases lt_trichotomy a a' with ha | ha | ha
  · exact absurd hY (h.inj_aux hz hz' ha hT).ne
  · subst ha
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact absurd hY (h.Y_lt_right hz hb).ne
    · rw [hb]
    · exact absurd hY.symm (h.Y_lt_right hz' hb).ne
  · exact absurd hY.symm (h.inj_aux hz' hz ha hT.symm).ne

/-- Near a point of the half plane `a ≤ b` a nonnegative time forces `a ≤ b`. -/
theorem side (h : CharCoord c T Y P N δ V) {z₀ : ℝ × ℝ} (hz₀ : z₀.1 ≤ z₀.2) :
    ∀ᶠ z in 𝓝 z₀, 0 ≤ T z → z.1 ≤ z.2 := by
  rcases hz₀.lt_or_eq with hlt | heq
  · filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with z hz _
    exact le_of_lt hz
  · have hP : 0 < P z₀ := h.δpos.trans_le (h.Pδ z₀.1 z₀.2 hz₀)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((isOpen_lt continuous_const h.contP).mem_nhds hP)
    filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz hTz
    by_contra hcon
    rw [not_le] at hcon
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hz
    have h1 := lt_of_hasDerivAt_pos (f := fun x => T (z.1, x)) hcon (h.Tb z.1) fun x hx => by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨hz.1, by simp only; linarith [hx.1, hz.2.1], by simp only; linarith [hx.2, hz.1.2]⟩
    simp only [h.T0] at h1
    exact absurd hTz (not_le.2 h1)

/-- The local smooth inverse. -/
theorem exists_local (h : CharCoord c T Y P N δ V) {z₀ : ℝ × ℝ} (hz₀ : z₀.1 ≤ z₀.2) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ ψ (T z₀, Y z₀) ∧
      HasFDerivAt ψ ((lin2 (-(1 / (2 * N z₀))) (1 / (2 * c z₀ * N z₀))).prod
        (lin2 (1 / (2 * P z₀)) (1 / (2 * c z₀ * P z₀)))) (T z₀, Y z₀) ∧
      ∀ᶠ w in 𝓝 (T z₀, Y z₀), 0 ≤ w.1 → (ψ w).1 ≤ (ψ w).2 ∧ T (ψ w) = w.1 ∧ Y (ψ w) = w.2 := by
  have hP : 0 < P z₀ := h.δpos.trans_le (h.Pδ z₀.1 z₀.2 hz₀)
  have hN : 0 < N z₀ := h.δpos.trans_le (h.Nδ z₀.1 z₀.2 hz₀)
  have hTd := diag_strict h.Ta h.Tb h.contN.neg h.contP z₀
  have hYd := diag_strict h.Ya h.Yb (h.contc.mul h.contN) (h.contc.mul h.contP) z₀
  have hd : HasStrictFDerivAt (fun z => (T z, Y z)) (charCLE (c z₀) (P z₀) (N z₀) (h.cpos z₀) hP hN : _ →L[ℝ] _) z₀ :=
    hTd.prodMk hYd
  have hsm : ContDiffAt ℝ ∞ (fun z => (T z, Y z)) z₀ := (h.smoothT.prodMk h.smoothY).contDiffAt
  refine ⟨hd.localInverse, hsm.to_localInverse hd.hasFDerivAt (by simp), hd.to_localInverse.hasFDerivAt, ?_⟩
  filter_upwards [hd.eventually_right_inverse, hd.localInverse_tendsto.eventually (h.side hz₀)] with w hw1 hw2 hw0
  have e1 : T (hd.localInverse _ _ _ w) = w.1 := congrArg Prod.fst hw1
  exact ⟨hw2 (e1.symm ▸ hw0), e1, congrArg Prod.snd hw1⟩

/-- Every point `(t, y)` with `t ≥ 0` is the meeting point of two characteristics. -/
theorem surj (h : CharCoord c T Y P N δ V) {w : ℝ × ℝ} (hw : 0 ≤ w.1) :
    ∃ z : ℝ × ℝ, z.1 ≤ z.2 ∧ T z = w.1 ∧ Y z = w.2 := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z => (T z, Y z)
  have hΦ : Continuous Φ := h.smoothT.continuous.prodMk h.smoothY.continuous
  let D : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hD : IsClosed D := isClosed_le continuous_fst continuous_snd
  have hV : 0 < V := (h.cpos 0).trans_le (h.cV 0)
  set R := dist (Φ 0) w with hR
  have hR0 : 0 ≤ R := dist_nonneg
  -- the sublevel set is bounded
  have hbd : ∀ z ∈ D, dist (Φ z) w ≤ R →
      z ∈ Icc (w.2 - R - V * (w.1 + R)) (w.2 + R) ×ˢ Icc (w.2 - R - V * (w.1 + R)) (w.2 + R + (w.1 + R) / δ) := by
    intro z hz hzR
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hzR
    obtain ⟨⟨_, h2⟩, h3, h4⟩ := hzR
    simp only [Φ] at h2 h3 h4
    have h5 := h.Y_bounds hz
    have h6 := h.T_ge hz
    have h7 : V * T z ≤ V * (w.1 + R) := mul_le_mul_of_nonneg_left (by linarith) hV.le
    have h8 : z.2 - z.1 ≤ (w.1 + R) / δ := by
      rw [le_div_iff₀ h.δpos]
      have : δ * (z.2 - z.1) ≤ T z := h6
      linarith
    have h9 : z.1 ≤ Y z := h5.1
    have h10 : Y z ≤ z.1 + V * T z := h5.2
    have hz' : z.1 ≤ z.2 := hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hcont : ContinuousOn (fun z => dist (Φ z) w) D := (hΦ.dist continuous_const).continuousOn
  obtain ⟨z₀, hz₀, hmin⟩ := hcont.exists_isMinOn' hD (x₀ := (0 : ℝ × ℝ)) (le_refl (0 : ℝ)) (by
    rw [eventually_inf_principal]
    filter_upwards [(isCompact_Icc.prod isCompact_Icc).compl_mem_cocompact (s :=
      Icc (w.2 - R - V * (w.1 + R)) (w.2 + R) ×ˢ Icc (w.2 - R - V * (w.1 + R)) (w.2 + R + (w.1 + R) / δ))] with z hz hzD
    by_contra hcon
    exact hz (hbd z hzD (not_le.1 hcon).le))
  by_cases heq : Φ z₀ = w
  · exact ⟨z₀, hz₀, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  exfalso
  have hpos : 0 < dist (Φ z₀) w := dist_pos.2 heq
  obtain ⟨ψ, _, _, hψ⟩ := h.exists_local hz₀
  let γ : ℝ → ℝ × ℝ := fun e => (T z₀ + e * (w.1 - T z₀), Y z₀ + e * (w.2 - Y z₀))
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (T z₀, Y z₀)) := by
    have h1 : Continuous γ := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [γ] using! h2
  have hlt1 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨e, he1, he2, he0⟩ := ((hγ.eventually hψ).and (hlt1.and self_mem_nhdsWithin)).exists
  have he0' : 0 < e := he0
  have hγ0 : 0 ≤ (γ e).1 := by
    have h1 : 0 ≤ T z₀ := h.T_nonneg hz₀
    have h2 : (γ e).1 = (1 - e) * T z₀ + e * w.1 := by simp only [γ]; ring
    rw [h2]
    exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg he0'.le hw)
  obtain ⟨h1, h2, h3⟩ := he1 hγ0
  have hle : dist (Φ z₀) w ≤ dist (Φ (ψ (γ e))) w := hmin h1
  have hval : dist (Φ (ψ (γ e))) w = (1 - e) * dist (Φ z₀) w := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Φ, h2, h3, γ, Real.dist_eq]
    rw [mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 - e)]
    congr 1
    · rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e), ← abs_mul]
      congr 1; ring
    · rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e), ← abs_mul]
      congr 1; ring
  rw [hval] at hle
  nlinarith

/-- The inverse of the coordinate change on `t ≥ 0`. -/
theorem exists_inverse (h : CharCoord c T Y P N δ V) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Ψ (Ici 0 ×ˢ univ) ∧ (∀ y, Ψ (0, y) = (y, y)) ∧
      ∀ w : ℝ × ℝ, 0 ≤ w.1 → 0 < P (Ψ w) ∧ 0 < N (Ψ w) ∧
        HasFDerivWithinAt Ψ ((lin2 (-(1 / (2 * N (Ψ w)))) (1 / (2 * c (Ψ w) * N (Ψ w)))).prod
          (lin2 (1 / (2 * P (Ψ w))) (1 / (2 * c (Ψ w) * P (Ψ w))))) (Ici 0 ×ˢ univ) w := by
  have hex : ∀ w : ℝ × ℝ, ∃ z : ℝ × ℝ, 0 ≤ w.1 → z.1 ≤ z.2 ∧ T z = w.1 ∧ Y z = w.2 := by
    intro w
    by_cases hw : 0 ≤ w.1
    · obtain ⟨z, hz⟩ := h.surj hw
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hw' => absurd hw' hw⟩
  choose Ψ hΨ using hex
  have hloc : ∀ w : ℝ × ℝ, 0 ≤ w.1 → ∃ ψ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ ψ w ∧
      HasFDerivAt ψ ((lin2 (-(1 / (2 * N (Ψ w)))) (1 / (2 * c (Ψ w) * N (Ψ w)))).prod
          (lin2 (1 / (2 * P (Ψ w))) (1 / (2 * c (Ψ w) * P (Ψ w))))) w ∧
      Ψ =ᶠ[𝓝[Ici 0 ×ˢ univ] w] ψ ∧ Ψ w = ψ w := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hΨ w hw
    obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := h.exists_local h1
    have hw' : (T (Ψ w), Y (Ψ w)) = w := by rw [h2, h3]
    rw [hw'] at hψ1 hψ2 hψ3
    have hev : Ψ =ᶠ[𝓝[Ici 0 ×ˢ univ] w] ψ := by
      filter_upwards [nhdsWithin_le_nhds hψ3, self_mem_nhdsWithin] with w' hw1 hw2
      have hw3 : 0 ≤ w'.1 := hw2.1
      obtain ⟨k1, k2, k3⟩ := hw1 hw3
      obtain ⟨l1, l2, l3⟩ := hΨ w' hw3
      exact h.inj l1 k1 (l2.trans k2.symm) (l3.trans k3.symm)
    exact ⟨ψ, hψ1, hψ2, hev, hev.self_of_nhdsWithin ⟨hw, mem_univ _⟩⟩
  refine ⟨Ψ, fun w hw => ?_, fun y => ?_, fun w hw => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨ψ, hψ1, _, hev, hval⟩ := hloc w hw.1
    exact hψ1.contDiffWithinAt.congr_of_eventuallyEq hev hval
  · obtain ⟨h1, h2, h3⟩ := hΨ (0, y) le_rfl
    exact h.inj (z' := (y, y)) h1 le_rfl (h2.trans (h.T0 y).symm) (h3.trans (h.Y0 y).symm)
  · exact h.δpos.trans_le (h.Pδ _ _ (hΨ w hw).1)
  · exact h.δpos.trans_le (h.Nδ _ _ (hΨ w hw).1)
  · obtain ⟨ψ, _, hψ2, hev, hval⟩ := hloc w hw
    exact hψ2.hasFDerivWithinAt.congr_of_eventuallyEq hev hval

end CharCoord

end GasFollowsEuler

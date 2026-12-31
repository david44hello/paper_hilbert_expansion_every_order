-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

import Mathlib.Tactic

@[expose] public section

/-!
# The test function in the units of the mean free path
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The two facts on the flow -/

/-- The Maxwellian with the density `ρ`, the velocity `u e₁` and the temperature `θ`, written out. -/
private noncomputable def ldMax (ρ u θ : ℝ) (v : Vec3) : ℝ :=
  ρ * (2 * Real.pi * θ) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖v - u • e1‖ ^ 2 / (2 * θ))

/-- The power `3/2` by the square root. -/
private lemma ld_r32 {X : ℝ} (hX : 0 ≤ X) : X ^ (3 / 2 : ℝ) = Real.sqrt X ^ 3 := by
  first
    | (have h : (3 / 2 : ℝ) = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) := by norm_num
       rw [h, Real.rpow_mul hX, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
       done)
    | (rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX]
       norm_num
       done)

set_option maxHeartbeats 1000000 in
/-- The definition of `maxwellian`, written out. This is the only place where that definition is used. -/
private lemma ld_maxw_form (a : ℝ) (w : Vec3) {θ : ℝ} (hθ : 0 < θ) (v : Vec3) :
    maxwellian a w θ v =
      a * (2 * Real.pi * θ) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖v - w‖ ^ 2 / (2 * θ)) := by
  have p2 : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
  have p1 : 0 ≤ 2 * Real.pi * θ := mul_nonneg p2 hθ.le
  have hs : Real.sqrt (2 * Real.pi * θ) = Real.sqrt (2 * Real.pi) * Real.sqrt θ :=
    Real.sqrt_mul p2 θ
  have k1 : (2 * Real.pi * θ) ^ (3 / 2 : ℝ) = (Real.sqrt (2 * Real.pi) * Real.sqrt θ) ^ 3 :=
    (ld_r32 p1).trans (congrArg (fun r : ℝ => r ^ 3) hs)
  have k2 : (2 * Real.pi) ^ (3 / 2 : ℝ) = Real.sqrt (2 * Real.pi) ^ 3 := ld_r32 p2
  have k3 : θ ^ (3 / 2 : ℝ) = Real.sqrt θ ^ 3 := ld_r32 hθ.le
  have n1 : (2 * Real.pi * θ) ^ (-(3 / 2 : ℝ)) =
      ((Real.sqrt (2 * Real.pi) * Real.sqrt θ) ^ 3)⁻¹ :=
    (Real.rpow_neg p1 _).trans (congrArg (fun r : ℝ => r⁻¹) k1)
  have n2 : (2 * Real.pi) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (2 * Real.pi) ^ 3)⁻¹ :=
    (Real.rpow_neg p2 _).trans (congrArg (fun r : ℝ => r⁻¹) k2)
  have n3 : θ ^ (-(3 / 2 : ℝ)) = (Real.sqrt θ ^ 3)⁻¹ :=
    (Real.rpow_neg hθ.le _).trans (congrArg (fun r : ℝ => r⁻¹) k3)
  unfold maxwellian
  first
    | with_reducible rfl
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs]
       done)
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs]
       ring1)
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs]
       ring_nf
       done)
    | (simp (disch := positivity) only [neg_div, Real.rpow_neg]
       ring_nf
       done)
    | (rw [if_pos hθ]
       simp only [neg_div, n1, n2, n3, k1, k2, k3, hs]
       ring_nf
       done)
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs, norm_smul, norm_inv, norm_div,
         Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow,
         Real.sq_sqrt hθ.le]
       ring_nf
       done)
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs, real_inner_self_eq_norm_sq]
       ring_nf
       done)
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs, EuclideanSpace.real_norm_sq_eq,
         PiLp.sub_apply]
       ring_nf
       done)
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs]
       field_simp
       done)
    | (simp only [neg_div, n1, n2, n3, k1, k2, k3, hs]
       field_simp
       ring_nf
       done)

private lemma ld_gas_form {S : State} (_hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = ldMax S.ρ S.u S.θ v :=
  ld_maxw_form S.ρ (S.u • e1) hθ v

private lemma ld_mul_le {a e : ℝ} (h0 : 0 < e) (h1 : e ≤ 1) : |a * e| ≤ |a| := by
  have h : |a * e| = |a| * e := by rw [abs_mul, abs_of_pos h0]
  rw [h]
  exact mul_le_of_le_one_right (abs_nonneg a) h1

private lemma ld_max_le {ρ u θ : ℝ} (hθ : 0 < θ) (v : Vec3) :
    |ldMax ρ u θ v| ≤ |ρ * (2 * Real.pi * θ) ^ (-(3 / 2 : ℝ))| := by
  have h1 : -‖v - u • e1‖ ^ 2 / (2 * θ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (mul_pos two_pos hθ).le
  unfold ldMax
  exact ld_mul_le (Real.exp_pos _) (Real.exp_le_one_iff.2 h1)

private lemma ld_max_meas {r w s : ℝ × Phase → ℝ} (hr : Continuous r) (hw : Continuous w)
    (hs : Continuous s) : Measurable (fun q : ℝ × Phase => ldMax (r q) (w q) (s q) q.2.2) := by
  have hv : Continuous (fun q : ℝ × Phase => q.2.2) := continuous_snd.comp continuous_snd
  have h1 : Measurable (fun q : ℝ × Phase => (2 * Real.pi * s q) ^ (-(3 / 2 : ℝ))) :=
    (hs.measurable.const_mul (2 * Real.pi)).pow_const (-(3 / 2 : ℝ))
  have hwe : Continuous (fun q : ℝ × Phase => w q • e1) := hw.smul continuous_const
  have hd : Continuous (fun q : ℝ × Phase => q.2.2 - w q • e1) := hv.sub hwe
  have hn : Continuous (fun q : ℝ × Phase => ‖q.2.2 - w q • e1‖) := hd.norm
  have hn2 : Continuous (fun q : ℝ × Phase => ‖q.2.2 - w q • e1‖ ^ 2) := hn.pow 2
  have h2 : Continuous (fun q : ℝ × Phase => -‖q.2.2 - w q • e1‖ ^ 2) := hn2.neg
  have h3 : Measurable (fun q : ℝ × Phase => 2 * s q) := hs.measurable.const_mul 2
  have h4 : Measurable (fun q : ℝ × Phase => -‖q.2.2 - w q • e1‖ ^ 2 / (2 * s q)) :=
    h2.measurable.div h3
  have h5 : Measurable (fun q : ℝ × Phase =>
      Real.exp (-‖q.2.2 - w q • e1‖ ^ 2 / (2 * s q))) := Real.measurable_exp.comp h4
  have h6 : Measurable (fun q : ℝ × Phase => r q * (2 * Real.pi * s q) ^ (-(3 / 2 : ℝ))) :=
    hr.measurable.mul h1
  unfold ldMax
  exact h6.mul h5

/-- A field that is continuous on the strip, with the time cut off. -/
private lemma ld_clamp_cont {T : ℝ} (hT : 0 ≤ T) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T ×ˢ univ)) :
    Continuous (fun q : ℝ × Phase => g (max 0 (min T q.1), q.2.1)) := by
  have h1 : Continuous (fun q : ℝ × Phase => max 0 (min T q.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have h2 : Continuous (fun q : ℝ × Phase => q.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun q : ℝ × Phase => (max 0 (min T q.1), q.2.1)) := h1.prodMk h2
  exact hg.comp_continuous h3 fun q =>
    ⟨⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩, mem_univ _⟩

/-- The flow, with the time cut off, is measurable. -/
private lemma ld_flow_meas {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    0 ≤ T ∧ Measurable (fun q : ℝ × Phase => flowGas U (max 0 (min T q.1)) q.2) := by
  have hT : 0 ≤ T := hU.T_pos.le
  refine ⟨hT, ?_⟩
  have hr : Continuous (fun q : ℝ × Phase => (U (max 0 (min T q.1)) q.2.1).ρ) := by
    have h := ld_clamp_cont hT hU.smooth_ρ.continuousOn
    exact h
  have hw : Continuous (fun q : ℝ × Phase => (U (max 0 (min T q.1)) q.2.1).u) := by
    have h := ld_clamp_cont hT hU.smooth_u.continuousOn
    exact h
  have hs : Continuous (fun q : ℝ × Phase => (U (max 0 (min T q.1)) q.2.1).θ) := by
    have h := ld_clamp_cont hT hU.smooth_θ.continuousOn
    exact h
  have he : (fun q : ℝ × Phase => flowGas U (max 0 (min T q.1)) q.2) = fun q : ℝ × Phase =>
      ldMax (U (max 0 (min T q.1)) q.2.1).ρ (U (max 0 (min T q.1)) q.2.1).u
        (U (max 0 (min T q.1)) q.2.1).θ q.2.2 := by
    funext q
    have hp := hU.pos (max 0 (min T q.1)) ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩ q.2.1
    exact ld_gas_form hp.1 hp.2 q.2.2
  rw [he]
  exact ld_max_meas hr hw hs

/-- Each state of the flow occurs at a point of a fixed bounded interval. -/
private lemma ld_reduce {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : ℝ) : ∃ x' ∈ Icc (-|L₀|) (|L₀|), U t x = U t x' := by
  obtain ⟨Sl, hl⟩ := hU.left
  obtain ⟨Sr, hr⟩ := hU.right
  have h0 : L₀ ≤ |L₀| := le_abs_self L₀
  have hn : 0 ≤ |L₀| := abs_nonneg L₀
  rcases lt_or_ge x (-|L₀|) with h | h
  · have e1' : U t x = Sl := hl t ht x (by linarith only [h, h0])
    have e2' : U t (-|L₀|) = Sl := hl t ht (-|L₀|) (by linarith only [h0])
    exact ⟨-|L₀|, ⟨le_rfl, by linarith only [hn]⟩, e1'.trans e2'.symm⟩
  · rcases le_or_gt x (|L₀|) with h' | h'
    · exact ⟨x, ⟨h, h'⟩, rfl⟩
    · have e1' : U t x = Sr := hr t ht x (by linarith only [h', h0])
      have e2' : U t (|L₀|) = Sr := hr t ht (|L₀|) h0
      exact ⟨|L₀|, ⟨by linarith only [hn], le_rfl⟩, e1'.trans e2'.symm⟩

/-- The Maxwellians of the flow are bounded on the time interval. -/
private lemma ld_flow_bound {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ z : Phase, |flowGas U t z| ≤ B := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (-|L₀|) (|L₀|)) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (0 : ℝ) T ×ˢ Icc (-|L₀|) (|L₀|) ⊆ Icc (0 : ℝ) T ×ˢ (univ : Set ℝ) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hρ : ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).ρ) (Icc (0 : ℝ) T ×ˢ Icc (-|L₀|) (|L₀|)) :=
    hU.smooth_ρ.continuousOn.mono hsub
  have hθ : ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).θ) (Icc (0 : ℝ) T ×ˢ Icc (-|L₀|) (|L₀|)) :=
    hU.smooth_θ.continuousOn.mono hsub
  have hθ' : ContinuousOn (fun q : ℝ × ℝ => 2 * Real.pi * (U q.1 q.2).θ)
      (Icc (0 : ℝ) T ×ˢ Icc (-|L₀|) (|L₀|)) := hθ.const_mul (2 * Real.pi)
  have hpw : ContinuousOn (fun q : ℝ × ℝ => (2 * Real.pi * (U q.1 q.2).θ) ^ (-(3 / 2 : ℝ)))
      (Icc (0 : ℝ) T ×ˢ Icc (-|L₀|) (|L₀|)) :=
    hθ'.rpow_const fun q hq =>
      Or.inl (mul_pos Real.two_pi_pos (hU.pos q.1 hq.1 q.2).2).ne'
  have hP : ContinuousOn (fun q : ℝ × ℝ =>
      (U q.1 q.2).ρ * (2 * Real.pi * (U q.1 q.2).θ) ^ (-(3 / 2 : ℝ)))
      (Icc (0 : ℝ) T ×ˢ Icc (-|L₀|) (|L₀|)) := hρ.mul hpw
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hP
  refine ⟨C, fun t ht z => ?_⟩
  obtain ⟨x, hx, he⟩ := ld_reduce hU ht z.1
  have hp := hU.pos t ht x
  have h1 : flowGas U t z = ldMax (U t x).ρ (U t x).u (U t x).θ z.2 := by
    have h2 : flowGas U t z = (U t z.1).gas z.2 := rfl
    rw [h2, he]
    exact ld_gas_form hp.1 hp.2 z.2
  have h3 : ‖(U t x).ρ * (2 * Real.pi * (U t x).θ) ^ (-(3 / 2 : ℝ))‖ ≤ C := hC (t, x) ⟨ht, hx⟩
  rw [Real.norm_eq_abs] at h3
  rw [h1]
  exact (ld_max_le hp.2 z.2).trans h3

/-! ### The weight -/

private lemma ld_ang (v : Vec3) : 1 ≤ ang v ∧ |v 0| ≤ ang v := by
  have h0 : |v 0| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v 0
  have h1 : 0 ≤ ‖v‖ := norm_nonneg v
  have h2 : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h3 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  constructor
  · unfold ang
    first
      | exact Real.le_sqrt_of_sq_le (by nlinarith only [h1, h3])
      | (rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith only [h1, h3]))
      | nlinarith only [h1, h3]
  · unfold ang
    first
      | exact Real.le_sqrt_of_sq_le (by nlinarith only [h1, h2, h3])
      | (rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith only [h1, h2, h3]))
      | nlinarith only [h0, h1, h2, h3]

/-! ### The free derivative of the test function -/

private lemma ld_partial {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (t x : ℝ) :
    deriv (fun r => ζ (r, x)) t = fderiv ℝ ζ (t, x) ((1 : ℝ), (0 : ℝ)) ∧
      deriv (fun y => ζ (t, y)) x = fderiv ℝ ζ (t, x) ((0 : ℝ), (1 : ℝ)) := by
  have hd : HasFDerivAt ζ (fderiv ℝ ζ (t, x)) (t, x) :=
    (hζ.differentiable one_ne_zero (t, x)).hasFDerivAt
  constructor
  · have hc : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, x)) t hd hc
    exact h.deriv
  · have hc : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (t, y)) x hd hc
    exact h.deriv

private lemma ld_formula {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (ψ : Vec3 → ℝ) (t : ℝ) (z : Phase) :
    freeTest ζ ψ t z = (fderiv ℝ ζ (t, z.1) ((1 : ℝ), (0 : ℝ)) +
      z.2 0 * fderiv ℝ ζ (t, z.1) ((0 : ℝ), (1 : ℝ))) * ψ z.2 := by
  unfold freeTest
  rw [(ld_partial hζ t z.1).1, (ld_partial hζ t z.1).2]

private lemma ld_cont {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) {ψ : Vec3 → ℝ} (hψ : Continuous ψ) :
    Continuous (fun q : ℝ × Phase => freeTest ζ ψ q.1 q.2) := by
  have hD : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv one_ne_zero
  have hp : Continuous (fun q : ℝ × Phase => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hv : Continuous (fun q : ℝ × Phase => q.2.2) := continuous_snd.comp continuous_snd
  have hc : Continuous (fun v : Vec3 => v 0) := by
    first
      | exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
      | fun_prop
  have hv0 : Continuous (fun q : ℝ × Phase => q.2.2 0) := hc.comp hv
  have hDp : Continuous (fun q : ℝ × Phase => fderiv ℝ ζ (q.1, q.2.1)) := hD.comp hp
  have h1 : Continuous (fun q : ℝ × Phase => fderiv ℝ ζ (q.1, q.2.1) ((1 : ℝ), (0 : ℝ))) :=
    hDp.clm_apply continuous_const
  have h2 : Continuous (fun q : ℝ × Phase => fderiv ℝ ζ (q.1, q.2.1) ((0 : ℝ), (1 : ℝ))) :=
    hDp.clm_apply continuous_const
  have h3 : Continuous (fun q : ℝ × Phase => ψ q.2.2) := hψ.comp hv
  exact ((h1.add (hv0.mul h2)).mul h3).congr fun q => (ld_formula hζ ψ q.1 q.2).symm

private lemma ld_zero_left {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (ψ : Vec3 → ℝ) (t : ℝ) (z : Phase)
    (h : (t, z.1) ∉ tsupport ζ) : freeTest ζ ψ t z = 0 := by
  rw [ld_formula hζ, fderiv_of_notMem_tsupport ℝ h]
  simp

private lemma ld_zero_right (ζ : ℝ × ℝ → ℝ) {ψ : Vec3 → ℝ} (t : ℝ) (z : Phase)
    (h : z.2 ∉ tsupport ψ) : freeTest ζ ψ t z = 0 := by
  unfold freeTest
  rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

private lemma ld_compact {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    {ψ : Vec3 → ℝ} (hψs : HasCompactSupport ψ) (t : ℝ) :
    HasCompactSupport (fun z : Phase => freeTest ζ ψ t z) := by
  have hK₁ : IsCompact (tsupport ζ) := hζs
  have hK₂ : IsCompact (tsupport ψ) := hψs
  have hK : IsCompact ((Prod.snd '' tsupport ζ) ×ˢ tsupport ψ) :=
    (hK₁.image continuous_snd).prod hK₂
  refine HasCompactSupport.intro hK fun z hz => ?_
  by_cases h1 : (t, z.1) ∈ tsupport ζ
  · by_cases h2 : z.2 ∈ tsupport ψ
    · exact absurd (⟨⟨(t, z.1), h1, rfl⟩, h2⟩ : z ∈ (Prod.snd '' tsupport ζ) ×ˢ tsupport ψ) hz
    · exact ld_zero_right ζ t z h2
  · exact ld_zero_left hζ ψ t z h1

private lemma ld_compact_joint {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    {ψ : Vec3 → ℝ} (hψs : HasCompactSupport ψ) :
    HasCompactSupport (fun q : ℝ × Phase => freeTest ζ ψ q.1 q.2) := by
  have hK₁ : IsCompact (tsupport ζ) := hζs
  have hK₂ : IsCompact (tsupport ψ) := hψs
  have hm : Continuous (fun p : (ℝ × ℝ) × Vec3 => ((p.1.1, (p.1.2, p.2)) : ℝ × Phase)) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hK : IsCompact ((fun p : (ℝ × ℝ) × Vec3 => ((p.1.1, (p.1.2, p.2)) : ℝ × Phase)) ''
      (tsupport ζ ×ˢ tsupport ψ)) := (hK₁.prod hK₂).image hm
  refine HasCompactSupport.intro hK fun q hq => ?_
  by_cases h1 : (q.1, q.2.1) ∈ tsupport ζ
  · by_cases h2 : q.2.2 ∈ tsupport ψ
    · exact absurd ⟨((q.1, q.2.1), q.2.2), ⟨h1, h2⟩, rfl⟩ hq
    · exact ld_zero_right ζ q.1 q.2 h2
  · exact ld_zero_left hζ ψ q.1 q.2 h1

/-! ### Integrability -/

private lemma ld_slice {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    {ψ : Vec3 → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) {F : Phase → ℝ}
    (hF : Measurable F) {B : ℝ} (hB : ∀ z, |F z| ≤ B) (t : ℝ) :
    Integrable (fun z : Phase => F z * freeTest ζ ψ t z) := by
  have hm : Continuous (fun z : Phase => ((t, z) : ℝ × Phase)) :=
    continuous_const.prodMk continuous_id
  have hc : Continuous (fun z : Phase => freeTest ζ ψ t z) := (ld_cont hζ hψ).comp hm
  have hi : Integrable (fun z : Phase => freeTest ζ ψ t z) :=
    hc.integrable_of_hasCompactSupport (ld_compact hζ hζs hψs t)
  have hb : ∀ᵐ z : Phase, ‖F z‖ ≤ B := Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact hB z
  exact hi.bdd_mul hF.aestronglyMeasurable hb

private lemma ld_joint {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    {ψ : Vec3 → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) {F : ℝ × Phase → ℝ}
    (hF : Measurable F) {B : ℝ} (hB : ∀ q, |F q| ≤ B) :
    Integrable (fun q : ℝ × Phase => F q * freeTest ζ ψ q.1 q.2)
      ((volume : Measure ℝ).prod (volume : Measure Phase)) := by
  have hi : Integrable (fun q : ℝ × Phase => freeTest ζ ψ q.1 q.2)
      ((volume : Measure ℝ).prod (volume : Measure Phase)) :=
    (ld_cont hζ hψ).integrable_of_hasCompactSupport (ld_compact_joint hζ hζs hψs)
  have hb : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure Phase)), ‖F q‖ ≤ B :=
    Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]
      exact hB q
  exact hi.bdd_mul hF.aestronglyMeasurable hb

/-! ### The bounds -/

private lemma ld_scalar {a b c p D P g : ℝ} (hD : 0 ≤ D) (hg : 1 ≤ g) (ha : |a| ≤ D)
    (hb : |b| ≤ D) (hc : |c| ≤ g) (hp : |p| ≤ P) : |(a + c * b) * p| ≤ 2 * (D * P) * g := by
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  have k1 : |a + c * b| ≤ |a| + |c| * |b| := by
    rw [← abs_mul]
    exact abs_add_le _ _
  have k2 : |c| * |b| ≤ g * D := mul_le_mul hc hb (abs_nonneg _) hg0
  have k3 : D * 1 ≤ D * g := mul_le_mul_of_nonneg_left hg hD
  have k4 : |a + c * b| ≤ 2 * (D * g) := by linarith only [k1, k2, k3, ha]
  have k5 : 0 ≤ 2 * (D * g) := mul_nonneg zero_le_two (mul_nonneg hD hg0)
  calc |(a + c * b) * p| = |a + c * b| * |p| := abs_mul _ _
    _ ≤ 2 * (D * g) * P := mul_le_mul k4 hp (abs_nonneg _) k5
    _ = 2 * (D * P) * g := by ring

private lemma ld_bounds {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζs : HasCompactSupport ζ)
    {ψ : Vec3 → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    ∃ R ≥ (1 : ℝ), (∀ p, |ζ p| ≤ R) ∧ (∀ (t : ℝ) (z : Phase), |freeTest ζ ψ t z| ≤ R * ang z.2) ∧
      ∀ p ∈ tsupport ζ, |p.2| ≤ R := by
  obtain ⟨A, hA⟩ := hζ.continuous.bounded_above_of_compact_support hζs
  obtain ⟨D, hD⟩ := (hζ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (HasCompactSupport.fderiv ℝ hζs)
  obtain ⟨P, hP⟩ := hψ.bounded_above_of_compact_support hψs
  have hK : IsCompact (tsupport ζ) := hζs
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hDP : 0 ≤ D * P := mul_nonneg hD0 hP0
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hrr : r ≤ |r| := le_abs_self r
  refine ⟨1 + A + 2 * (D * P) + |r|, ?_, ?_, ?_, ?_⟩
  · show (1 : ℝ) ≤ 1 + A + 2 * (D * P) + |r|
    linarith only [hA0, hDP, hr0]
  · intro p
    have h := hA p
    rw [Real.norm_eq_abs] at h
    linarith only [h, hDP, hr0]
  · intro t z
    have n1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have n2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have e : ∀ w : ℝ × ℝ, ‖w‖ ≤ 1 → |fderiv ℝ ζ (t, z.1) w| ≤ D := by
      intro w hw
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ ζ (t, z.1) w‖ ≤ ‖fderiv ℝ ζ (t, z.1)‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ D * 1 := mul_le_mul (hD _) hw (norm_nonneg _) hD0
        _ = D := mul_one D
    have hp : |ψ z.2| ≤ P := by
      rw [← Real.norm_eq_abs]
      exact hP _
    have h := ld_scalar hD0 (ld_ang z.2).1 (e _ n1) (e _ n2) (ld_ang z.2).2 hp
    rw [ld_formula hζ]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (ld_ang z.2).1))
    linarith only [hA0, hr0]
  · intro p hp
    have h1 : ‖p‖ ≤ r := mem_closedBall_zero_iff.1 (hr hp)
    have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    rw [Real.norm_eq_abs] at h2
    linarith only [h1, h2, hrr, hA0, hDP]

/-! ### The change of the units -/

/-- The test function `ζ(ε t, ε x)`. -/
private noncomputable def ldEta (ε : ℝ) (ζ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ζ (ε * p.1, ε * p.2)

private lemma ld_scale (ε : ℝ) (ζ : ℝ × ℝ → ℝ) (ψ : Vec3 → ℝ) (t : ℝ) (z : Phase) :
    freeTest (ldEta ε ζ) ψ t z = ε * freeTest ζ ψ (ε * t) (ε * z.1, z.2) := by
  have h1 : deriv (fun r => ldEta ε ζ (r, z.1)) t =
      ε * deriv (fun r => ζ (r, ε * z.1)) (ε * t) :=
    deriv_comp_mul_left ε (fun r => ζ (r, ε * z.1)) t
  have h2 : deriv (fun x => ldEta ε ζ (t, x)) z.1 =
      ε * deriv (fun x => ζ (ε * t, x)) (ε * z.1) :=
    deriv_comp_mul_left ε (fun x => ζ (ε * t, x)) z.1
  show (deriv (fun r => ldEta ε ζ (r, z.1)) t +
      z.2 0 * deriv (fun x => ldEta ε ζ (t, x)) z.1) * ψ z.2 =
    ε * ((deriv (fun r => ζ (r, ε * z.1)) (ε * t) +
      z.2 0 * deriv (fun x => ζ (ε * t, x)) (ε * z.1)) * ψ z.2)
  rw [h1, h2]
  ring

private lemma ld_test {T ε : ℝ} (hε : 0 < ε) {ζ : ℝ × ℝ → ℝ} (h : IsTimeTest T ζ) :
    IsTimeTest (T / ε) (ldEta ε ζ) := by
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => (ε * p.1, ε * p.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hsm : ContDiff ℝ 1 (ldEta ε ζ) := by
    have h1 := h.smooth.comp hf
    exact h1
  have hm : Continuous (fun p : ℝ × ℝ => (ε⁻¹ * p.1, ε⁻¹ * p.2)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hK₀ : IsCompact (tsupport ζ) := h.compact
  have hK : IsCompact ((fun p : ℝ × ℝ => (ε⁻¹ * p.1, ε⁻¹ * p.2)) '' tsupport ζ) := hK₀.image hm
  have h0 : ∀ p, p ∉ (fun p : ℝ × ℝ => (ε⁻¹ * p.1, ε⁻¹ * p.2)) '' tsupport ζ → ldEta ε ζ p = 0 := by
    intro p hp
    have h1 : (ε * p.1, ε * p.2) ∉ tsupport ζ := fun hq =>
      hp ⟨(ε * p.1, ε * p.2), hq, Prod.ext (inv_mul_cancel_left₀ hε.ne' p.1)
        (inv_mul_cancel_left₀ hε.ne' p.2)⟩
    have h2 : ζ (ε * p.1, ε * p.2) = 0 := image_eq_zero_of_notMem_tsupport h1
    exact h2
  refine ⟨hsm, HasCompactSupport.intro hK h0, ?_⟩
  have hs0 : Function.support (ldEta ε ζ) ⊆
      (fun p : ℝ × ℝ => (ε⁻¹ * p.1, ε⁻¹ * p.2)) '' tsupport ζ := fun p hp =>
    by_contra fun hn => (Function.mem_support.1 hp) (h0 p hn)
  have hs : tsupport (ldEta ε ζ) ⊆ (fun p : ℝ × ℝ => (ε⁻¹ * p.1, ε⁻¹ * p.2)) '' tsupport ζ :=
    closure_minimal hs0 hK.isClosed
  intro p hp
  obtain ⟨q, hq, rfl⟩ := hs hp
  have h1 : q.1 ∈ Ioo 0 T := (h.inside hq).1
  have h2 : 0 < ε⁻¹ * q.1 := mul_pos (inv_pos.2 hε) h1.1
  have h3 : ε⁻¹ * q.1 < T / ε := by
    rw [div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left h1.2 (inv_pos.2 hε)
  exact ⟨⟨h2, h3⟩, mem_univ _⟩

private lemma ld_outside {ε R x : ℝ} (hε : 0 < ε) (hx : x ∉ Icc (-(R / ε)) (R / ε)) :
    R < |ε * x| := by
  by_contra hn
  have h := abs_le.1 (not_lt.1 hn)
  have h1 : x ≤ R / ε := (le_div_iff₀ hε).2 (by linarith only [h.2])
  have h2 : -x ≤ R / ε := (le_div_iff₀ hε).2 (by linarith only [h.1])
  exact hx ⟨by linarith only [h2], h1⟩

/-- The change of the unit of length in an integral over the phase space. -/
private lemma ld_integral {ε : ℝ} (hε : 0 < ε) (g : Phase → ℝ) (hg : Integrable g)
    (hg' : Integrable (fun z : Phase => g (ε * z.1, z.2))) :
    ∫ z : Phase, g (ε * z.1, z.2) = ε⁻¹ * ∫ z : Phase, g z := by
  have e1 : ∫ z : Phase, g (ε * z.1, z.2) = ∫ x : ℝ, ∫ v : Vec3, g (ε * x, v) :=
    integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))
      (fun z : ℝ × Vec3 => g (ε * z.1, z.2)) hg'
  have e2 : ∫ z : Phase, g z = ∫ x : ℝ, ∫ v : Vec3, g (x, v) :=
    integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3)) g hg
  have e3 : ∫ x : ℝ, ∫ v : Vec3, g (ε * x, v) = |ε⁻¹| • ∫ x : ℝ, ∫ v : Vec3, g (x, v) :=
    MeasureTheory.Measure.integral_comp_mul_left (fun x : ℝ => ∫ v : Vec3, g (x, v)) ε
  rw [e1, e2, e3, abs_of_pos (inv_pos.2 hε), smul_eq_mul]

/-- The integrand in the new units. -/
private lemma ld_point (ε : ℝ) (U : ℝ → ℝ → State) (ζ : ℝ × ℝ → ℝ) (ψ : Vec3 → ℝ) (t : ℝ)
    (z : Phase) :
    flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z =
      ε * (flowGas U (ε * t) (ε * z.1, z.2) * freeTest ζ ψ (ε * t) (ε * z.1, z.2)) := by
  have h : flowGas U (ε * t) (ε * z.1, z.2) = flowGas (scaleFlow ε U) t z :=
    congrFun (congrFun (mfp_flowGas ε U) t) z
  rw [h, ld_scale]
  ring

private lemma ld_time {T ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 (T / ε)) : ε * t ∈ Icc 0 T := by
  have h := (le_div_iff₀ hε).1 ht.2
  exact ⟨mul_nonneg hε.le ht.1, by linarith only [h]⟩

private lemma ld_clamp {T s : ℝ} (hs : s ∈ Icc 0 T) : max 0 (min T s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma ld_flow_slice {T : ℝ} {U : ℝ → ℝ → State}
    (hF : Measurable (fun q : ℝ × Phase => flowGas U (max 0 (min T q.1)) q.2)) {s : ℝ}
    (hs : s ∈ Icc 0 T) : Measurable (flowGas U s) := by
  have hm : Measurable (fun z : Phase => ((s, z) : ℝ × Phase)) :=
    measurable_const.prodMk measurable_id
  have h : Measurable (fun z : Phase => flowGas U (max 0 (min T s)) z) := hF.comp hm
  rw [ld_clamp hs] at h
  exact h

/-- The integrand at one time in the new units is integrable, and its integral. -/
private lemma ld_value {T B ε : ℝ} {U : ℝ → ℝ → State}
    (hF : Measurable (fun q : ℝ × Phase => flowGas U (max 0 (min T q.1)) q.2))
    (hB : ∀ t ∈ Icc 0 T, ∀ z : Phase, |flowGas U t z| ≤ B) {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ}
    (hζ : IsTimeTest T ζ) (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) (hε : 0 < ε) {t : ℝ}
    (ht : t ∈ Icc 0 (T / ε)) :
    Integrable (fun z : Phase => flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z) ∧
      (∫ z : Phase, flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z) =
        ∫ z : Phase, flowGas U (ε * t) z * freeTest ζ ψ (ε * t) z := by
  have hs : ε * t ∈ Icc 0 T := ld_time hε ht
  have hm : Measurable (flowGas U (ε * t)) := ld_flow_slice hF hs
  have hη : IsTimeTest (T / ε) (ldEta ε ζ) := ld_test hε hζ
  have hcv : ∀ z : Phase, flowGas (scaleFlow ε U) t z = flowGas U (ε * t) (ε * z.1, z.2) := fun z =>
    (congrFun (congrFun (mfp_flowGas ε U) t) z).symm
  have hd : Measurable (fun z : Phase => ((ε * z.1, z.2) : Phase)) :=
    (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hm' : Measurable (flowGas (scaleFlow ε U) t) := by
    have h1 : Measurable (fun z : Phase => flowGas U (ε * t) (ε * z.1, z.2)) := hm.comp hd
    have h2 : flowGas (scaleFlow ε U) t = fun z : Phase => flowGas U (ε * t) (ε * z.1, z.2) :=
      funext hcv
    rw [h2]
    exact h1
  have hB' : ∀ z : Phase, |flowGas (scaleFlow ε U) t z| ≤ B := fun z => by
    rw [hcv z]
    exact hB _ hs _
  have hi : Integrable
      (fun z : Phase => flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z) :=
    ld_slice hη.smooth hη.compact hψ hψs hm' hB' t
  have hg : Integrable (fun z : Phase => flowGas U (ε * t) z * freeTest ζ ψ (ε * t) z) :=
    ld_slice hζ.smooth hζ.compact hψ hψs hm (hB _ hs) (ε * t)
  have hg' : Integrable (fun z : Phase =>
      flowGas U (ε * t) (ε * z.1, z.2) * freeTest ζ ψ (ε * t) (ε * z.1, z.2)) := by
    refine (hi.const_mul ε⁻¹).congr (Eventually.of_forall fun z => ?_)
    show ε⁻¹ * (flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z) =
      flowGas U (ε * t) (ε * z.1, z.2) * freeTest ζ ψ (ε * t) (ε * z.1, z.2)
    rw [ld_point, inv_mul_cancel_left₀ hε.ne']
  have hI : (∫ z : Phase, flowGas U (ε * t) (ε * z.1, z.2) * freeTest ζ ψ (ε * t) (ε * z.1, z.2)) =
      ε⁻¹ * ∫ z : Phase, flowGas U (ε * t) z * freeTest ζ ψ (ε * t) z :=
    ld_integral hε (fun z : Phase => flowGas U (ε * t) z * freeTest ζ ψ (ε * t) z) hg hg'
  refine ⟨hi, ?_⟩
  calc (∫ z : Phase, flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z)
      = ∫ z : Phase, ε *
          (flowGas U (ε * t) (ε * z.1, z.2) * freeTest ζ ψ (ε * t) (ε * z.1, z.2)) :=
        integral_congr_ae (Eventually.of_forall fun z => ld_point ε U ζ ψ t z)
    _ = ε * ∫ z : Phase,
          flowGas U (ε * t) (ε * z.1, z.2) * freeTest ζ ψ (ε * t) (ε * z.1, z.2) :=
        integral_const_mul ε _
    _ = ∫ z : Phase, flowGas U (ε * t) z * freeTest ζ ψ (ε * t) z := by
        rw [hI, mul_inv_cancel_left₀ hε.ne']

/-- The test function in the units of the mean free path. -/
theorem lower_dilation {T L₀ : ℝ} {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U) {ζ : ℝ × ℝ → ℝ} {ψ : Vec3 → ℝ}
    (hζ : IsTimeTest T ζ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    ∃ R ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ η : ℝ × ℝ → ℝ,
      IsTimeTest (T / ε) η ∧
      (∀ t x, |η (t, x)| ≤ R) ∧
      (∀ t z, |freeTest η ψ t z| ≤ ε * R * ang z.2) ∧
      (∀ t x, x ∉ Icc (-(R / ε)) (R / ε) →
        η (t, x) = 0 ∧ ∀ v, freeTest η ψ t (x, v) = 0) ∧
      (∀ t ∈ Icc 0 (T / ε),
        Integrable (fun z : Phase => flowGas (scaleFlow ε U) t z * freeTest η ψ t z)) ∧
      IntervalIntegrable (fun t => ∫ z : Phase,
        flowGas (scaleFlow ε U) t z * freeTest η ψ t z) volume 0 (T / ε) ∧
      (∫ t in (0 : ℝ)..T, ∫ z : Phase, flowGas U t z * freeTest ζ ψ t z) =
        ε * (∫ t in (0 : ℝ)..(T / ε), ∫ z : Phase,
          flowGas (scaleFlow ε U) t z * freeTest η ψ t z) := by
  obtain ⟨hT, hF⟩ := ld_flow_meas hU
  obtain ⟨B, hB⟩ := ld_flow_bound hU
  have hψc : Continuous ψ := hψ.continuous
  obtain ⟨R, hR1, hRz, hRf, hRs⟩ := ld_bounds hζ.smooth hζ.compact hψc hψs
  have hBc : ∀ q : ℝ × Phase, |flowGas U (max 0 (min T q.1)) q.2| ≤ B := fun q =>
    hB _ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩ _
  have hJ : Integrable (fun s : ℝ => ∫ z : Phase,
      flowGas U (max 0 (min T s)) z * freeTest ζ ψ s z) :=
    (ld_joint hζ.smooth hζ.compact hψc hψs hF hBc).integral_prod_left
  refine ⟨R, hR1, fun ε hε => ⟨ldEta ε ζ, ld_test hε hζ, fun t x => hRz (ε * t, ε * x), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t z
    rw [ld_scale, abs_mul, abs_of_pos hε, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hRf (ε * t) (ε * z.1, z.2)) (le_of_lt hε)
  · intro t x hx
    have h1 : R < |ε * x| := ld_outside hε hx
    have h2 : (ε * t, ε * x) ∉ tsupport ζ := fun h => absurd (hRs _ h) (not_le.2 h1)
    have h4 : ζ (ε * t, ε * x) = 0 := image_eq_zero_of_notMem_tsupport h2
    refine ⟨h4, fun v => ?_⟩
    have h3 : freeTest ζ ψ (ε * t) (ε * x, v) = 0 :=
      ld_zero_left hζ.smooth ψ (ε * t) (ε * x, v) h2
    exact (ld_scale ε ζ ψ t (x, v)).trans ((congrArg (fun r => ε * r) h3).trans (mul_zero ε))
  · intro t ht
    exact (ld_value hF hB hζ hψc hψs hε ht).1
  · have hTe : 0 ≤ T / ε := div_nonneg hT (le_of_lt hε)
    have h1 : IntervalIntegrable (fun t : ℝ => ∫ z : Phase,
        flowGas U (max 0 (min T (ε * t))) z * freeTest ζ ψ (ε * t) z) volume 0 (T / ε) :=
      (hJ.comp_mul_left' (ne_of_gt hε)).intervalIntegrable
    refine (intervalIntegrable_congr ?_).1 h1
    intro t ht
    rw [uIoc_of_le hTe] at ht
    have ht' : t ∈ Icc 0 (T / ε) := ⟨ht.1.le, ht.2⟩
    show (∫ z : Phase, flowGas U (max 0 (min T (ε * t))) z * freeTest ζ ψ (ε * t) z) =
      ∫ z : Phase, flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z
    rw [ld_clamp (ld_time hε ht'), (ld_value hF hB hζ hψc hψs hε ht').2]
  · have hTe : 0 ≤ T / ε := div_nonneg hT (le_of_lt hε)
    have hne : ε ≠ 0 := ne_of_gt hε
    have h1 : (∫ t in (0 : ℝ)..(T / ε), ∫ z : Phase,
        flowGas (scaleFlow ε U) t z * freeTest (ldEta ε ζ) ψ t z) =
        ∫ t in (0 : ℝ)..(T / ε), ∫ z : Phase, flowGas U (ε * t) z * freeTest ζ ψ (ε * t) z := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hTe] at ht
      exact (ld_value hF hB hζ hψc hψs hε ht).2
    have h2 : (∫ t in (0 : ℝ)..(T / ε), ∫ z : Phase,
        flowGas U (ε * t) z * freeTest ζ ψ (ε * t) z) =
        ε⁻¹ • ∫ t in (ε * 0)..(ε * (T / ε)), ∫ z : Phase, flowGas U t z * freeTest ζ ψ t z :=
      intervalIntegral.integral_comp_mul_left
        (fun s : ℝ => ∫ z : Phase, flowGas U s z * freeTest ζ ψ s z) hne
    have h3 : ε * (T / ε) = T := by field_simp
    have h4 : ε * (0 : ℝ) = 0 := mul_zero ε
    rw [h1, h2, h3, h4, smul_eq_mul, mul_inv_cancel_left₀ hne]

end HilbertExpansion

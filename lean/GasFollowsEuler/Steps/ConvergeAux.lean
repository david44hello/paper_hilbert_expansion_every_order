-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Global
public import GasFollowsEuler.Steps.MeansAuxSeq

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.Flux

public import BoltzmannRelaxation.Proofs.PartB_Core

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace GasFollowsEuler.ConvergeAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Tools for the convergence in space and time -/

/-- The chain rule along a Lipschitz curve that is the integral of its derivative. -/
theorem path_chain {K : ℝ × ℝ → ℝ} {Y β : ℝ → ℝ} {a b Λ : ℝ} (hab : a ≤ b)
    (hK : ∀ s ∈ Icc a b, ∀ y, ContDiffAt ℝ 1 K (s, y)) (hβm : IntervalIntegrable β volume a b)
    (hβ : ∀ᵐ s ∂volume.restrict (Ioc a b), |β s| ≤ Λ)
    (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, β s) :
    IntervalIntegrable (fun s => fderiv ℝ K (s, Y s) (1, β s)) volume a b ∧
      K (b, Y b) = K (a, Y a) + ∫ s in a..b, fderiv ℝ K (s, Y s) (1, β s) := by
  have hsub : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, IntervalIntegrable β volume u w := by
    intro u hu w hw
    apply hβm.mono_set
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hu hw
  have hlip : LipschitzOnWith (Real.toNNReal Λ) Y (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    have key : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, u ≤ w → dist (Y w) (Y u) ≤ Real.toNNReal Λ * dist w u := by
      intro u hu w hw huw
      have h1 : Y w - Y u = ∫ s in u..w, β s := by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hsub a ⟨le_rfl, hab⟩ u hu) (hsub u hu w hw)
        linarith [hY w hw, hY u hu]
      rw [Real.dist_eq, h1, Real.dist_eq]
      have h2 : ∀ᵐ s : ℝ, s ∈ uIoc u w → ‖β s‖ ≤ Real.toNNReal Λ := by
        have h3 := (ae_restrict_iff' measurableSet_Ioc).1 hβ
        filter_upwards [h3] with s hs hsu
        rw [uIoc_of_le huw] at hsu
        exact (hs ⟨hu.1.trans_lt hsu.1, hsu.2.trans hw.2⟩).trans (Real.le_coe_toNNReal Λ)
      exact intervalIntegral.norm_integral_le_of_norm_le_const_ae h2
    intro u hu w hw
    rcases le_total u w with h | h
    · rw [dist_comm, dist_comm u w]; exact key u hu w hw h
    · exact key w hw u hu h
  -- a compact rectangle that contains the curve
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hlip.continuousOn).isBounded.exists_norm_le
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-M) M
  have hmem : ∀ s ∈ Icc a b, (s, Y s) ∈ S := by
    intro s hs
    exact ⟨hs, abs_le.1 (hM _ (mem_image_of_mem _ hs))⟩
  have hScont : ContinuousOn (fderiv ℝ K) S := by
    intro z hz
    exact ((hK z.1 hz.1 z.2).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hScont).isBounded.exists_norm_le
  have hC0 : ∀ z ∈ S, ‖fderiv ℝ K z‖₊ ≤ Real.toNNReal C := by
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC _ (mem_image_of_mem _ hz)).trans (Real.le_coe_toNNReal C)
  have hKlip : LipschitzOnWith (Real.toNNReal C) K S :=
    ((convex_Icc a b).prod (convex_Icc (-M) M)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hK z.1 hz.1 z.2).differentiableAt one_ne_zero) hC0
  let φ : ℝ → ℝ := fun s => K (s, Y s)
  have hcurve : LipschitzOnWith (max 1 (Real.toNNReal Λ)) (fun s => (s, Y s)) (Icc a b) :=
    (LipschitzWith.id.lipschitzOnWith).prodMk hlip
  have hφ : AbsolutelyContinuousOnInterval φ a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal C * max 1 (Real.toNNReal Λ))
    rw [uIcc_of_le hab]
    exact hKlip.comp hcurve hmem
  have hder : ∀ᵐ s ∂volume.restrict (Ioc a b), deriv φ s = fderiv ℝ K (s, Y s) (1, β s) := by
    have h1 := hβm.ae_hasDerivAt_integral
    have hne : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h1, hne] with s hs hsb hsab
    have hsI : s ∈ Ioo a b := ⟨hsab.1, lt_of_le_of_ne hsab.2 hsb⟩
    have h2 := hs (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hsab) a left_mem_uIcc
    have h3 : HasDerivAt Y (β s) s := by
      have h4 : HasDerivAt (fun t => Y a + ∫ r in a..t, β r) (β s) s := by
        simpa using h2.const_add (Y a)
      apply h4.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht
      exact hY t (Ioo_subset_Icc_self ht)
    have h5 : HasDerivAt (fun t : ℝ => (t, Y t)) (1, β s) s := (hasDerivAt_id s).prodMk h3
    have h6 := ((hK s (Ioo_subset_Icc_self hsI) (Y s)).differentiableAt one_ne_zero).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt s h6 h5).deriv
  have hint := hφ.intervalIntegrable_deriv
  have hderu : ∀ᵐ s ∂volume.restrict (uIoc a b), deriv φ s = fderiv ℝ K (s, Y s) (1, β s) := by
    rwa [uIoc_of_le hab]
  refine ⟨hint.congr_ae hderu, ?_⟩
  have h := hφ.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hderu)] at h
  change φ b = φ a + _
  linarith

/-! ### Maxwellians with parameters in a box -/

theorem norm_sub_e1_sq (v : Vec3) (u : ℝ) : ‖v - u • e1‖ ^ 2 = ‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm]
  unfold e1
  rw [inner_stdBasis_left, stdBasis_norm, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The logarithm of a Maxwellian as a function of its parameters. -/
noncomputable def gasLog (ρ u θ : ℝ) (v : Vec3) : ℝ :=
  Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - (‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2) / (2 * θ)

theorem gas_eq_exp {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = Real.exp (gasLog S.ρ S.u S.θ v) := by
  have h2 : 0 < 2 * Real.pi * S.θ := by positivity
  unfold State.gas maxwellian gasLog
  have e1 : Real.exp (Real.log (2 * Real.pi * S.θ) * (-(3 : ℝ) / 2)) =
      (Real.exp (3 / 2 * Real.log (2 * Real.pi * S.θ)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [norm_sub_e1_sq, Real.exp_sub, Real.exp_sub, Real.exp_log hρ, Real.rpow_def_of_pos h2, e1, neg_div,
    Real.exp_neg]
  simp only [div_eq_mul_inv]

theorem box_θ_pos {m B : ℝ} (hm : 0 < m) {S : State} (h : S.InBox m B) : 0 < S.θ := hm.trans_le h.2.2.2.1

theorem box_ρ_pos {m B : ℝ} (hm : 0 < m) {S : State} (h : S.InBox m B) : 0 < S.ρ := hm.trans_le h.1

theorem gas_meas (S : State) : Measurable S.gas := core_M_meas _ _ _

/-- A Maxwellian with parameters in a box lies between two fixed Gaussians. -/
theorem box_gas_between {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v,
      c * maxwellian 1 0 (m / 2) v ≤ S.gas v ∧ S.gas v ≤ C * maxwellian 1 0 (2 * B) v := by
  have hB0 : 0 < B := by linarith
  let N : ℝ → ℝ := fun θ => (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hN : ∀ θ, 0 < θ → 0 < N θ := fun θ hθ => by unfold N; positivity
  have hNanti : ∀ a b, 0 < a → a ≤ b → N b ≤ N a := by
    intro a b ha hab
    unfold N
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have hcancel : ∀ a n e : ℝ, 0 < n → a / n * (n * e) = a * e := by
    intro a n e hn
    field_simp
  refine ⟨m * N B * Real.exp (-(B ^ 2 / m)) / N (m / 2), by
    have := hN B hB0; have := hN (m / 2) (by positivity); positivity,
    B * N m * Real.exp (B / 2) / N (2 * B), by
    have := hN m hm; have := hN (2 * B) (by positivity); positivity, ?_⟩
  intro S hS v
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hρ : 0 < S.ρ := hm.trans_le h1
  have hθ : 0 < S.θ := hm.trans_le h4
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hu2 : S.u ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hsq := norm_sub_e1_sq v S.u
  have hcr : |2 * S.u * v 0| ≤ S.u ^ 2 * 2 + ‖v‖ ^ 2 / 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h6 : |S.u| * |v 0| ≤ |S.u| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg _)
    nlinarith [sq_nonneg (2 * |S.u| - ‖v‖), sq_abs S.u]
  have hcr2 : |2 * S.u * v 0| ≤ S.u ^ 2 + ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h6 : |S.u| * |v 0| ≤ |S.u| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg _)
    nlinarith [sq_nonneg (|S.u| - ‖v‖), sq_abs S.u]
  have hlo : ‖v‖ ^ 2 / 2 - B ^ 2 ≤ ‖v - S.u • e1‖ ^ 2 := by
    rw [hsq]; nlinarith [abs_le.1 hcr]
  have hup : ‖v - S.u • e1‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * B ^ 2 := by
    rw [hsq]; nlinarith [abs_le.1 hcr2]
  have hx : 0 ≤ ‖v - S.u • e1‖ ^ 2 := sq_nonneg _
  have hgas : S.gas v = S.ρ * N S.θ * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) := rfl
  have hG : ∀ θ, maxwellian 1 0 θ v = N θ * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
    intro θ; unfold maxwellian N; rw [sub_zero, one_mul]
  have hNm := hN (m / 2) (by positivity)
  have hNB := hN (2 * B) (by positivity)
  rw [hgas, hG, hG]
  constructor
  · have h7 : m * N B * Real.exp (-(B ^ 2 / m)) / N (m / 2) *
        (N (m / 2) * Real.exp (-‖v‖ ^ 2 / (2 * (m / 2)))) =
        m * N B * Real.exp (-(B ^ 2 / m) + -‖v‖ ^ 2 / (2 * (m / 2))) := by
      rw [Real.exp_add, hcancel _ _ _ hNm]; ring
    rw [h7]
    have hNn := (hN B hB0).le
    have h8 : m * N B ≤ S.ρ * N S.θ := mul_le_mul h1 (hNanti _ _ hθ h5) hNn hρ.le
    apply mul_le_mul h8 _ (Real.exp_pos _).le (mul_nonneg hρ.le (hN _ hθ).le)
    apply Real.exp_le_exp.2
    have h9 : ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ (2 * ‖v‖ ^ 2 + 2 * B ^ 2) / (2 * m) := by
      apply div_le_div₀ (by positivity) hup (by positivity) (by linarith)
    have h10 : (2 * ‖v‖ ^ 2 + 2 * B ^ 2) / (2 * m) = B ^ 2 / m + ‖v‖ ^ 2 / (2 * (m / 2)) := by
      field_simp; ring
    rw [neg_div, neg_div]
    linarith
  · have h7 : B * N m * Real.exp (B / 2) / N (2 * B) * (N (2 * B) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * B)))) =
        B * N m * Real.exp (B / 2 + -‖v‖ ^ 2 / (2 * (2 * B))) := by
      rw [Real.exp_add, hcancel _ _ _ hNB]; ring
    rw [h7]
    have h8 : S.ρ * N S.θ ≤ B * N m := mul_le_mul h2 (hNanti _ _ hm h4) (hN _ hθ).le hB0.le
    apply mul_le_mul h8 _ (Real.exp_pos _).le (mul_nonneg hB0.le (hN _ hm).le)
    apply Real.exp_le_exp.2
    have h9 : ‖v - S.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by
      apply div_le_div_of_nonneg_left hx (by positivity) (by linarith)
    have h10 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B) := by
      apply div_le_div_of_nonneg_right hlo (by positivity)
    have h11 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) = ‖v‖ ^ 2 / (2 * (2 * B)) - B / 2 := by
      field_simp
    rw [neg_div, neg_div]
    linarith

theorem box_gas_le {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℝ) (hk : 0 ≤ k) :
    ∃ A > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, ang v ^ k * S.gas v ≤ A := by
  obtain ⟨_, _, C, hC, h⟩ := box_gas_between hm hB
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound k 1 (2 * B) 0 hk one_pos (by linarith)
  refine ⟨C * K, by positivity, ?_⟩
  intro S hS v
  have ha : 0 ≤ ang v ^ k := Real.rpow_nonneg (ang_pos v).le _
  calc ang v ^ k * S.gas v ≤ ang v ^ k * (C * maxwellian 1 0 (2 * B) v) := mul_le_mul_of_nonneg_left (h S hS v).2 ha
    _ = C * (ang v ^ k * maxwellian 1 0 (2 * B) v) := by ring
    _ ≤ C * K := mul_le_mul_of_nonneg_left (hb v) hC.le

theorem box_gas_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (box_ρ_pos hm hS) (box_θ_pos hm hS) _ _

theorem abs_exp_sub_le (x y : ℝ) : |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
  have key : ∀ a b : ℝ, b ≤ a → |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
    intro a b hab
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h3 := Real.exp_pos a
    have h4 := Real.exp_pos b
    nlinarith [mul_nonneg (sub_nonneg.2 hab) h4.le, mul_le_mul_of_nonneg_left h1 h3.le]
  rcases le_total y x with h | h
  · exact key x y h
  · rw [abs_sub_comm, abs_sub_comm x y, add_comm]; exact key y x h

theorem abs_log_sub_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have key : ∀ x y : ℝ, a ≤ x → a ≤ y → y ≤ x → |Real.log x - Real.log y| ≤ |x - y| / a := by
    intro x y hx hy hxy
    have hy0 := ha.trans_le hy
    have hx0 := ha.trans_le hx
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy0 hxy)), abs_of_nonneg (sub_nonneg.2 hxy),
      ← Real.log_div hx0.ne' hy0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.2 hxy) ha hy)
  rcases le_total y x with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x hy hx h

/-- Maxwellians with parameters in a box depend Lipschitz continuously on the parameters, in every weighted norm. -/
theorem box_gas_dist {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℝ) (hk : 0 ≤ k) :
    ∃ C > (0 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v,
      ang v ^ k * |S.gas v - S'.gas v| ≤ C * stateDist S S' := by
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB (k + 2) (by linarith)
  let D := 1 / m + 3 / 2 / m + 2 * B / m + 2 * B ^ 2 / m ^ 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * (2 * A), by positivity, ?_⟩
  intro S S' hS hS' v
  have hρ := box_ρ_pos hm hS
  have hθ := box_θ_pos hm hS
  have hρ' := box_ρ_pos hm hS'
  have hθ' := box_θ_pos hm hS'
  have hav := ang_pos v
  have hav1 := one_le_ang v
  have hsq := ang_sq v
  have hv0 : |v 0| ≤ ang v := core_coord_le v
  have hvsq : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [hsq]; linarith
  have h1 : |gasLog S.ρ S.u S.θ v - gasLog S'.ρ S'.u S'.θ v| ≤ D * stateDist S S' * ang v ^ 2 := by
    have e1 := abs_log_sub_le hm hS.1 hS'.1
    have e2 : |Real.log (2 * Real.pi * S.θ) - Real.log (2 * Real.pi * S'.θ)| ≤ |S.θ - S'.θ| / m := by
      rw [Real.log_mul (by positivity) hθ.ne', Real.log_mul (by positivity) hθ'.ne', add_sub_add_left_eq_sub]
      exact abs_log_sub_le hm hS.2.2.2.1 hS'.2.2.2.1
    have hu := hS.2.2.1
    have hu' := hS'.2.2.1
    have e3 : |(‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ)| ≤
        (2 * B / m * |S.u - S'.u| + 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ|) * ang v ^ 2 := by
      have g0 : (‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ) =
          (S.u - S'.u) * (S.u + S'.u - 2 * v 0) / (2 * S.θ) +
            (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) * (S'.θ - S.θ) / (2 * S.θ * S'.θ) := by
        field_simp
        ring
      rw [g0]
      refine (abs_add_le _ _).trans ?_
      have g1 : |(S.u - S'.u) * (S.u + S'.u - 2 * v 0) / (2 * S.θ)| ≤ 2 * B / m * |S.u - S'.u| * ang v ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * S.θ)]
        have g2 : |S.u + S'.u - 2 * v 0| ≤ 4 * B * ang v ^ 2 := by
          have : |S.u + S'.u - 2 * v 0| ≤ |S.u| + |S'.u| + 2 * |v 0| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_two]
            linarith [abs_add_le S.u S'.u]
          nlinarith [mul_le_mul hB hav1 zero_le_one (by linarith)]
        rw [div_le_iff₀ (by positivity)]
        have g3 : 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * m) ≤ 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * S.θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hS.2.2.2.1]
        refine le_trans ?_ g3
        have g4 : 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * m) = |S.u - S'.u| * (4 * B * ang v ^ 2) := by
          field_simp; ring
        rw [g4]
        exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)
      have g5 : |(‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) * (S'.θ - S.θ) / (2 * S.θ * S'.θ)| ≤
          2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * S.θ * S'.θ), ← norm_sub_e1_sq,
          abs_of_nonneg (sq_nonneg _), norm_sub_e1_sq, abs_sub_comm S'.θ]
        have g6 : ‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2 ≤ 4 * B ^ 2 * ang v ^ 2 := by
          have q1 : |2 * S'.u * v 0| ≤ 2 * B * ang v := by
            rw [abs_mul, abs_mul, abs_two]
            have := mul_le_mul hu' hv0 (abs_nonneg _) (by linarith)
            linarith
          have q2 : S'.u ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
          have q3 := abs_le.1 q1
          have q4 : 1 ≤ ang v ^ 2 := by nlinarith
          have q5 : 1 ≤ B ^ 2 := by nlinarith
          have q6 : ang v ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_left (by positivity) q5
          have q7 : B ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_right (by positivity) q4
          have q8 : 2 * B * ang v ≤ B ^ 2 + ang v ^ 2 := by nlinarith [sq_nonneg (B - ang v)]
          nlinarith
        rw [div_le_iff₀ (by positivity)]
        have g3 : 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * m * m) ≤
            2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * S.θ * S'.θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hS'.2.2.2.1 hm.le (by positivity)
          linarith [hS.2.2.2.1]
        refine le_trans ?_ g3
        have g4 : 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * m * m) =
            (4 * B ^ 2 * ang v ^ 2) * |S.θ - S'.θ| := by
          field_simp; ring
        rw [g4]
        exact mul_le_mul_of_nonneg_right g6 (abs_nonneg _)
      calc _ ≤ _ := add_le_add g1 g5
        _ = _ := by ring
    have e4 : gasLog S.ρ S.u S.θ v - gasLog S'.ρ S'.u S'.θ v =
        (Real.log S.ρ - Real.log S'.ρ) - 3 / 2 * (Real.log (2 * Real.pi * S.θ) - Real.log (2 * Real.pi * S'.θ)) -
        ((‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ)) := by
      unfold gasLog; ring
    rw [e4]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have q4 : 1 ≤ ang v ^ 2 := by nlinarith
    have hd1 := abs_nonneg (S.ρ - S'.ρ)
    have hd2 := abs_nonneg (S.u - S'.u)
    have hd3 := abs_nonneg (S.θ - S'.θ)
    have f1 : |S.ρ - S'.ρ| / m ≤ 1 / m * stateDist S S' * ang v ^ 2 := by
      have : |S.ρ - S'.ρ| ≤ stateDist S S' * ang v ^ 2 := by
        unfold stateDist; nlinarith
      calc _ ≤ (stateDist S S' * ang v ^ 2) / m := div_le_div_of_nonneg_right this hm.le
        _ = _ := by ring
    have f2 : 3 / 2 * (|S.θ - S'.θ| / m) ≤ 3 / 2 / m * stateDist S S' * ang v ^ 2 := by
      have : |S.θ - S'.θ| ≤ stateDist S S' * ang v ^ 2 := by
        unfold stateDist; nlinarith
      calc _ ≤ 3 / 2 * ((stateDist S S' * ang v ^ 2) / m) := by gcongr
        _ = _ := by ring
    have f3 : (2 * B / m * |S.u - S'.u| + 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ|) * ang v ^ 2 ≤
        (2 * B / m + 2 * B ^ 2 / m ^ 2) * stateDist S S' * ang v ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have t1 : |S.u - S'.u| ≤ stateDist S S' := by unfold stateDist; linarith
      have t2 : |S.θ - S'.θ| ≤ stateDist S S' := by unfold stateDist; linarith
      rw [add_mul]
      gcongr
    have : D * stateDist S S' * ang v ^ 2 = 1 / m * stateDist S S' * ang v ^ 2 + 3 / 2 / m * stateDist S S' * ang v ^ 2 +
        (2 * B / m + 2 * B ^ 2 / m ^ 2) * stateDist S S' * ang v ^ 2 := by unfold D; ring
    rw [this]
    linarith
  have h2 := abs_exp_sub_le (gasLog S.ρ S.u S.θ v) (gasLog S'.ρ S'.u S'.θ v)
  rw [← gas_eq_exp hρ hθ, ← gas_eq_exp hρ' hθ'] at h2
  have hsd : 0 ≤ stateDist S S' := by unfold stateDist; positivity
  have ha : 0 ≤ ang v ^ k := Real.rpow_nonneg hav.le _
  have hs := (box_gas_pos hm hS v).le
  have hs' := (box_gas_pos hm hS' v).le
  have hak : ang v ^ (k + 2) = ang v ^ k * ang v ^ 2 := by
    rw [Real.rpow_add hav, Real.rpow_two]
  calc ang v ^ k * |S.gas v - S'.gas v|
      ≤ ang v ^ k * (D * stateDist S S' * ang v ^ 2 * (S.gas v + S'.gas v)) := by
        apply mul_le_mul_of_nonneg_left _ ha
        exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
    _ = D * stateDist S S' * (ang v ^ (k + 2) * S.gas v + ang v ^ (k + 2) * S'.gas v) := by rw [hak]; ring
    _ ≤ D * stateDist S S' * (A + A) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (hAb S hS v) (hAb S' hS' v)) (by positivity)
    _ = _ := by ring

theorem dens_gas {S : State} (hθ : 0 < S.θ) : dens S.gas = S.ρ := integral_maxwellian hθ _

theorem integrable_ang_mul_of_le {A : ℝ} {g : Vec3 → ℝ} (hg : Measurable g) {k : ℝ} (hk : k + 3 < 6)
    (h : ∀ᵐ v : Vec3, ang v ^ (6 : ℝ) * |g v| ≤ A) : Integrable (fun v => ang v ^ k * |g v|) := by
  have hi := (integrable_ang_rpow_neg (α := 6 - k) (by linarith)).const_mul A
  have hmeas : Measurable (fun v => ang v ^ k * |g v|) := (core_ang_meas.pow_const _).mul (core_meas_abs hg)
  apply hi.mono' hmeas.aestronglyMeasurable
  filter_upwards [h] with v hv
  have hav := ang_pos v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hav.le _) (abs_nonneg _))]
  have h1 := core_weight_unwrap hv
  calc ang v ^ k * |g v| ≤ ang v ^ k * (A * ang v ^ (-6 : ℝ)) := by gcongr
    _ = A * (ang v ^ k * ang v ^ (-6 : ℝ)) := by ring
    _ = A * ang v ^ (-(6 - k)) := by rw [← Real.rpow_add hav]; congr 2; ring

theorem massFlux_gas {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) {S : State} (hS : S.InBox m B) :
    massFlux S.gas = S.ρ * S.u := by
  have hθ := box_θ_pos hm hS
  have h := integral_maxwellian_smul (ρ := S.ρ) hθ (S.u • e1)
  have h1 : (∫ v : Vec3, S.gas v • v) = S.ρ • (S.u • e1) := h
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB 6 (by norm_num)
  have hm1 := gas_meas S
  have hi : Integrable (fun v : Vec3 => S.gas v • v) := by
    have h2 := integrable_ang_mul_of_le (k := 1) hm1 (by norm_num) (Eventually.of_forall fun v => by
      rw [abs_of_nonneg (box_gas_pos hm hS v).le]; exact hAb S hS v)
    apply h2.mono' (by fun_prop)
    filter_upwards with v
    rw [norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_ang v) (abs_nonneg _)
  have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm hi
  rw [h1] at h3
  have h4 : massFlux S.gas = ∫ v : Vec3, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (S.gas v • v) := by
    unfold massFlux
    apply integral_congr_ae
    filter_upwards with v
    simp [mul_comm]
  rw [h4, h3]
  simp [e1, stdBasis]

/-! ### The derivative of the reference along a path -/

/-! ### The difference between the gas and the reference along the free paths -/

/-- The point at the time `s` on the free path that starts in `z` at the time `t₀`. -/
noncomputable def linePath (t₀ s : ℝ) (z : Phase) : Phase := (z.1 + (s - t₀) * z.2 0, z.2)

theorem linePath_meas (t₀ : ℝ) : Measurable (fun q : ℝ × Phase => linePath t₀ q.1 q.2) := by
  unfold linePath
  fun_prop

theorem linePath_mp (t₀ s : ℝ) : MeasurePreserving (linePath t₀ s) volume volume := by
  have hm : Measurable (linePath t₀ s) := (linePath_meas t₀).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change (volume.prod volume) (linePath t₀ s ⁻¹' S) = (volume.prod volume) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro v
  have hslice : MeasurableSet ((fun x : ℝ => (x, v)) ⁻¹' S) := (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure ℝ) ((s - t₀) * v 0)).measure_preimage hslice.nullMeasurableSet

/-- A property that holds almost everywhere at each time holds along almost every path. -/
theorem ae_paths {t₀ : ℝ} {P : ℝ × Phase → Prop} (hm : MeasurableSet {z | P z})
    (hb : ∀ s ≥ t₀, ∀ᵐ z : Phase ∂volume, P (s, z)) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s : ℝ ∂volume, t₀ ≤ s → P (s, linePath t₀ s z) := by
  have hs : MeasurableSet {q : ℝ × Phase | t₀ ≤ q.1 → P (q.1, linePath t₀ q.1 q.2)} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_const measurable_fst).compl.union
      ((measurable_fst.prodMk (linePath_meas t₀)) hm)
  apply (Measure.ae_ae_comm hs).mp
  filter_upwards with s
  by_cases h : t₀ ≤ s
  · filter_upwards [(linePath_mp t₀ s).quasiMeasurePreserving.ae (hb s h)] with z hz
    exact fun _ => hz
  · exact Eventually.of_forall fun _ hs' => (h hs').elim

/-- The difference `d` between the gas `f` and the local Maxwellian with the states `S`, with its derivative `J` along the
free paths, and the bounds that we need. -/
structure LineData (p t₀ m B A K E : ℝ) (S : ℝ → ℝ → State) (f d J : ℝ × Phase → ℝ) : Prop where
  f_meas : Measurable f
  d_meas : Measurable d
  J_meas : Measurable J
  f_nonneg : ∀ q, 0 ≤ f q
  d_eq : ∀ q, d q = f q - (S q.1 q.2.1).gas q.2.2
  box : ∀ t x, (S t x).InBox m B
  f_bound : ∀ t, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f (t, z) ≤ A
  gas_bound : ∀ t x v, ang v ^ p * (S t x).gas v ≤ A
  d_bound : ∀ t, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d (t, z)| ≤ A
  J_bound : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, |J (t, z)| ≤ K
  J_eq : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |J (t, z) - Q (fun w => f (t, z.1, w)) z.2| ≤ E / t
  mild : ∀ᵐ z : Phase ∂volume, ∀ t ≥ t₀,
    IntervalIntegrable (fun s => J (s, linePath t₀ s z)) volume t₀ t ∧
    d (t, linePath t₀ t z) = d (t₀, z) + ∫ s in t₀..t, J (s, linePath t₀ s z)
  mean : Tendsto (fun t => ⨆ a : ℝ, ∫⁻ z in Icc (a - 1) (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |d (t, z)|)
    atTop (𝓝 0)

/-- Bounds for the density and the flux of a function with a bound for the norm. -/
theorem slice_moments {p W : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ W) :
    Integrable g ∧ Integrable (fun v => v 0 * g v) ∧
      |dens g| ≤ W * (∫ w : Vec3, ang w ^ (-4 : ℝ)) ∧ |massFlux g| ≤ W * (∫ w : Vec3, ang w ^ (-4 : ℝ)) := by
  have hi := core_int_four.const_mul W
  have key : ∀ᵐ v : Vec3, |g v| ≤ W * ang v ^ (-4 : ℝ) ∧ |v 0 * g v| ≤ W * ang v ^ (-4 : ℝ) := by
    filter_upwards [hb] with v hv
    have hav := ang_pos v
    have hav1 := one_le_ang v
    have h1 := core_weight_unwrap hv
    have hW : 0 ≤ W := (mul_nonneg (Real.rpow_nonneg hav.le _) (abs_nonneg _)).trans hv
    have h2 : |v 0 * g v| ≤ W * ang v ^ (-4 : ℝ) := by
      rw [abs_mul]
      calc |v 0| * |g v| ≤ ang v * (W * ang v ^ (-p)) :=
            mul_le_mul (core_coord_le v) h1 (abs_nonneg _) hav.le
        _ = W * ang v ^ (1 + -p) := by rw [Real.rpow_add hav, Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hav1 (by linarith)) hW
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hav1 (by linarith)) hW), h2⟩
  have i1 : Integrable g := by
    apply hi.mono' hg.aestronglyMeasurable
    filter_upwards [key] with v hv
    exact hv.1
  have i2 : Integrable (fun v => v 0 * g v) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [key] with v hv
    exact hv.2
  refine ⟨i1, i2, ?_, ?_⟩
  · unfold dens
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae i1.abs hi ?_)
    filter_upwards [key] with v hv
    exact hv.1
  · unfold massFlux
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae i2.abs hi ?_)
    filter_upwards [key] with v hv
    exact hv.2

/-! ### The flux through the free paths tends to zero -/

/-- The flux of `d²` through a path with the velocity `v`. -/
noncomputable def fluxLine (d : ℝ × Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  ∫ w : Vec3, |w 0 - q.2.2 0| * d (q.1, q.2.1, w) ^ 2

theorem fluxLine_nonneg (d : ℝ × Phase → ℝ) (q : ℝ × Phase) : 0 ≤ fluxLine d q :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem restrict_strip (s : Set ℝ) :
    (volume : Measure Phase).restrict (s ×ˢ (univ : Set Vec3)) = (volume.restrict s).prod volume := by
  change (volume.prod volume).restrict (s ×ˢ (univ : Set Vec3)) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem lintegral_strip_vel (a b : ℝ) {g : Vec3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in Icc a b ×ˢ (univ : Set Vec3), g z.2 = ENNReal.ofReal (b - a) * ∫⁻ v, g v := by
  rw [restrict_strip, lintegral_prod (fun z : ℝ × Vec3 => g z.2) (hg.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  rw [mul_comm]

/-- The square of `d` along a path. -/
theorem square_mild {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ}
    (hD : LineData p t₀ m B A K E S f d J) :
    ∀ᵐ z : Phase ∂volume, ∀ t ≥ t₀,
      IntervalIntegrable (fun s => 2 * d (s, linePath t₀ s z) * J (s, linePath t₀ s z)) volume t₀ t ∧
      d (t, linePath t₀ t z) ^ 2 = d (t₀, z) ^ 2 +
        ∫ s in t₀..t, 2 * d (s, linePath t₀ s z) * J (s, linePath t₀ s z) := by
  have hm : MeasurableSet {q : ℝ × Phase | |J q| ≤ K} := measurableSet_le (core_meas_abs hD.J_meas) measurable_const
  filter_upwards [hD.mild, ae_paths hm hD.J_bound] with z hz hJ
  intro t ht
  have h0 : linePath t₀ t₀ z = z := by simp [linePath]
  have h1 := path_chain (K := fun q : ℝ × ℝ => q.2 ^ 2) (Y := fun s => d (s, linePath t₀ s z))
    (β := fun s => J (s, linePath t₀ s z)) (Λ := K) ht (fun s _ y => by fun_prop) (hz t ht).1
    (by
      filter_upwards [ae_restrict_of_ae hJ, ae_restrict_mem measurableSet_Ioc] with s hs hsI
      exact hs hsI.1.le)
    (by
      intro s hs
      simp only [h0]
      exact (hz s hs.1).2)
  have h2 : ∀ s : ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.2 ^ 2) (s, d (s, linePath t₀ s z)) (1, J (s, linePath t₀ s z)) =
      2 * d (s, linePath t₀ s z) * J (s, linePath t₀ s z) := by
    intro s
    have h3 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2)
        ((2 * d (s, linePath t₀ s z)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, d (s, linePath t₀ s z)) := by
      have h4 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, d (s, linePath t₀ s z)) : ℝ × ℝ))).pow 2
      simpa using h4
    rw [h3.fderiv]
    simp
  simp only [h2, h0] at h1
  exact h1

/-- Bounds at almost every point for the difference. -/
theorem point_bounds {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {x : ℝ} (w : Vec3) (h : ang w ^ p * |x| ≤ A) :
    ang w * |x| ≤ A ∧ |x| ≤ A * ang w ^ (-4 : ℝ) ∧ |x| ≤ A ∧ ang w * x ^ 2 ≤ A * A * ang w ^ (-4 : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := core_planar_weights hp hA w (abs_nonneg x) h
  refine ⟨h1, h2, h3, ?_⟩
  calc _ = (ang w * |x|) * |x| := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ A * (A * ang w ^ (-4 : ℝ)) := mul_le_mul h1 h2 (abs_nonneg _) hA
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- For late times the flux through the free paths is small. -/
theorem flux_small {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hD : LineData p t₀ m B A K E S f d J) {R T ε : ℝ} (hR : 0 < R) (hT : 0 < T) (hε : 0 < ε) :
    ∃ a₀ ≥ t₀, ∀ t, a₀ + T ≤ t → ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R →
      ∫ s in Icc (t - T) t, fluxLine d (s, linePath t₀ s z) ≤ ε := by
  let C := T * ((1 + R) * A) + 2 * A + T * (2 * K) + 1
  have hC : 0 < C := by unfold C; positivity
  let η := ε / C
  have hη : 0 < η := by unfold η; positivity
  have hev := hD.mean.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 ((eventually_ge_atTop t₀).and hev)
  refine ⟨a₀, (ha₀ a₀ le_rfl).1, ?_⟩
  intro t ht
  have hdm := hD.d_meas
  have hJm := hD.J_meas
  have hd2 : ∀ r, Measurable (fun z : Phase => d (r, z)) := fun r => hdm.comp (measurable_const.prodMk measurable_id)
  have hJ2 : ∀ r, Measurable (fun z : Phase => J (r, z)) := fun r => hJm.comp (measurable_const.prodMk measurable_id)
  have hang : Measurable (fun z : Phase => ang z.2) := core_ang_meas.comp measurable_snd
  have haa : t₀ ≤ a₀ := (ha₀ a₀ le_rfl).1
  have hta : a₀ ≤ t - T := by linarith
  have htt : t₀ ≤ t := by linarith
  let I := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-4 : ℝ))
  have hIfin : I < ⊤ := by
    have h1 := core_int_four.lintegral_lt_top
    exact h1
  have hwm : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v ^ (-4 : ℝ))) :=
    (core_ang_meas.pow_const _).ennreal_ofReal
  have hpt : ∀ r, ∀ᵐ z : Phase ∂volume, ang z.2 * |d (r, z)| ≤ A ∧ |d (r, z)| ≤ A * ang z.2 ^ (-4 : ℝ) ∧
      |d (r, z)| ≤ A ∧ ang z.2 * d (r, z) ^ 2 ≤ A * A * ang z.2 ^ (-4 : ℝ) := by
    intro r
    filter_upwards [hD.d_bound r] with z hz
    exact point_bounds hp hA z.2 hz
  let A' := A * A * (I.toReal)
  have hflux := flux_along_free_paths (T := t) (ℓ := 1) htt le_rfl (F := fun _ r z => d (r, z) ^ 2)
    (q := fun _ r z => 2 * d (r, z) * J (r, z))
    ((hdm.comp measurable_snd).pow_const 2)
    (((hdm.comp measurable_snd).const_mul 2).mul (hJm.comp measurable_snd))
    (fun _ _ _ => sq_nonneg _) (A := fun _ => A')
    (by
      intro _ r _ a
      calc ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 * d (r, z) ^ 2)
          ≤ ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (A * A) * ENNReal.ofReal (ang z.2 ^ (-4 : ℝ)) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_of_ae (hpt r)] with z hz
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hz.2.2.2
        _ = ENNReal.ofReal A' := by
            rw [lintegral_strip_vel a (a + 1) (hwm.const_mul _), lintegral_const_mul _ hwm]
            have h1 : ENNReal.ofReal (a + 1 - a) = 1 := by simp
            rw [h1, one_mul]
            have h2 : ENNReal.ofReal A' = ENNReal.ofReal (A * A) * I := by
              unfold A'
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hIfin.ne]
            exact h2.symm)
    (by
      intro _ a
      have h1 : ∀ r ∈ Icc t₀ t, ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal |2 * d (r, z) * J (r, z)| ≤ ENNReal.ofReal (2 * K * A) * I := by
        intro r hr
        calc _ ≤ ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3),
              ENNReal.ofReal (2 * K * A) * ENNReal.ofReal (ang z.2 ^ (-4 : ℝ)) := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_of_ae (hpt r), ae_restrict_of_ae (hD.J_bound r hr.1)] with z hz hz'
              rw [← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              rw [abs_mul, abs_mul, abs_two]
              calc 2 * |d (r, z)| * |J (r, z)| ≤ 2 * (A * ang z.2 ^ (-4 : ℝ)) * K := by
                    apply mul_le_mul _ hz' (abs_nonneg _)
                      (mul_nonneg two_pos.le (mul_nonneg hA (Real.rpow_nonneg (ang_pos _).le _)))
                    linarith [hz.2.1]
                _ = _ := by ring
          _ = _ := by
              rw [lintegral_strip_vel a (a + 1) (hwm.const_mul _), lintegral_const_mul _ hwm]
              have h1 : ENNReal.ofReal (a + 1 - a) = 1 := by simp
              rw [h1, one_mul]
      calc _ ≤ ∫⁻ _r in Icc t₀ t, ENNReal.ofReal (2 * K * A) * I := setLIntegral_mono measurable_const h1
        _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIfin) ENNReal.ofReal_lt_top)
    (by
      intro _
      filter_upwards [square_mild hD] with z hz
      exact fun r hr => hz r hr.1)
  filter_upwards [hflux] with z hz hzR
  have h1 := (hz (t - T) t (haa.trans hta) (by linarith) le_rfl).1
  -- the means over the strips
  have hv0 : |z.2 0| ≤ R := (PiLp.norm_apply_le z.2 0).trans hzR
  have hmean : ∀ r ∈ Icc (t - T) t, ∀ c' : ℝ,
      ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |d (r, z')| ≤ ENNReal.ofReal η := by
    intro r hr c'
    have h2 := (ha₀ r (hta.trans hr.1)).2.le
    have h3 := (le_iSup (fun a : ℝ => ∫⁻ z in Icc (a - 1) (a + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal |d (r, z)|) (c' + 1)).trans h2
    have h4 : c' + 1 - 1 = c' := by ring
    have h5 : c' + 1 + 1 = c' + 2 * 1 := by ring
    rwa [h4, h5] at h3
  have hcomp : ∀ r ∈ Icc (t - T) t, ∀ (c' D : ℝ) (G : Phase → ℝ), 0 ≤ D →
      (∀ᵐ z' : Phase ∂volume, G z' ≤ D * |d (r, z')|) →
      ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (G z') ≤ ENNReal.ofReal (D * η) := by
    intro r hr c' D G hD0 hG
    calc _ ≤ ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal D * ENNReal.ofReal |d (r, z')| := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae hG] with z' hz'
          rw [← ENNReal.ofReal_mul hD0]
          exact ENNReal.ofReal_le_ofReal hz'
      _ = ENNReal.ofReal D * ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |d (r, z')| :=
          lintegral_const_mul _ (core_meas_abs (hd2 r)).ennreal_ofReal
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal η := by gcongr; exact hmean r hr c'
      _ = _ := (ENNReal.ofReal_mul hD0).symm
  have htime : ∀ (G : ℝ → ℝ≥0∞) (b : ℝ), 0 ≤ b → (∀ r ∈ Icc (t - T) t, G r ≤ ENNReal.ofReal b) →
      ∫⁻ r in Icc (t - T) t, G r ≤ ENNReal.ofReal (T * b) := by
    intro G b hb hG
    calc _ ≤ ∫⁻ _r in Icc (t - T) t, ENNReal.ofReal b := setLIntegral_mono measurable_const hG
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hb]
        congr 1; ring
  have e1 : ENNReal.ofReal (1 / (2 * 1)) * (∫⁻ r in Icc (t - T) t,
      ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (|z'.2 0 - z.2 0| * d (r, z') ^ 2)) ≤ ENNReal.ofReal (T * ((1 + R) * A * η)) := by
    refine le_trans (mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (by norm_num))) ?_
    apply htime _ _ (by positivity)
    intro r hr
    apply hcomp r hr _ _ _ (by positivity)
    filter_upwards [hpt r] with z' hz'
    apply (core_planar_flux_point z'.2 (z.2 0) hz'.1).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hA
    linarith
  have e2 : (⨆ r ∈ Icc (t - T) t, ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
      (univ : Set Vec3), ENNReal.ofReal (d (r, z') ^ 2)) ≤ ENNReal.ofReal (A * η) := by
    apply iSup₂_le
    intro r hr
    apply hcomp r hr _ _ _ hA
    filter_upwards [hpt r] with z' hz'
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hz'.2.2.1 (abs_nonneg _)
  have e3 : (∫⁻ r in Icc (t - T) t, ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
      (univ : Set Vec3), ENNReal.ofReal |2 * d (r, z') * J (r, z')|) ≤ ENNReal.ofReal (T * (2 * K * η)) := by
    apply htime _ _ (by positivity)
    intro r hr
    apply hcomp r hr _ _ _ (by positivity)
    filter_upwards [hD.J_bound r (haa.trans (hta.trans hr.1))] with z' hz'
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |d (r, z')| * |J (r, z')| ≤ 2 * |d (r, z')| * K := by gcongr
      _ = _ := by ring
  have h2 : (∫⁻ r in Icc (t - T) t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| *
      d (r, z.1 + z.2 0 * (r - t₀), w) ^ 2)) ≤ ENNReal.ofReal ε := by
    refine h1.trans ?_
    have h3 := add_le_add e1 (add_le_add (mul_le_mul_right e2 2) e3)
    refine h3.trans ?_
    have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h4, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h5 : η * C = ε := div_mul_cancel₀ _ hC.ne'
    have h6 : η * C = T * ((1 + R) * A * η) + (2 * (A * η) + T * (2 * K * η)) + η := by unfold C; ring
    linarith
  apply (ENNReal.ofReal_le_ofReal_iff hε.le).1
  refine le_trans ?_ h2
  refine (core_ofReal_integral_le _ fun s => fluxLine_nonneg d _).trans ?_
  apply lintegral_mono
  intro r
  refine (core_ofReal_integral_le _ fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)).trans ?_
  apply lintegral_mono
  intro w
  change ENNReal.ofReal (|w 0 - z.2 0| * d (r, z.1 + (r - t₀) * z.2 0, w) ^ 2) ≤ _
  rw [mul_comm (r - t₀)]

/-! ### The collisions near Maxwellians with parameters in a box -/

/-! ### The difference tends to zero in the norm of the solution -/

theorem slice_meas {g : ℝ × Phase → ℝ} (hg : Measurable g) (t x : ℝ) : Measurable (fun w : Vec3 => g (t, x, w)) :=
  hg.comp (f := fun w : Vec3 => (t, x, w)) (by fun_prop)

end GasFollowsEuler.ConvergeAux

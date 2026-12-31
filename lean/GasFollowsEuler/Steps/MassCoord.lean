-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.MassCoordAux

public import Mathlib.Analysis.Calculus.BumpFunction.Normed

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

public import Mathlib.Analysis.Calculus.Rademacher

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

section Private

open MassCoordAux

variable {p W a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-! ### Integrals of the density and of the flux -/

private lemma mc_locInt {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hb : ∀ᵐ x ∂volume, |g x| ≤ K) :
    LocallyIntegrable g volume := by
  refine (locallyIntegrable_const K).mono hg.aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  exact hx.trans (le_abs_self K)

private lemma mc_rho_loc (h : Bdd p W a b f f₀) {t : ℝ} (ht : t ∈ Icc a b) : LocallyIntegrable (rho f t) volume :=
  mc_locInt ((measurable_rho h.sol.meas).comp (measurable_const.prodMk measurable_id))
    ((h.bounds ht).mono fun _ hx => hx.1)

private lemma mc_rho_ii (h : Bdd p W a b f f₀) {t : ℝ} (ht : t ∈ Icc a b) (x x' : ℝ) :
    IntervalIntegrable (rho f t) volume x x' :=
  ((mc_rho_loc h ht).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma mc_flux_time (h : Bdd p W a b f f₀) :
    ∀ᵐ x : ℝ ∂volume, ∀ᵐ s ∂volume.restrict (Icc a b), |flux f s x| ≤ momC p W := by
  have hm : Measurable (fun q : ℝ × ℝ => |flux f q.2 q.1|) :=
    continuous_abs.measurable.comp ((measurable_flux h.sol.meas).comp measurable_swap)
  rw [Measure.ae_ae_comm (p := fun (x s : ℝ) => |flux f s x| ≤ momC p W) (measurableSet_le hm measurable_const)]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (h.bounds hs).mono fun _ hx => hx.2

private lemma mc_flux_ii (h : Bdd p W a b f f₀) {x : ℝ}
    (hx : ∀ᵐ s ∂volume.restrict (Icc a b), |flux f s x| ≤ momC p W) :
    IntervalIntegrable (fun s => flux f s x) volume a b := by
  have hm : Measurable (fun s => flux f s x) :=
    (measurable_flux h.sol.meas).comp (measurable_id.prodMk measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.hab]
  exact (integrableOn_const (C := (momC p W : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hm.aestronglyMeasurable hx

private lemma mc_int_bound {g : ℝ → ℝ} {K c d : ℝ} (hcd : c ≤ d)
    (h : ∀ᵐ s ∂volume.restrict (Ioc c d), |g s| ≤ K) : |∫ s in c..d, g s| ≤ K * (d - c) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := g) (g := fun _ => K) hcd
    ((ae_restrict_iff' measurableSet_Ioc).mp h) intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
  exact h1

/-! ### Lipschitz continuity -/

private lemma mc_lip (h : Bdd p W a b f f₀) {y : ℝ → ℝ → ℝ}
    (hspace : ∀ t ∈ Icc a b, ∀ x x', y t x' - y t x = ∫ r in x..x', rho f t r)
    (htime : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ ∂volume, y t x - y a x = -∫ s in a..t, flux f s x) :
    LipschitzOnWith (momC p W + momC p W) (Function.uncurry y) (Icc a b ×ˢ univ) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, h.hab⟩
  have hx : ∀ t ∈ Icc a b, LipschitzWith (momC p W) (y t) := by
    intro t ht
    have ho : ∀ x x' : ℝ, x ≤ x' → |y t x' - y t x| ≤ (momC p W : ℝ) * (x' - x) := by
      intro x x' hxx
      rw [hspace t ht x x']
      exact mc_int_bound hxx (ae_restrict_of_ae ((h.bounds ht).mono fun _ hr => hr.1))
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x x' with hle | hle
    · rw [abs_sub_comm (y t x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ho x x' hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ho x' x hle
  have ho : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ∀ x, |y t x - y s x| ≤ (momC p W : ℝ) * (t - s) := by
    intro s hs t ht hst
    have hall : ∀ᵐ x : ℝ ∂volume, |y t x - y s x| ≤ (momC p W : ℝ) * (t - s) := by
      filter_upwards [htime s hs, htime t ht, mc_flux_time h] with x hsx htx hbx
      have hii := mc_flux_ii h hbx
      have h1 : IntervalIntegrable (fun r => flux f r x) volume a s := hii.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le h.hab]; exact Icc_subset_Icc_right hs.2)
      have h2 : IntervalIntegrable (fun r => flux f r x) volume s t := hii.mono_set (by
        rw [uIcc_of_le hst, uIcc_of_le h.hab]; exact Icc_subset_Icc hs.1 ht.2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have he : y t x - y s x = -∫ r in s..t, flux f r x := by linarith
      rw [he, abs_neg]
      exact mc_int_bound hst (ae_restrict_of_ae_restrict_of_subset
        (show Ioc s t ⊆ Icc a b from fun r hr => ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩) hbx)
    have hc : IsClosed {x | |y t x - y s x| ≤ (momC p W : ℝ) * (t - s)} :=
      isClosed_le ((hx t ht).continuous.sub (hx s hs).continuous).abs continuous_const
    intro x
    have hd := hc.closure_eq ▸ (Measure.dense_of_ae hall) x
    exact hd
  refine LipschitzOnWith.of_dist_le_mul ?_
  rintro ⟨s, x⟩ hs ⟨t, x'⟩ ht
  change dist (y s x) (y t x') ≤ ((momC p W + momC p W : NNReal) : ℝ) * dist (s, x) (t, x')
  have h1 : dist (y s x) (y t x) ≤ (momC p W : ℝ) * dist s t := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hle | hle
    · rw [abs_sub_comm (y s x), abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ho s hs.1 t ht.1 hle x
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ho t ht.1 s hs.1 hle x
  rw [Prod.dist_eq, NNReal.coe_add, add_mul]
  refine (dist_triangle _ (y t x) _).trans (add_le_add ?_ ?_)
  · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (momC p W).coe_nonneg)
  · exact ((hx t ht.1).dist_le_mul x x').trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (momC p W).coe_nonneg)

/-! ### The constant of integration -/

/-- A locally integrable function that is orthogonal to all test functions with integral zero is constant. -/
private lemma mc_const {H : ℝ → ℝ} (hH : LocallyIntegrable H volume)
    (h : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → (∫ x, ψ x) = 0 → (∫ x, ψ x * H x) = 0) :
    ∃ c, ∀ᵐ x ∂volume, H x = c := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let β : ℝ → ℝ := B.normed volume
  have hβc : Continuous β := B.continuous_normed
  have hβs : HasCompactSupport β := B.hasCompactSupport_normed
  have hβ1 : (∫ x, β x) = 1 := B.integral_normed
  have hβi : Integrable β volume := hβc.integrable_of_hasCompactSupport hβs
  have hβH : Integrable (fun x => β x * H x) volume := hH.integrable_smul_left_of_hasCompactSupport hβc hβs
  refine ⟨∫ x, β x * H x, ?_⟩
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℝ))
    (f := fun x => H x - ∫ x, β x * H x) (hH.sub (locallyIntegrable_const _)) (fun g hg hgs => by
      have hgc : Continuous g := hg.continuous
      have hgi : Integrable g volume := hgc.integrable_of_hasCompactSupport hgs
      have hgH : Integrable (fun x => g x * H x) volume := hH.integrable_smul_left_of_hasCompactSupport hgc hgs
      have h1 := h (fun x => g x - (∫ x, g x) * β x) (hgc.sub (continuous_const.mul hβc))
        (hgs.sub (hβs.mul_left)) (by
          rw [integral_sub hgi (hβi.const_mul _), integral_const_mul, hβ1, mul_one, sub_self])
      have h2 : (∫ x, (g x - (∫ x, g x) * β x) * H x) = (∫ x, g x * H x) - (∫ x, g x) * ∫ x, β x * H x := by
        rw [← integral_const_mul, ← integral_sub hgH (hβH.const_mul _)]
        congr 1; ext x; ring
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub hgH (hgi.mul_const _), integral_mul_const]
      linarith)
  filter_upwards [h0] with x hx
  linarith

/-- The primitive of a test function with integral zero is a test function. -/
private lemma mc_primitive {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) (h0 : (∫ x, ψ x) = 0) :
    ∃ R : ℝ, ∃ φ : ℝ → ℝ, 0 < R ∧ ContDiff ℝ 1 φ ∧ deriv φ = ψ ∧ HasCompactSupport φ ∧
      (∀ x, x ∉ Ioc (-R) R → ψ x = 0) ∧ (∀ x, x ∉ Ioo (-R) R → φ x = 0) := by
  obtain ⟨R, hR0, hR⟩ := hψs.exists_pos_le_norm
  have hz : ∀ x, x ∉ Ioo (-R) R → ψ x = 0 := by
    intro x hx
    refine hR x ?_
    rw [Real.norm_eq_abs]
    by_contra hc
    exact hx (abs_lt.mp (not_le.mp hc))
  have hz' : ∀ x, x ∉ Ioc (-R) R → ψ x = 0 := fun x hx => hz x fun h => hx ⟨h.1, h.2.le⟩
  have hd : ∀ x, HasDerivAt (fun x => ∫ r in (-R)..x, ψ r) (ψ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
      (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt
  have hdd : deriv (fun x => ∫ r in (-R)..x, ψ r) = ψ := funext fun x => (hd x).deriv
  have hφ0 : ∀ x, x ∉ Ioo (-R) R → (∫ r in (-R)..x, ψ r) = 0 := by
    intro x hx
    rcases le_or_gt x (-R) with hle | hgt
    · rw [intervalIntegral.integral_symm, neg_eq_zero]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr => hz r fun hc => ?_)
      rw [uIoc_of_le hle] at hr
      linarith [hr.2, hc.1]
    · have hxR : R ≤ x := by
        by_contra hc; exact hx ⟨hgt, not_le.mp hc⟩
      rw [intervalIntegral.integral_of_le hgt.le, ← h0]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => hz r fun hc => hr ⟨hc.1, hc.2.le.trans hxR⟩
  refine ⟨R, fun x => ∫ r in (-R)..x, ψ r, hR0, ?_, hdd, ?_, hz', hφ0⟩
  · rw [contDiff_one_iff_deriv, hdd]
    exact ⟨fun x => (hd x).differentiableAt, hψ⟩
  · exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
      fun x hx => hφ0 x fun hc => hx ⟨hc.1.le, hc.2.le⟩

/-- Integration by parts against the primitive of the density. -/
private lemma mc_parts {R : ℝ} (hR : 0 < R) {φ ψ r : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hd : deriv φ = ψ)
    (hφs : HasCompactSupport φ) (hψ0 : ∀ x, x ∉ Ioc (-R) R → ψ x = 0) (hφ0 : ∀ x, x ∉ Ioo (-R) R → φ x = 0)
    (hr : LocallyIntegrable r volume) :
    (∫ x, φ x * r x) = -∫ x, ψ x * ∫ r' in (0 : ℝ)..x, r r' := by
  have hii : ∀ x x' : ℝ, IntervalIntegrable r volume x x' := fun x x' =>
    (hr.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hψc : Continuous ψ := hd ▸ hφ.continuous_deriv le_rfl
  have hψs : HasCompactSupport ψ := hd ▸ hφs.deriv
  have hP : Continuous (fun x => ∫ r' in (0 : ℝ)..x, r r') := intervalIntegral.continuous_primitive hii 0
  have h1 := ac_prod_sub_eq_integral (a := -R) (t := R) (by linarith) (y := φ) (y' := ψ)
    (w := fun x => ∫ r' in (0 : ℝ)..x, r r') (w' := r) (hψc.intervalIntegrable _ _) (hii _ _)
    (fun s _ => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd ▸ (hφ.differentiable one_ne_zero x).hasDerivAt) (hψc.intervalIntegrable _ _)]
      ring)
    (fun s _ => (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm)
  have hRn : φ R = 0 := hφ0 R fun h => lt_irrefl _ h.2
  have hRn' : φ (-R) = 0 := hφ0 (-R) fun h => lt_irrefl _ h.1
  rw [hRn, hRn', zero_mul, zero_mul, sub_self, intervalIntegral.integral_of_le (by linarith)] at h1
  have i1 : Integrable (fun x => ψ x * ∫ r' in (0 : ℝ)..x, r r') volume :=
    (hψc.mul hP).integrable_of_hasCompactSupport hψs.mul_right
  have i2 : Integrable (fun x => φ x * r x) volume :=
    hr.integrable_smul_left_of_hasCompactSupport hφ.continuous hφs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hψ0 x hx, hφ0 x fun h => hx ⟨h.1, h.2.le⟩, zero_mul, zero_mul, add_zero]), integral_add i1 i2] at h1
  linarith

/-- The primitive of the density changes by the integral of the flux, up to a constant. -/
private lemma mc_exists_const (h : Bdd p W a b f f₀) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ c : ℝ, ∀ᵐ x : ℝ ∂volume,
      (∫ r in (0 : ℝ)..x, rho f t r) - (∫ r in (0 : ℝ)..x, rho f a r) + (∫ s in a..t, flux f s x) = c := by
  have ha : a ∈ Icc a b := ⟨le_rfl, h.hab⟩
  have hPt : Continuous (fun x => ∫ r in (0 : ℝ)..x, rho f t r) :=
    intervalIntegral.continuous_primitive (mc_rho_ii h ht) 0
  have hPa : Continuous (fun x => ∫ r in (0 : ℝ)..x, rho f a r) :=
    intervalIntegral.continuous_primitive (mc_rho_ii h ha) 0
  have hJm : Measurable (fun x => ∫ s in a..t, flux f s x) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    exact ((measurable_flux h.sol.meas).comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hJl : LocallyIntegrable (fun x => ∫ s in a..t, flux f s x) volume := by
    refine mc_locInt hJm (K := momC p W * (t - a)) ?_
    filter_upwards [mc_flux_time h] with x hx
    exact mc_int_bound ht.1 (ae_restrict_of_ae_restrict_of_subset
      (show Ioc a t ⊆ Icc a b from fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩) hx)
  refine mc_const ((hPt.sub hPa).locallyIntegrable.add hJl) fun ψ hψ hψs h0 => ?_
  obtain ⟨R, φ, hR, hφ, hd, hφs, hψ0, hφ0⟩ := mc_primitive hψ hψs h0
  have hw := h.weak hφ hφs ht
  have h1 := mc_parts hR hφ hd hφs hψ0 hφ0 (mc_rho_loc h ht)
  have h2 := mc_parts hR hφ hd hφs hψ0 hφ0 (mc_rho_loc h ha)
  rw [h1, h2, hd] at hw
  have i1 : Integrable (fun x => ψ x * ∫ r in (0 : ℝ)..x, rho f t r) volume :=
    (hψ.mul hPt).integrable_of_hasCompactSupport hψs.mul_right
  have i2 : Integrable (fun x => ψ x * ∫ r in (0 : ℝ)..x, rho f a r) volume :=
    (hψ.mul hPa).integrable_of_hasCompactSupport hψs.mul_right
  have i3 : Integrable (fun x => ψ x * ∫ s in a..t, flux f s x) volume :=
    hJl.integrable_smul_left_of_hasCompactSupport hψ hψs
  have he : (∫ x, ψ x * ((∫ r in (0 : ℝ)..x, rho f t r) - (∫ r in (0 : ℝ)..x, rho f a r) +
      (∫ s in a..t, flux f s x))) = (∫ x, ψ x * ∫ r in (0 : ℝ)..x, rho f t r) -
        (∫ x, ψ x * ∫ r in (0 : ℝ)..x, rho f a r) + ∫ x, ψ x * ∫ s in a..t, flux f s x := by
    have e1 := integral_sub i1 i2
    have e2 := integral_add (i1.sub i2) i3
    simp only [Pi.sub_apply] at e2
    rw [← e1, ← e2]
    congr 1; ext x; ring
  refine Eq.trans ?_ (he.trans ?_)
  · rfl
  · linarith

/-- If the formula for `∂_t y` holds for every time almost everywhere, it holds almost everywhere for all times. -/
private lemma mc_time_all (h : Bdd p W a b f f₀) {y : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry y) (Icc a b ×ˢ univ))
    (htime : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ ∂volume, y t x - y a x = -∫ s in a..t, flux f s x) :
    ∀ᵐ x : ℝ ∂volume, ∀ t ∈ Icc a b, y t x - y a x = -∫ s in a..t, flux f s x := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ S, y t x - y a x = -∫ s in a..(t : ℝ), flux f s x :=
    (ae_ball_iff hSc).mpr fun t _ => htime t t.2
  filter_upwards [hall, mc_flux_time h] with x hx hbx t ht
  have h1 : Continuous (fun t : Icc a b => y t x - y a x) := by
    refine Continuous.sub ?_ continuous_const
    exact hcont.comp_continuous (f := fun t : Icc a b => ((t : ℝ), x)) (by fun_prop) fun t => ⟨t.2, mem_univ _⟩
  have h2 : Continuous (fun t : Icc a b => -∫ s in a..(t : ℝ), flux f s x) := by
    have h3 : ContinuousOn (fun t => ∫ s in a..t, flux f s x) (uIcc a b) :=
      intervalIntegral.continuousOn_primitive_interval' (mc_flux_ii h hbx) left_mem_uIcc
    rw [uIcc_of_le h.hab] at h3
    exact (continuousOn_iff_continuous_restrict.mp h3).neg
  exact congrFun (Continuous.ext_on hSd h1 h2 fun t ht => hx t ht) ⟨t, ht⟩

/-! ### The transport formula -/

/-- The points at which `y` has the derivatives `∂_t y = -ρ u` and `∂_x y = ρ`. -/
private def mcGood (a b : ℝ) (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ioo a b → DifferentiableAt ℝ (Function.uncurry y) q ∧
    fderiv ℝ (Function.uncurry y) q (0, 1) = rho f q.1 q.2 ∧ fderiv ℝ (Function.uncurry y) q (1, 0) = -flux f q.1 q.2}

private lemma mcGood_measurable (hf : Measurable (Function.uncurry f)) (y : ℝ → ℝ → ℝ) :
    MeasurableSet (mcGood a b f y) := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioo a b} := measurableSet_Ioo.preimage measurable_fst
  have h2 : MeasurableSet {q : ℝ × ℝ | DifferentiableAt ℝ (Function.uncurry y) q} :=
    measurableSet_of_differentiableAt ℝ _
  have h3 : MeasurableSet {q : ℝ × ℝ | fderiv ℝ (Function.uncurry y) q (0, 1) = rho f q.1 q.2} :=
    measurableSet_eq_fun (measurable_fderiv_apply_const ℝ _ _) (measurable_rho hf)
  have h4 : MeasurableSet {q : ℝ × ℝ | fderiv ℝ (Function.uncurry y) q (1, 0) = -flux f q.1 q.2} :=
    measurableSet_eq_fun (measurable_fderiv_apply_const ℝ _ _) (measurable_flux hf).neg
  have he : mcGood a b f y = {q : ℝ × ℝ | q.1 ∈ Ioo a b}ᶜ ∪ ({q | DifferentiableAt ℝ (Function.uncurry y) q} ∩
      ({q | fderiv ℝ (Function.uncurry y) q (0, 1) = rho f q.1 q.2} ∩
        {q | fderiv ℝ (Function.uncurry y) q (1, 0) = -flux f q.1 q.2})) := by
    ext q
    simp only [mcGood, mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff]
    tauto
  rw [he]
  exact h1.compl.union (h2.inter (h3.inter h4))

private lemma mcGood_ae (h : Bdd p W a b f f₀) {y : ℝ → ℝ → ℝ}
    (hspace : ∀ t ∈ Icc a b, ∀ x x', y t x' - y t x = ∫ r in x..x', rho f t r)
    (htime : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ Icc a b, y t x - y a x = -∫ s in a..t, flux f s x) :
    ∀ᵐ s : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume, (s, x) ∈ mcGood a b f y := by
  have hf := h.sol.meas
  have hL := mc_lip h hspace fun t ht => htime.mono fun x hx => hx t ht
  -- differentiability in both variables
  have hD : ∀ᵐ q : ℝ × ℝ ∂((volume : Measure ℝ).prod volume), q.1 ∈ Ioo a b →
      DifferentiableAt ℝ (Function.uncurry y) q := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [hL.ae_differentiableWithinAt_of_mem (μ := (volume : Measure (ℝ × ℝ)))] with q hq hqi
    exact (hq ⟨Ioo_subset_Icc_self hqi, mem_univ _⟩).differentiableAt
      (prod_mem_nhds (Icc_mem_nhds hqi.1 hqi.2) univ_mem)
  -- the derivative in `x`
  have hX : ∀ᵐ s : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume, s ∈ Ioo a b →
      DifferentiableAt ℝ (Function.uncurry y) (s, x) → fderiv ℝ (Function.uncurry y) (s, x) (0, 1) = rho f s x := by
    refine Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Ioo a b
    · have hs' := Ioo_subset_Icc_self hs
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (mc_rho_loc h hs')] with x hx _ hd
      have h1 : HasDerivAt (y s) (rho f s x) x := by
        have h2 := (hx 0).const_add (y s 0)
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
        have := hspace s hs' 0 x'
        simp only; linarith
      have h3 : HasDerivAt (y s) (fderiv ℝ (Function.uncurry y) (s, x) (0, 1)) x :=
        hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))
      exact h3.unique h1
    · exact Eventually.of_forall fun x hs' => absurd hs' hs
  -- the derivative in `t`
  have hT : ∀ᵐ x : ℝ ∂volume, ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b →
      DifferentiableAt ℝ (Function.uncurry y) (s, x) → fderiv ℝ (Function.uncurry y) (s, x) (1, 0) = -flux f s x := by
    filter_upwards [htime, mc_flux_time h] with x hx hbx
    filter_upwards [(mc_flux_ii h hbx).ae_hasDerivAt_integral] with s hsd hs hd
    have h1 : HasDerivAt (fun s' => y s' x) (-flux f s x) s := by
      have h2 := (hsd (by rw [uIcc_of_le h.hab]; exact Ioo_subset_Icc_self hs) a left_mem_uIcc).neg.const_add (y a x)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
      have := hx s' (Ioo_subset_Icc_self hs')
      simp only [Pi.neg_apply]; linarith
    have h3 : HasDerivAt (fun s' => y s' x) (fderiv ℝ (Function.uncurry y) (s, x) (1, 0)) s :=
      hd.hasFDerivAt.comp_hasDerivAt (f := fun s' : ℝ => (s', x)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
    exact h3.unique h1
  have hTm : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioo a b → DifferentiableAt ℝ (Function.uncurry y) (q.2, q.1) →
      fderiv ℝ (Function.uncurry y) (q.2, q.1) (1, 0) = -flux f q.2 q.1} := by
    have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioo a b} := measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × ℝ | DifferentiableAt ℝ (Function.uncurry y) q} :=
      measurableSet_of_differentiableAt ℝ _
    have h4 : MeasurableSet {q : ℝ × ℝ | fderiv ℝ (Function.uncurry y) q (1, 0) = -flux f q.1 q.2} :=
      measurableSet_eq_fun (measurable_fderiv_apply_const ℝ _ _) (measurable_flux hf).neg
    have h5 := (h1.compl.union (h2.compl.union h4)).preimage (measurable_swap (α := ℝ) (β := ℝ))
    convert h5 using 1
    ext q
    simp only [mem_setOf_eq, mem_preimage, mem_union, mem_compl_iff, Prod.swap]
    tauto
  have hT' := (Measure.ae_ae_comm hTm).mp hT
  filter_upwards [Measure.ae_ae_of_ae_prod hD, hX, hT'] with s h1 h2 h3
  filter_upwards [h1, h2, h3] with x h4 h5 h6 hs
  exact ⟨h4 hs, h5 hs (h4 hs), h6 hs (h4 hs)⟩

private lemma mcGood_path (h : Bdd p W a b f f₀) {y : ℝ → ℝ → ℝ}
    (hspace : ∀ t ∈ Icc a b, ∀ x x', y t x' - y t x = ∫ r in x..x', rho f t r)
    (htime : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ Icc a b, y t x - y a x = -∫ s in a..t, flux f s x) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s : ℝ ∂volume, (s, z.1 + (s - a) * z.2 0) ∈ mcGood a b f y := by
  have hm : Measurable (fun q : Phase × ℝ => (q.2, q.1.1 + (q.2 - a) * q.1.2 0)) := by fun_prop
  rw [Measure.ae_ae_comm (p := fun (z : Phase) (s : ℝ) => (s, z.1 + (s - a) * z.2 0) ∈ mcGood a b f y)
    (hm (mcGood_measurable h.sol.meas y))]
  filter_upwards [mcGood_ae h hspace htime] with s hs
  have h1 : ∀ᵐ z : Phase ∂volume, (s, z.1) ∈ mcGood a b f y := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hs
  exact (shift_mp (s - a)).quasiMeasurePreserving.ae h1

private lemma mc_direction {k : ℝ → ℝ → ℝ} {s x : ℝ} (hk : ContDiffAt ℝ 1 (Function.uncurry k) (s, x)) (r : ℝ) :
    fderiv ℝ (Function.uncurry k) (s, x) (1, r) = deriv (fun s' => k s' x) s + r * deriv (k s) x := by
  have hd := (hk.differentiableAt one_ne_zero).hasFDerivAt
  have h₁ : HasDerivAt (fun s' => k s' x) (fderiv ℝ (Function.uncurry k) (s, x) (1, 0)) s :=
    hd.comp_hasDerivAt (f := fun s' : ℝ => (s', x)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  have h₂ : HasDerivAt (k s) (fderiv ℝ (Function.uncurry k) (s, x) (0, 1)) x :=
    hd.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))
  rw [h₁.deriv, h₂.deriv]
  have he : ((1, r) : ℝ × ℝ) = (1, 0) + r • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [he, map_add, map_smul, smul_eq_mul]

/-- A continuously differentiable function of a Lipschitz curve is Lipschitz. -/
private lemma mc_comp_lip {k : ℝ → ℝ → ℝ} (hk : ∀ t ∈ Icc a b, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (t, y'))
    {u : ℝ → ℝ} {K : NNReal} (hu : LipschitzOnWith K u (Icc a b)) :
    ∃ K', LipschitzOnWith K' (fun s => k s (u s)) (Icc a b) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun s hs => ?_
  obtain ⟨C, U, hU, hC⟩ := (hk s hs (u s)).exists_lipschitzOnWith
  have hg : LipschitzOnWith (max 1 K) (fun s => (s, u s)) (Icc a b) := (LipschitzWith.id.lipschitzOnWith).prodMk hu
  have hg' : ContinuousWithinAt (fun s => (s, u s)) (Icc a b) s := hg.continuousOn s hs
  refine ⟨C * max 1 K, Icc a b ∩ (fun s => (s, u s)) ⁻¹' U, inter_mem self_mem_nhdsWithin (hg' hU), ?_⟩
  exact hC.comp (hg.mono inter_subset_left) fun s hs => hs.2

end Private

/-- The mass coordinate of a solution exists. -/
theorem exists_massCoord {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) : ∃ y : ℝ → ℝ → ℝ, IsMassCoord t₀ x₀ (Icc t₀ T) f y := by
  obtain ⟨W, h⟩ := MassCoordAux.Bdd.exists hp hT hf
  have ha : t₀ ∈ Icc t₀ T := ⟨le_rfl, hT⟩
  have hc : ∀ t : ℝ, ∃ c : ℝ, t ∈ Icc t₀ T → ∀ᵐ x : ℝ ∂volume,
      (∫ r in (0 : ℝ)..x, MassCoordAux.rho f t r) - (∫ r in (0 : ℝ)..x, MassCoordAux.rho f t₀ r) +
        (∫ s in t₀..t, MassCoordAux.flux f s x) = c := by
    intro t
    by_cases ht : t ∈ Icc t₀ T
    · obtain ⟨c, hc⟩ := mc_exists_const h ht
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun ht' => absurd ht' ht⟩
  choose c hc using hc
  have hc0 : c t₀ = 0 := by
    obtain ⟨x, hx⟩ := (hc t₀ ha).exists
    rw [intervalIntegral.integral_same, sub_self, add_zero] at hx
    exact hx.symm
  let y : ℝ → ℝ → ℝ := fun t x =>
    (∫ r in (0 : ℝ)..x, MassCoordAux.rho f t r) - c t - ∫ r in (0 : ℝ)..x₀, MassCoordAux.rho f t₀ r
  have hspace : ∀ t ∈ Icc t₀ T, ∀ x x', y t x' - y t x = ∫ r in x..x', MassCoordAux.rho f t r := by
    intro t ht x x'
    have h1 := intervalIntegral.integral_add_adjacent_intervals (mc_rho_ii h ht 0 x) (mc_rho_ii h ht x x')
    simp only [y]; linarith
  have htime : ∀ t ∈ Icc t₀ T, ∀ᵐ x : ℝ ∂volume, y t x - y t₀ x = -∫ s in t₀..t, MassCoordAux.flux f s x := by
    intro t ht
    filter_upwards [hc t ht] with x hx
    simp only [y, hc0]; linarith
  have hcont := (mc_lip h hspace htime).continuousOn
  exact ⟨y, by simp only [y, hc0]; ring, hspace, mc_time_all h hcont htime, hcont⟩

/-- The mass coordinate is Lipschitz continuous. -/
theorem massCoord_lipschitz {p : ℝ} (hp : 6 < p) (W : ℝ) (hW : 0 ≤ W) :
    ∃ K : NNReal, ∀ (t₀ T x₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), t₀ ≤ T →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) →
      IsMassCoord t₀ x₀ (Icc t₀ T) f y → LipschitzOnWith K (Function.uncurry y) (Icc t₀ T ×ˢ univ) := by
  refine ⟨MassCoordAux.momC p W + MassCoordAux.momC p W, ?_⟩
  intro t₀ T x₀ f f₀ y hT hf hb hy
  exact mc_lip (f₀ := f₀) ⟨hp, hW, hT, hf, hb⟩ hy.space fun t ht => hy.time.mono fun x hx => hx t ht

/-- The transport formula: along almost every free path a function `k(t, y(t, x))` has the derivative
`∂_t k + ρ (v₁ - u) ∂_y k`. No derivative of `f` occurs. -/
theorem massCoord_transport {p t₀ T x₀ : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {y : ℝ → ℝ → ℝ}
    (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y) {k : ℝ → ℝ → ℝ}
    (hk : ∀ t ∈ Icc t₀ T, ∀ y', ContDiffAt ℝ 1 (Function.uncurry k) (t, y')) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => deriv (fun s' => k s' (y s (z.1 + (s - t₀) * z.2 0))) s +
        (z.2 0 * dens (fun v => f s (z.1 + (s - t₀) * z.2 0, v)) - massFlux (fun v => f s (z.1 + (s - t₀) * z.2 0, v))) *
          deriv (k s) (y s (z.1 + (s - t₀) * z.2 0))) volume t₀ t ∧
      k t (y t (z.1 + (t - t₀) * z.2 0)) = k t₀ (y t₀ z.1) +
        ∫ s in t₀..t, (deriv (fun s' => k s' (y s (z.1 + (s - t₀) * z.2 0))) s +
          (z.2 0 * dens (fun v => f s (z.1 + (s - t₀) * z.2 0, v)) - massFlux (fun v => f s (z.1 + (s - t₀) * z.2 0, v))) *
            deriv (k s) (y s (z.1 + (s - t₀) * z.2 0))) := by
  obtain ⟨W, h⟩ := MassCoordAux.Bdd.exists hp hT hf
  have hL := mc_lip h hy.space fun t ht => hy.time.mono fun x hx => hx t ht
  filter_upwards [mcGood_path h hy.space hy.time] with z hz t ht
  let u : ℝ → ℝ := fun s => y s (z.1 + (s - t₀) * z.2 0)
  let D : ℝ → ℝ := fun s => deriv (fun s' => k s' (u s)) s +
    (z.2 0 * dens (fun v => f s (z.1 + (s - t₀) * z.2 0, v)) - massFlux (fun v => f s (z.1 + (s - t₀) * z.2 0, v))) *
      deriv (k s) (u s)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z.1 + (s - t₀) * z.2 0) (z.2 0) s := fun s => by
    simpa using (((hasDerivAt_id s).sub_const t₀).mul_const (z.2 0)).const_add z.1
  -- the curve is Lipschitz
  have hpath : LipschitzWith (max 1 ‖z.2 0‖₊) (fun s : ℝ => (s, z.1 + (s - t₀) * z.2 0)) := by
    refine LipschitzWith.id.prodMk (LipschitzWith.of_dist_le_mul fun s s' => ?_)
    rw [Real.dist_eq, Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← abs_mul]
    refine le_of_eq (congrArg abs ?_)
    ring
  have hu : LipschitzOnWith _ u (Icc t₀ T) :=
    hL.comp (hpath.lipschitzOnWith (s := Icc t₀ T)) fun s hs => ⟨hs, mem_univ _⟩
  obtain ⟨K', hK'⟩ := mc_comp_lip hk hu
  have hac : AbsolutelyContinuousOnInterval (fun s => k s (u s)) t₀ t := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K') (hK'.mono ?_)
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  -- its derivative
  have hder : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc t₀ t → deriv (fun s => k s (u s)) s = D s := by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [hz, hne] with s hs hsT hst
    rw [uIoc_of_le ht.1] at hst
    have hsI : s ∈ Ioo t₀ T := ⟨hst.1, lt_of_le_of_ne (hst.2.trans ht.2) hsT⟩
    obtain ⟨hd, hd1, hd2⟩ := hs hsI
    have hu' : HasDerivAt u (z.2 0 * MassCoordAux.rho f s (z.1 + (s - t₀) * z.2 0) -
        MassCoordAux.flux f s (z.1 + (s - t₀) * z.2 0)) s := by
      have h0 : HasDerivAt (fun s : ℝ => (s, z.1 + (s - t₀) * z.2 0)) ((1, z.2 0) : ℝ × ℝ) s :=
        (hasDerivAt_id' s).prodMk (hline s)
      have h1 := hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, z.1 + (s - t₀) * z.2 0)) s h0
      have he : ((1, z.2 0) : ℝ × ℝ) = (1, 0) + z.2 0 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [he, map_add, map_smul, hd1, hd2, smul_eq_mul, neg_add_eq_sub] at h1
      exact h1
    have hks := hk s (Ioo_subset_Icc_self hsI) (u s)
    have h0 : HasDerivAt (fun s : ℝ => (s, u s)) ((1, z.2 0 * MassCoordAux.rho f s (z.1 + (s - t₀) * z.2 0) -
        MassCoordAux.flux f s (z.1 + (s - t₀) * z.2 0)) : ℝ × ℝ) s := (hasDerivAt_id' s).prodMk hu'
    have h2 := (hks.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, u s)) s h0
    rw [mc_direction hks] at h2
    exact h2.deriv
  have hi : IntervalIntegrable D volume t₀ t :=
    hac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hder)
  refine ⟨hi, ?_⟩
  have h3 := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder] at h3
  have hu0 : u t₀ = y t₀ z.1 := by simp [u]
  change k t (u t) = k t₀ (y t₀ z.1) + ∫ s in t₀..t, D s
  rw [h3, ← hu0]; ring

end GasFollowsEuler

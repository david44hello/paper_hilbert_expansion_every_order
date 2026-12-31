-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.MomDeriv

import Mathlib.Tactic

@[expose] public section

/-!
# The correction of the density and the mean velocity
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The functions `wt j * bump` -/

private lemma nc_bump_smooth : ContDiff ℝ (⊤ : ℕ∞) bump := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun c : Vec3 => 2 - 4 * ‖c‖ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  exact h2.comp h

private lemma nc_bump_zero {c : Vec3} (h : 1 / 2 ≤ ‖c‖ ^ 2) : bump c = 0 := by
  unfold bump
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [h])

private lemma nc_sq {c : Vec3} (h : 1 ≤ ‖c‖) : 1 / 2 < ‖c‖ ^ 2 := by
  nlinarith only [h]

private lemma nc_bump_nonneg (c : Vec3) : 0 ≤ bump c := Real.smoothTransition.nonneg _

private lemma nc_wt_smooth (j : Option (Fin 3)) : ContDiff ℝ (⊤ : ℕ∞) (wt j) := by
  cases j with
  | none =>
    have h : wt none = fun _ : Vec3 => (1 : ℝ) := by
      funext c
      rfl
    rw [h]
    exact contDiff_const
  | some i =>
    have h : wt (some i) = fun c : Vec3 => (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) c := by
      funext c
      rfl
    rw [h]
    exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff

private lemma nc_compact {f : Vec3 → ℝ} (h : ∀ c, 1 ≤ ‖c‖ → f c = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 1) fun c hc => h c ?_
  rw [mem_closedBall_zero_iff, not_le] at hc
  exact hc.le

/-- `η` times one of the weights. -/
private noncomputable def ncG (j : Option (Fin 3)) (c : Vec3) : ℝ := wt j c * bump c

private lemma ncG_smooth (j : Option (Fin 3)) : ContDiff ℝ (⊤ : ℕ∞) (ncG j) := (nc_wt_smooth j).mul nc_bump_smooth

private lemma ncG_diff (j : Option (Fin 3)) : Differentiable ℝ (ncG j) := (ncG_smooth j).differentiable (by simp)

private lemma ncG_zero (j : Option (Fin 3)) {c : Vec3} (h : 1 ≤ ‖c‖) : ncG j c = 0 := by
  unfold ncG
  rw [nc_bump_zero (nc_sq h).le, mul_zero]

private lemma ncG_fderiv_zero (j : Option (Fin 3)) {c : Vec3} (h : 1 ≤ ‖c‖) : fderiv ℝ (ncG j) c = 0 := by
  have ho : IsOpen {x : Vec3 | 1 / 2 < ‖x‖ ^ 2} := isOpen_lt continuous_const (continuous_norm.pow 2)
  have he : ncG j =ᶠ[𝓝 c] fun _ => (0 : ℝ) := by
    filter_upwards [ho.mem_nhds (nc_sq h)] with x hx
    have hx' : (1 : ℝ) / 2 < ‖x‖ ^ 2 := hx
    unfold ncG
    rw [nc_bump_zero hx'.le, mul_zero]
  rw [he.fderiv_eq]
  exact (hasFDerivAt_const (0 : ℝ) c).fderiv

private lemma ncG_bound (j : Option (Fin 3)) : ∃ A : ℝ, 0 ≤ A ∧ ∀ c, |ncG j c| ≤ A ∧ ‖fderiv ℝ (ncG j) c‖ ≤ A := by
  have hc : HasCompactSupport (ncG j) := nc_compact fun c h => ncG_zero j h
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous (ncG_smooth j).continuous
  obtain ⟨b, hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous ((ncG_smooth j).continuous_fderiv (by simp))
  refine ⟨max a b, le_trans (le_trans (norm_nonneg _) (ha 0)) (le_max_left _ _), fun c => ⟨?_, (hb c).trans (le_max_right _ _)⟩⟩
  have h1 := ha c
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

private lemma ncG_bounds : ∃ A : ℝ, 0 ≤ A ∧ ∀ j c, |ncG j c| ≤ A ∧ ‖fderiv ℝ (ncG j) c‖ ≤ A := by
  choose A hA hb using ncG_bound
  have hle : ∀ j, A j ≤ ∑ i, A i := fun j => Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ j)
  exact ⟨∑ i, A i, Finset.sum_nonneg fun i _ => hA i, fun j c => ⟨(hb j c).1.trans (hle j), (hb j c).2.trans (hle j)⟩⟩

private lemma nc_integrable (i j : Option (Fin 3)) : Integrable fun c => wt i c * wt j c * bump c := by
  have hs : Continuous fun c => wt i c * wt j c * bump c :=
    ((nc_wt_smooth i).continuous.mul (nc_wt_smooth j).continuous).mul nc_bump_smooth.continuous
  refine hs.integrable_of_hasCompactSupport (nc_compact fun c h => ?_)
  rw [nc_bump_zero (nc_sq h).le, mul_zero]

private lemma nc_point (j : Option (Fin 3)) : ∃ x : Vec3, ‖x‖ ^ 2 ≤ 1 / 4 ∧ wt j x ≠ 0 := by
  cases j with
  | none =>
    refine ⟨0, by simp, ?_⟩
    change (1 : ℝ) ≠ 0
    exact one_ne_zero
  | some i =>
    refine ⟨EuclideanSpace.single i (1 / 2 : ℝ), ?_, ?_⟩
    · have h : ‖(EuclideanSpace.single i (1 / 2 : ℝ) : Vec3)‖ = 1 / 2 := by
        simp
      rw [h]
      norm_num
    · have h : wt (some i) (EuclideanSpace.single i (1 / 2 : ℝ)) = 1 / 2 := by
        change (EuclideanSpace.single i (1 / 2 : ℝ) : Vec3) i = 1 / 2
        simp
      rw [h]
      norm_num

private lemma nc_mom_pos (j : Option (Fin 3)) : 0 < bumpMom j := by
  obtain ⟨x, hx, hw⟩ := nc_point j
  have hs : Continuous fun c => wt j c ^ 2 * bump c := ((nc_wt_smooth j).continuous.pow 2).mul nc_bump_smooth.continuous
  have hc : HasCompactSupport fun c => wt j c ^ 2 * bump c := nc_compact fun c h => by
    rw [nc_bump_zero (nc_sq h).le, mul_zero]
  have h0 : (0 : Vec3 → ℝ) ≤ fun c => wt j c ^ 2 * bump c := fun c => mul_nonneg (sq_nonneg _) (nc_bump_nonneg c)
  have h1 : bump x = 1 := by
    unfold bump
    exact Real.smoothTransition.one_of_one_le (by linarith only [hx])
  have hne : (fun c => wt j c ^ 2 * bump c) x ≠ 0 := by
    change wt j x ^ 2 * bump x ≠ 0
    rw [h1, mul_one]
    exact pow_ne_zero 2 hw
  unfold bumpMom
  exact hs.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc h0 hne

/-! ### Symmetries -/

/-- The reflection of the coordinate `a`. -/
private noncomputable def ncFlip (a : Fin 3) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k : Fin 3 => if k = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma ncFlip_apply (a k : Fin 3) (c : Vec3) : ncFlip a c k = if k = a then -(c k) else c k := by
  have h : ncFlip a c k = (if k = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) (c k) := by
    first
      | rfl
      | (unfold ncFlip; rw [LinearIsometryEquiv.piLpCongrRight_apply])
  rw [h]
  split_ifs
  · first
      | rfl
      | simp
  · first
      | rfl
      | simp

private lemma nc_odd {e : Vec3 ≃ₗᵢ[ℝ] Vec3} {f : Vec3 → ℝ} (h : ∀ c, f (e c) = -f c) : ∫ c, f c = 0 := by
  have h1 : ∫ c, f (e c) = ∫ c, f c := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
  have h2 : ∫ c, f (e c) = -∫ c, f c := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall h)
  linarith only [h1, h2]

private lemma nc_orth_some (a : Fin 3) {j : Option (Fin 3)} (h : j ≠ some a) : ∫ c, wt (some a) c * wt j c * bump c = 0 := by
  refine nc_odd (e := ncFlip a) fun c => ?_
  have h1 : wt (some a) (ncFlip a c) = -wt (some a) c := by
    change ncFlip a c a = -(c a)
    rw [ncFlip_apply, if_pos rfl]
  have h2 : wt j (ncFlip a c) = wt j c := by
    cases j with
    | none => rfl
    | some b =>
      have hb : b ≠ a := fun hb => h (by rw [hb])
      change ncFlip a c b = c b
      rw [ncFlip_apply, if_neg hb]
  have h3 : bump (ncFlip a c) = bump c := by
    unfold bump
    rw [LinearIsometryEquiv.norm_map]
  rw [h1, h2, h3]
  ring

private lemma nc_orth (i j : Option (Fin 3)) (h : i ≠ j) : ∫ c, wt i c * wt j c * bump c = 0 := by
  cases i with
  | some a => exact nc_orth_some a (Ne.symm h)
  | none =>
    cases j with
    | none => exact absurd rfl h
    | some a =>
      have h1 := nc_orth_some a h
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      change wt none c * wt (some a) c * bump c = wt (some a) c * wt none c * bump c
      ring

/-- The function `η`: smooth, between zero and one, with positive moments and the symmetries that make the equations for `a` and `b` diagonal. -/
theorem bump_facts : ContDiff ℝ (⊤ : ℕ∞) bump ∧ (∀ c, 0 ≤ bump c ∧ bump c ≤ 1) ∧ (∀ c, 1 ≤ ‖c‖ → bump c = 0) ∧ (∀ j, 0 < bumpMom j) ∧
    (∀ i j, Integrable fun c => wt i c * wt j c * bump c) ∧ ∀ i j, i ≠ j → ∫ c, wt i c * wt j c * bump c = 0 :=
  ⟨nc_bump_smooth, fun c => ⟨nc_bump_nonneg c, Real.smoothTransition.le_one _⟩, fun _ h => nc_bump_zero (nc_sq h).le, nc_mom_pos,
    nc_integrable, nc_orth⟩

/-! ### The moments -/

private lemma nc_fix_eq (F : Approx) (t y : ℝ) (c : Vec3) :
    F.fix t y c = ∑ j, -(F.defect j t y / bumpMom j) * ncG j c := by
  unfold Approx.fix ncG
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma nc_mom_sq (j : Option (Fin 3)) : ∫ c, wt j c * wt j c * bump c = bumpMom j := by
  unfold bumpMom
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  change wt j c * wt j c * bump c = wt j c ^ 2 * bump c
  ring

private lemma nc_fix_moment (F : Approx) (t y : ℝ) (j : Option (Fin 3)) :
    Integrable (fun c => wt j c * F.fix t y c) ∧ ∫ c, wt j c * F.fix t y c = -F.defect j t y := by
  have he : (fun c => wt j c * F.fix t y c) = fun c => ∑ i, -(F.defect i t y / bumpMom i) * (wt j c * wt i c * bump c) := by
    funext c
    rw [nc_fix_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ncG
    ring
  have hi : ∀ i ∈ (Finset.univ : Finset (Option (Fin 3))),
      Integrable fun c => -(F.defect i t y / bumpMom i) * (wt j c * wt i c * bump c) := fun i _ => (nc_integrable j i).const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, Finset.sum_eq_single j]
  · rw [integral_const_mul, nc_mom_sq, neg_mul, div_mul_cancel₀ _ (nc_mom_pos j).ne']
  · intro i _ hij
    rw [integral_const_mul, nc_orth j i (Ne.symm hij), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma nc_moment {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ)
    (j : Option (Fin 3)) : ∫ c, wt j c * (F.gas t y c + F.fix t y c) = if j = none then F.ρ t y else 0 := by
  have hg := (pre_defect hF ht y j).1
  obtain ⟨hf, hm⟩ := nc_fix_moment F t y j
  have he : (fun c => wt j c * (F.gas t y c + F.fix t y c)) = fun c => wt j c * F.gas t y c + wt j c * F.fix t y c := by
    funext c
    ring
  rw [he, integral_add hg hf, hm]
  unfold Approx.defect
  ring

/-- The normalized function has exactly the density `ρ̄` and the mean velocity zero. -/
theorem fix_moments {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) :
    (∫ c, (F.gas t y c + F.fix t y c)) = F.ρ t y ∧ ∀ i : Fin 3, ∫ c, c i * (F.gas t y c + F.fix t y c) = 0 := by
  refine ⟨?_, fun i => ?_⟩
  · have h := nc_moment hF ht y none
    rw [if_pos rfl] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    change F.gas t y c + F.fix t y c = 1 * (F.gas t y c + F.fix t y c)
    rw [one_mul]
  · have h := nc_moment hF ht y (some i)
    rw [if_neg (Option.some_ne_none i)] at h
    exact h

/-! ### The region where the fields are constant -/

private lemma nc_maxw_mul (r θ : ℝ) (v : Vec3) : maxwellian r 0 θ v = r * maxwellian 1 0 θ v := by
  unfold maxwellian
  ring

private lemma nc_maxw_neg (r θ : ℝ) (v : Vec3) : maxwellian r 0 θ (-v) = maxwellian r 0 θ v := by
  simp only [maxwellian, sub_zero, norm_neg]

private lemma nc_defect_far {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {y : ℝ}
    (hy : k.C₀ / ε ≤ |y|) (j : Option (Fin 3)) : F.defect j t y = 0 := by
  have hK : 0 < k.K := lt_of_lt_of_le one_pos hF.good.one_le_K
  have hθ : 0 < F.θ t y := lt_of_lt_of_le (inv_pos.mpr hK) (hF.box_θ t ht y).1
  have hg : ∀ c, F.gas t y c = maxwellian (F.ρ t y) 0 (F.θ t y) c := by
    intro c
    unfold Approx.gas Approx.ψ Approx.maxw
    rw [hF.ψ_far t ht y hy c, mul_zero, Real.exp_zero, mul_one]
  cases j with
  | none =>
    have h1 : ∫ c, wt none c * F.gas t y c = F.ρ t y := by
      have h2 : ∀ c, wt none c * F.gas t y c = F.ρ t y * maxwellian 1 0 (F.θ t y) c := by
        intro c
        change 1 * F.gas t y c = _
        rw [one_mul, hg, nc_maxw_mul]
      rw [integral_congr_ae (Eventually.of_forall h2), integral_const_mul, gauss_mass hθ, mul_one]
    unfold Approx.defect
    rw [h1, if_pos rfl, sub_self]
  | some i =>
    have h1 : ∫ c, wt (some i) c * F.gas t y c = 0 := by
      refine nc_odd (e := LinearIsometryEquiv.neg ℝ) fun c => ?_
      change (-c) i * F.gas t y (-c) = -(c i * F.gas t y c)
      rw [hg, hg, nc_maxw_neg, PiLp.neg_apply, neg_mul]
    unfold Approx.defect
    rw [h1, if_neg (Option.some_ne_none i), sub_self]

/-! ### The bounds -/

private lemma nc_term {x g m A B : ℝ} (hm : 0 < m) (hx : |x| ≤ B) (hg : |g| ≤ A) : |-(x / m) * g| ≤ B * (A / m) := by
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  rw [abs_mul, abs_neg, abs_div, abs_of_pos hm]
  calc |x| / m * |g| ≤ B / m * A :=
        mul_le_mul (div_le_div_of_nonneg_right hx hm.le) hg (abs_nonneg g) (div_nonneg hB hm.le)
    _ = B * (A / m) := by ring

private lemma nc_sum {x g : Option (Fin 3) → ℝ} {A B : ℝ} (hx : ∀ j, |x j| ≤ B) (hg : ∀ j, |g j| ≤ A) :
    |∑ j, -(x j / bumpMom j) * g j| ≤ B * ∑ j, A / bumpMom j := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => nc_term (nc_mom_pos j) (hx j) (hg j))

private lemma nc_sum_clm {x : Option (Fin 3) → ℝ} {L : Option (Fin 3) → Vec3 →L[ℝ] ℝ} {A B : ℝ} (hx : ∀ j, |x j| ≤ B) (hL : ∀ j, ‖L j‖ ≤ A) :
    ‖∑ j, (-(x j / bumpMom j)) • L j‖ ≤ B * ∑ j, A / bumpMom j := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h := nc_term (g := ‖L j‖) (A := A) (nc_mom_pos j) (hx j) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hL j)
  rw [abs_mul, abs_of_nonneg (norm_nonneg (L j))] at h
  rw [norm_smul, Real.norm_eq_abs]
  exact h

private lemma nc_fix_fun (F : Approx) (t y : ℝ) : F.fix t y = fun c => ∑ j, -(F.defect j t y / bumpMom j) * ncG j c :=
  funext fun c => nc_fix_eq F t y c

private lemma nc_fix_fderiv (F : Approx) (t y : ℝ) (c : Vec3) :
    fderiv ℝ (F.fix t y) c = ∑ j, (-(F.defect j t y / bumpMom j)) • fderiv ℝ (ncG j) c := by
  rw [nc_fix_fun]
  exact (HasFDerivAt.fun_sum fun j _ => ((ncG_diff j c).hasFDerivAt.const_mul (-(F.defect j t y / bumpMom j)))).fderiv

private lemma nc_line {D : Option (Fin 3) → ℝ → ℝ} {t : ℝ} (hD : ∀ j, DifferentiableAt ℝ (D j) t) (c : Vec3) :
    deriv (fun s => ∑ j, -(D j s / bumpMom j) * ncG j c) t = ∑ j, -(deriv (D j) t / bumpMom j) * ncG j c :=
  (HasDerivAt.fun_sum fun j _ => (((hD j).hasDerivAt.div_const (bumpMom j)).fun_neg.mul_const (ncG j c))).deriv

private lemma nc_fix_smooth {F : Approx} {t y : ℝ} (h : ∀ j, ContDiffAt ℝ 1 (Function.uncurry (F.defect j)) (t, y)) (c : Vec3) :
    ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.fix z.1.1 z.1.2 z.2) ((t, y), c) := by
  have he : (fun z : (ℝ × ℝ) × Vec3 => F.fix z.1.1 z.1.2 z.2) =
      fun z => ∑ j, -(F.defect j z.1.1 z.1.2 / bumpMom j) * ncG j z.2 := funext fun z => nc_fix_eq F z.1.1 z.1.2 z.2
  rw [he]
  refine ContDiffAt.sum fun j _ => ?_
  have h1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.defect j z.1.1 z.1.2) ((t, y), c) :=
    ContDiffAt.comp (g := Function.uncurry (F.defect j)) (f := fun z : (ℝ × ℝ) × Vec3 => z.1) ((t, y), c) (h j) contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => ncG j z.2) ((t, y), c) :=
    (((ncG_smooth j).of_le (by exact_mod_cast le_top)).comp contDiff_snd).contDiffAt
  exact (h1.div_const (bumpMom j)).neg.mul h2

private lemma nc_const {K S e : ℝ} (hS : 0 ≤ S) (he : 0 ≤ e) {a b c d : ℝ} (ha : a ≤ K * e * S) (hb : b ≤ K * e * S) (hc : c ≤ K * e * S)
    (hd : d ≤ K * e * S) : a + b + c + d ≤ (1 + 4 * |K| * S) * e := by
  have h1 : K * (e * S) ≤ |K| * (e * S) := mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg he hS)
  have h2 : K * e * S = K * (e * S) := by ring
  have h3 : (1 + 4 * |K| * S) * e = e + 4 * (|K| * (e * S)) := by ring
  rw [h2] at ha hb hc hd
  rw [h3]
  linarith only [ha, hb, hc, hd, h1, he]

/-- The correction and its derivatives are of the order `ε^N`, and it is zero for `|c| ≥ 1` and where `ψ` is zero. -/
theorem fix_bounds (K C₀ : ℝ) (q N : ℕ) : ∃ C ≥ (1 : ℝ), ∀ k : Consts, k.Same K C₀ q → ∀ (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx), IsRaw k N T ε U F →
    ∀ t ∈ Icc 0 (T / ε), ∀ y c,
      ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.fix z.1.1 z.1.2 z.2) ((t, y), c) ∧
        |F.fix t y c| + ‖fderiv ℝ (F.fix t y) c‖ + |deriv (fun s => F.fix s y c) t| + |deriv (fun z => F.fix t z c) y| ≤ C * ε ^ N ∧
        (1 ≤ ‖c‖ → F.fix t y c = 0 ∧ fderiv ℝ (F.fix t y) c = 0 ∧ deriv (fun s => F.fix s y c) t = 0 ∧ deriv (fun z => F.fix t z c) y = 0) ∧
        (k.C₀ / ε ≤ |y| → F.fix t y c = 0) := by
  obtain ⟨A, hA, hG⟩ := ncG_bounds
  have hS : 0 ≤ ∑ j, A / bumpMom j := Finset.sum_nonneg fun j _ => div_nonneg hA (nc_mom_pos j).le
  refine ⟨1 + 4 * |K| * ∑ j, A / bumpMom j,
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg K)) hS), ?_⟩
  intro k hk T ε U F hF t ht y c
  have hP : IsPre k T ε U F := hF.toIsPre
  have hε : 0 ≤ ε ^ N := pow_nonneg hP.ε_pos.le N
  have hD : ∀ j, ContDiffAt ℝ 1 (Function.uncurry (F.defect j)) (t, y) := fun j => (pre_defect hP ht y j).2.1
  have hs : ∀ j, DifferentiableAt ℝ (fun s => F.defect j s y) t ∧ DifferentiableAt ℝ (F.defect j t) y :=
    fun j => mix_sections ((hD j).differentiableAt one_ne_zero)
  have hb := hF.defect_le t ht y
  rw [hk.1] at hb
  have hdt : deriv (fun s => F.fix s y c) t = ∑ j, -(deriv (fun s => F.defect j s y) t / bumpMom j) * ncG j c := by
    rw [funext fun s => nc_fix_eq F s y c]
    exact nc_line (D := fun j s => F.defect j s y) (fun j => (hs j).1) c
  have hdy : deriv (fun z => F.fix t z c) y = ∑ j, -(deriv (F.defect j t) y / bumpMom j) * ncG j c := by
    rw [funext fun z => nc_fix_eq F t z c]
    exact nc_line (D := fun j z => F.defect j t z) (fun j => (hs j).2) c
  refine ⟨nc_fix_smooth hD c, ?_, fun hc => ⟨?_, ?_, ?_, ?_⟩, fun hy => ?_⟩
  · refine nc_const hS hε ?_ ?_ ?_ ?_
    · rw [nc_fix_eq]
      exact nc_sum (fun j => (hb j).1) fun j => (hG j c).1
    · rw [nc_fix_fderiv]
      exact nc_sum_clm (fun j => (hb j).1) fun j => (hG j c).2
    · rw [hdt]
      exact nc_sum (fun j => (hb j).2.1) fun j => (hG j c).1
    · rw [hdy]
      exact nc_sum (fun j => (hb j).2.2) fun j => (hG j c).1
  · rw [nc_fix_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [ncG_zero j hc, mul_zero]
  · rw [nc_fix_fderiv]
    exact Finset.sum_eq_zero fun j _ => by rw [ncG_fderiv_zero j hc, smul_zero]
  · rw [hdt]
    exact Finset.sum_eq_zero fun j _ => by rw [ncG_zero j hc, mul_zero]
  · rw [hdy]
    exact Finset.sum_eq_zero fun j _ => by rw [ncG_zero j hc, mul_zero]
  · rw [nc_fix_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [nc_defect_far hP ht hy j, zero_div, neg_zero, zero_mul]

end HilbertExpansion

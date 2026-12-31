-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CorrLinearAux

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# Moments of the solutions with the cut-off

Integration by parts against the Gaussian, and the moments of `χ^R` and of its derivatives up to errors `e^{-R²/16}`.
-/

namespace GasFollowsEuler.CorrAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The size of the errors. -/
noncomputable def epsR (ρ : ℝ) : ℝ := Real.exp (-(ρ ^ 2 / 16))

lemma epsR_pos (ρ : ℝ) : 0 < epsR ρ := Real.exp_pos _

lemma cutDir_eq_fderiv {ρ : ℝ} (hρ : 0 < ρ) {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) (w z : Vec3) :
    fderiv ℝ (cutAt ρ χ) w z = cutDir ρ χ w z := by
  have hW : HasDerivAt (fun s : ℝ => w + s • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add w
  have h1 := cut_hasDerivAt hχ (hasDerivAt_const (0 : ℝ) ρ) hW (fun _ => hρ)
  have hd : HasFDerivAt (cutAt ρ χ) (fderiv ℝ (cutAt ρ χ) (w + (0 : ℝ) • z)) (w + (0 : ℝ) • z) :=
    ((cutAt_contDiff hρ hχ).differentiable (by norm_num) _).hasFDerivAt
  have h2 := hd.comp_hasDerivAt (0 : ℝ) hW
  have h3 := h2.unique h1
  simpa using h3

lemma cutAt_compactSupport {ρ : ℝ} (hρ : 0 < ρ) (χ : Vec3 → ℝ) : HasCompactSupport (cutAt ρ χ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) (2 * ρ)) fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  refine hw ?_
  have : 4 ≤ ‖w‖ ^ 2 / ρ ^ 2 := by
    by_contra h4
    exact h (div_sq_le hρ (not_le.mp h4).le)
  rw [cutAt_eq hρ, cutEta_eq_zero this, zero_mul]

lemma stdGas_hasFDerivAt (w z : Vec3) : DifferentiableAt ℝ stdGas w ∧ fderiv ℝ stdGas w z = -(inner ℝ w z) * stdGas w := by
  have e : stdGas = fun w : Vec3 => (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 2) := by
    funext w
    unfold stdGas maxwellian
    simp
  have h1 : HasFDerivAt (fun w : Vec3 => ‖w‖ ^ 2) (2 • (innerSL ℝ w)) w := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h2 : HasFDerivAt (fun w : Vec3 => -‖w‖ ^ 2 / 2) ((-(1 / 2) : ℝ) • (2 • (innerSL ℝ w))) w := by
    have := h1.const_mul (-(1 / 2) : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have h3 := (h2.exp).const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2))
  rw [e]
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  simp
  ring

/-- Integration by parts against the Gaussian. -/
lemma gauss_ibp {X g g' : Vec3 → ℝ} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hg : ContDiff ℝ 1 g) (z : Vec3)
    (hg' : ∀ w, fderiv ℝ g w z = g' w) :
    ∫ w, stdGas w * (g w * fderiv ℝ X w z) = ∫ w, stdGas w * ((inner ℝ w z * g w - g' w) * X w) := by
  have dM : Differentiable ℝ stdGas := fun w => (stdGas_hasFDerivAt w 0).1
  have dg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have dX : Differentiable ℝ X := hX.differentiable (by norm_num)
  have cX' : Continuous fun w => fderiv ℝ X w z := (hX.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have cg' : Continuous fun w => fderiv ℝ g w z := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have e : ∀ w, fderiv ℝ (fun w => stdGas w * g w) w z = stdGas w * (g' w - inner ℝ w z * g w) := by
    intro w
    rw [fderiv_fun_mul (dM w) (dg w)]
    have h0 : (stdGas w • fderiv ℝ g w + g w • fderiv ℝ stdGas w) z =
        stdGas w * fderiv ℝ g w z + g w * fderiv ℝ stdGas w z := rfl
    rw [h0, hg', (stdGas_hasFDerivAt w z).2]
    ring
  have hcX' : HasCompactSupport fun w => fderiv ℝ X w z := hc.fderiv_apply (𝕜 := ℝ) z
  have ci : Continuous fun w : Vec3 => inner ℝ w z := by fun_prop
  have cM := continuous_stdGas
  have cg := hg.continuous
  have i1 : Integrable fun w => fderiv ℝ (fun w => stdGas w * g w) w z * X w := by
    simp_rw [e, ← hg']
    exact ((cM.mul (cg'.sub (ci.mul cg))).mul hX.continuous).integrable_of_hasCompactSupport hc.mul_left
  have i2 : Integrable fun w => (stdGas w * g w) * fderiv ℝ X w z :=
    ((cM.mul cg).mul cX').integrable_of_hasCompactSupport hcX'.mul_left
  have i3 : Integrable fun w => (stdGas w * g w) * X w :=
    ((cM.mul cg).mul hX.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3 (fun w _ => (dM w).mul (dg w)) (fun w _ => dX w)
  simp_rw [e] at h
  rw [← integral_neg] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring

lemma coord_contDiff (i : Fin 3) : ContDiff ℝ 1 (fun w : Vec3 => w i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ).contDiff

lemma coord_fderiv (i : Fin 3) (w z : Vec3) : fderiv ℝ (fun w : Vec3 => w i) w z = z i := by
  have h : HasFDerivAt (fun w : Vec3 => w i) (EuclideanSpace.proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Vec3 →L[ℝ] ℝ).hasFDerivAt
  rw [h.fderiv]
  rfl

lemma coord_mul_fderiv (i j : Fin 3) (w z : Vec3) :
    fderiv ℝ (fun w : Vec3 => w i * w j) w z = z i * w j + w i * z j := by
  rw [fderiv_fun_mul ((coord_contDiff i).differentiable (by norm_num) w) ((coord_contDiff j).differentiable (by norm_num) w)]
  have h0 : (w i • fderiv ℝ (fun w : Vec3 => w j) w + w j • fderiv ℝ (fun w : Vec3 => w i) w) z =
      w i * fderiv ℝ (fun w : Vec3 => w j) w z + w j * fderiv ℝ (fun w : Vec3 => w i) w z := rfl
  rw [h0, coord_fderiv, coord_fderiv]
  ring

lemma sum_basis (w : Vec3) : w = w 0 • stdBasis 0 + w 1 • stdBasis 1 + w 2 • stdBasis 2 := by
  ext i
  fin_cases i <;> simp [stdBasis_apply]

lemma inner_basis (w : Vec3) (i : Fin 3) : inner ℝ w (stdBasis i) = w i := by
  rw [real_inner_comm]
  exact inner_stdBasis_left i w

/-- The four integrations by parts that are needed. -/
lemma gauss_ibp_all {X : Vec3 → ℝ} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    (∫ w, stdGas w * fderiv ℝ X w w = (∫ w, stdGas w * (‖w‖ ^ 2 * X w)) - 3 * ∫ w, stdGas w * X w) ∧
    (∫ w, stdGas w * fderiv ℝ X w e1 = ∫ w, stdGas w * (w 0 * X w)) ∧
    (∫ w, stdGas w * (w 0 * fderiv ℝ X w w) =
      (∫ w, stdGas w * (w 0 * ‖w‖ ^ 2 * X w)) - 4 * ∫ w, stdGas w * (w 0 * X w)) ∧
    (∫ w, stdGas w * (w 0 * fderiv ℝ X w e1) = (∫ w, stdGas w * (w 0 ^ 2 * X w)) - ∫ w, stdGas w * X w) := by
  have cX := hX.continuous
  have cM := continuous_stdGas
  have co : ∀ i, Continuous fun w : Vec3 => w i := fun i => (coord_contDiff i).continuous
  have cF : ∀ z, Continuous fun w => fderiv ℝ X w z := fun z =>
    (hX.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have iX : ∀ q : Vec3 → ℝ, Continuous q → Integrable fun w => stdGas w * (q w * X w) := fun q hq =>
    (cM.mul (hq.mul cX)).integrable_of_hasCompactSupport (hc.mul_left.mul_left)
  have iF : ∀ q : Vec3 → ℝ, Continuous q → ∀ z, Integrable fun w => stdGas w * (q w * fderiv ℝ X w z) := fun q hq z =>
    (cM.mul (hq.mul (cF z))).integrable_of_hasCompactSupport ((hc.fderiv_apply (𝕜 := ℝ) z).mul_left.mul_left)
  have iX1 : Integrable fun w => stdGas w * X w := (iX (fun _ => 1) continuous_const).congr
    (Eventually.of_forall fun w => by simp)
  have hexp : ∀ w, fderiv ℝ X w w = w 0 * fderiv ℝ X w (stdBasis 0) + w 1 * fderiv ℝ X w (stdBasis 1) +
      w 2 * fderiv ℝ X w (stdBasis 2) := by
    intro w
    conv_lhs => rw [congrArg (fderiv ℝ X w) (sum_basis w)]
    simp only [map_add, map_smul, smul_eq_mul]
  have cn : Continuous fun w : Vec3 => ‖w‖ ^ 2 := by fun_prop
  have c0 : ∀ i : Fin 3, Continuous fun w : Vec3 => w 0 * w i := fun i => (co 0).mul (co i)
  have c2 : Continuous fun w : Vec3 => w 0 ^ 2 := (co 0).pow 2
  have hself : ∀ i : Fin 3, stdBasis i i = 1 := fun i => by simp [stdBasis_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have b : ∀ i : Fin 3, ∫ w, stdGas w * (w i * fderiv ℝ X w (stdBasis i)) =
        ∫ w, stdGas w * ((w i * w i - 1) * X w) := by
      intro i
      rw [gauss_ibp hX hc (coord_contDiff i) (stdBasis i) (g' := fun _ => 1)
        (fun w => by rw [coord_fderiv, hself])]
      simp_rw [inner_basis]
    have e1 := int_comb4 (f := fun w => stdGas w * fderiv ℝ X w w) (iF _ (co 0) (stdBasis 0)) (iF _ (co 1) (stdBasis 1))
      (iF _ (co 2) (stdBasis 2)) (integrable_zero _ _ _) 1 1 1 0 (fun w => by rw [hexp]; ring)
    have cc : ∀ i : Fin 3, Continuous fun w : Vec3 => w i * w i - 1 := fun i => ((co i).mul (co i)).sub continuous_const
    have e2 := int_comb4 (f := fun w => stdGas w * (‖w‖ ^ 2 * X w)) (iX _ (cc 0)) (iX _ (cc 1)) (iX _ (cc 2)) iX1 1 1 1 3
      (fun w => by rw [norm_sq_vec3]; ring)
    rw [e1, e2, b 0, b 1, b 2]
    ring
  · have h := gauss_ibp hX hc (g := fun _ => 1) contDiff_const e1 (g' := fun _ => 0) (fun w => by simp)
    simp only [one_mul, mul_one, sub_zero, inner_e1] at h
    exact h
  · have b : ∀ i : Fin 3, ∫ w, stdGas w * (w 0 * w i * fderiv ℝ X w (stdBasis i)) =
        ∫ w, stdGas w * ((w i * (w 0 * w i) - (stdBasis i 0 * w i + w 0)) * X w) := by
      intro i
      rw [gauss_ibp hX hc ((coord_contDiff 0).mul (coord_contDiff i)) (stdBasis i)
        (g' := fun w => stdBasis i 0 * w i + w 0) (fun w => by
          have := coord_mul_fderiv 0 i w (stdBasis i)
          rw [hself, mul_one] at this
          exact this)]
      simp_rw [inner_basis]
    have e1 := int_comb4 (f := fun w => stdGas w * (w 0 * fderiv ℝ X w w)) (iF _ (c0 0) (stdBasis 0))
      (iF _ (c0 1) (stdBasis 1)) (iF _ (c0 2) (stdBasis 2)) (integrable_zero _ _ _) 1 1 1 0
      (fun w => by rw [hexp]; ring)
    have cc : ∀ i : Fin 3, Continuous fun w : Vec3 => w i * (w 0 * w i) - (stdBasis i 0 * w i + w 0) := fun i =>
      ((co i).mul ((co 0).mul (co i))).sub ((continuous_const.mul (co i)).add (co 0))
    have e2 := int_comb4 (f := fun w => stdGas w * (w 0 * ‖w‖ ^ 2 * X w)) (iX _ (cc 0)) (iX _ (cc 1)) (iX _ (cc 2))
      (iX _ (co 0)) 1 1 1 4 (fun w => by
        rw [norm_sq_vec3]
        simp only [stdBasis_apply]
        simp
        ring)
    rw [e1, e2, b 0, b 1, b 2]
    ring
  · have h := gauss_ibp hX hc (coord_contDiff 0) e1 (g' := fun _ => 1) (fun w => by
      rw [coord_fderiv]
      exact hself 0)
    simp only [inner_e1] at h
    rw [h]
    have e2 := int_comb4 (f := fun w => stdGas w * ((w 0 * w 0 - 1) * X w)) (iX _ c2) iX1
      (integrable_zero _ _ _) (integrable_zero _ _ _) 1 (-1) 0 0 (fun w => by ring)
    rw [e2]
    ring

/-! ### Moments up to small errors -/

lemma gauss_tail2 {k K ρ : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {f : Vec3 → ℝ}
    (hb : ∀ v, |f v| ≤ K * ang v ^ k * ((if ρ / 2 ≤ ‖v‖ then 1 else 0) + epsR ρ)) :
    |∫ v, stdGas v * f v| ≤ 2 * gMom k * K * epsR ρ := by
  have he := epsR_pos ρ
  have h := norm_integral_le_of_norm_le (f := fun v => stdGas v * f v)
    ((gauss_moment hk).const_mul (2 * K * epsR ρ)) (Eventually.of_forall fun v => by
      have h1 := stdGas_pos v
      have h0 := ang_pos v
      have h4 := one_le_exp_sq v
      have h5 : (if ρ / 2 ≤ ‖v‖ then (1 : ℝ) else 0) + epsR ρ ≤ 2 * (Real.exp (‖v‖ ^ 2 / 4) * epsR ρ) := by
        have h6 : epsR ρ ≤ Real.exp (‖v‖ ^ 2 / 4) * epsR ρ := by nlinarith
        split_ifs with hv
        · have h2 := exp_tail hρ hv
          change 1 ≤ Real.exp (‖v‖ ^ 2 / 4) * epsR ρ at h2
          linarith
        · linarith
      rw [norm_mul, Real.norm_of_nonneg h1.le, Real.norm_eq_abs]
      calc _ ≤ stdGas v * (K * ang v ^ k * (2 * (Real.exp (‖v‖ ^ 2 / 4) * epsR ρ))) := by
            gcongr
            exact (hb v).trans (by gcongr)
        _ = _ := by ring)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  refine h.trans (le_of_eq ?_)
  unfold gMom
  ring

lemma ang_three (w : Vec3) : ang w ^ (3 : ℝ) = ang w ^ 3 := by exact_mod_cast Real.rpow_natCast (ang w) 3

lemma abs_coord_le (w : Vec3) : |w 0| ≤ ang w := by
  have h : |inner ℝ w e1| ≤ ‖w‖ := by
    simpa [e1_norm] using abs_real_inner_le_norm w e1
  rw [inner_e1] at h
  exact h.trans (norm_le_ang w)

/-- The polynomials that occur are bounded by `3 ⟨w⟩³`. -/
lemma poly_bounds (w : Vec3) : |(1 : ℝ)| ≤ 3 * ang w ^ (3 : ℝ) ∧ |w 0| ≤ 3 * ang w ^ (3 : ℝ) ∧
    |‖w‖ ^ 2| ≤ 3 * ang w ^ (3 : ℝ) ∧ |w 0 ^ 2| ≤ 3 * ang w ^ (3 : ℝ) ∧ |w 0 * ‖w‖ ^ 2| ≤ 3 * ang w ^ (3 : ℝ) ∧
    |zeta₁ w| ≤ 3 * ang w ^ (3 : ℝ) ∧ |zeta₄ w| ≤ 3 * ang w ^ (3 : ℝ) := by
  rw [ang_three]
  have h1 := one_le_ang w
  have h2 := abs_coord_le w
  have h3 := ang_sq w
  have h4 : ‖w‖ ^ 2 ≤ ang w ^ 2 := by linarith
  have h5 : ang w ≤ ang w ^ 3 := le_self_pow₀ h1 (by norm_num)
  have h6 : ang w ^ 2 ≤ ang w ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have h7 : |‖w‖ ^ 2| ≤ ang w ^ 2 := by rwa [abs_of_nonneg (by positivity)]
  have h8 : |w 0 ^ 2| ≤ ang w ^ 2 := by
    rw [abs_pow]
    gcongr
  have h9 : |w 0 * ‖w‖ ^ 2| ≤ ang w ^ 3 := by
    refine (amul h2 h7).trans (le_of_eq (by ring))
  have h10 : 0 < ang w ^ 3 := by positivity
  refine ⟨by rw [abs_one]; linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have e : zeta₁ w = w 0 ^ 2 - (1 / 3) * ‖w‖ ^ 2 := by unfold zeta₁; ring
    rw [e]
    refine (asub h8 (amul (abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)).le h7)).trans ?_
    linarith
  · have e : zeta₄ w = (1 / 2) * (w 0 * ‖w‖ ^ 2) - (5 / 2) * w 0 := by unfold zeta₄; ring
    rw [e]
    refine (asub (amul (abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).le h9)
      (amul (abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2)).le h2)).trans ?_
    linarith

lemma continuous_coord (i : Fin 3) : Continuous fun w : Vec3 => w i := (coord_contDiff i).continuous

lemma continuous_zeta₁ : Continuous zeta₁ := by
  have := continuous_coord 0
  unfold zeta₁
  fun_prop

lemma continuous_zeta₄ : Continuous zeta₄ := by
  have := continuous_coord 0
  unfold zeta₄
  fun_prop

/-- A moment changes little by the cut-off. -/
lemma bracket_err {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ (1 : ℝ),
    ∀ q : Vec3 → ℝ, Continuous q → (∀ w, |q w| ≤ 3 * ang w ^ (3 : ℝ)) →
      Integrable (fun w => stdGas w * (q w * χ w)) ∧ Integrable (fun w => stdGas w * (q w * cutAt ρ χ w)) ∧
      |(∫ w, stdGas w * (q w * cutAt ρ χ w)) - ∫ w, stdGas w * (q w * χ w)| ≤ C * epsR ρ := by
  obtain ⟨K, hK, hb⟩ := cut_bounds h
  have hK0 : 0 ≤ K := by linarith
  have hG := gMom_nonneg (3 + m)
  refine ⟨1 + 2 * gMom (3 + m) * (3 * (2 * K)), ?_, fun ρ hρ q hq hqb => ?_⟩
  · have : 0 ≤ 2 * gMom (3 + m) * (3 * (2 * K)) := by positivity
    linarith
  have hρ0 : 0 < ρ := by linarith
  have cχ := h.smooth.continuous
  have cX := (cutAt_contDiff hρ0 h.smooth).continuous
  have b1 : ∀ w, |χ w| ≤ K * ang w ^ m := fun w => (hb ρ hρ w).1
  have b2 : ∀ w, |cutAt ρ χ w| ≤ K * cutN m ρ w := fun w => (hb ρ hρ w).2.1
  have b2' : ∀ w, |cutAt ρ χ w| ≤ K * ang w ^ m := fun w =>
    (b2 w).trans (mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK0)
  have hadd : ∀ w : Vec3, ang w ^ (3 + m) = ang w ^ (3 : ℝ) * ang w ^ m := fun w => Real.rpow_add (ang_pos w) _ _
  have i1 : Integrable (fun w => stdGas w * (q w * χ w)) := by
    refine gauss_int (k := 3 + m) (K := 3 * K) (by linarith) (hq.mul cχ).measurable fun w => ?_
    rw [hadd]
    exact (amul (hqb w) (b1 w)).trans (le_of_eq (by ring))
  have i2 : Integrable (fun w => stdGas w * (q w * cutAt ρ χ w)) := by
    refine gauss_int (k := 3 + m) (K := 3 * K) (by linarith) (hq.mul cX).measurable fun w => ?_
    rw [hadd]
    exact (amul (hqb w) (b2' w)).trans (le_of_eq (by ring))
  refine ⟨i1, i2, ?_⟩
  rw [abs_sub_comm, ← integral_sub i1 i2]
  have e : ∀ w, stdGas w * (q w * χ w) - stdGas w * (q w * cutAt ρ χ w) = stdGas w * (q w * (χ w - cutAt ρ χ w)) :=
    fun w => by ring
  simp_rw [e]
  have he := epsR_pos ρ
  refine (gauss_tail2 (k := 3 + m) (K := 3 * (2 * K)) (by linarith) (by positivity) hρ0.le fun w => ?_).trans ?_
  · have hw := ang_pos w
    refine (amul (hqb w) (cut_diff_bound hρ b1 b2 w)).trans ?_
    rw [hadd]
    by_cases hS : ρ ≤ ‖w‖
    · rw [ite_eq_left hS, ite_eq_left (by linarith : ρ / 2 ≤ ‖w‖)]
      calc _ = 3 * (2 * K) * (ang w ^ (3 : ℝ) * ang w ^ m) * 1 := by ring
        _ ≤ _ := by gcongr; linarith
    · rw [ite_eq_right hS, mul_zero]
      have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then 1 else 0 := by split_ifs <;> norm_num
      positivity
  · gcongr
    linarith

/-- `∫ M ζ χ dv`. -/
noncomputable def zMom (ζ χ : Vec3 → ℝ) : ℝ := ∫ w, stdGas w * (ζ w * χ w)

lemma cutG_continuous {ρ : ℝ} (hρ : 0 < ρ) {χ : Vec3 → ℝ} (hχ : Continuous χ) : Continuous (cutG ρ χ) := by
  have h1 : Continuous fun w : Vec3 => deriv cutEta (‖w‖ ^ 2 / ρ ^ 2) := cutEta_deriv_continuous.comp (by fun_prop)
  unfold cutG
  exact (h1.mul (by fun_prop)).mul hχ

lemma mom_facts {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ (1 : ℝ),
    |∫ w, stdGas w * cutAt ρ χ w| ≤ C * epsR ρ ∧ |∫ w, stdGas w * (w 0 * cutAt ρ χ w)| ≤ C * epsR ρ ∧
    |∫ w, stdGas w * (‖w‖ ^ 2 * cutAt ρ χ w)| ≤ C * epsR ρ ∧
    |(∫ w, stdGas w * (w 0 ^ 2 * cutAt ρ χ w)) - zMom zeta₁ χ| ≤ C * epsR ρ ∧
    |(∫ w, stdGas w * (w 0 * ‖w‖ ^ 2 * cutAt ρ χ w)) - 2 * zMom zeta₄ χ| ≤ C * epsR ρ ∧
    Integrable (fun w => stdGas w * cutG ρ χ w) ∧ |∫ w, stdGas w * cutG ρ χ w| ≤ C * epsR ρ := by
  obtain ⟨C, hC, hbr⟩ := bracket_err hm h
  obtain ⟨K, hK, hb⟩ := cut_bounds h
  have hK0 : 0 ≤ K := by linarith
  have hG := gMom_nonneg m
  refine ⟨C + 2 * gMom m * K, by have : 0 ≤ 2 * gMom m * K := by positivity
                                 linarith, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have he := epsR_pos ρ
  have hle : C * epsR ρ ≤ (C + 2 * gMom m * K) * epsR ρ := by
    have : 0 ≤ 2 * gMom m * K := by positivity
    gcongr
    linarith
  have hle2 : 2 * gMom m * K * epsR ρ ≤ (C + 2 * gMom m * K) * epsR ρ := by
    gcongr
    linarith
  have c0 := continuous_coord 0
  have cn : Continuous fun w : Vec3 => ‖w‖ ^ 2 := by fun_prop
  obtain ⟨o0, o1, o2⟩ := h.orth
  obtain ⟨j1, k1, f1⟩ := hbr ρ hρ (fun _ => 1) continuous_const (fun w => (poly_bounds w).1)
  obtain ⟨j2, k2, f2⟩ := hbr ρ hρ (fun w => w 0) c0 (fun w => (poly_bounds w).2.1)
  obtain ⟨j3, k3, f3⟩ := hbr ρ hρ (fun w => ‖w‖ ^ 2) cn (fun w => (poly_bounds w).2.2.1)
  obtain ⟨j4, k4, f4⟩ := hbr ρ hρ (fun w => w 0 ^ 2) (c0.pow 2) (fun w => (poly_bounds w).2.2.2.1)
  obtain ⟨j5, k5, f5⟩ := hbr ρ hρ (fun w => w 0 * ‖w‖ ^ 2) (c0.mul cn) (fun w => (poly_bounds w).2.2.2.2.1)
  obtain ⟨j6, _, _⟩ := hbr ρ hρ zeta₁ continuous_zeta₁ (fun w => (poly_bounds w).2.2.2.2.2.1)
  obtain ⟨j7, _, _⟩ := hbr ρ hρ zeta₄ continuous_zeta₄ (fun w => (poly_bounds w).2.2.2.2.2.2)
  have z1 : ∫ w, stdGas w * (1 * χ w) = 0 := by simpa using o0
  have z2 : ∫ w, stdGas w * (w 0 * χ w) = 0 := by
    rw [← o1 0]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  have z3 : ∫ w, stdGas w * (‖w‖ ^ 2 * χ w) = 0 := by
    rw [← o2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  have z4 : ∫ w, stdGas w * (w 0 ^ 2 * χ w) = zMom zeta₁ χ := by
    have e := int_comb4 (f := fun w => stdGas w * (w 0 ^ 2 * χ w)) j6 j3 (integrable_zero _ _ _) (integrable_zero _ _ _)
      1 (1 / 3) 0 0 (fun w => by unfold zeta₁; ring)
    rw [e, z3]
    unfold zMom
    ring
  have z5 : ∫ w, stdGas w * (w 0 * ‖w‖ ^ 2 * χ w) = 2 * zMom zeta₄ χ := by
    have e := int_comb4 (f := fun w => stdGas w * (w 0 * ‖w‖ ^ 2 * χ w)) j7 j2 (integrable_zero _ _ _)
      (integrable_zero _ _ _) 2 5 0 0 (fun w => by unfold zeta₄; ring)
    rw [e, z2]
    unfold zMom
    ring
  rw [z1, sub_zero] at f1
  rw [z2, sub_zero] at f2
  rw [z3, sub_zero] at f3
  rw [z4] at f4
  rw [z5] at f5
  simp only [one_mul] at f1
  have cG := cutG_continuous hρ0 h.smooth.continuous
  have bG : ∀ w, |cutG ρ χ w| ≤ if ρ ≤ ‖w‖ then K * cutN m ρ w else 0 := fun w => (hb ρ hρ w).2.2.2.2
  refine ⟨f1.trans hle, f2.trans hle, f3.trans hle, f4.trans hle, f5.trans hle, ?_, ?_⟩
  · refine gauss_int hm cG.measurable (K := K) fun w => (bG w).trans ?_
    have h1 := cutN_le_ang m ρ w
    have hw := Real.rpow_nonneg (ang_pos w).le m
    split_ifs
    · gcongr
    · positivity
  · refine (gauss_tail2 hm hK0 hρ0.le fun w => (bG w).trans ?_).trans hle2
    have h1 := cutN_le_ang m ρ w
    have hw := Real.rpow_nonneg (ang_pos w).le m
    by_cases hS : ρ ≤ ‖w‖
    · rw [ite_eq_left hS, ite_eq_left (by linarith : ρ / 2 ≤ ‖w‖)]
      calc _ ≤ K * ang w ^ m * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := by gcongr; linarith
    · rw [ite_eq_right hS]
      have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then 1 else 0 := by split_ifs <;> norm_num
      positivity

/-- The moments of the four functions in the derivative of the correction. -/
lemma part_facts {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ (1 : ℝ),
    ∀ x₁ x₂ x₃ x₄ B : ℝ, |x₁| ≤ B → |x₂| ≤ B → |x₃| ≤ B → |x₄| ≤ B →
      Integrable (fun w => stdGas w *
        (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1 + x₄ * cutG ρ χ w)) ∧
      |∫ w, stdGas w * (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1 + x₄ * cutG ρ χ w)| ≤
        C * B * epsR ρ ∧
      Integrable (fun w => stdGas w * (w 0 * (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1))) ∧
      |(∫ w, stdGas w * (w 0 * (x₁ * cutAt ρ χ w + x₂ * cutDir ρ χ w w + x₃ * cutDir ρ χ w e1))) -
        (x₂ * (2 * zMom zeta₄ χ) + x₃ * zMom zeta₁ χ)| ≤ C * B * epsR ρ := by
  obtain ⟨C, hC, hf⟩ := mom_facts hm h
  refine ⟨8 * C, by linarith, fun ρ hρ x₁ x₂ x₃ x₄ B h1 h2 h3 h4 => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have he := epsR_pos ρ
  obtain ⟨f0, f1, f2, f3, f4, iG, f5⟩ := hf ρ hρ
  have hX := cutAt_contDiff hρ0 h.smooth
  have hc := cutAt_compactSupport hρ0 χ
  obtain ⟨p1, p2, p3, p4⟩ := gauss_ibp_all hX hc
  have cX := hX.continuous
  have cM := continuous_stdGas
  have c0 := continuous_coord 0
  have cF : Continuous fun w => fderiv ℝ (cutAt ρ χ) w := hX.continuous_fderiv (by norm_num)
  have cF1 : Continuous fun w => fderiv ℝ (cutAt ρ χ) w w := cF.clm_apply continuous_id
  have cF2 : Continuous fun w => fderiv ℝ (cutAt ρ χ) w e1 := cF.clm_apply continuous_const
  have sF1 : HasCompactSupport fun w => fderiv ℝ (cutAt ρ χ) w w := by
    refine (hc.fderiv (𝕜 := ℝ)).mono fun w hw => ?_
    intro h0
    refine hw ?_
    simp only [h0]
    rfl
  have sF2 : HasCompactSupport fun w => fderiv ℝ (cutAt ρ χ) w e1 := hc.fderiv_apply (𝕜 := ℝ) e1
  have i1 : Integrable fun w => stdGas w * cutAt ρ χ w := (cM.mul cX).integrable_of_hasCompactSupport hc.mul_left
  have i2 : Integrable fun w => stdGas w * fderiv ℝ (cutAt ρ χ) w w :=
    (cM.mul cF1).integrable_of_hasCompactSupport sF1.mul_left
  have i3 : Integrable fun w => stdGas w * fderiv ℝ (cutAt ρ χ) w e1 :=
    (cM.mul cF2).integrable_of_hasCompactSupport sF2.mul_left
  have k1 : Integrable fun w => stdGas w * (w 0 * cutAt ρ χ w) :=
    (cM.mul (c0.mul cX)).integrable_of_hasCompactSupport hc.mul_left.mul_left
  have k2 : Integrable fun w => stdGas w * (w 0 * fderiv ℝ (cutAt ρ χ) w w) :=
    (cM.mul (c0.mul cF1)).integrable_of_hasCompactSupport sF1.mul_left.mul_left
  have k3 : Integrable fun w => stdGas w * (w 0 * fderiv ℝ (cutAt ρ χ) w e1) :=
    (cM.mul (c0.mul cF2)).integrable_of_hasCompactSupport sF2.mul_left.mul_left
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  have hE : 0 ≤ C * epsR ρ := by positivity
  simp_rw [← cutDir_eq_fderiv hρ0 h.smooth]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((((i1.const_mul x₁).add (i2.const_mul x₂)).add (i3.const_mul x₃)).add (iG.const_mul x₄)).congr
      (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply]
    ring
  · rw [int_comb4 i1 i2 i3 iG x₁ x₂ x₃ x₄ (fun w => by ring), p1, p2]
    have h3' : |(3 : ℝ)| ≤ 3 := by norm_num
    refine (aadd (aadd (aadd (amul h1 f0) (amul h2 (asub f2 (amul h3' f0)))) (amul h3 f1)) (amul h4 f5)).trans ?_
    nlinarith [mul_nonneg hB hE]
  · refine (((k1.const_mul x₁).add (k2.const_mul x₂)).add (k3.const_mul x₃)).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply]
    ring
  · rw [int_comb4 k1 k2 k3 (integrable_zero _ _ _) x₁ x₂ x₃ 0 (fun w => by ring), p3, p4]
    have h4' : |(4 : ℝ)| ≤ 4 := by norm_num
    set J0 := ∫ w, stdGas w * cutAt ρ χ w
    set J1 := ∫ w, stdGas w * (w 0 * cutAt ρ χ w)
    set J3 := ∫ w, stdGas w * (w 0 * ‖w‖ ^ 2 * cutAt ρ χ w)
    set J2 := ∫ w, stdGas w * (w 0 ^ 2 * cutAt ρ χ w)
    have e : x₁ * J1 + x₂ * (J3 - 4 * J1) + x₃ * (J2 - J0) + 0 * (∫ w : Vec3, (0 : Vec3 → ℝ) w) -
        (x₂ * (2 * zMom zeta₄ χ) + x₃ * zMom zeta₁ χ) =
        x₁ * J1 + x₂ * ((J3 - 2 * zMom zeta₄ χ) - 4 * J1) + x₃ * ((J2 - zMom zeta₁ χ) - J0) := by ring
    rw [e]
    refine (aadd (aadd (amul h1 f1) (amul h2 (asub f4 (amul h4' f1)))) (amul h3 (asub f3 f0))).trans ?_
    nlinarith [mul_nonneg hB hE]

/-- `∫ M χ_i^R 𝓛_M χ_j^R dv` is `∫ M χ_i ζ_j dv` up to a small error. -/
lemma pair_err {m : ℝ} (hm : 0 ≤ m) {ζ ζ' χ χ' : Vec3 → ℝ} (h : IsLinSolution m ζ χ) (h' : IsLinSolution m ζ' χ')
    (cζ : Continuous ζ') (bζ : ∀ w, |ζ' w| ≤ 3 * ang w ^ (3 : ℝ)) : ∃ C ≥ (1 : ℝ), ∀ ρ ≥ (1 : ℝ),
      Integrable (fun w => stdGas w * (cutAt ρ χ w * linL stdGas (cutAt ρ χ') w)) ∧
      |(∫ w, stdGas w * (cutAt ρ χ w * linL stdGas (cutAt ρ χ') w)) - zMom ζ' χ| ≤ C * epsR ρ := by
  obtain ⟨C, hC, hbr⟩ := bracket_err hm h
  obtain ⟨K, hK, hb⟩ := cut_bounds h
  obtain ⟨E, hE, hbE⟩ := linSol_error hm h'
  have hK0 : 0 ≤ K := by linarith
  have hE0 : 0 ≤ E := by linarith
  set k := m + (m + 1) with hk
  have hk0 : 0 ≤ k := by linarith
  have hG := gMom_nonneg k
  refine ⟨C + 2 * gMom k * (K * E), by have : 0 ≤ 2 * gMom k * (K * E) := by positivity
                                       linarith, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have he := epsR_pos ρ
  obtain ⟨_, i2, f⟩ := hbr ρ hρ ζ' cζ bζ
  have cX := (cutAt_contDiff hρ0 h.smooth).continuous.measurable
  have mL := measurable_linL continuous_stdGas.measurable (cutAt_contDiff hρ0 h'.smooth).continuous.measurable
  have b2 : ∀ w, |cutAt ρ χ w| ≤ K * ang w ^ m := fun w =>
    (hb ρ hρ w).2.1.trans (mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK0)
  have b3 : ∀ w, |cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w)| ≤
      K * E * ang w ^ k * ((if ρ / 2 ≤ ‖w‖ then 1 else 0) + epsR ρ) := by
    intro w
    refine (amul (b2 w) (hbE ρ hρ w)).trans (le_of_eq ?_)
    rw [hk, Real.rpow_add (ang_pos w) m (m + 1)]
    unfold epsR
    ring
  have i3 : Integrable (fun w => stdGas w * (cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w))) := by
    refine gauss_int (K := K * E * (1 + epsR ρ)) hk0 (cX.mul (cζ.measurable.sub mL)) fun w => (b3 w).trans ?_
    have hw := Real.rpow_nonneg (ang_pos w).le k
    have : (if ρ / 2 ≤ ‖w‖ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    calc _ ≤ K * E * ang w ^ k * (1 + epsR ρ) := by gcongr
      _ = _ := by ring
  have t := gauss_tail2 hk0 (by positivity : 0 ≤ K * E) hρ0.le b3
  have e : ∀ w, stdGas w * (cutAt ρ χ w * linL stdGas (cutAt ρ χ') w) =
      stdGas w * (ζ' w * cutAt ρ χ w) - stdGas w * (cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w)) := fun w => by ring
  simp_rw [e]
  refine ⟨i2.sub i3, ?_⟩
  rw [integral_sub i2 i3]
  set P := ∫ w, stdGas w * (ζ' w * cutAt ρ χ w)
  set Q := ∫ w, stdGas w * (cutAt ρ χ w * (ζ' w - linL stdGas (cutAt ρ χ') w))
  change |P - zMom ζ' χ| ≤ _ at f
  have e2 : P - Q - zMom ζ' χ = (P - zMom ζ' χ) - Q := by ring
  rw [e2]
  exact (asub f t).trans (le_of_eq (by ring))

end GasFollowsEuler.CorrAux

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoCorrAuxA

public import GasFollowsEuler.Steps.LinInverse

import Mathlib.Tactic

@[expose] public section

/-!
# Lipschitz bounds for the functions with the cut-off

The first derivatives of the two solutions `χ₁`, `χ₄` are Lipschitz continuous with a weight. So the derivatives of the functions with the
cut-off are Lipschitz continuous, with a constant that is a power of the radius.
-/

namespace GasFollowsEuler.CorrTwo

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux LinInv

open scoped ENNReal Topology

/-! ### The solutions have Lipschitz continuous derivatives -/

lemma taylor_small (H : CitedInputs) {m : ℝ} (hm : 2 < m) {Cs : ℝ} {ψ χ : Vec3 → ℝ} (hs : Src (m + 1) Cs ψ)
    (h : IsLinSolution m ψ χ) :
    ∃ C ≥ (0 : ℝ), ∀ v b : Vec3, ‖b‖ ≤ 1 / 20 → |χ (v + b) - χ v - fderiv ℝ χ v b| ≤ C * ‖b‖ ^ 2 * ang v ^ m := by
  obtain ⟨K, hK⟩ := h.bound
  obtain ⟨C₂, hC₂, h₂⟩ := second_order H hm (K := K) ⟨h.smooth.continuous.measurable, fun v => (hK v).1⟩ h.orth h.eq hs
  refine ⟨400 * C₂, by positivity, fun v b hb => ?_⟩
  have hw := wpos m v
  rcases (norm_nonneg b).eq_or_lt with h0 | h0
  · have : b = 0 := norm_eq_zero.mp h0.symm
    simp [this]
  set r := 20 * ‖b‖ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by linarith
  set e : Vec3 := r⁻¹ • b with he
  have hbe : r • e = b := by rw [he, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hen : ‖e‖ ≤ 1 / 20 := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, hr]
    refine le_of_eq ?_
    field_simp
  have hd : HasDerivAt (fun s : ℝ => χ (v + s • e)) (fderiv ℝ χ v e) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
    have h2 : HasFDerivAt χ (fderiv ℝ χ v) (v + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact (h.smooth.differentiable (by norm_num) v).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hlim : Tendsto (fun s => quo χ s v e) (𝓝[>] 0) (𝓝 (fderiv ℝ χ v e)) := by
    have h1 := hd.tendsto_slope_zero_right
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold quo
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [div_eq_inv_mul]
  have h3 : |quo χ r v e - fderiv ℝ χ v e| ≤ C₂ * r * ang v ^ m := by
    have h4 : Tendsto (fun s => |quo χ r v e - quo χ s v e|) (𝓝[>] 0) (𝓝 |quo χ r v e - fderiv ℝ χ v e|) :=
      (tendsto_const_nhds.sub hlim).abs
    have h5 : Tendsto (fun s : ℝ => C₂ * (r + s) * ang v ^ m) (𝓝[>] 0) (𝓝 (C₂ * (r + 0) * ang v ^ m)) := by
      have : Continuous fun s : ℝ => C₂ * (r + s) * ang v ^ m := by fun_prop
      exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [add_zero] at h5
    refine le_of_tendsto_of_tendsto h4 h5 ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact (h₂ e r s hen hr0 hr1 hs.1 hs.2).bd v
  have h6 : χ (v + b) - χ v - fderiv ℝ χ v b = r * (quo χ r v e - fderiv ℝ χ v e) := by
    unfold quo
    rw [mul_sub, mul_div_cancel₀ _ hr0.ne', hbe]
    congr 1
    rw [← smul_eq_mul, ← map_smul, hbe]
  rw [h6, abs_mul, abs_of_pos hr0]
  calc r * |quo χ r v e - fderiv ℝ χ v e| ≤ r * (C₂ * r * ang v ^ m) := by gcongr
    _ = _ := by rw [hr]; ring

lemma lip_of_solution (H : CitedInputs) {m : ℝ} (hm : 2 < m) {Cs : ℝ} {ψ χ : Vec3 → ℝ} (hs : Src (m + 1) Cs ψ)
    (h : IsLinSolution m ψ χ) :
    ∃ C : ℝ, ∀ v w : Vec3, ‖w - v‖ ≤ 1 → ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ C * ‖w - v‖ * ang v ^ m := by
  obtain ⟨T, hT, ht⟩ := taylor_small H hm hs h
  obtain ⟨K, hK⟩ := h.bound
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK 0).2.1) (wpos m 0)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨T * (6 + 2 ^ m) + 40 * (K * (2 ^ m + 1)), fun v w hvw => ?_⟩
  have hw := wpos m v
  have hang : ang w ^ m ≤ 2 ^ m * ang v ^ m := by
    have h1 : ang w ≤ 2 * ang v := ang_shift zero_le_one le_rfl (by
      rw [one_mul]; exact hvw.trans (one_le_ang v))
    calc ang w ^ m ≤ (2 * ang v) ^ m := Real.rpow_le_rpow (ang_pos w).le h1 (by linarith)
      _ = _ := Real.mul_rpow (by norm_num) (ang_pos v).le
  set d := ‖w - v‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  rcases hd0.eq_or_lt with h0 | h0
  · have : w = v := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [this, sub_self, norm_zero]; positivity
  rcases le_total d (1 / 40) with hs' | hs'
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
    set b := w - v with hb
    set k : Vec3 := d • z with hk
    have hkn : ‖k‖ = d := by rw [hk, norm_smul, hz, mul_one, Real.norm_of_nonneg hd0]
    have e1 := ht w k (by rw [hkn]; linarith)
    have e2 := ht v (b + k) (by have := norm_add_le b k; rw [hkn] at this; linarith)
    have e3 := ht v b (by linarith)
    have e4 := ht v k (by rw [hkn]; linarith)
    have hwv : w = v + b := by rw [hb]; abel
    have hbk : ‖b + k‖ ^ 2 ≤ 4 * d ^ 2 := by
      have h1 : ‖b + k‖ ≤ 2 * d := by have := norm_add_le b k; rw [hkn] at this; linarith
      calc _ ≤ (2 * d) ^ 2 := by gcongr
        _ = _ := by ring
    have e5 : (fderiv ℝ χ w - fderiv ℝ χ v) k = -(χ (w + k) - χ w - fderiv ℝ χ w k) +
        (χ (v + (b + k)) - χ v - fderiv ℝ χ v (b + k)) - (χ (v + b) - χ v - fderiv ℝ χ v b) -
          (χ (v + k) - χ v - fderiv ℝ χ v k) + (χ (v + k) - χ v - fderiv ℝ χ v k) := by
      rw [_root_.sub_apply, map_add, ← add_assoc, ← hwv]
      ring
    have e6 : |(fderiv ℝ χ w - fderiv ℝ χ v) k| ≤ T * (6 + 2 ^ m) * d ^ 2 * ang v ^ m := by
      rw [e5, sub_add_cancel]
      refine (asub (aadd (aneg e1) e2) e3).trans ?_
      rw [hkn]
      have n1 : T * d ^ 2 * ang w ^ m ≤ T * d ^ 2 * (2 ^ m * ang v ^ m) := by gcongr
      have n2 : T * ‖b + k‖ ^ 2 * ang v ^ m ≤ T * (4 * d ^ 2) * ang v ^ m := by gcongr
      have n3 : 0 ≤ T * d ^ 2 * ang v ^ m := by positivity
      rw [← hd]
      linarith
    rw [hk, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hd0] at e6
    rw [Real.norm_eq_abs]
    have e7 : |(fderiv ℝ χ w - fderiv ℝ χ v) z| ≤ T * (6 + 2 ^ m) * d * ang v ^ m := by
      refine le_of_mul_le_mul_left (e6.trans (le_of_eq ?_)) h0
      ring
    refine e7.trans ?_
    have : 0 ≤ 40 * (K * (2 ^ m + 1)) * d * ang v ^ m := by positivity
    linarith
  · have h1 : ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ K * (2 ^ m + 1) * ang v ^ m := by
      refine (norm_sub_le _ _).trans ((add_le_add (hK w).2.1 (hK v).2.1).trans ?_)
      have := mul_le_mul_of_nonneg_left hang hK0
      linarith
    have h2 : K * (2 ^ m + 1) * ang v ^ m ≤ 40 * (K * (2 ^ m + 1)) * d * ang v ^ m := by
      have h3 : 1 ≤ 40 * d := by linarith
      calc _ = K * (2 ^ m + 1) * 1 * ang v ^ m := by ring
        _ ≤ K * (2 ^ m + 1) * (40 * d) * ang v ^ m := by gcongr
        _ = _ := by ring
    have : 0 ≤ T * (6 + 2 ^ m) * d * ang v ^ m := by positivity
    linarith

/-! ### The second derivative of the cut-off -/

/-! ### Functions that are bounded and Lipschitz continuous on a ball -/

/-- `|f| ≤ X` in the ball with the radius `r`, and `|f(w) - f(v)| ≤ Y |w - v|` for two points of the ball with a distance of at most one. -/
structure BL (r X Y : ℝ) (f : Vec3 → ℝ) : Prop where
  X0 : 0 ≤ X
  Y0 : 0 ≤ Y
  bd : ∀ v, ‖v‖ ≤ r → |f v| ≤ X
  lp : ∀ v w, ‖v‖ ≤ r → ‖w‖ ≤ r → ‖w - v‖ ≤ 1 → |f w - f v| ≤ Y * ‖w - v‖

lemma BL.mul {r X₁ Y₁ X₂ Y₂ : ℝ} {f g : Vec3 → ℝ} (hf : BL r X₁ Y₁ f) (hg : BL r X₂ Y₂ g) :
    BL r (X₁ * X₂) (X₁ * Y₂ + Y₁ * X₂) (fun v => f v * g v) := by
  have a1 := hf.X0
  have a2 := hf.Y0
  have a3 := hg.X0
  have a4 := hg.Y0
  refine ⟨by positivity, by positivity, fun v hv => amul (hf.bd v hv) (hg.bd v hv), fun v w hv hw h => ?_⟩
  have e : f w * g w - f v * g v = f w * (g w - g v) + (f w - f v) * g v := by ring
  rw [e]
  exact (aadd (amul (hf.bd w hw) (hg.lp v w hv hw h)) (amul (hf.lp v w hv hw h) (hg.bd v hv))).trans (le_of_eq (by ring))

lemma BL.add {r X₁ Y₁ X₂ Y₂ : ℝ} {f g : Vec3 → ℝ} (hf : BL r X₁ Y₁ f) (hg : BL r X₂ Y₂ g) :
    BL r (X₁ + X₂) (Y₁ + Y₂) (fun v => f v + g v) := by
  have a1 := hf.X0
  have a2 := hf.Y0
  have a3 := hg.X0
  have a4 := hg.Y0
  refine ⟨by positivity, by positivity, fun v hv => aadd (hf.bd v hv) (hg.bd v hv), fun v w hv hw h => ?_⟩
  have e : f w + g w - (f v + g v) = (f w - f v) + (g w - g v) := by ring
  rw [e]
  exact (aadd (hf.lp v w hv hw h) (hg.lp v w hv hw h)).trans (le_of_eq (by ring))

lemma BL.mono {r X Y X' Y' : ℝ} {f : Vec3 → ℝ} (hf : BL r X Y f) (hX : X ≤ X') (hY : Y ≤ Y') : BL r X' Y' f :=
  ⟨hf.X0.trans hX, hf.Y0.trans hY, fun v hv => (hf.bd v hv).trans hX,
    fun v w hv hw h => (hf.lp v w hv hw h).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))⟩

lemma BL.comp {r X Y E Z : ℝ} {f : Vec3 → ℝ} {η : ℝ → ℝ} (hf : BL r X Y f) (hE : 0 ≤ E) (hZ : 0 ≤ Z) (h1 : ∀ x, |η x| ≤ Z)
    (h2 : ∀ x y, |η y - η x| ≤ E * |y - x|) : BL r Z (E * Y) (fun v => η (f v)) :=
  ⟨hZ, mul_nonneg hE hf.Y0, fun v _ => h1 _, fun v w hv hw h => (h2 _ _).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf.lp v w hv hw h) hE)⟩

/-- A function that vanishes for large velocities is Lipschitz continuous everywhere. -/
lemma BL.all {Rc X Y : ℝ} {f : Vec3 → ℝ} (hR : 1 ≤ Rc) (hf : BL (3 * Rc) X Y f) (h0 : ∀ v, 2 * Rc ≤ ‖v‖ → f v = 0) :
    (∀ v, |f v| ≤ X) ∧ ∀ v w, ‖w - v‖ ≤ 1 → |f w - f v| ≤ Y * ‖w - v‖ := by
  constructor
  · intro v
    by_cases h : ‖v‖ ≤ 3 * Rc
    · exact hf.bd v h
    · rw [h0 v (by linarith), abs_zero]; exact hf.X0
  · intro v w h
    have h1 : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by have := norm_add_le v (w - v); rwa [add_sub_cancel] at this
    have h2 : ‖v‖ ≤ ‖w‖ + ‖w - v‖ := by have := norm_add_le w (v - w); rwa [add_sub_cancel, norm_sub_rev v w] at this
    by_cases hv : ‖v‖ ≤ 3 * Rc
    · by_cases hw : ‖w‖ ≤ 3 * Rc
      · exact hf.lp v w hv hw h
      · rw [h0 v (by linarith), h0 w (by linarith), sub_self, abs_zero]
        exact mul_nonneg hf.Y0 (norm_nonneg _)
    · rw [h0 v (by linarith), h0 w (by linarith), sub_self, abs_zero]
      exact mul_nonneg hf.Y0 (norm_nonneg _)

/-! ### The factors -/

/-! ### The functions with the cut-off -/

/-! ### The difference in a collision -/

end GasFollowsEuler.CorrTwo

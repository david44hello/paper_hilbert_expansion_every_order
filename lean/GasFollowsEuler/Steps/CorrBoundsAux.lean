-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.Elementary

public import Mathlib.Analysis.InnerProductSpace.Calculus

public import Mathlib.Analysis.SpecialFunctions.Sqrt

public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-!
# The derivatives of the first correction

The cut-off is written as a smooth function of `|w|² / R²`, and the derivatives of the correction along a path of the
parameters are computed.
-/

namespace GasFollowsEuler.CorrAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The cut-off as a function of `|w|² / R²`. -/
noncomputable def cutEta (x : ℝ) : ℝ := Real.smoothTransition (2 - Real.sqrt x)

lemma cutEta_eq_one {x : ℝ} (hx : x ≤ 1) : cutEta x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx
  linarith

lemma cutEta_eq_zero {x : ℝ} (hx : 4 ≤ x) : cutEta x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : (2 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  linarith

lemma cutEta_nonneg (x : ℝ) : 0 ≤ cutEta x := Real.smoothTransition.nonneg _

lemma cutEta_le_one (x : ℝ) : cutEta x ≤ 1 := Real.smoothTransition.le_one _

lemma cutEta_contDiff : ContDiff ℝ 1 cutEta := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x 1 with hx | hx
  · have : cutEta =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact cutEta_eq_one (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ 1 (fun y : ℝ => 2 - Real.sqrt y) x :=
      contDiffAt_const.sub (Real.contDiffAt_sqrt (by linarith))
    exact (Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp x h1

lemma cutEta_deriv_zero {x : ℝ} (hx : x < 1 ∨ 4 < x) : deriv cutEta x = 0 := by
  rcases hx with hx | hx
  · have : cutEta =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact cutEta_eq_one (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : cutEta =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact cutEta_eq_zero (le_of_lt hy)
    rw [this.deriv_eq]; simp

lemma cutEta_deriv_continuous : Continuous (deriv cutEta) :=
  cutEta_contDiff.continuous_deriv le_rfl

lemma cutEta_deriv_bound : ∃ K ≥ (1 : ℝ), ∀ x, |deriv cutEta x| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 4)
    cutEta_deriv_continuous.continuousOn
  refine ⟨max K 1, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (1 : ℝ) 4
  · exact (hK x hx).trans (le_max_left _ _)
  · have : x < 1 ∨ 4 < x := by
      by_contra h
      push Not at h
      exact hx ⟨h.1, h.2⟩
    rw [cutEta_deriv_zero this, abs_zero]
    positivity

lemma cutAt_eq {ρ : ℝ} (hρ : 0 < ρ) (χ : Vec3 → ℝ) (w : Vec3) :
    cutAt ρ χ w = cutEta (‖w‖ ^ 2 / ρ ^ 2) * χ w := by
  unfold cutAt cutEta
  rw [← div_pow, Real.sqrt_sq (by positivity)]

/-- The derivative of the cut-off function `χ^R` in the direction `z`. -/
noncomputable def cutDir (ρ : ℝ) (χ : Vec3 → ℝ) (w z : Vec3) : ℝ :=
  deriv cutEta (‖w‖ ^ 2 / ρ ^ 2) * (2 * inner ℝ w z / ρ ^ 2) * χ w + cutEta (‖w‖ ^ 2 / ρ ^ 2) * fderiv ℝ χ w z

/-- `-R` times the derivative of `χ^R` in the number `R`. -/
noncomputable def cutG (ρ : ℝ) (χ : Vec3 → ℝ) (w : Vec3) : ℝ :=
  deriv cutEta (‖w‖ ^ 2 / ρ ^ 2) * (2 * ‖w‖ ^ 2 / ρ ^ 2) * χ w

lemma cutDir_comb (ρ : ℝ) (χ : Vec3 → ℝ) (w : Vec3) (α δ : ℝ) :
    cutDir ρ χ w (α • w + δ • e1) = α * cutDir ρ χ w w + δ * cutDir ρ χ w e1 := by
  unfold cutDir
  rw [inner_add_right, inner_smul_right, inner_smul_right, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

lemma cut_hasDerivAt {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) {ρ : ℝ → ℝ} {W : ℝ → Vec3} {ρ' : ℝ} {W' : Vec3} {s : ℝ}
    (hρ : HasDerivAt ρ ρ' s) (hW : HasDerivAt W W' s) (h0 : ∀ s, 0 < ρ s) :
    HasDerivAt (fun s => cutAt (ρ s) χ (W s)) (cutDir (ρ s) χ (W s) W' - ρ' / ρ s * cutG (ρ s) χ (W s)) s := by
  have hfun : (fun s => cutAt (ρ s) χ (W s)) = fun s => cutEta (‖W s‖ ^ 2 / ρ s ^ 2) * χ (W s) := by
    funext s
    exact cutAt_eq (h0 s) χ (W s)
  rw [hfun]
  have h1 : HasDerivAt (fun s => ‖W s‖ ^ 2) (2 * inner ℝ (W s) W') s := hW.norm_sq
  have h2 : HasDerivAt (fun s => ρ s ^ 2) (2 * ρ s * ρ') s :=
    HasDerivAt.congr_deriv (f := fun s => ρ s ^ 2) (hρ.pow 2) (by simp)
  have hne : ρ s ^ 2 ≠ 0 := by have := h0 s; positivity
  have h3 : HasDerivAt (fun s => ‖W s‖ ^ 2 / ρ s ^ 2)
      ((2 * inner ℝ (W s) W' * ρ s ^ 2 - ‖W s‖ ^ 2 * (2 * ρ s * ρ')) / (ρ s ^ 2) ^ 2) s := h1.div h2 hne
  have h4 : HasDerivAt cutEta (deriv cutEta (‖W s‖ ^ 2 / ρ s ^ 2)) (‖W s‖ ^ 2 / ρ s ^ 2) :=
    (cutEta_contDiff.differentiable (by norm_num) _).hasDerivAt
  have h5 : HasDerivAt (fun s => cutEta (‖W s‖ ^ 2 / ρ s ^ 2)) (deriv cutEta (‖W s‖ ^ 2 / ρ s ^ 2) *
      ((2 * inner ℝ (W s) W' * ρ s ^ 2 - ‖W s‖ ^ 2 * (2 * ρ s * ρ')) / (ρ s ^ 2) ^ 2)) s :=
    HasDerivAt.comp (h₂ := cutEta) s h4 h3
  have h6 : HasDerivAt (fun s => χ (W s)) (fderiv ℝ χ (W s) W') s :=
    ((hχ.differentiable (by norm_num) (W s)).hasFDerivAt).comp_hasDerivAt s hW
  have h7 := h5.mul h6
  refine h7.congr_deriv ?_
  have hρ0 : ρ s ≠ 0 := (h0 s).ne'
  simp only [cutDir, cutG]
  field_simp
  ring

/-- The scaled velocity `θ^{-1/2} (v - u e₁)`. -/
noncomputable def scaledV (θ u : ℝ) (v : Vec3) : Vec3 := (Real.sqrt θ)⁻¹ • (v - u • e1)

lemma scaledV_hasDerivAt {θ u : ℝ → ℝ} {θ' u' s : ℝ} (hθ : HasDerivAt θ θ' s) (hu : HasDerivAt u u' s) (h0 : 0 < θ s)
    (v : Vec3) :
    HasDerivAt (fun s => scaledV (θ s) (u s) v)
      ((-(θ' / (2 * θ s))) • scaledV (θ s) (u s) v + (-(u' / Real.sqrt (θ s))) • e1) s := by
  have hs : 0 < Real.sqrt (θ s) := Real.sqrt_pos.mpr h0
  have h1 : HasDerivAt (fun s => Real.sqrt (θ s)) (θ' / (2 * Real.sqrt (θ s))) s := hθ.sqrt h0.ne'
  have h2 := h1.inv hs.ne'
  have h3 : HasDerivAt (fun s => v - u s • e1) (-(u' • e1)) s := by
    simpa using (hu.smul_const e1).const_sub v
  have h4 := h2.smul h3
  refine h4.congr_deriv ?_
  unfold scaledV
  rw [smul_smul, smul_neg, smul_smul, ← neg_smul, add_comm]
  congr 1
  · congr 1
    have hsq : Real.sqrt (θ s) ^ 2 = θ s := Real.sq_sqrt h0.le
    rw [hsq]
    field_simp
  · congr 1
    first
    | (simp only [Pi.inv_apply]; ring)
    | ring

/-- The derivative of the correction along a path of the parameters. -/
noncomputable def corrD (χ₁ χ₄ : Vec3 → ℝ) (ρ a b θ lam a' b' θ' u' : ℝ) (w : Vec3) : ℝ :=
  -((θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a') * cutAt ρ χ₁ w +
      Real.sqrt θ * a * (-(θ' / (2 * θ)) * cutDir ρ χ₁ w w - u' / Real.sqrt θ * cutDir ρ χ₁ w e1 - lam * cutG ρ χ₁ w)) -
    (b' * cutAt ρ χ₄ w +
      b * (-(θ' / (2 * θ)) * cutDir ρ χ₄ w w - u' / Real.sqrt θ * cutDir ρ χ₄ w e1 - lam * cutG ρ χ₄ w))

lemma corrector_hasDerivAt {χ₁ χ₄ : Vec3 → ℝ} (h₁ : ContDiff ℝ 1 χ₁) (h₄ : ContDiff ℝ 1 χ₄) {ρ a b θ u : ℝ → ℝ}
    {ρ' a' b' θ' u' s : ℝ} (hρ : HasDerivAt ρ ρ' s) (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    (hθ : HasDerivAt θ θ' s) (hu : HasDerivAt u u' s) (hρ0 : ∀ s, 0 < ρ s) (h0 : 0 < θ s) (v : Vec3) :
    HasDerivAt (fun s => corrector χ₁ χ₄ (ρ s) (a s) (b s) (θ s) (u s) v)
      (corrD χ₁ χ₄ (ρ s) (a s) (b s) (θ s) (ρ' / ρ s) a' b' θ' u' (scaledV (θ s) (u s) v)) s := by
  have hW := scaledV_hasDerivAt hθ hu h0 v
  have hX₁ := cut_hasDerivAt h₁ hρ hW hρ0
  have hX₄ := cut_hasDerivAt h₄ hρ hW hρ0
  have h1 : HasDerivAt (fun s => Real.sqrt (θ s)) (θ' / (2 * Real.sqrt (θ s))) s := hθ.sqrt h0.ne'
  have h2 := (((h1.mul ha).mul hX₁).neg).sub (hb.mul hX₄)
  refine h2.congr_deriv ?_
  rw [cutDir_comb, cutDir_comb]
  unfold corrD
  simp only [Pi.mul_apply]
  ring

/-! ### Bounds -/

/-- `⟨w⟩^m` on the support of the cut-off. -/
noncomputable def cutN (m ρ : ℝ) (w : Vec3) : ℝ := if ‖w‖ ≤ 2 * ρ then ang w ^ m else 0

lemma cutN_nonneg (m ρ : ℝ) (w : Vec3) : 0 ≤ cutN m ρ w := by
  unfold cutN
  split_ifs
  · exact Real.rpow_nonneg (ang_pos w).le _
  · exact le_rfl

lemma div_sq_ge {ρ : ℝ} (hρ : 0 < ρ) {w : Vec3} (h : 1 ≤ ‖w‖ ^ 2 / ρ ^ 2) : ρ ≤ ‖w‖ := by
  rw [le_div_iff₀ (by positivity), one_mul] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma div_sq_le {ρ : ℝ} (hρ : 0 < ρ) {w : Vec3} (h : ‖w‖ ^ 2 / ρ ^ 2 ≤ 4) : ‖w‖ ≤ 2 * ρ := by
  rw [div_le_iff₀ (by positivity)] at h
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

lemma cutEta_mul_le {ρ : ℝ} (hρ : 0 < ρ) {m K : ℝ} {w : Vec3} {z : ℝ} (hz : |z| ≤ K * ang w ^ m) :
    |cutEta (‖w‖ ^ 2 / ρ ^ 2) * z| ≤ K * cutN m ρ w := by
  unfold cutN
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg (cutEta_nonneg _)]
    calc _ ≤ 1 * |z| := by gcongr; exact cutEta_le_one _
      _ ≤ _ := by rw [one_mul]; exact hz
  · have : 4 ≤ ‖w‖ ^ 2 / ρ ^ 2 := by
      by_contra h4
      exact h (div_sq_le hρ (not_le.mp h4).le)
    rw [cutEta_eq_zero this]
    simp

lemma cutEta_deriv_mul_le {ρ : ℝ} (hρ : 0 < ρ) {m K E B : ℝ} (hK : 0 ≤ K) (hE : ∀ x, |deriv cutEta x| ≤ E)
    {w : Vec3} {z q : ℝ} (hz : |z| ≤ K * ang w ^ m) (hq : ‖w‖ ≤ 2 * ρ → |q| ≤ B) :
    |deriv cutEta (‖w‖ ^ 2 / ρ ^ 2) * q * z| ≤ (if ρ ≤ ‖w‖ then E * B * K * cutN m ρ w else 0) := by
  by_cases h0 : ‖w‖ ^ 2 / ρ ^ 2 < 1 ∨ 4 < ‖w‖ ^ 2 / ρ ^ 2
  · rw [cutEta_deriv_zero h0, zero_mul, zero_mul, abs_zero]
    split_ifs with h
    · unfold cutN
      split_ifs with h2
      · have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hq h2)
        have := Real.rpow_nonneg (ang_pos w).le m
        positivity
      · simp
    · exact le_rfl
  · push Not at h0
    have hw1 := div_sq_ge hρ h0.1
    have hw2 := div_sq_le hρ h0.2
    rw [ite_eq_left hw1, cutN, ite_eq_left hw2, abs_mul, abs_mul]
    have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hq hw2)
    calc _ ≤ E * B * (K * ang w ^ m) := by
          gcongr
          · exact hE _
          · exact hq hw2
      _ = _ := by ring

lemma e1_norm : ‖e1‖ = 1 := by
  exact stdBasis_norm 0

lemma inner_e1 (w : Vec3) : inner ℝ w e1 = w 0 := by
  rw [real_inner_comm]
  exact inner_stdBasis_left 0 w

/-- All functions in the derivative of the cut-off function are bounded by `⟨w⟩^m` on its support. -/
lemma cut_bounds {m : ℝ} {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) :
    ∃ K ≥ (1 : ℝ), ∀ ρ ≥ (1 : ℝ), ∀ w, |χ w| ≤ K * ang w ^ m ∧ |cutAt ρ χ w| ≤ K * cutN m ρ w ∧
      |cutDir ρ χ w w| ≤ K * cutN m ρ w ∧ |cutDir ρ χ w e1| ≤ K * cutN m ρ w ∧
      |cutG ρ χ w| ≤ (if ρ ≤ ‖w‖ then K * cutN m ρ w else 0) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨E, hE1, hE⟩ := cutEta_deriv_bound
  have hC0 : 0 ≤ C := by
    have h1 := (hC 0).1
    have h2 := (abs_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos (ang_pos _) _)
  have hEC : 0 ≤ E * C := by positivity
  refine ⟨E * 8 * C + C + 1, by nlinarith, fun ρ hρ w => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hp : 0 ≤ ang w ^ m := Real.rpow_nonneg (ang_pos w).le _
  have hN := cutN_nonneg m ρ w
  obtain ⟨hc1, hc2, hc3⟩ := hC w
  have hq1 : ‖w‖ ≤ 2 * ρ → |2 * ‖w‖ ^ 2 / ρ ^ 2| ≤ 8 := by
    intro hw
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg w]
  have hq2 : ‖w‖ ≤ 2 * ρ → |2 * inner ℝ w w / ρ ^ 2| ≤ 8 := by
    intro hw
    rw [real_inner_self_eq_norm_sq]
    exact hq1 hw
  have hq3 : ‖w‖ ≤ 2 * ρ → |2 * inner ℝ w e1 / ρ ^ 2| ≤ 8 := by
    intro hw
    have h1 : |inner ℝ w e1| ≤ ‖w‖ := by
      simpa [e1_norm] using abs_real_inner_le_norm w e1
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ρ ^ 2), div_le_iff₀ (by positivity)]
    simp only [abs_two]
    nlinarith [norm_nonneg w]
  have hfe : |fderiv ℝ χ w e1| ≤ C * ang w ^ m := by
    have h1 := (fderiv ℝ χ w).le_opNorm e1
    rw [e1_norm, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans hc2
  have hdrop : (if ρ ≤ ‖w‖ then E * 8 * C * cutN m ρ w else 0) ≤ E * 8 * C * cutN m ρ w := by
    split_ifs
    · exact le_rfl
    · positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hc1.trans ?_
    gcongr
    nlinarith
  · rw [cutAt_eq hρ0]
    refine (cutEta_mul_le hρ0 hc1).trans ?_
    gcongr
    nlinarith
  · unfold cutDir
    refine (abs_add_le _ _).trans ?_
    have h1 := (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq2).trans hdrop
    have h2 := cutEta_mul_le hρ0 hc3
    nlinarith
  · unfold cutDir
    refine (abs_add_le _ _).trans ?_
    have h1 := (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq3).trans hdrop
    have h2 := cutEta_mul_le hρ0 hfe
    nlinarith
  · unfold cutG
    refine (cutEta_deriv_mul_le hρ0 hC0 hE hc1 hq1).trans ?_
    split_ifs
    · gcongr
      nlinarith
    · exact le_rfl

/-! ### The reference at a point -/

/-- The derivatives of the reference at a point and their bounds. -/
structure RefAt (K : ℝ) (F : Ref) (A r : ℝ) (t y at' bt θt ut ay by' : ℝ) : Prop where
  dat : HasDerivAt (fun s => F.a s y) at' t
  dbt : HasDerivAt (fun s => F.b s y) bt t
  dθt : HasDerivAt (fun s => F.θ s y) θt t
  dut : HasDerivAt (fun s => F.u s y) ut t
  day : HasDerivAt (fun y' => F.a t y') ay y
  dby : HasDerivAt (fun y' => F.b t y') by' y
  dθy : HasDerivAt (fun y' => F.θ t y') (F.b t y) y
  duy : HasDerivAt (fun y' => F.u t y') (F.a t y) y
  A0 : 0 ≤ A
  Ar : A ^ 2 ≤ r
  AK : A ≤ K
  ba : |F.a t y| ≤ K * A
  bb : |F.b t y| ≤ K * A
  bθt : |θt| ≤ K * A
  but : |ut| ≤ K * A
  bat : |at'| ≤ r
  bbt : |bt| ≤ r
  bay : |ay| ≤ r
  bby : |by'| ≤ r

lemma slope_contDiffAt {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => deriv (k q.1) q.2) (t, y) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry k)) (t, y) := h.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry k) q ((0 : ℝ), (1 : ℝ))) (t, y) :=
    h1.clm_apply contDiffAt_const
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ q in 𝓝 (t, y), ContDiffAt ℝ 2 (Function.uncurry k) q := h.eventually (by simp)
  filter_upwards [h3] with q hq
  have h4 : HasFDerivAt (Function.uncurry k) (fderiv ℝ (Function.uncurry k) (q.1, q.2)) (q.1, q.2) :=
    (hq.differentiableAt (by norm_num)).hasFDerivAt
  have h5 : HasDerivAt (fun y' : ℝ => (q.1, y')) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (h4.comp_hasDerivAt q.2 h5).deriv

lemma partial_hasDerivAt {k : ℝ → ℝ → ℝ} {t y : ℝ} (h : DifferentiableAt ℝ (fun q : ℝ × ℝ => k q.1 q.2) (t, y)) :
    HasDerivAt (fun s => k s y) (deriv (fun s => k s y) t) t ∧ HasDerivAt (fun y' => k t y') (deriv (k t) y) y := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have h2 : HasDerivAt (fun y' : ℝ => (t, y')) ((0 : ℝ), (1 : ℝ)) y := (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  have h3 := h.hasFDerivAt.comp_hasDerivAt t h1
  have h4 := h.hasFDerivAt.comp_hasDerivAt y h2
  exact ⟨h3.differentiableAt.hasDerivAt, h4.differentiableAt.hasDerivAt⟩

lemma ref_at {c : RefConst} (hc : c.Good) : ∃ K ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), 1 ≤ t₀ →
    IsRef c t₀ T F A r → ∀ t ∈ Icc t₀ T, ∀ y, ∃ at' bt θt ut ay by' : ℝ,
      RefAt K F (A t y) (r t y) t y at' bt θt ut ay by' := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hC := hc.one_le_C
  refine ⟨c.C + c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2), ?_, ?_⟩
  · have : 0 < c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2) := by positivity
    linarith
  intro t₀ T F A r ht₀ H t ht y
  set K := c.C + c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2) with hK
  have hK1 : c.C ≤ K := by
    have : 0 < c.C * (c.B / c.m) + (c.C / c.m + c.B * c.C / c.m ^ 2) := by positivity
    linarith
  have hu := H.smooth_u t ht y
  have hθ := H.smooth_θ t ht y
  have hτ := H.smooth_τ t ht y
  have hA0 := H.A_nonneg t ht y
  have hsl := H.slopes t ht y
  have hrl := H.r_lower t ht y
  obtain ⟨hτ1, hτ2⟩ := H.box_τ t ht y
  obtain ⟨hθ1, hθ2⟩ := H.box_θ t ht y
  have hτ0 : 0 < F.τ t y := by linarith
  have hθ0 : 0 < F.θ t y := by linarith
  have hda := partial_hasDerivAt (k := F.a) ((slope_contDiffAt hu).differentiableAt (by norm_num))
  have hdb := partial_hasDerivAt (k := F.b) ((slope_contDiffAt hθ).differentiableAt (by norm_num))
  have hdθ := partial_hasDerivAt (k := F.θ) (hθ.differentiableAt (by norm_num))
  have hdu := partial_hasDerivAt (k := F.u) (hu.differentiableAt (by norm_num))
  have hdτ := partial_hasDerivAt (k := F.τ) (hτ.differentiableAt (by norm_num))
  have n1 := abs_nonneg (F.a t y)
  have n2 := abs_nonneg (F.b t y)
  have n3 := abs_nonneg (deriv (F.τ t) y)
  have ha : |F.a t y| ≤ c.C * A t y := by linarith
  have hb : |F.b t y| ≤ c.C * A t y := by linarith
  have hτy : |deriv (F.τ t) y| ≤ c.C * A t y := by linarith
  have hsτ : 0 ≤ Ref.second F.τ t y := by unfold Ref.second; positivity
  have hsu : 0 ≤ Ref.second F.u t y := by unfold Ref.second; positivity
  have hsθ : 0 ≤ Ref.second F.θ t y := by unfold Ref.second; positivity
  have hr0 := abs_nonneg (F.r₀ t y)
  have hA2 : 0 ≤ A t y ^ 2 := sq_nonneg _
  have hKA : c.C * A t y ≤ K * A t y := by gcongr
  have hp : 0 < F.pres t y := div_pos hθ0 hτ0
  have hp2 : F.pres t y ≤ c.B / c.m := by unfold Ref.pres; gcongr
  -- the derivative of the pressure
  have hdp : HasDerivAt (F.pres t) ((F.b t y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2) y :=
    hdθ.2.div hdτ.2 hτ0.ne'
  have hpy : |deriv (F.pres t) y| ≤ (c.C / c.m + c.B * c.C / c.m ^ 2) * A t y := by
    rw [hdp.deriv]
    have e : (F.b t y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2 =
        F.b t y / F.τ t y - F.θ t y * deriv (F.τ t) y / F.τ t y ^ 2 := by
      field_simp
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos hτ0, abs_of_pos hθ0, abs_of_pos (by positivity : 0 < F.τ t y ^ 2)]
    calc _ ≤ c.C * A t y / c.m + c.B * (c.C * A t y) / c.m ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨_, _, _, _, _, _, ⟨hda.1, hdb.1, hdθ.1, hdu.1, hda.2, hdb.2, hdθ.2, hdu.2, hA0, by linarith, ?_,
    ha.trans hKA, hb.trans hKA, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine (H.A_le t ht y).trans ((div_le_self (by linarith) ?_).trans hK1)
    linarith [ht.1]
  · rw [H.energy t ht y, abs_mul, abs_mul, abs_of_pos hp]
    have : |(-(2 / 3) : ℝ)| = 2 / 3 := by rw [abs_neg]; exact abs_of_pos (by norm_num)
    rw [this]
    calc _ ≤ 1 * (c.B / c.m) * (c.C * A t y) := by gcongr; norm_num
      _ = c.C * (c.B / c.m) * A t y := by ring
      _ ≤ K * A t y := by
        gcongr
        have : 0 < (c.C / c.m + c.B * c.C / c.m ^ 2) := by positivity
        rw [hK]; linarith
  · have e : deriv (fun s => F.u s y) t = F.r₀ t y - deriv (F.pres t) y := by unfold Ref.r₀; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 := H.r₀_le t ht y
    have h2 : 0 ≤ c.C * (c.B / c.m) * A t y := by positivity
    calc _ ≤ c.C * A t y + (c.C / c.m + c.B * c.C / c.m ^ 2) * A t y := add_le_add h1 hpy
      _ ≤ K * A t y := by rw [hK]; linarith
  · have : |deriv (fun s => F.a s y) t| ≤ Ref.second F.u t y := by
      change |deriv (fun s => deriv (F.u s) y) t| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.u s' y) s) t)
      have := abs_nonneg (deriv (deriv (F.u t)) y)
      linarith
    linarith
  · have : |deriv (fun s => F.b s y) t| ≤ Ref.second F.θ t y := by
      change |deriv (fun s => deriv (F.θ s) y) t| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.θ s' y) s) t)
      have := abs_nonneg (deriv (deriv (F.θ t)) y)
      linarith
    linarith
  · have : |deriv (F.a t) y| ≤ Ref.second F.u t y := by
      change |deriv (deriv (F.u t)) y| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.u s' y) s) t)
      have := abs_nonneg (deriv (fun s => deriv (F.u s) y) t)
      linarith
    linarith
  · have : |deriv (F.b t) y| ≤ Ref.second F.θ t y := by
      change |deriv (deriv (F.θ t)) y| ≤ _
      unfold Ref.second
      have := abs_nonneg (deriv (fun s => deriv (fun s' => F.θ s' y) s) t)
      have := abs_nonneg (deriv (fun s => deriv (F.θ s) y) t)
      linarith
    linarith

lemma cutRadius_pos {β t₀ : ℝ} (h : 1 ≤ t₀) (t : ℝ) : 0 < cutRadius β t₀ t := by
  unfold cutRadius
  have : 0 < t₀ := by linarith
  positivity

lemma one_le_cutRadius {β t₀ t : ℝ} (h : 1 ≤ t₀) (hβ : 0 < β) (ht : t₀ ≤ t) : 1 ≤ cutRadius β t₀ t := by
  unfold cutRadius
  have h1 : 1 ≤ t₀ ^ β := Real.one_le_rpow h hβ.le
  have h3 : 0 ≤ t - t₀ := by linarith
  have h2 : 1 ≤ Real.exp (β * (t - t₀)) := Real.one_le_exp (by positivity)
  nlinarith

lemma cutRadius_hasDerivAt (β t₀ t : ℝ) : HasDerivAt (cutRadius β t₀) (β * cutRadius β t₀ t) t := by
  have h1 : HasDerivAt (fun s => β * (s - t₀)) β t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul β
  have h2 := (h1.exp).const_mul (t₀ ^ β)
  refine h2.congr_deriv ?_
  unfold cutRadius
  ring

/-- The derivatives of the correction. -/
lemma corr_partials {χ₁ χ₄ : Vec3 → ℝ} (h₁ : ContDiff ℝ 1 χ₁) (h₄ : ContDiff ℝ 1 χ₄) {K β t₀ t y A r : ℝ} {F : Ref}
    (ht₀ : 1 ≤ t₀) (hθ : 0 < F.θ t y) {at' bt θt ut ay by' : ℝ} (H : RefAt K F A r t y at' bt θt ut ay by') (v : Vec3) :
    deriv (fun s => corr F χ₁ χ₄ β t₀ s y v) t =
      corrD χ₁ χ₄ (cutRadius β t₀ t) (F.a t y) (F.b t y) (F.θ t y) β at' bt θt ut (scaledV (F.θ t y) (F.u t y) v) ∧
    deriv (fun y' => corr F χ₁ χ₄ β t₀ t y' v) y =
      corrD χ₁ χ₄ (cutRadius β t₀ t) (F.a t y) (F.b t y) (F.θ t y) 0 ay by' (F.b t y) (F.a t y)
        (scaledV (F.θ t y) (F.u t y) v) := by
  constructor
  · have h := corrector_hasDerivAt h₁ h₄ (cutRadius_hasDerivAt β t₀ t) H.dat H.dbt H.dθt H.dut
      (fun s => cutRadius_pos ht₀ s) hθ v
    rw [mul_div_cancel_right₀ _ (cutRadius_pos ht₀ t).ne'] at h
    exact h.deriv
  · have h := corrector_hasDerivAt h₁ h₄ (hasDerivAt_const y (cutRadius β t₀ t)) H.day H.dby H.dθy H.duy
      (fun _ => cutRadius_pos ht₀ t) hθ v
    rw [zero_div] at h
    exact h.deriv

/-! ### Comparison of the scaled velocity with the velocity -/

lemma amul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma aadd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y :=
  (abs_add_le _ _).trans (add_le_add hx hy)

lemma asub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x - y| ≤ X + Y :=
  (abs_sub _ _).trans (add_le_add hx hy)

lemma aneg {x X : ℝ} (hx : |x| ≤ X) : |-x| ≤ X := by rwa [abs_neg]

lemma ang_le_one_add (w : Vec3) : ang w ≤ 1 + ‖w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [ang_sq]
  nlinarith [norm_nonneg w]

lemma scaledV_ang {c : RefConst} (hc : c.Good) : ∃ K ≥ (3 : ℝ), ∀ θ u : ℝ, c.m ≤ θ → |u| ≤ c.B → ∀ v : Vec3,
    ang (scaledV θ u v) ≤ K * ang v := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  refine ⟨3 + (Real.sqrt c.m)⁻¹ * (1 + c.B), by have : 0 ≤ (Real.sqrt c.m)⁻¹ * (1 + c.B) := by positivity
                                                linarith, fun θ u hθ hu v => ?_⟩
  have h1 := one_le_ang v
  have h2 := norm_le_ang v
  have h3 : ‖scaledV θ u v‖ ≤ (Real.sqrt c.m)⁻¹ * ((1 + c.B) * ang v) := by
    unfold scaledV
    have hs : 0 < Real.sqrt c.m := Real.sqrt_pos.mpr hm
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, e1_norm, mul_one, Real.norm_eq_abs]
    nlinarith
  refine (ang_le_one_add _).trans ?_
  nlinarith

lemma cutN_le {m : ℝ} (hm : 0 ≤ m) (hm3 : m ≤ 3) {K ρ : ℝ} (hK : 3 ≤ K) (hρ : 1 ≤ ρ) {v w : Vec3} (h : ang w ≤ K * ang v) :
    cutN m ρ w ≤ K ^ 3 * min (ang v) ρ ^ m := by
  have hv := ang_pos v
  have h0 : 0 < min (ang v) ρ := lt_min hv (by linarith)
  unfold cutN
  split_ifs with hw
  · have h1 : ang w ≤ K * min (ang v) ρ := by
      rw [mul_min_of_nonneg _ _ (by linarith)]
      refine le_min h ?_
      have := ang_le_one_add w
      nlinarith
    calc ang w ^ m ≤ (K * min (ang v) ρ) ^ m := Real.rpow_le_rpow (ang_pos w).le h1 hm
      _ = K ^ m * min (ang v) ρ ^ m := Real.mul_rpow (by linarith) h0.le
      _ ≤ K ^ (3 : ℝ) * min (ang v) ρ ^ m := by
          gcongr
          linarith
      _ = _ := by
          have h2 : K ^ (3 : ℝ) = K ^ 3 := by exact_mod_cast Real.rpow_natCast K 3
          rw [h2]
  · positivity

/-- A number that bounds the powers of `θ` that occur. -/
lemma theta_bounds {c : RefConst} (hc : c.Good) : ∃ L ≥ (1 : ℝ), ∀ θ : ℝ, c.m ≤ θ → θ ≤ c.B →
    |Real.sqrt θ| ≤ L ∧ ∀ x X : ℝ, |x| ≤ X → |x / (2 * Real.sqrt θ)| ≤ L * X ∧ |x / (2 * θ)| ≤ L * X ∧
      |x / Real.sqrt θ| ≤ L * X := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hs : 0 < Real.sqrt c.m := Real.sqrt_pos.mpr hm
  refine ⟨1 + Real.sqrt c.B + (Real.sqrt c.m)⁻¹ + c.m⁻¹, by
    have : 0 ≤ Real.sqrt c.B + (Real.sqrt c.m)⁻¹ + c.m⁻¹ := by positivity
    linarith, fun θ h1 h2 => ?_⟩
  have hsB := Real.sqrt_nonneg c.B
  have i1 : 0 < (Real.sqrt c.m)⁻¹ := by positivity
  have i2 : 0 < c.m⁻¹ := by positivity
  have hθ : 0 < θ := by linarith
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have h3 : Real.sqrt θ ≤ Real.sqrt c.B := Real.sqrt_le_sqrt h2
  have h4 : (Real.sqrt θ)⁻¹ ≤ (Real.sqrt c.m)⁻¹ := by gcongr
  have h5 : θ⁻¹ ≤ c.m⁻¹ := by gcongr
  refine ⟨by rw [abs_of_pos hsθ]; linarith, fun x X hx => ⟨?_, ?_, ?_⟩⟩
  · have hX : 0 ≤ X := (abs_nonneg _).trans hx
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt θ), div_eq_mul_inv, mul_comm]
    have : (2 * Real.sqrt θ)⁻¹ ≤ (Real.sqrt θ)⁻¹ := by
      gcongr
      linarith
    gcongr
    linarith
  · have hX : 0 ≤ X := (abs_nonneg _).trans hx
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * θ), div_eq_mul_inv, mul_comm]
    have : (2 * θ)⁻¹ ≤ θ⁻¹ := by
      gcongr
      linarith
    gcongr
    linarith
  · have hX : 0 ≤ X := (abs_nonneg _).trans hx
    rw [abs_div, abs_of_pos hsθ, div_eq_mul_inv, mul_comm]
    gcongr
    linarith

end GasFollowsEuler.CorrAux

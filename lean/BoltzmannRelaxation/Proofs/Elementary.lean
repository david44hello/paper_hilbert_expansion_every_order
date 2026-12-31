-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Witness

public import Mathlib.Analysis.Calculus.MeanValue

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Elementary analysis and geometry

Properties of the weight `ang` and of the orthonormal frame `(orthoE1, orthoE2, orthoDir)`, elementary inequalities, and an
identity for integrals in polar coordinates.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology BigOperators

/-- Standard positivity fact for the unit circle period `1 > 0`, giving `IsFiniteMeasure Torus1`
and `SigmaFinite` on `Torus1 × Vec3` and `Torus3 × Vec3`. -/
instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### 1. Japanese bracket and orthonormal frame on `ω^⊥` -/

lemma angR_pos (r : ℝ) : 0 < angR r := by
  unfold angR; positivity

lemma one_le_angR (r : ℝ) : 1 ≤ angR r := by
  unfold angR
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg r])

lemma angR_sq (r : ℝ) : angR r ^ 2 = 1 + r ^ 2 := by
  unfold angR
  exact Real.sq_sqrt (by positivity)

lemma ang_sq (v : Vec3) : ang v ^ 2 = 1 + ‖v‖ ^ 2 :=
  angR_sq ‖v‖

lemma norm_sq_vec3 (x : Vec3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma inner_vec3 (x y : Vec3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

lemma stdBasis_apply (i j : Fin 3) :
    stdBasis i j = if j = i then 1 else 0 := by
  unfold stdBasis
  simp [PiLp.single_apply]

lemma stdBasis_norm (i : Fin 3) : ‖stdBasis i‖ = 1 := by
  unfold stdBasis
  simp

lemma inner_stdBasis_left (i : Fin 3) (x : Vec3) :
    inner ℝ (stdBasis i) x = x i := by
  rw [inner_vec3]
  fin_cases i <;> simp [stdBasis_apply]

lemma orthoE1_proj_norm_pos {ω : Vec3} (hω : ‖ω‖ = 1) :
    let ref : Vec3 := if |ω 2| < (1 / 2 : ℝ) then stdBasis 2 else stdBasis 0
    0 < ‖ref - (inner ℝ ref ω) • ω‖ := by
  intro ref
  have href_norm : ‖ref‖ = 1 := by
    dsimp [ref]; split_ifs <;> exact stdBasis_norm _
  have hsq : ‖ref - (inner ℝ ref ω) • ω‖ ^ 2 = 1 - (inner ℝ ref ω) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hω, mul_one,
      sq_abs, href_norm]
    ring
  have habs : (inner ℝ ref ω) ^ 2 ≤ 3 / 4 := by
    dsimp [ref]
    split_ifs with h2
    · rw [inner_stdBasis_left]
      have h2' : |ω 2| ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (ω 2)]
      rw [sq_abs] at h2'
      linarith
    · rw [inner_stdBasis_left]
      have h2' : 1 / 2 ≤ |ω 2| := le_of_not_gt h2
      have h2sq : (1 / 4 : ℝ) ≤ ω 2 ^ 2 := by
        have : (1 / 2 : ℝ) ^ 2 ≤ |ω 2| ^ 2 := by nlinarith
        rw [sq_abs] at this; linarith
      have hsum := norm_sq_vec3 ω
      rw [hω, one_pow] at hsum
      nlinarith [sq_nonneg (ω 1)]
  have hpos_sq : 0 < ‖ref - (inner ℝ ref ω) • ω‖ ^ 2 := by linarith
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h, zero_pow two_ne_zero] at hpos_sq; linarith)

lemma orthoE1_norm {ω : Vec3} (hω : ‖ω‖ = 1) : ‖orthoE1 ω‖ = 1 := by
  unfold orthoE1
  dsimp only
  have hpos := orthoE1_proj_norm_pos hω
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (ne_of_gt hpos)]

lemma orthoE1_inner_eq_zero {ω : Vec3} (hω : ‖ω‖ = 1) :
    inner ℝ (orthoE1 ω) ω = 0 := by
  unfold orthoE1
  dsimp only
  rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hω]
  simp

lemma cross3_apply_0 (a b : Vec3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := by
  unfold cross3; simp

lemma cross3_apply_1 (a b : Vec3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := by
  unfold cross3; simp

lemma cross3_apply_2 (a b : Vec3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := by
  unfold cross3; simp

lemma cross3_inner_left (a b : Vec3) : inner ℝ (cross3 a b) a = 0 := by
  rw [inner_vec3, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma cross3_inner_right (a b : Vec3) : inner ℝ (cross3 a b) b = 0 := by
  rw [inner_vec3, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma cross3_norm_sq (a b : Vec3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec3, norm_sq_vec3, inner_vec3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

lemma orthoE2_norm {ω : Vec3} (hω : ‖ω‖ = 1) : ‖orthoE2 ω‖ = 1 := by
  unfold orthoE2
  have h1 : ‖orthoE1 ω‖ = 1 := orthoE1_norm hω
  have horth : inner ℝ ω (orthoE1 ω) = 0 := by
    rw [real_inner_comm]; exact orthoE1_inner_eq_zero hω
  have hsq : ‖cross3 ω (orthoE1 ω)‖ ^ 2 = 1 := by
    rw [cross3_norm_sq, hω, h1, horth]; ring
  nlinarith [norm_nonneg (cross3 ω (orthoE1 ω))]

lemma orthoE2_inner_ω_eq_zero {ω : Vec3} : inner ℝ (orthoE2 ω) ω = 0 :=
  cross3_inner_left ω (orthoE1 ω)

lemma orthoE2_inner_e1_eq_zero {ω : Vec3} : inner ℝ (orthoE2 ω) (orthoE1 ω) = 0 :=
  cross3_inner_right ω (orthoE1 ω)

lemma orthoDir_norm (ω : Sphere2) (θ : ℝ) : ‖orthoDir ω θ‖ = 1 := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  unfold orthoDir
  have h1 : ‖orthoE1 ω.1‖ = 1 := orthoE1_norm hω
  have h2 : ‖orthoE2 ω.1‖ = 1 := orthoE2_norm hω
  have horth : inner ℝ (orthoE1 ω.1) (orthoE2 ω.1) = 0 := by
    rw [real_inner_comm]; exact orthoE2_inner_e1_eq_zero
  have hsq : ‖Real.cos θ • orthoE1 ω.1 + Real.sin θ • orthoE2 ω.1‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
      inner_smul_left, inner_smul_right, horth]
    simp only [mul_one, mul_zero, sq_abs, add_zero]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (Real.cos θ • orthoE1 ω.1 + Real.sin θ • orthoE2 ω.1)]

lemma orthoDir_inner_eq_zero (ω : Sphere2) (θ : ℝ) :
    inner ℝ (orthoDir ω θ) ω.1 = 0 := by
  have hω : ‖ω.1‖ = 1 := by simp [Sphere2]
  unfold orthoDir
  rw [inner_add_left, inner_smul_left, inner_smul_left,
    orthoE1_inner_eq_zero hω, orthoE2_inner_ω_eq_zero]
  simp

/-! ### 2. Entropy algebraic inequality (`lem:K`) and log barrier bound (`lem:barrier`) -/

/-- Elementary inequality `2(x - 1) / (x + 1) ≤ log x` for `x ≥ 1` (used in Lemma 3.2 / `lem:K`). -/
theorem two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hg1 : g 1 = 0 := by simp [g]
  suffices hmono : MonotoneOn g (Ici 1) by
    have := hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) hx hx
    linarith [hg1]
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [mem_Ici.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ici.mp ht]
    exact ((Real.continuousAt_log ht0).sub
      ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.add continuousAt_const) ht1)).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := by linarith [mem_Ioi.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ioi.mp ht]
    exact ((Real.differentiableAt_log ht0).sub
      (((differentiableAt_id.sub_const 1).const_mul 2).div
        (differentiableAt_id.add_const 1) ht1)).differentiableWithinAt
  · intro t ht
    have ht' : 1 < t := by simpa [interior_Ici] using ht
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht0
    have hd2 : HasDerivAt (fun s : ℝ => 2 * (s - 1) / (s + 1)) (4 / (t + 1) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ => 2 * (s - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
      have hden : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
      convert hnum.div hden ht1 using 1
      ring
    have hdg : HasDerivAt g (t⁻¹ - 4 / (t + 1) ^ 2) t := hd1.sub hd2
    rw [hdg.deriv]
    have hpos : 0 < t * (t + 1) ^ 2 := by positivity
    have heq : t⁻¹ - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp
      ring
    rw [heq]
    positivity

/-- **Lemma 3.2 (`lem:K`) algebraic inequality:**
For `a, b > 0`, `2 (a - b)² ≤ (a + b) (a - b) log(a / b)`. -/
theorem two_mul_sub_sq_le_entropy_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 ≤ (a + b) * ((a - b) * Real.log (a / b)) := by
  rcases le_total b a with hba | hab
  · have hx : 1 ≤ a / b := (one_le_div hb).mpr hba
    have hlog := two_mul_sub_div_add_le_log hx
    have hfrac : 2 * (a / b - 1) / (a / b + 1) = 2 * (a - b) / (a + b) := by
      field_simp
    rw [hfrac] at hlog
    have hmul : 2 * (a - b) ≤ (a + b) * Real.log (a / b) :=
      (div_le_iff₀ (by linarith)).mp hlog |>.trans_eq (mul_comm _ _)
    have hdiff : 0 ≤ a - b := by linarith
    nlinarith
  · have hx : 1 ≤ b / a := (one_le_div ha).mpr hab
    have hlog := two_mul_sub_div_add_le_log hx
    have hfrac : 2 * (b / a - 1) / (b / a + 1) = 2 * (b - a) / (a + b) := by
      field_simp
      ring
    rw [hfrac] at hlog
    have hmul : 2 * (b - a) ≤ (a + b) * Real.log (b / a) :=
      (div_le_iff₀ (by linarith)).mp hlog |>.trans_eq (mul_comm _ _)
    have hlogneg : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha), Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
      ring
    rw [hlogneg] at hmul
    have hdiff : 0 ≤ b - a := by linarith
    nlinarith

/-- Explicit evaluation `J(0) = ∫₀^∞ u exp(-6 u²) du = 1 / 12` (Lemma 4.1 / `lem:barrier`). -/
theorem integral_J_zero :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-6 * u ^ 2) = 1 / 12 := by
  let F : ℝ → ℝ := fun u => -(1 / 12 : ℝ) * Real.exp (-6 * u ^ 2)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-6 * u ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -6 * s ^ 2) (-12 * u) u := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      convert hpow.const_mul (-6 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-6 * s ^ 2))
        (Real.exp (-6 * u ^ 2) * (-12 * u)) u := h1.exp
    convert h2.const_mul (-(1 / 12 : ℝ)) using 1
    ring
  have hF0 : F 0 = -(1 / 12 : ℝ) := by simp [F]
  have htend : Tendsto F atTop (nhds 0) := by
    have hsq : Tendsto (fun u : ℝ => 6 * u ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop two_ne_zero)
    have hexp : Tendsto (fun u : ℝ => Real.exp (-(6 * u ^ 2))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    have hF : F = fun u => -(1 / 12 : ℝ) * Real.exp (-(6 * u ^ 2)) := by
      ext u; simp [F]
    rw [hF]
    simpa using hexp.const_mul (-(1 / 12 : ℝ))
  have hF_cont0 : ContinuousWithinAt F (Ici 0) 0 :=
    (hderiv 0 le_rfl).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-6 * u ^ 2)) (Ioi 0) volume := by
    have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u * Real.exp (-6 * u ^ 2) := fun u hu => by
      have := mem_Ioi.mp hu; positivity
    exact integrableOn_Ioi_deriv_of_nonneg hF_cont0
      (fun u hu => hderiv u (le_of_lt hu)) hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont0
    (fun u hu => hderiv u (le_of_lt hu)) hint htend
  linarith [hval, hF0]

/-! ### 3. Window induction (`thm:A`, Section 3.3) -/

/-- Good-window contraction step (eq. (3.6) of the companion paper):
if `a_k ≤ ϑ max(a_{k-1}, a_k) + C₂` with `0 < ϑ < 1` and `C_∞ = C₂ / (1 - ϑ)`, then
`(a_k - C_∞)_+ ≤ ϑ (a_{k-1} - C_∞)_+`, and in particular `a_k ≤ max(a_{k-1}, C_∞)`. -/
theorem window_good_step {aPrev aCur ϑ C2 : ℝ}
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hstep : aCur ≤ ϑ * max aPrev aCur + C2) :
    let Cinf := C2 / (1 - ϑ)
    max (aCur - Cinf) 0 ≤ ϑ * max (aPrev - Cinf) 0 ∧ aCur ≤ max aPrev Cinf := by
  intro Cinf
  have h1ϑ : 0 < 1 - ϑ := by linarith
  have hC2 : C2 = (1 - ϑ) * Cinf := by
    dsimp [Cinf]; field_simp
  have hle : aCur ≤ max aPrev Cinf := by
    rcases le_total aCur aPrev with hle1 | hle2
    · exact le_trans hle1 (le_max_left _ _)
    · rw [max_eq_right hle2] at hstep
      have : (1 - ϑ) * aCur ≤ (1 - ϑ) * Cinf := by linarith [hC2]
      have : aCur ≤ Cinf := le_of_mul_le_mul_left this h1ϑ
      exact le_trans this (le_max_right _ _)
  refine ⟨?_, hle⟩
  apply max_le
  · rcases le_total aCur aPrev with hle1 | hle2
    · rw [max_eq_left hle1] at hstep
      have : aCur - Cinf ≤ ϑ * (aPrev - Cinf) := by linarith [hC2]
      exact le_trans this (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hϑ0))
    · rw [max_eq_right hle2] at hstep
      have : (1 - ϑ) * aCur ≤ (1 - ϑ) * Cinf := by linarith [hC2]
      have hcur : aCur ≤ Cinf := le_of_mul_le_mul_left this h1ϑ
      have h0 : 0 ≤ ϑ * max (aPrev - Cinf) 0 := by positivity
      linarith
  · positivity

/-- **Window induction bound (Section 3.3, Proof of Theorem 2.1 / `thm:A`):**
Given `a : ℕ → ℝ` with `a 0 ≤ Λ m₀`, a finite set `bad ⊆ ℕ` of at most `N` bad indices where
`a k ≤ Λ a (k - 1)`, and contraction `a k ≤ ϑ max(a (k - 1), a k) + C₂` on all good indices
`k ≥ 1`, we have `a k ≤ Λ^{1 + N} max(m₀, C₂ / (1 - ϑ))` for every `k : ℕ`. -/
theorem window_induction_bound
    (a : ℕ → ℝ) (m0 ϑ C2 Λ : ℝ) (bad : Finset ℕ)
    (hm0 : 0 ≤ m0) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hC2 : 0 ≤ C2) (hΛ : 1 ≤ Λ)
    (ha0 : a 0 ≤ Λ * m0)
    (hgood : ∀ k : ℕ, 1 ≤ k → k ∉ bad → a k ≤ ϑ * max (a (k - 1)) (a k) + C2)
    (hbad : ∀ k : ℕ, 1 ≤ k → k ∈ bad → a k ≤ Λ * a (k - 1)) :
    let Cinf := C2 / (1 - ϑ)
    ∀ k : ℕ, a k ≤ Λ ^ (1 + bad.card) * max m0 Cinf := by
  intro Cinf
  have h1ϑ : 0 < 1 - ϑ := by linarith
  have hCinf : 0 ≤ Cinf := div_nonneg hC2 (le_of_lt h1ϑ)
  have hM : 0 ≤ max m0 Cinf := le_trans hm0 (le_max_left _ _)
  -- Stronger invariant: `a k ≤ Λ ^ (1 + (bad.filter (· ≤ k)).card) * max m0 Cinf`
  have hinv : ∀ k : ℕ, a k ≤ Λ ^ (1 + (bad.filter (· ≤ k)).card) * max m0 Cinf := by
    intro k
    induction k with
    | zero =>
      have hcard : 1 ≤ 1 + (bad.filter (· ≤ 0)).card := Nat.le_add_right 1 _
      have hpow : Λ ^ 1 ≤ Λ ^ (1 + (bad.filter (· ≤ 0)).card) :=
        pow_le_pow_right₀ hΛ hcard
      calc a 0 ≤ Λ * m0 := ha0
        _ ≤ Λ * max m0 Cinf := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        _ = Λ ^ 1 * max m0 Cinf := by rw [pow_one]
        _ ≤ Λ ^ (1 + (bad.filter (· ≤ 0)).card) * max m0 Cinf :=
            mul_le_mul_of_nonneg_right hpow hM
    | succ k ih =>
      have hsub : bad.filter (· ≤ k) ⊆ bad.filter (· ≤ k + 1) := by
        intro j hj
        simp only [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, Nat.le_succ_of_le hj.2⟩
      by_cases hk : k + 1 ∈ bad
      · have hnot : k + 1 ∉ bad.filter (· ≤ k) := by
          simp only [Finset.mem_filter, not_and, not_le]
          intro _; exact Nat.lt_succ_self k
        have heq : bad.filter (· ≤ k + 1) = insert (k + 1) (bad.filter (· ≤ k)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hj, hle⟩
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hj, Nat.lt_succ_iff.mp hlt⟩
          · rintro (rfl | ⟨hj, hle⟩)
            · exact ⟨hk, le_rfl⟩
            · exact ⟨hj, Nat.le_succ_of_le hle⟩
        have hcard : (bad.filter (· ≤ k + 1)).card = (bad.filter (· ≤ k)).card + 1 := by
          rw [heq, Finset.card_insert_of_notMem hnot]
        have hbk := hbad (k + 1) (Nat.succ_pos k) hk
        simp only [Nat.add_sub_cancel] at hbk
        calc a (k + 1) ≤ Λ * a k := hbk
          _ ≤ Λ * (Λ ^ (1 + (bad.filter (· ≤ k)).card) * max m0 Cinf) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = Λ ^ (1 + (bad.filter (· ≤ k + 1)).card) * max m0 Cinf := by
              rw [hcard, ← mul_assoc, ← pow_succ']
              ring_nf
      · have hgk := hgood (k + 1) (Nat.succ_pos k) hk
        simp only [Nat.add_sub_cancel] at hgk
        have hstep := (window_good_step hϑ0 hϑ1 hgk).2
        have hpow_ge_one : 1 ≤ Λ ^ (1 + (bad.filter (· ≤ k + 1)).card) :=
          one_le_pow₀ hΛ
        have hmono : Λ ^ (1 + (bad.filter (· ≤ k)).card) ≤
            Λ ^ (1 + (bad.filter (· ≤ k + 1)).card) :=
          pow_le_pow_right₀ hΛ (Nat.add_le_add_left (Finset.card_le_card hsub) 1)
        refine le_trans hstep (max_le ?_ ?_)
        · exact le_trans ih (mul_le_mul_of_nonneg_right hmono hM)
        · calc Cinf ≤ 1 * max m0 Cinf := by rw [one_mul]; exact le_max_right _ _
            _ ≤ Λ ^ (1 + (bad.filter (· ≤ k + 1)).card) * max m0 Cinf :=
                mul_le_mul_of_nonneg_right hpow_ge_one hM
  intro k
  have hle : (bad.filter (· ≤ k)).card ≤ bad.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact le_trans (hinv k)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ (Nat.add_le_add_left hle 1)) hM)

/-! ### 4. Tensor-power telescoping inequality (`thm:D`, Step 5) -/

end BoltzmannRelaxation

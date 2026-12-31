-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAuxE

public import Mathlib.Analysis.Calculus.MeanValue

public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Differences of the Maxwellian and of the source terms

Bounds of the first and the second order for the Maxwellian times an invariant and for the two functions `ζ₁`, `ζ₄` under
translations and dilations, and the behaviour of `𝓛_M` under these maps.
-/

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

/-! ### The a priori bound without orthogonality -/

lemma apriori' (H : CitedInputs) {m : ℝ} (hm : 2 < m) : ∃ C : ℝ, 0 < C ∧ ∀ (K B : ℝ) (f : Vec3 → ℝ), Gr m K f → 0 < B →
    (∀ v, |linL stdGas f v| ≤ B * ang v ^ (m + 1)) → |avg f| ≤ B → (∀ i, |avg (fun v => f v * v i)| ≤ B) →
    |avg (fun v => f v * ‖v‖ ^ 2)| ≤ B → Gr m (C * B) f := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨C, hC, h⟩ := apriori H hm
  refine ⟨C + 7, by positivity, fun K B f hf hB hL h0 h1 h2 => ?_⟩
  have hp : Gr m _ (proj f) := (gr_proj h0 h1 h2).up hm.le
  have h3 := h _ B _ (hf.sub hp) hB (orth_proj hm0 hf) (fun v => by
    rw [linL_sub hm0 hf hp]
    unfold proj
    rw [linL_inv, sub_zero]
    exact hL v)
  have h4 := h3.add hp
  simp only [sub_add_cancel] at h4
  exact h4.mono (le_of_eq (by ring))

/-! ### Weights that decay like a Gaussian -/

/-- A Gaussian that is wider than the Maxwellian. -/
noncomputable def gau (v : Vec3) : ℝ := Real.exp (‖v‖ ^ 2 / 4) * stdGas v

lemma gau_pos (v : Vec3) : 0 < gau v := mul_pos (Real.exp_pos _) (stdGas_pos v)

lemma std_eq (v : Vec3) : stdGas v = stdGas 0 * Real.exp (-‖v‖ ^ 2 / 2) := by
  unfold stdGas maxwellian
  simp

lemma gau_eq (v : Vec3) : gau v = stdGas 0 * Real.exp (-‖v‖ ^ 2 / 4) := by
  unfold gau
  rw [std_eq v, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

lemma std_le_gau (v : Vec3) : stdGas v ≤ gau v := le_mul_of_one_le_left (stdGas_pos v).le (one_le_exp_sq v)

lemma gau_int {k : ℝ} (hk : 0 ≤ k) : Integrable (fun v => ang v ^ k * gau v) := gauss_moment hk

/-- The operator with a weight that decays like a Gaussian. -/
lemma linL_weight {m k δ K : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hδ : 0 ≤ δ) {W g : Vec3 → ℝ} (hW : Measurable W)
    (hb : ∀ w, |W w| ≤ δ * (ang w ^ k * gau w)) (hg : Gr m K g) (v : Vec3) :
    Integrable (linI W g v) (volume.prod sphereProb) ∧ |linL W g v| ≤ 8 * gMom (k + (m + 1)) * (δ * K) * ang v ^ (m + 1) := by
  have h1 := ((gau_int (k := k + (m + 1)) (by linarith)).comp_fst sphereProb).const_mul (8 * (δ * K) * ang v ^ (m + 1))
  have hK := hg.nonneg
  have h2 : ∀ p, |linI W g v p| ≤ 8 * (δ * K) * ang v ^ (m + 1) * (ang p.1 ^ (k + (m + 1)) * gau p.1) := by
    intro p
    have a1 := ang_pos v
    have a2 := ang_pos p.1
    have hG := gau_pos p.1
    have hd := (cb_diff hm hg).2 v p.1 p.2
    have hw := wpos k p.1
    unfold linI
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc _ ≤ 2 * (ang v * ang p.1) * (δ * (ang p.1 ^ k * gau p.1)) * (4 * K * (ang v * ang p.1) ^ m) := by
          gcongr
          · exact norm_sub_le_ang _ _
          · exact hb _
          · exact hd
      _ = _ := by
          rw [Real.mul_rpow a1.le a2.le, Real.rpow_add a2, Real.rpow_add_one a1.ne', Real.rpow_add_one a2.ne']
          ring
  have hi : Integrable (linI W g v) (volume.prod sphereProb) :=
    h1.mono' (measurable_linI hW hg.meas v).aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact h2 p)
  refine ⟨hi, ?_⟩
  rw [linL_eq hi, abs_neg]
  have h3 := norm_integral_le_of_norm_le h1 (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact h2 p)
  rw [Real.norm_eq_abs, integral_const_mul, integral_fun_fst (μ := volume) (ν := sphereProb)
    (fun w : Vec3 => ang w ^ (k + (m + 1)) * gau w), probReal_univ, one_smul] at h3
  refine h3.trans (le_of_eq ?_)
  unfold gMom gau
  ring

lemma linL_add_weight {W₁ W₂ g : Vec3 → ℝ} {v : Vec3} (h₁ : Integrable (linI W₁ g v) (volume.prod sphereProb))
    (h₂ : Integrable (linI W₂ g v) (volume.prod sphereProb)) (x y : ℝ) :
    linL (fun w => x * W₁ w + y * W₂ w) g v = x * linL W₁ g v + y * linL W₂ g v := by
  have e : linI (fun w => x * W₁ w + y * W₂ w) g v = fun p => x * linI W₁ g v p + y * linI W₂ g v p := by
    funext p
    unfold linI
    ring
  have h₃ : Integrable (linI (fun w => x * W₁ w + y * W₂ w) g v) (volume.prod sphereProb) := by
    rw [e]
    exact (h₁.const_mul x).add (h₂.const_mul y)
  rw [linL_eq h₁, linL_eq h₂, linL_eq h₃, e, integral_add (h₁.const_mul x) (h₂.const_mul y), integral_const_mul,
    integral_const_mul]
  ring

/-! ### Translations and dilations -/

lemma collDiff_map (k : Vec3 → ℝ) {lam : ℝ} (hl : 0 ≤ lam) (b v w σ : Vec3) :
    collDiff k (lam • v + b) (lam • w + b) σ = collDiff (fun x => k (lam • x + b)) v w σ := by
  have hn : ‖lam • v + b - (lam • w + b)‖ = lam * ‖v - w‖ := by
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hl]
  have e1 : vPost (lam • v + b) (lam • w + b) σ = lam • vPost v w σ + b := by
    unfold vPost
    rw [hn]
    module
  have e2 : wPost (lam • v + b) (lam • w + b) σ = lam • wPost v w σ + b := by
    unfold wPost
    rw [hn]
    module
  unfold collDiff
  rw [e1, e2]

lemma integral_map (F : Vec3 → ℝ) {lam : ℝ} (hl : 0 < lam) (b : Vec3) :
    ∫ w, F w = lam ^ 3 * ∫ w, F (lam • w + b) := by
  have h1 := integral_add_right_eq_self F b (μ := volume)
  have h2 := Measure.integral_comp_smul (volume : Measure Vec3) (fun x => F (x + b)) lam
  rw [h1] at h2
  rw [h2, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

lemma linL_map (M k : Vec3 → ℝ) {lam : ℝ} (hl : 0 < lam) (b v : Vec3) :
    linL M k (lam • v + b) = lam ^ 4 * linL (fun w => M (lam • w + b)) (fun w => k (lam • w + b)) v := by
  unfold linL
  rw [integral_map _ hl b, mul_neg, neg_inj, show lam ^ 4 = lam ^ 3 * lam by ring, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  rw [collDiff_map k hl.le, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
  ring

/-! ### A Gaussian times a polynomial along a line -/

lemma mean1 {g g' : ℝ → ℝ} (h1 : ∀ τ, HasDerivAt g (g' τ) τ) {X t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ τ ∈ Icc (0 : ℝ) t, |g' τ| ≤ X) : |g t - g 0| ≤ X * t := by
  have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := X)
    (fun x _ => (h1 x).hasDerivWithinAt) (fun x hx => hb x hx) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [Real.norm_eq_abs, abs_of_nonneg ht] using this

lemma taylor2 {g g' g'' : ℝ → ℝ} (h1 : ∀ τ, HasDerivAt g (g' τ) τ) (h2 : ∀ τ, HasDerivAt g' (g'' τ) τ) {X t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hb : ∀ τ ∈ Icc (0 : ℝ) 1, |g'' τ| ≤ X) : |(g t - g 0) / t - g' 0| ≤ X * t := by
  have hX : 0 ≤ X := (abs_nonneg _).trans (hb 0 (by simp))
  have h3 : ∀ τ ∈ Icc (0 : ℝ) t, |g' τ - g' 0| ≤ X * t := by
    intro τ hτ
    refine (mean1 h2 hτ.1 fun x hx => hb x ⟨hx.1, hx.2.trans (hτ.2.trans ht1)⟩).trans ?_
    exact mul_le_mul_of_nonneg_left hτ.2 hX
  have h4 := mean1 (g := fun τ => g τ - τ * g' 0) (g' := fun τ => g' τ - g' 0)
    (fun τ => ((h1 τ).sub ((hasDerivAt_id τ).mul_const (g' 0))).congr_deriv (by simp)) ht.le h3
  have e : (g t - g 0) / t - g' 0 = (g t - t * g' 0 - (g 0 - 0 * g' 0)) / t := by field_simp; ring
  rw [e, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact h4

lemma quot2 {g g' g'' : ℝ → ℝ} (h1 : ∀ τ, HasDerivAt g (g' τ) τ) (h2 : ∀ τ, HasDerivAt g' (g'' τ) τ) {X t s : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hb : ∀ τ ∈ Icc (0 : ℝ) 1, |g'' τ| ≤ X) :
    |(g t - g 0) / t - (g s - g 0) / s| ≤ X * (t + s) := by
  have h3 := taylor2 h1 h2 ht ht1 hb
  have h4 := taylor2 h1 h2 hs hs1 hb
  have := asub h3 h4
  rw [sub_sub_sub_cancel_right] at this
  linarith

/-- The Gaussian times a polynomial, and its two derivatives. -/
noncomputable def ln0 (A B C p q r τ : ℝ) : ℝ := Real.exp (-(A + 2 * B * τ + C * τ ^ 2) / 2) * (p + q * τ + r * τ ^ 2)

noncomputable def ln1 (A B C p q r τ : ℝ) : ℝ :=
  Real.exp (-(A + 2 * B * τ + C * τ ^ 2) / 2) * (-(B + C * τ) * (p + q * τ + r * τ ^ 2) + (q + 2 * r * τ))

noncomputable def ln2 (A B C p q r τ : ℝ) : ℝ :=
  Real.exp (-(A + 2 * B * τ + C * τ ^ 2) / 2) *
    ((B + C * τ) ^ 2 * (p + q * τ + r * τ ^ 2) - C * (p + q * τ + r * τ ^ 2) - 2 * (B + C * τ) * (q + 2 * r * τ) + 2 * r)

lemma ln_exp_deriv (A B C τ : ℝ) : HasDerivAt (fun τ => Real.exp (-(A + 2 * B * τ + C * τ ^ 2) / 2))
    (Real.exp (-(A + 2 * B * τ + C * τ ^ 2) / 2) * -(B + C * τ)) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => -(A + 2 * B * τ + C * τ ^ 2) / 2) (-(B + C * τ)) τ := by
    have := (((((hasDerivAt_id τ).const_mul (2 * B)).const_add A).add (((hasDerivAt_id τ).pow 2).const_mul C)).neg).div_const 2
    refine this.congr_deriv ?_
    simp
    ring
  exact h1.exp

lemma ln_poly_deriv (p q r τ : ℝ) : HasDerivAt (fun τ => p + q * τ + r * τ ^ 2) (q + 2 * r * τ) τ := by
  have := ((((hasDerivAt_id τ).const_mul q).const_add p).add (((hasDerivAt_id τ).pow 2).const_mul r))
  refine this.congr_deriv ?_
  simp
  ring

lemma ln0_deriv (A B C p q r τ : ℝ) : HasDerivAt (ln0 A B C p q r) (ln1 A B C p q r τ) τ := by
  refine ((ln_exp_deriv A B C τ).mul (ln_poly_deriv p q r τ)).congr_deriv ?_
  unfold ln1
  ring

lemma ln1_deriv (A B C p q r τ : ℝ) : HasDerivAt (ln1 A B C p q r) (ln2 A B C p q r τ) τ := by
  have h1 : HasDerivAt (fun τ => -(B + C * τ)) (-C) τ := by
    refine (((hasDerivAt_id τ).const_mul C).const_add B).neg.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun τ => q + 2 * r * τ) (2 * r) τ := by
    refine (((hasDerivAt_id τ).const_mul (2 * r)).const_add q).congr_deriv ?_
    simp
  refine ((ln_exp_deriv A B C τ).mul ((h1.mul (ln_poly_deriv p q r τ)).add h2)).congr_deriv ?_
  unfold ln2
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

lemma abs_line {x y z X Y Z τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |x + y * τ + z * τ ^ 2| ≤ X + Y + Z := by
  have h1 : |y * τ| ≤ Y * 1 := amul hy (by rw [abs_of_nonneg hτ.1]; exact hτ.2)
  have h2 : |z * τ ^ 2| ≤ Z * 1 := amul hz (by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hτ.1 hτ.2)
  have := aadd (aadd hx h1) h2
  linarith

/-- The functions `1`, `v_i` and `|v|²` along a line. -/
def Q2 (P : Vec3 → ℝ) : Prop := Measurable P ∧ ∀ v u : Vec3, ∃ q r : ℝ, (∀ τ : ℝ, P (v + τ • u) = P v + q * τ + r * τ ^ 2) ∧
  |P v| ≤ ang v ^ 2 ∧ |q| ≤ 2 * ang v * ‖u‖ ∧ |r| ≤ ‖u‖ ^ 2

lemma q2_one : Q2 (fun _ => 1) := ⟨measurable_const, fun v u => ⟨0, 0, fun τ => by ring, by
  rw [abs_one]; exact one_le_pow₀ (one_le_ang v), by have := ang_pos v; rw [abs_zero]; positivity, by rw [abs_zero]; positivity⟩⟩

lemma q2_coord (i : Fin 3) : Q2 (fun v => v i) := ⟨measurable_coord i, fun v u => by
  have h1 := one_le_ang v
  refine ⟨u i, 0, fun τ => by simp; ring, ?_, ?_, by rw [abs_zero]; positivity⟩
  · refine ((coord_le v i).trans (norm_le_ang v)).trans ?_
    nlinarith
  · refine (coord_le u i).trans ?_
    have := norm_nonneg u
    nlinarith⟩

lemma norm_line (v u : Vec3) (τ : ℝ) : ‖v + τ • u‖ ^ 2 = ‖v‖ ^ 2 + 2 * inner ℝ v u * τ + ‖u‖ ^ 2 * τ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma inner_le_ang (v u : Vec3) : |inner ℝ v u| ≤ ang v * ‖u‖ :=
  (abs_real_inner_le_norm v u).trans (mul_le_mul_of_nonneg_right (norm_le_ang v) (norm_nonneg u))

lemma q2_sq : Q2 (fun v => ‖v‖ ^ 2) := ⟨by fun_prop, fun v u => by
  refine ⟨2 * inner ℝ v u, ‖u‖ ^ 2, fun τ => norm_line v u τ, ?_, ?_, le_of_eq (abs_of_nonneg (sq_nonneg _))⟩
  · rw [abs_of_nonneg (sq_nonneg _), ang_sq]
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [inner_le_ang v u]⟩

/-- The square of the norm along a short line. -/
lemma line_lower {v u : Vec3} (hu : ‖u‖ ≤ 1 / 10 * ang v) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖v‖ ^ 2 / 2 - 2 ≤ ‖v‖ ^ 2 + 2 * inner ℝ v u * τ + ‖u‖ ^ 2 * τ ^ 2 := by
  rw [← norm_line]
  have h1 : ‖v‖ ≤ ‖v + τ • u‖ + ‖u‖ := by
    have h2 := norm_sub_le (v + τ • u) (τ • u)
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hτ.1] at h2
    have := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg u)
    linarith
  have h3 := ang_le_one_add v
  have h4 := norm_nonneg v
  have h5 := norm_nonneg (v + τ • u)
  have h6 : 9 / 10 * ‖v‖ - 1 / 10 ≤ ‖v + τ • u‖ := by linarith
  rcases le_total (9 / 10 * ‖v‖ - 1 / 10) 0 with h | h
  · nlinarith
  · have := pow_le_pow_left₀ h h6 2
    nlinarith [sq_nonneg (‖v‖ - 1)]

lemma exp_lower {v : Vec3} {x : ℝ} (h : ‖v‖ ^ 2 / 2 - 2 ≤ x) : stdGas 0 * Real.exp (-x / 2) ≤ 3 * gau v := by
  have h0 := stdGas_pos 0
  rw [gau_eq]
  have h1 : Real.exp (-x / 2) ≤ Real.exp 1 * Real.exp (-‖v‖ ^ 2 / 4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (-‖v‖ ^ 2 / 4)
  calc _ ≤ stdGas 0 * (Real.exp 1 * Real.exp (-‖v‖ ^ 2 / 4)) := by gcongr
    _ ≤ stdGas 0 * (3 * Real.exp (-‖v‖ ^ 2 / 4)) := by gcongr; linarith
    _ = _ := by ring

lemma line_eq {P : Vec3 → ℝ} {v u : Vec3} {q r : ℝ} (h : ∀ τ : ℝ, P (v + τ • u) = P v + q * τ + r * τ ^ 2) (τ : ℝ) :
    stdGas (v + τ • u) * P (v + τ • u) = stdGas 0 * ln0 (‖v‖ ^ 2) (inner ℝ v u) (‖u‖ ^ 2) (P v) q r τ := by
  rw [std_eq, norm_line, h]
  unfold ln0
  ring

/-- The difference of the first order for the Maxwellian times an invariant. -/
lemma diff1 {P : Vec3 → ℝ} (hP : Q2 P) {v u : Vec3} {δ : ℝ} (hδ : δ ≤ 1 / 10) (hu : ‖u‖ ≤ δ * ang v) :
    |stdGas (v + u) * P (v + u) - stdGas v * P v| ≤ 48 * δ * (ang v ^ (4 : ℝ) * gau v) := by
  obtain ⟨q, r, h, hp, hq, hr⟩ := hP.2 v u
  have hv := one_le_ang v
  have hv0 := ang_pos v
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg u).trans hu) hv0
  have hu' : ‖u‖ ≤ 1 / 10 * ang v := hu.trans (by gcongr)
  have hG := gau_pos v
  have h0 := stdGas_pos 0
  have hB : |inner ℝ v u| ≤ δ * ang v ^ 2 := (inner_le_ang v u).trans (by nlinarith)
  have hC : |‖u‖ ^ 2| ≤ δ * ang v ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := norm_nonneg u
    calc ‖u‖ ^ 2 ≤ (δ * ang v) ^ 2 := by gcongr
      _ = δ * (δ * ang v ^ 2) := by ring
      _ ≤ δ * (1 * ang v ^ 2) := by gcongr; linarith
      _ = _ := by ring
  have hq' : |q| ≤ 2 * δ * ang v ^ 2 := hq.trans (by nlinarith)
  have hr' : |r| ≤ δ * ang v ^ 2 := hr.trans (by rw [abs_of_nonneg (sq_nonneg _)] at hC; exact hC)
  have e1 := line_eq h 1
  have e0 := line_eq h 0
  rw [one_smul] at e1
  rw [zero_smul, add_zero] at e0
  rw [e1, e0, ← mul_sub, abs_mul, abs_of_pos h0]
  have h4 : ang v ^ (4 : ℝ) = ang v ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h5 : 1 ≤ ang v ^ 2 := one_le_pow₀ hv
  have hmain := mean1 (ln0_deriv (‖v‖ ^ 2) (inner ℝ v u) (‖u‖ ^ 2) (P v) q r) (t := 1)
    (X := 48 * δ * (ang v ^ (4 : ℝ) * gau v) / stdGas 0) zero_le_one (fun τ hτ => by
      have h6 := exp_lower (line_lower hu' hτ)
      have h7 := abs_line hτ hB hC (le_of_eq (abs_zero (α := ℝ)))
      have h8 := abs_line hτ hp hq' hr'
      have h9 : |q + 2 * r * τ| ≤ 4 * δ * ang v ^ 2 := by
        have := abs_line hτ hq' (show |2 * r| ≤ 2 * (δ * ang v ^ 2) by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) (le_of_eq (abs_zero (α := ℝ)))
        simp only [zero_mul, add_zero] at this
        linarith
      simp only [zero_mul, add_zero] at h7
      rw [le_div_iff₀ h0]
      unfold ln1
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h10 : |-(inner ℝ v u + ‖u‖ ^ 2 * τ) * (P v + q * τ + r * τ ^ 2) + (q + 2 * r * τ)| ≤ 16 * δ * ang v ^ 4 := by
        have h11 := aadd (amul (aneg h7) h8) h9
        refine h11.trans ?_
        have h12 : δ * ang v ^ 2 ≤ δ * ang v ^ 4 := by
          have : ang v ^ 2 * 1 ≤ ang v ^ 2 * ang v ^ 2 := by gcongr
          have h13 : ang v ^ 2 ≤ ang v ^ 4 := by nlinarith
          gcongr
        have h13 : δ * δ * ang v ^ 4 ≤ 1 / 10 * δ * ang v ^ 4 := by gcongr
        nlinarith
      rw [h4]
      calc _ = stdGas 0 * Real.exp (-(‖v‖ ^ 2 + 2 * inner ℝ v u * τ + ‖u‖ ^ 2 * τ ^ 2) / 2) *
            |-(inner ℝ v u + ‖u‖ ^ 2 * τ) * (P v + q * τ + r * τ ^ 2) + (q + 2 * r * τ)| := by ring
        _ ≤ 3 * gau v * (16 * δ * ang v ^ 4) := by gcongr
        _ = _ := by ring)
  rw [mul_one, le_div_iff₀ h0] at hmain
  linarith

/-- The difference of the second order for the Maxwellian times an invariant. -/
lemma diff2 {P : Vec3 → ℝ} (hP : Q2 P) {v u : Vec3} (hu : ‖u‖ ≤ 1 / 10) {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s)
    (hs1 : s ≤ 1) :
    |(stdGas (v + t • u) * P (v + t • u) - stdGas v * P v) / t - (stdGas (v + s • u) * P (v + s • u) - stdGas v * P v) / s| ≤
      36 * (t + s) * (ang v ^ (4 : ℝ) * gau v) := by
  obtain ⟨q, r, h, hp, hq, hr⟩ := hP.2 v u
  have hv := one_le_ang v
  have hv0 := ang_pos v
  have hu' : ‖u‖ ≤ 1 / 10 * ang v := hu.trans (by linarith)
  have hG := gau_pos v
  have h0 := stdGas_pos 0
  have hu0 := norm_nonneg u
  have hB : |inner ℝ v u| ≤ ang v := (inner_le_ang v u).trans (by nlinarith)
  have hu2 : ‖u‖ ^ 2 ≤ 1 / 10 := by nlinarith
  have hC : |‖u‖ ^ 2| ≤ 1 / 10 := by rw [abs_of_nonneg (sq_nonneg _)]; exact hu2
  have hq' : |q| ≤ ang v := hq.trans (by nlinarith)
  have hr' : |r| ≤ 1 / 10 := hr.trans hu2
  have e0 := line_eq h 0
  rw [zero_smul, add_zero] at e0
  rw [line_eq h t, line_eq h s, e0, ← mul_sub, ← mul_sub, mul_div_assoc, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos h0]
  have h4 : ang v ^ (4 : ℝ) = ang v ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h5 : ang v ≤ ang v ^ 2 := by nlinarith
  have h51 : ang v ^ 2 ≤ ang v ^ 3 := by nlinarith [sq_nonneg (ang v)]
  have h52 : ang v ^ 3 ≤ ang v ^ 4 := by nlinarith [pow_pos hv0 3]
  have hmain := quot2 (ln0_deriv (‖v‖ ^ 2) (inner ℝ v u) (‖u‖ ^ 2) (P v) q r) (ln1_deriv (‖v‖ ^ 2) (inner ℝ v u) (‖u‖ ^ 2) (P v) q r)
    (X := 36 * (ang v ^ (4 : ℝ) * gau v) / stdGas 0) ht ht1 hs hs1 (fun τ hτ => by
      have h6 := exp_lower (line_lower hu' hτ)
      have h7 := abs_line hτ hB hC (le_of_eq (abs_zero (α := ℝ)))
      have h8 := abs_line hτ hp hq' hr'
      have h9 : |q + 2 * r * τ| ≤ ang v + 2 / 10 := by
        have := abs_line hτ hq' (show |2 * r| ≤ 2 * (1 / 10) by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) (le_of_eq (abs_zero (α := ℝ)))
        simp only [zero_mul, add_zero] at this
        linarith
      simp only [zero_mul, add_zero] at h7
      rw [le_div_iff₀ h0]
      unfold ln2
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h7' : |inner ℝ v u + ‖u‖ ^ 2 * τ| ≤ 11 / 10 * ang v := h7.trans (by linarith)
      have h8' : |P v + q * τ + r * τ ^ 2| ≤ 21 / 10 * ang v ^ 2 := h8.trans (by nlinarith)
      have h9' : |q + 2 * r * τ| ≤ 12 / 10 * ang v := h9.trans (by linarith)
      have h72 : |(inner ℝ v u + ‖u‖ ^ 2 * τ) ^ 2| ≤ (11 / 10 * ang v) ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h7' 2
      have h10 : |(inner ℝ v u + ‖u‖ ^ 2 * τ) ^ 2 * (P v + q * τ + r * τ ^ 2) - ‖u‖ ^ 2 * (P v + q * τ + r * τ ^ 2) -
          2 * (inner ℝ v u + ‖u‖ ^ 2 * τ) * (q + 2 * r * τ) + 2 * r| ≤ 12 * ang v ^ 4 := by
        have h2r : |2 * r| ≤ 2 * (1 / 10) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have h27 : |2 * (inner ℝ v u + ‖u‖ ^ 2 * τ)| ≤ 2 * (11 / 10 * ang v) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        refine (aadd (asub (asub (amul h72 h8') (amul hC h8')) (amul h27 h9')) h2r).trans ?_
        nlinarith
      rw [h4]
      calc _ = stdGas 0 * Real.exp (-(‖v‖ ^ 2 + 2 * inner ℝ v u * τ + ‖u‖ ^ 2 * τ ^ 2) / 2) *
            |(inner ℝ v u + ‖u‖ ^ 2 * τ) ^ 2 * (P v + q * τ + r * τ ^ 2) - ‖u‖ ^ 2 * (P v + q * τ + r * τ ^ 2) -
              2 * (inner ℝ v u + ‖u‖ ^ 2 * τ) * (q + 2 * r * τ) + 2 * r| := by ring
        _ ≤ 3 * gau v * (12 * ang v ^ 4) := by gcongr
        _ = _ := by ring)
  rw [div_mul_eq_mul_div, le_div_iff₀ h0] at hmain
  linarith

/-! ### The source terms -/

/-- The bounds that the proof needs for a source term. -/
structure Src (n C : ℝ) (ψ : Vec3 → ℝ) : Prop where
  gr : Gr n C ψ
  first : ∀ (v u : Vec3) (δ : ℝ), δ ≤ 1 → ‖u‖ ≤ δ * ang v → |ψ (v + u) - ψ v| ≤ C * δ * ang v ^ n
  second : ∀ (v u : Vec3) (t s : ℝ), ‖u‖ ≤ 1 → 0 < t → t ≤ 1 → 0 < s → s ≤ 1 →
    |(ψ (v + t • u) - ψ v) / t - (ψ (v + s • u) - ψ v) / s| ≤ C * (t + s) * ang v ^ n

lemma src_cubic {ψ : Vec3 → ℝ} (hψ : Measurable ψ) (h : ∀ v u : Vec3, ∃ p q r : ℝ,
    (∀ τ : ℝ, ψ (v + τ • u) = ψ v + p * τ + q * τ ^ 2 + r * τ ^ 3) ∧ |ψ v| ≤ 8 * ang v ^ 3 ∧ |p| ≤ 8 * ang v ^ 2 * ‖u‖ ∧
      |q| ≤ 8 * ang v * ‖u‖ ^ 2 ∧ |r| ≤ 8 * ‖u‖ ^ 3) {n : ℝ} (hn : 3 ≤ n) : Src n 24 ψ := by
  have h3 (v : Vec3) : ang v ^ 3 ≤ ang v ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by push_cast; exact hn)
  refine ⟨⟨hψ, fun v => ?_⟩, fun v u δ hδ hu => ?_, fun v u t s hu ht ht1 hs hs1 => ?_⟩
  · obtain ⟨_, _, _, _, h1, _⟩ := h v 0
    have := h3 v
    have := pow_pos (ang_pos v) 3
    linarith
  · obtain ⟨p, q, r, he, _, hp, hq, hr⟩ := h v u
    have hv0 := ang_pos v
    have hu0 := norm_nonneg u
    have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (hu0.trans hu) hv0
    have e1 := he 1
    rw [one_smul] at e1
    rw [e1, show ψ v + p * 1 + q * 1 ^ 2 + r * 1 ^ 3 - ψ v = p + q + r by ring]
    have h1 : |p| ≤ 8 * δ * ang v ^ 3 := hp.trans (by
      calc _ ≤ 8 * ang v ^ 2 * (δ * ang v) := by gcongr
        _ = _ := by ring)
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    have hδ3 : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ]
    have h2 : |q| ≤ 8 * δ * ang v ^ 3 := hq.trans (by
      calc _ ≤ 8 * ang v * (δ * ang v) ^ 2 := by gcongr
        _ = 8 * δ ^ 2 * ang v ^ 3 := by ring
        _ ≤ _ := by gcongr)
    have h4 : |r| ≤ 8 * δ * ang v ^ 3 := hr.trans (by
      calc _ ≤ 8 * (δ * ang v) ^ 3 := by gcongr
        _ = 8 * δ ^ 3 * ang v ^ 3 := by ring
        _ ≤ _ := by gcongr)
    calc _ ≤ 24 * δ * ang v ^ 3 := (aadd (aadd h1 h2) h4).trans (le_of_eq (by ring))
      _ ≤ _ := by have := h3 v; gcongr
  · obtain ⟨p, q, r, he, _, hp, hq, hr⟩ := h v u
    have hv := one_le_ang v
    have hv0 := ang_pos v
    have hu0 := norm_nonneg u
    have e : (ψ (v + t • u) - ψ v) / t - (ψ (v + s • u) - ψ v) / s = q * (t - s) + r * (t ^ 2 - s ^ 2) := by
      rw [he, he]
      field_simp
      ring
    rw [e]
    have h1 : |t - s| ≤ t + s := by rw [abs_le]; constructor <;> linarith
    have h2 : |t ^ 2 - s ^ 2| ≤ t + s := by rw [abs_le]; constructor <;> nlinarith
    have h4 : |q| ≤ 8 * ang v ^ 3 := hq.trans (by
      calc _ ≤ 8 * ang v * 1 ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (ang v)])
    have h5 : |r| ≤ 8 * ang v ^ 3 := hr.trans (by
      have h6 := one_le_pow₀ hv (n := 3)
      have h7 := pow_le_one₀ hu0 hu (n := 3)
      linarith)
    calc _ ≤ 16 * (t + s) * ang v ^ 3 := (aadd (amul h4 h1) (amul h5 h2)).trans (le_of_eq (by ring))
      _ ≤ _ := by
        have := h3 v
        have : 0 < ang v ^ 3 := by positivity
        gcongr
        norm_num

lemma src_zeta₁ {n : ℝ} (hn : 3 ≤ n) : Src n 24 zeta₁ := by
  refine src_cubic (by unfold zeta₁; fun_prop) (fun v u => ?_) hn
  have hv := one_le_ang v
  have hv0 := ang_pos v
  have hu0 := norm_nonneg u
  have h1 := (coord_le v 0).trans (norm_le_ang v)
  have h2 := coord_le u 0
  have h3 := inner_le_ang v u
  have h23 : ang v ^ 2 ≤ ang v ^ 3 := by nlinarith [sq_nonneg (ang v)]
  have h12 : ang v ≤ ang v ^ 2 := by nlinarith
  refine ⟨2 * (v 0 * u 0) - 2 / 3 * inner ℝ v u, u 0 * u 0 - ‖u‖ ^ 2 / 3, 0, fun τ => ?_, ?_, ?_, ?_, by rw [abs_zero]; positivity⟩
  · unfold zeta₁
    rw [norm_line]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · unfold zeta₁
    have h4 : |v 0 ^ 2| ≤ ang v ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h5 : |‖v‖ ^ 2 / 3| ≤ ang v ^ 2 := by
      rw [abs_of_nonneg (by positivity), ang_sq]
      have := sq_nonneg ‖v‖
      linarith
    have := pow_pos hv0 3
    exact (asub h4 h5).trans (by linarith)
  · have h4 : |2 * (v 0 * u 0)| ≤ 2 * (ang v * ‖u‖) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [amul h1 h2]
    have h5 : |2 / 3 * inner ℝ v u| ≤ 2 / 3 * (ang v * ‖u‖) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith
    refine (asub h4 h5).trans ?_
    have := mul_le_mul_of_nonneg_right h12 hu0
    have : 0 ≤ ang v ^ 2 * ‖u‖ := by positivity
    nlinarith
  · have h4 := amul h2 h2
    have h5 : |‖u‖ ^ 2 / 3| ≤ ‖u‖ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have := sq_nonneg ‖u‖
      linarith
    refine (asub h4 h5).trans ?_
    have := sq_nonneg ‖u‖
    nlinarith

lemma src_zeta₄ {n : ℝ} (hn : 3 ≤ n) : Src n 24 zeta₄ := by
  refine src_cubic (by unfold zeta₄; fun_prop) (fun v u => ?_) hn
  have hv := one_le_ang v
  have hv0 := ang_pos v
  have hu0 := norm_nonneg u
  have h1 := (coord_le v 0).trans (norm_le_ang v)
  have h2 := coord_le u 0
  have h3 := inner_le_ang v u
  have h5 : |‖v‖ ^ 2 - 5| ≤ 5 * ang v ^ 2 := by
    rw [ang_sq, abs_le]
    have := sq_nonneg ‖v‖
    constructor <;> linarith
  have hu2 : |‖u‖ ^ 2| ≤ ‖u‖ ^ 2 := le_of_eq (abs_of_nonneg (sq_nonneg _))
  have half : ∀ x X : ℝ, |x| ≤ 2 * X → |x / 2| ≤ X := by
    intro x X hx
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨(2 * (v 0 * inner ℝ v u) + u 0 * (‖v‖ ^ 2 - 5)) / 2, (v 0 * ‖u‖ ^ 2 + 2 * (u 0 * inner ℝ v u)) / 2, u 0 * ‖u‖ ^ 2 / 2,
    fun τ => ?_, ?_, ?_, ?_, ?_⟩
  · unfold zeta₄
    rw [norm_line]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · unfold zeta₄
    refine half _ _ ((amul h1 h5).trans ?_)
    have := pow_pos hv0 3
    nlinarith
  · refine half _ _ ?_
    have h4 : |2 * (v 0 * inner ℝ v u)| ≤ 2 * (ang v * (ang v * ‖u‖)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [amul h1 h3]
    refine (aadd h4 (amul h2 h5)).trans ?_
    have : 0 ≤ ang v ^ 2 * ‖u‖ := by positivity
    nlinarith
  · refine half _ _ ?_
    have h4 : |2 * (u 0 * inner ℝ v u)| ≤ 2 * (‖u‖ * (ang v * ‖u‖)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [amul h2 h3]
    refine (aadd (amul h1 hu2) h4).trans ?_
    have : 0 ≤ ang v * ‖u‖ ^ 2 := by positivity
    nlinarith
  · refine half _ _ ((amul h2 hu2).trans ?_)
    have : 0 ≤ ‖u‖ ^ 3 := by positivity
    nlinarith

/-- The two source terms are orthogonal to the invariants. -/
lemma orth_zeta : OrthInv stdGas zeta₁ ∧ OrthInv stdGas zeta₄ := by
  have g0 := gr_coord2 0 0
  constructor
  · rw [orth_iff]
    refine ⟨?_, fun i => ?_, ?_⟩
    · rw [avg_congr (g := fun v => v 0 * v 0 - 1 / 3 * ‖v‖ ^ 2) (fun v => by unfold zeta₁; ring),
        avg_sub g0 (gr_sq.smul _) (by norm_num) (by norm_num), avg_smul, avg_coord2, avg_sq]
      norm_num
    · refine avg_odd fun v => ?_
      unfold zeta₁
      simp
    · rw [avg_congr (g := fun v => v 0 * v 0 * ‖v‖ ^ 2 - 1 / 3 * (‖v‖ ^ 2 * ‖v‖ ^ 2)) (fun v => by unfold zeta₁; ring),
        avg_sub (g0.mul gr_sq) ((gr_sq.mul gr_sq).smul _) (by norm_num) (by norm_num), avg_smul, avg_coord2_sq, avg_four]
      norm_num
  · rw [orth_iff]
    refine ⟨?_, fun i => ?_, ?_⟩
    · refine avg_odd fun v => ?_
      unfold zeta₄
      simp
      ring
    · rw [avg_congr (g := fun v => 1 / 2 * (v 0 * v i * ‖v‖ ^ 2) - 5 / 2 * (v 0 * v i)) (fun v => by unfold zeta₄; ring),
        avg_sub (((gr_coord2 0 i).mul gr_sq).smul _) ((gr_coord2 0 i).smul _) (by norm_num) (by norm_num), avg_smul, avg_smul,
        avg_coord2_sq, avg_coord2]
      split_ifs <;> norm_num
    · refine avg_odd fun v => ?_
      unfold zeta₄
      simp
      ring

end GasFollowsEuler.LinInv

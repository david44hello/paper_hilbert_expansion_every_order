-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LinInverseAuxF

public import GasFollowsEuler.Steps.LinInverseAuxG

@[expose] public section

/-!
# Differences of the solution

A solution `φ` of `𝓛_M φ = ψ` that is orthogonal to the invariants changes under a translation or a dilation at most by a
multiple of the parameter times `⟨v⟩^m`, and its difference quotients form Cauchy sequences.
-/

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

lemma ang_shift {v x : Vec3} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (h : ‖x - v‖ ≤ δ * ang v) : ang x ≤ 2 * ang v := by
  have hv := ang_pos v
  have h1 : ‖x‖ ≤ ‖v‖ + δ * ang v := by
    have := norm_add_le v (x - v)
    rw [add_sub_cancel] at this
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 : ‖x‖ ^ 2 ≤ (‖v‖ + δ * ang v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := norm_le_ang v
  have h4 := norm_nonneg v
  have h5 := ang_sq v
  rw [ang_sq]
  have h6 : (δ * ang v) ^ 2 ≤ ang v ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h7 : ‖v‖ * (δ * ang v) ≤ ang v * ang v := mul_le_mul h3 (by nlinarith) (by positivity) hv.le
  nlinarith

lemma map_sub (lam : ℝ) (b v : Vec3) {δ : ℝ} (h : |lam - 1| + ‖b‖ ≤ δ) : ‖lam • v + b - v‖ ≤ δ * ang v := by
  have e : lam • v + b - v = (lam - 1) • v + b := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := norm_le_ang v
  have h2 := one_le_ang v
  have h3 := norm_nonneg b
  have h4 := abs_nonneg (lam - 1)
  calc _ ≤ |lam - 1| * ang v + ‖b‖ * ang v := by nlinarith
    _ = (|lam - 1| + ‖b‖) * ang v := by ring
    _ ≤ _ := by gcongr

lemma gr_map {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) {lam δ : ℝ} {b : Vec3} (hδ : δ ≤ 1) (h : |lam - 1| + ‖b‖ ≤ δ) :
    Gr m (2 ^ m * K) (fun v => f (lam • v + b)) := by
  refine ⟨hf.meas.comp (by fun_prop), fun v => (hf.bd _).trans ?_⟩
  have hδ0 : 0 ≤ δ := le_trans (by positivity) h
  have h1 := ang_shift hδ0 hδ (map_sub lam b v h)
  have hK := hf.nonneg
  calc _ ≤ K * (2 * ang v) ^ m := by
        have := (ang_pos (lam • v + b)).le
        gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (ang_pos v).le]; ring

/-! ### Moments of a shifted function -/

lemma int_bd {m K X : ℝ} (hm : 0 ≤ m) {φ E : Vec3 → ℝ} (hφ : Gr m K φ) (hE : Measurable E) (hX : 0 ≤ X)
    (hb : ∀ x, |E x| ≤ X * (ang x ^ (4 : ℝ) * gau x)) : Integrable (fun x => φ x * E x) ∧ |∫ x, φ x * E x| ≤ X * K * gMom (4 + m) := by
  have h1 := (gau_int (k := 4 + m) (by linarith)).const_mul (X * K)
  have h2 : ∀ x, ‖φ x * E x‖ ≤ X * K * (ang x ^ (4 + m) * gau x) := by
    intro x
    rw [Real.norm_eq_abs, Real.rpow_add (ang_pos x)]
    exact (amul (hφ.bd x) (hb x)).trans (le_of_eq (by ring))
  refine ⟨h1.mono' (hφ.meas.mul hE).aestronglyMeasurable (Eventually.of_forall h2), ?_⟩
  have h3 := norm_integral_le_of_norm_le h1 (Eventually.of_forall h2)
  rw [Real.norm_eq_abs, integral_const_mul] at h3
  exact h3

lemma gr_q2 {P : Vec3 → ℝ} (hP : Q2 P) : Gr 2 1 P := ⟨hP.1, fun v => by
  obtain ⟨_, _, _, h, _⟩ := hP.2 v 0
  rw [one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact h⟩

lemma moment_map {m K : ℝ} (hm : 0 ≤ m) {φ P : Vec3 → ℝ} (hφ : Gr m K φ) (hP : Q2 P) (h0 : avg (fun v => φ v * P v) = 0)
    {lam : ℝ} (hl : 0 < lam) (b : Vec3)
    (hi : Integrable fun x => φ x * (stdGas (lam⁻¹ • x + -(lam⁻¹ • b)) * P (lam⁻¹ • x + -(lam⁻¹ • b)) - stdGas x * P x)) :
    avg (fun v => φ (lam • v + b) * P v) = (lam ^ 3)⁻¹ *
      ∫ x, φ x * (stdGas (lam⁻¹ • x + -(lam⁻¹ • b)) * P (lam⁻¹ • x + -(lam⁻¹ • b)) - stdGas x * P x) := by
  have h1 := integral_map (fun x => φ x * (stdGas (lam⁻¹ • x + -(lam⁻¹ • b)) * P (lam⁻¹ • x + -(lam⁻¹ • b)))) hl b
  have hinv : ∀ w : Vec3, lam⁻¹ • (lam • w + b) + -(lam⁻¹ • b) = w := by
    intro w
    rw [smul_add, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, add_neg_cancel_right]
  simp_rw [hinv] at h1
  have hj := (hφ.mul (gr_q2 hP)).int (by linarith)
  have e : ∫ x, φ x * (stdGas (lam⁻¹ • x + -(lam⁻¹ • b)) * P (lam⁻¹ • x + -(lam⁻¹ • b))) =
      (∫ x, φ x * (stdGas (lam⁻¹ • x + -(lam⁻¹ • b)) * P (lam⁻¹ • x + -(lam⁻¹ • b)) - stdGas x * P x)) + avg (fun v => φ v * P v) := by
    unfold avg
    rw [← integral_add hi hj]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e, h0, add_zero] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  unfold avg
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma three {φ f : Vec3 → ℝ} (ho : OrthInv stdGas φ) {B : ℝ}
    (h : ∀ P, Q2 P → avg (fun v => φ v * P v) = 0 → |avg (fun v => f v * P v)| ≤ B) :
    |avg f| ≤ B ∧ (∀ i, |avg (fun v => f v * v i)| ≤ B) ∧ |avg (fun v => f v * ‖v‖ ^ 2)| ≤ B := by
  obtain ⟨h0, h1, h2⟩ := orth_iff.mp ho
  refine ⟨?_, fun i => h _ (q2_coord i) (h1 i), h _ q2_sq h2⟩
  have := h _ q2_one (by simpa only [mul_one] using h0)
  simpa only [mul_one] using this

/-! ### The equation for the shifted function -/

lemma measurable_shift {P : Vec3 → ℝ} (hP : Measurable P) (lam : ℝ) (b : Vec3) :
    Measurable fun x => stdGas (lam • x + b) * P (lam • x + b) :=
  (continuous_stdGas.measurable.comp (by fun_prop)).mul (hP.comp (by fun_prop))

lemma std_diff {lam δ : ℝ} {b : Vec3} (hδ : δ ≤ 1 / 10) (h : |lam - 1| + ‖b‖ ≤ δ) (w : Vec3) :
    |stdGas w - stdGas (lam • w + b)| ≤ 48 * δ * (ang w ^ (4 : ℝ) * gau w) := by
  have := diff1 q2_one (v := w) (u := lam • w + b - w) hδ (map_sub lam b w h)
  rw [add_sub_cancel, mul_one, mul_one, abs_sub_comm] at this
  exact this

/-- The equation for `φ ∘ T - φ`, where `T v = λ v + b`. -/
lemma shift_eq {m K : ℝ} (hm : 0 ≤ m) {φ : Vec3 → ℝ} (hφ : Gr m K φ) {lam δ : ℝ} {b : Vec3} (hl : 0 < lam) (hδ : δ ≤ 1 / 10)
    (h : |lam - 1| + ‖b‖ ≤ δ) (v : Vec3) :
    linL stdGas (fun v => φ (lam • v + b) - φ v) v = (lam ^ 4)⁻¹ * linL stdGas φ (lam • v + b) - linL stdGas φ v +
      linL (fun w => stdGas w - stdGas (lam • w + b)) (fun v => φ (lam • v + b)) v := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) h
  have hs := continuous_stdGas.measurable
  have hT : Measurable fun w => stdGas (lam • w + b) := hs.comp (by fun_prop)
  have hg := gr_map hm hφ (by linarith : δ ≤ 1) h
  have i1 := (linL_weight hm (by norm_num : (0 : ℝ) ≤ 4) (δ := 48 * δ) (by positivity) (hs.sub hT) (std_diff hδ h) hg v).1
  have i2 := (linL_weight hm (by norm_num : (0 : ℝ) ≤ 4) (δ := 48 * δ + 1) (by positivity) hT (fun w => by
    have h1 := std_diff hδ h w
    have h2 := std_le_gau w
    have h3 := stdGas_pos w
    have h4 := gau_pos w
    have h5 := one_le_wpow (by norm_num : (0 : ℝ) ≤ 4) w
    have h6 : |stdGas w| ≤ ang w ^ (4 : ℝ) * gau w := by rw [abs_of_pos h3]; nlinarith
    have := asub h6 h1
    rw [sub_sub_cancel] at this
    linarith) hg v).1
  have h3 := linL_add_weight i1 i2 1 1
  have e : (fun w => 1 * (stdGas w - stdGas (lam • w + b)) + 1 * stdGas (lam • w + b)) = stdGas := by
    funext w
    ring
  change linL (fun w => 1 * (stdGas w - stdGas (lam • w + b)) + 1 * stdGas (lam • w + b)) _ v =
    1 * linL (fun w => stdGas w - stdGas (lam • w + b)) _ v + 1 * linL (fun w => stdGas (lam • w + b)) _ v at h3
  rw [e] at h3
  rw [linL_sub hm hg hφ, h3, linL_map stdGas φ hl b v]
  field_simp
  ring

/-- **The difference of the first order.** -/
lemma first_order (H : CitedInputs) {m : ℝ} (hm : 2 < m) {K Cs : ℝ} {φ ψ : Vec3 → ℝ} (hφ : Gr m K φ) (ho : OrthInv stdGas φ)
    (he : ∀ v, linL stdGas φ v = ψ v) (hs : Src (m + 1) Cs ψ) : ∃ C : ℝ, 0 < C ∧ ∀ (lam δ : ℝ) (b : Vec3), 0 < δ → δ ≤ 1 / 20 →
      |lam - 1| + ‖b‖ ≤ δ → Gr m (C * δ) (fun v => φ (lam • v + b) - φ v) := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨Ca, hCa, hap⟩ := apriori' H hm
  have hK := hφ.nonneg
  have hCs := hs.gr.nonneg
  have hg1 := gMom_nonneg (4 + (m + 1))
  have hg2 := gMom_nonneg (4 + m)
  set K' := 2 ^ m * K with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set C₁ := 12 * Cs + 8 * gMom (4 + (m + 1)) * (48 * K') + 2 * (96 * K * gMom (4 + m)) + 1 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨Ca * C₁, by positivity, fun lam δ b hδ hδ1 h => ?_⟩
  have hl1 : |lam - 1| ≤ δ := by linarith [norm_nonneg b]
  have hl2 := abs_le.mp hl1
  have hl : 19 / 20 ≤ lam := by linarith [hl2.1]
  have hl' : lam ≤ 21 / 20 := by linarith [hl2.2]
  have hl0 : 0 < lam := by linarith
  have hg := gr_map hm0 hφ (by linarith : δ ≤ 1) h
  rw [mul_assoc]
  refine hap _ (C₁ * δ) _ (hg.sub hφ) (by positivity) (fun v => ?_) ?_ ?_ ?_
  -- the right side of the equation
  · rw [shift_eq hm0 hφ hl0 (by linarith : δ ≤ 1 / 10) h v, he, he]
    have hw := wpos (m + 1) v
    have h1 := hs.first v (lam • v + b - v) δ (by linarith) (map_sub lam b v h)
    rw [add_sub_cancel] at h1
    have h2 := hs.gr.bd v
    have h3 := (linL_weight hm0 (by norm_num : (0 : ℝ) ≤ 4) (δ := 48 * δ) (by positivity) (continuous_stdGas.measurable.sub
      (continuous_stdGas.measurable.comp (by fun_prop) : Measurable fun w : Vec3 => stdGas (lam • w + b)))
      (std_diff (by linarith : δ ≤ 1 / 10) h) hg v).2
    have hl4 : 1 / 2 ≤ lam ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hl 4
      norm_num at this
      linarith
    have hinv : (lam ^ 4)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hinv0 : 0 < (lam ^ 4)⁻¹ := by positivity
    have h5 : |(lam ^ 4)⁻¹ - 1| ≤ 10 * δ := by
      have e : (lam ^ 4)⁻¹ - 1 = (lam ^ 4)⁻¹ * ((1 + lam) * (1 + lam ^ 2)) * (1 - lam) := by field_simp; ring
      have h6 : (1 + lam) * (1 + lam ^ 2) ≤ 5 := by nlinarith
      have h7 : 0 ≤ (1 + lam) * (1 + lam ^ 2) := by positivity
      rw [e, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      calc _ ≤ 2 * 5 * δ := by gcongr
        _ = _ := by ring
    have h6 : |(lam ^ 4)⁻¹ * ψ (lam • v + b) - ψ v| ≤ 12 * Cs * δ * ang v ^ (m + 1) := by
      have e : (lam ^ 4)⁻¹ * ψ (lam • v + b) - ψ v = (lam ^ 4)⁻¹ * (ψ (lam • v + b) - ψ v) + ((lam ^ 4)⁻¹ - 1) * ψ v := by ring
      rw [e]
      have h7 : |(lam ^ 4)⁻¹| ≤ 2 := by rw [abs_of_pos hinv0]; exact hinv
      exact (aadd (amul h7 h1) (amul h5 h2)).trans (le_of_eq (by ring))
    refine (aadd h6 h3).trans ?_
    have e : 12 * Cs * δ * ang v ^ (m + 1) + 8 * gMom (4 + (m + 1)) * (48 * δ * (2 ^ m * K)) * ang v ^ (m + 1) =
        (12 * Cs + 8 * gMom (4 + (m + 1)) * (48 * K')) * δ * ang v ^ (m + 1) := by rw [hK']; ring
    rw [e, hC₁]
    have h8 : 0 ≤ 2 * (96 * K * gMom (4 + m)) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδ.le) hw.le
  -- the moments
  all_goals
    have hmom : ∀ P, Q2 P → avg (fun v => φ v * P v) = 0 → |avg (fun v => (φ (lam • v + b) - φ v) * P v)| ≤ C₁ * δ := by
      intro P hP h0
      have hli : lam⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hl0 (by norm_num)]
        linarith
      have hli0 : 0 < lam⁻¹ := by positivity
      have h1 : |lam⁻¹ - 1| + ‖-(lam⁻¹ • b)‖ ≤ 2 * δ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hli0.le, show lam⁻¹ - 1 = lam⁻¹ * (1 - lam) by field_simp, abs_mul,
          abs_of_pos hli0, abs_sub_comm, ← mul_add]
        have : 0 ≤ |lam - 1| + ‖b‖ := by positivity
        gcongr
      have h2 : ∀ x, |stdGas (lam⁻¹ • x + -(lam⁻¹ • b)) * P (lam⁻¹ • x + -(lam⁻¹ • b)) - stdGas x * P x| ≤
          48 * (2 * δ) * (ang x ^ (4 : ℝ) * gau x) := by
        intro x
        have := diff1 hP (v := x) (u := lam⁻¹ • x + -(lam⁻¹ • b) - x) (by linarith : 2 * δ ≤ 1 / 10) (map_sub _ _ x h1)
        rwa [add_sub_cancel] at this
      have hE := (measurable_shift hP.1 lam⁻¹ (-(lam⁻¹ • b))).sub (continuous_stdGas.measurable.mul hP.1)
      obtain ⟨hi, h3⟩ := int_bd hm0 hφ hE (by positivity) h2
      have h4 : avg (fun v => (φ (lam • v + b) - φ v) * P v) = avg (fun v => φ (lam • v + b) * P v) := by
        rw [avg_congr (g := fun v => φ (lam • v + b) * P v - φ v * P v) (fun v => by ring),
          avg_sub (hg.mul (gr_q2 hP)) (hφ.mul (gr_q2 hP)) (by linarith) (by linarith), h0, sub_zero]
      rw [h4, moment_map hm0 hφ hP h0 hl0 b hi, abs_mul]
      have h5 : |(lam ^ 3)⁻¹| ≤ 2 := by
        rw [abs_of_pos (by positivity), inv_le_comm₀ (by positivity) (by norm_num)]
        have := pow_le_pow_left₀ (by norm_num) hl 3
        norm_num at this
        linarith
      have h6 : 0 ≤ 48 * (2 * δ) * K * gMom (4 + m) := by positivity
      calc _ ≤ 2 * (48 * (2 * δ) * K * gMom (4 + m)) := by
            refine mul_le_mul h5 h3 (abs_nonneg _) (by norm_num)
        _ = 2 * (96 * K * gMom (4 + m)) * δ := by ring
        _ ≤ C₁ * δ := by
          rw [hC₁]
          have h8 : 0 ≤ 12 * Cs + 8 * gMom (4 + (m + 1)) * (48 * K') + 1 := by positivity
          gcongr
          linarith
  · exact (three ho hmom).1
  · exact (three ho hmom).2.1
  · exact (three ho hmom).2.2

/-! ### The difference of the second order -/

lemma linL_weight_sub {W f g : Vec3 → ℝ} {v : Vec3} (hf : Integrable (linI W f v) (volume.prod sphereProb))
    (hg : Integrable (linI W g v) (volume.prod sphereProb)) :
    linL W (fun x => f x - g x) v = linL W f v - linL W g v := by
  have e : linI W (fun x => f x - g x) v = fun p => linI W f v p - linI W g v p := by
    funext p
    unfold linI collDiff
    ring
  have h : Integrable (linI W (fun x => f x - g x) v) (volume.prod sphereProb) := by
    rw [e]
    exact hf.sub hg
  rw [linL_eq h, linL_eq hf, linL_eq hg, e, integral_sub hf hg]
  ring

/-- **The difference of the second order.** -/
lemma second_order (H : CitedInputs) {m : ℝ} (hm : 2 < m) {K Cs : ℝ} {φ ψ : Vec3 → ℝ} (hφ : Gr m K φ) (ho : OrthInv stdGas φ)
    (he : ∀ v, linL stdGas φ v = ψ v) (hs : Src (m + 1) Cs ψ) : ∃ C : ℝ, 0 < C ∧ ∀ (b : Vec3) (t s : ℝ), ‖b‖ ≤ 1 / 20 →
      0 < t → t ≤ 1 → 0 < s → s ≤ 1 → Gr m (C * (t + s)) (fun v => quo φ t v b - quo φ s v b) := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨Ca, hCa, hap⟩ := apriori' H hm
  obtain ⟨Cf, hCf, hfirst⟩ := first_order H hm hφ ho he hs
  have hK := hφ.nonneg
  have hCs := hs.gr.nonneg
  have hg1 := gMom_nonneg (4 + (m + 1))
  have hg2 := gMom_nonneg (4 + m)
  set K' := 2 ^ m * K with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set g₁ := gMom (4 + (m + 1)) with hg₁
  set C₁ := Cs + 8 * g₁ * (36 * K') + 8 * g₁ * (48 * Cf) + 36 * K * gMom (4 + m) + 1 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨Ca * C₁, by positivity, fun b t s hb ht ht1 hs0 hs1 => ?_⟩
  have hst : 0 < t + s := by linarith
  -- the smallness of the two translations
  have small : ∀ r : ℝ, 0 < r → r ≤ 1 → |(1 : ℝ) - 1| + ‖r • b‖ ≤ r / 20 := by
    intro r hr hr1
    rw [sub_self, abs_zero, zero_add, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have ht' := small t ht ht1
  have hs' := small s hs0 hs1
  have hDt := hfirst 1 (t / 20) (t • b) (by positivity) (by linarith) ht'
  have hDs := hfirst 1 (s / 20) (s • b) (by positivity) (by linarith) hs'
  have hgt := gr_map hm0 hφ (by linarith : t / 20 ≤ 1) ht'
  have hgs := gr_map hm0 hφ (by linarith : s / 20 ≤ 1) hs'
  have hsm := continuous_stdGas.measurable
  have hTm (r : ℝ) : Measurable fun w : Vec3 => stdGas ((1 : ℝ) • w + r • b) := hsm.comp (by fun_prop)
  have ef : (fun v => quo φ t v b - quo φ s v b) =
      fun v => t⁻¹ * (φ ((1 : ℝ) • v + t • b) - φ v) + -s⁻¹ * (φ ((1 : ℝ) • v + s • b) - φ v) := by
    funext v
    unfold quo
    simp only [one_smul]
    ring
  obtain ⟨L, hfg⟩ : ∃ L, Gr m L (fun v => quo φ t v b - quo φ s v b) := by
    rw [ef]
    exact ⟨_, (hDt.smul t⁻¹).add (hDs.smul (-s⁻¹))⟩
  rw [mul_assoc]
  refine hap _ (C₁ * (t + s)) _ hfg (by positivity) (fun v => ?_) ?_ ?_ ?_
  -- the right side of the equation
  · have hw := wpos (m + 1) v
    have eqt := shift_eq hm0 hφ one_pos (by linarith : t / 20 ≤ 1 / 10) ht' v
    have eqs := shift_eq hm0 hφ one_pos (by linarith : s / 20 ≤ 1 / 10) hs' v
    have bt := std_diff (by linarith : t / 20 ≤ 1 / 10) ht'
    have bs := std_diff (by linarith : s / 20 ≤ 1 / 10) hs'
    -- the operators with the differences of the Maxwellian
    have htt := linL_weight hm0 (by norm_num : (0 : ℝ) ≤ 4) (δ := 48 * (t / 20)) (by positivity) (hsm.sub (hTm t)) bt hgt v
    have hst' := linL_weight hm0 (by norm_num : (0 : ℝ) ≤ 4) (δ := 48 * (s / 20)) (by positivity) (hsm.sub (hTm s)) bs hgt v
    have hss := linL_weight hm0 (by norm_num : (0 : ℝ) ≤ 4) (δ := 48 * (s / 20)) (by positivity) (hsm.sub (hTm s)) bs hgs v
    have hd : Gr m (Cf * (t / 20) + Cf * (s / 20)) (fun v => φ ((1 : ℝ) • v + t • b) - φ ((1 : ℝ) • v + s • b)) := by
      have := hDt.sub hDs
      simpa only [sub_sub_sub_cancel_right] using this
    have hsd := (linL_weight hm0 (by norm_num : (0 : ℝ) ≤ 4) (δ := 48 * (s / 20)) (by positivity) (hsm.sub (hTm s)) bs hd v).2
    have hW : ∀ w, |t⁻¹ * (stdGas w - stdGas ((1 : ℝ) • w + t • b)) + -s⁻¹ * (stdGas w - stdGas ((1 : ℝ) • w + s • b))| ≤
        36 * (t + s) * (ang w ^ (4 : ℝ) * gau w) := by
      intro w
      have := diff2 q2_one (v := w) (u := b) (by linarith : ‖b‖ ≤ 1 / 10) ht ht1 hs0 hs1
      rw [← abs_neg] at this
      refine le_trans (le_of_eq ?_) this
      simp only [one_smul]
      congr 1
      ring
    have hqd := (linL_weight hm0 (by norm_num : (0 : ℝ) ≤ 4) (δ := 36 * (t + s)) (by positivity)
      (((hsm.sub (hTm t)).const_mul t⁻¹).add ((hsm.sub (hTm s)).const_mul (-s⁻¹))) hW hgt v).2
    have a1 := linL_add_weight htt.1 hst'.1 t⁻¹ (-s⁻¹)
    have a2 := linL_weight_sub hst'.1 hss.1
    have a3 := linL_comb hm0 hDt.meas hDs.meas hDt.bd hDs.bd t⁻¹ (-s⁻¹) v
    have hsec := hs.second v b t s (by linarith) ht ht1 hs0 hs1
    rw [ef, a3, eqt, eqs, he, he, he]
    set Lt := linL (fun w => stdGas w - stdGas ((1 : ℝ) • w + t • b)) (fun v => φ ((1 : ℝ) • v + t • b)) v
    set Ls := linL (fun w => stdGas w - stdGas ((1 : ℝ) • w + s • b)) (fun v => φ ((1 : ℝ) • v + s • b)) v
    set Lst := linL (fun w => stdGas w - stdGas ((1 : ℝ) • w + s • b)) (fun v => φ ((1 : ℝ) • v + t • b)) v
    change |linL (fun w => t⁻¹ * (stdGas w - stdGas ((1 : ℝ) • w + t • b)) + -s⁻¹ * (stdGas w - stdGas ((1 : ℝ) • w + s • b))) _ v| ≤ _
      at hqd
    change |linL (fun w => stdGas w - stdGas ((1 : ℝ) • w + s • b)) _ v| ≤ _ at hsd
    change linL (fun w => t⁻¹ * (stdGas w - stdGas ((1 : ℝ) • w + t • b)) + -s⁻¹ * (stdGas w - stdGas ((1 : ℝ) • w + s • b))) _ v =
      t⁻¹ * Lt + -s⁻¹ * Lst at a1
    change linL (fun w => stdGas w - stdGas ((1 : ℝ) • w + s • b)) _ v = Lst - Ls at a2
    rw [a1] at hqd
    rw [a2] at hsd
    have e : t⁻¹ * ((1 ^ 4)⁻¹ * ψ ((1 : ℝ) • v + t • b) - ψ v + Lt) + -s⁻¹ * ((1 ^ 4)⁻¹ * ψ ((1 : ℝ) • v + s • b) - ψ v + Ls) =
        ((ψ (v + t • b) - ψ v) / t - (ψ (v + s • b) - ψ v) / s) + (t⁻¹ * Lt + -s⁻¹ * Lst) + s⁻¹ * (Lst - Ls) := by
      simp only [one_smul]
      ring
    rw [e]
    have h1 : |s⁻¹ * (Lst - Ls)| ≤ 8 * g₁ * (48 * Cf) * (t + s) * ang v ^ (m + 1) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s⁻¹)]
      calc _ ≤ s⁻¹ * (8 * g₁ * (48 * (s / 20) * (Cf * (t / 20) + Cf * (s / 20))) * ang v ^ (m + 1)) := by gcongr
        _ = 8 * g₁ * (48 * Cf) * (t + s) * ang v ^ (m + 1) * (1 / 400) := by field_simp; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)
    refine (aadd (aadd hsec hqd) h1).trans ?_
    have h2 : Cs * (t + s) * ang v ^ (m + 1) + 8 * g₁ * (36 * (t + s) * (2 ^ m * K)) * ang v ^ (m + 1) +
        8 * g₁ * (48 * Cf) * (t + s) * ang v ^ (m + 1) =
        (Cs + 8 * g₁ * (36 * K') + 8 * g₁ * (48 * Cf)) * (t + s) * ang v ^ (m + 1) := by rw [hK']; ring
    rw [h2, hC₁]
    have h8 : 0 ≤ 36 * K * gMom (4 + m) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hst.le) hw.le
  -- the moments
  all_goals
    have hmom : ∀ P, Q2 P → avg (fun v => φ v * P v) = 0 →
        |avg (fun v => (quo φ t v b - quo φ s v b) * P v)| ≤ C₁ * (t + s) := by
      intro P hP h0
      -- one translation
      have one : ∀ r : ℝ, 0 < r → r ≤ 1 →
          Integrable (fun x => φ x * (stdGas (x + r • -b) * P (x + r • -b) - stdGas x * P x)) ∧
          Gr m (2 ^ m * K) (fun v => φ (v + r • b)) ∧
          avg (fun v => φ (v + r • b) * P v) = ∫ x, φ x * (stdGas (x + r • -b) * P (x + r • -b) - stdGas x * P x) := by
        intro r hr hr1
        have hr' := small r hr hr1
        have hrn : |(1 : ℝ) - 1| + ‖r • -b‖ ≤ r / 20 := by rwa [smul_neg, norm_neg]
        have h2 : ∀ x, |stdGas (x + r • -b) * P (x + r • -b) - stdGas x * P x| ≤ 48 * (r / 20) * (ang x ^ (4 : ℝ) * gau x) := by
          intro x
          refine diff1 hP (by linarith : r / 20 ≤ 1 / 10) ?_
          have := map_sub 1 (r • -b) x hrn
          rwa [one_smul, add_sub_cancel_left] at this
        have hE : Measurable fun x => stdGas (x + r • -b) * P (x + r • -b) - stdGas x * P x := by
          have h5 := measurable_shift hP.1 1 (r • -b)
          simp only [one_smul] at h5
          exact h5.sub (hsm.mul hP.1)
        have hi := (int_bd hm0 hφ hE (by positivity) h2).1
        have h3 := moment_map hm0 hφ hP h0 one_pos (r • b) (by
          simpa only [inv_one, one_smul, smul_neg] using hi)
        have h4 := gr_map hm0 hφ (by linarith : r / 20 ≤ 1) hr'
        simp only [inv_one, one_smul, one_pow, one_mul, smul_neg] at h3 h4 hi ⊢
        exact ⟨hi, h4, h3⟩
      obtain ⟨it, gt, et⟩ := one t ht ht1
      obtain ⟨is, gs, es⟩ := one s hs0 hs1
      have hE : Measurable fun x => (stdGas (x + t • -b) * P (x + t • -b) - stdGas x * P x) / t -
          (stdGas (x + s • -b) * P (x + s • -b) - stdGas x * P x) / s := by
        have h1 (r : ℝ) : Measurable fun x => stdGas (x + r • -b) * P (x + r • -b) := by
          have := measurable_shift hP.1 1 (r • -b)
          simpa only [one_smul] using this
        have h2 := hsm.mul hP.1
        exact (((h1 t).sub h2).div_const t).sub (((h1 s).sub h2).div_const s)
      have hb2 : ∀ x, |(stdGas (x + t • -b) * P (x + t • -b) - stdGas x * P x) / t -
          (stdGas (x + s • -b) * P (x + s • -b) - stdGas x * P x) / s| ≤ 36 * (t + s) * (ang x ^ (4 : ℝ) * gau x) :=
        fun x => diff2 hP (by rw [norm_neg]; linarith) ht ht1 hs0 hs1
      have h3 := (int_bd hm0 hφ hE (by positivity) hb2).2
      have h4 : avg (fun v => (quo φ t v b - quo φ s v b) * P v) =
          ∫ x, φ x * ((stdGas (x + t • -b) * P (x + t • -b) - stdGas x * P x) / t -
            (stdGas (x + s • -b) * P (x + s • -b) - stdGas x * P x) / s) := by
        have hPg := gr_q2 hP
        have e1 : avg (fun v => (quo φ t v b - quo φ s v b) * P v) =
            avg (fun v => t⁻¹ * (φ (v + t • b) * P v - φ v * P v) - s⁻¹ * (φ (v + s • b) * P v - φ v * P v)) :=
          avg_congr fun v => by unfold quo; ring
        have dt := (gt.mul hPg).sub (hφ.mul hPg)
        have ds := (gs.mul hPg).sub (hφ.mul hPg)
        rw [e1, avg_sub (dt.smul t⁻¹) (ds.smul s⁻¹) (by linarith) (by linarith), avg_smul, avg_smul,
          avg_sub (gt.mul hPg) (hφ.mul hPg) (by linarith) (by linarith),
          avg_sub (gs.mul hPg) (hφ.mul hPg) (by linarith) (by linarith), h0, sub_zero, sub_zero, et, es, ← integral_const_mul,
          ← integral_const_mul, ← integral_sub (it.const_mul _) (is.const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [h4]
      refine h3.trans ?_
      have h8 : 0 ≤ Cs + 8 * g₁ * (36 * K') + 8 * g₁ * (48 * Cf) + 1 := by positivity
      calc _ = 36 * K * gMom (4 + m) * (t + s) := by ring
        _ ≤ C₁ * (t + s) := mul_le_mul_of_nonneg_right (by rw [hC₁]; linarith) hst.le
  · exact (three ho hmom).1
  · exact (three ho hmom).2.1
  · exact (three ho hmom).2.2

/-! ### The solution -/

/-- **Lemma 3.2** for one source term. -/
lemma solution (H : CitedInputs) {m : ℝ} (hm : 2 < m) {Cs : ℝ} {ψ : Vec3 → ℝ} (hs : Src (m + 1) Cs ψ) (hψ : OrthInv stdGas ψ) :
    ∃ χ : Vec3 → ℝ, IsLinSolution m ψ χ := by
  obtain ⟨K, χ, hχ, ho, he⟩ := exists_sol H hm hs.gr hψ
  obtain ⟨C₁, hC₁, h₁⟩ := first_order H hm hχ ho he hs
  obtain ⟨C₂, hC₂, h₂⟩ := second_order H hm hχ ho he hs
  have hK := hχ.nonneg
  -- translations
  have hl : ∀ b : Vec3, ‖b‖ ≤ 1 / 20 → ∀ v, |χ (v + b) - χ v| ≤ C₁ * ‖b‖ * ang v ^ m := by
    intro b hb v
    rcases (norm_nonneg b).eq_or_lt with h0 | h0
    · have : b = 0 := norm_eq_zero.mp h0.symm
      simp [this]
    · have := (h₁ 1 ‖b‖ b h0 hb (by simp)).bd v
      rwa [one_smul] at this
  have hsm : ContDiff ℝ 1 χ := by
    refine contDiff_of_quo (m := m) (C := C₁ + C₂) (by positivity) (fun b hb v => (hl b hb v).trans ?_)
      (fun b hb t s ht ht1 hs hs1 v => ((h₂ b t s hb ht ht1 hs hs1).bd v).trans ?_)
    · have := wpos m v
      gcongr
      linarith
    · have := wpos m v
      gcongr
      linarith
  have hd := hsm.differentiable (by norm_num)
  refine ⟨χ, hsm, he, ho, max K C₁, fun v => ?_⟩
  have hw := wpos m v
  refine ⟨(hχ.bd v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le), ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K C₁) hw.le)
    refine (hd v).hasFDerivAt.le_of_lip' (by positivity) ?_
    filter_upwards [Metric.closedBall_mem_nhds v (show (0 : ℝ) < 1 / 20 by norm_num)] with x hx
    have := hl (x - v) (by simpa [dist_eq_norm] using hx) v
    rw [add_sub_cancel] at this
    rw [Real.norm_eq_abs]
    exact this.trans (le_of_eq (by ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K C₁) hw.le)
    have hline : HasDerivAt (fun lam : ℝ => χ (lam • v)) (fderiv ℝ χ v v) 1 := by
      have h1 : HasDerivAt (fun lam : ℝ => lam • v) v 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
      have h2 : HasFDerivAt χ (fderiv ℝ χ v) ((1 : ℝ) • v) := by rw [one_smul]; exact (hd v).hasFDerivAt
      exact h2.comp_hasDerivAt 1 h1
    rw [← Real.norm_eq_abs]
    refine hline.le_of_lip' (by positivity) ?_
    filter_upwards [Metric.closedBall_mem_nhds (1 : ℝ) (show (0 : ℝ) < 1 / 20 by norm_num)] with lam hlam
    rw [Metric.mem_closedBall, Real.dist_eq] at hlam
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_smul]
    rcases (abs_nonneg (lam - 1)).eq_or_lt with h0 | h0
    · have : lam = 1 := by linarith [abs_eq_zero.mp h0.symm]
      simp [this]
    · have := (h₁ lam |lam - 1| 0 h0 hlam (by simp)).bd v
      rw [add_zero] at this
      exact this.trans (le_of_eq (by ring))

end GasFollowsEuler.LinInv

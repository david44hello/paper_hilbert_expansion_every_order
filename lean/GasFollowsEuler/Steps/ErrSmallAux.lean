-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrMoments

public import GasFollowsEuler.Steps.CorrBounds

@[expose] public section

/-!
# Auxiliary lemmas on the correction and on quadratic forms

Used for the small terms, the linear errors and the errors at small density.
-/

namespace GasFollowsEuler.ErrAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The correction as a function of the velocity -/

lemma measurable_cutAt (Rc : ℝ) {χ : Vec3 → ℝ} (hχ : Continuous χ) : Continuous (cutAt Rc χ) := by
  unfold cutAt
  exact (Real.smoothTransition.continuous.comp (by fun_prop)).mul hχ

lemma continuous_corrector {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄) (Rc a b θ u : ℝ) :
    Continuous (corrector χ₁ χ₄ Rc a b θ u) := by
  have c1 := measurable_cutAt Rc h₁
  have c4 := measurable_cutAt Rc h₄
  unfold corrector
  exact ((continuous_const.mul (c1.comp (by fun_prop))).neg).sub (continuous_const.mul (c4.comp (by fun_prop)))

lemma continuous_corr {m : ℝ} {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m zeta₁ χ₁) (h₄ : IsLinSolution m zeta₄ χ₄)
    (F : Ref) (β t₀ t y : ℝ) : Continuous (corr F χ₁ χ₄ β t₀ t y) :=
  continuous_corrector h₁.smooth.continuous h₄.smooth.continuous _ _ _ _ _

/-! ### The change of variables to the standard Maxwellian -/

lemma gas_eq_std {ρ u θ : ℝ} (hθ : 0 < θ) (v : Vec3) :
    maxwellian ρ (u • e1) θ v = ρ * (√θ ^ 3)⁻¹ * stdGas ((√θ)⁻¹ • (v - u • e1)) := by
  unfold stdGas maxwellian
  have hs : 0 < √θ := Real.sqrt_pos.mpr hθ
  have h1 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) = (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) * (√θ ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by positivity) hθ.le, mul_one]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, ← Real.rpow_neg hθ.le]
    norm_num
  have h2 : -‖(√θ)⁻¹ • (v - u • e1) - 0‖ ^ 2 / (2 * 1) = -‖v - u • e1‖ ^ 2 / (2 * θ) := by
    rw [sub_zero, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hθ.le]
    field_simp
  rw [h1, h2]; ring

lemma integral_gas_comp {ρ u θ : ℝ} (hθ : 0 < θ) (f : Vec3 → ℝ) :
    (∫ v, maxwellian ρ (u • e1) θ v * f ((√θ)⁻¹ • (v - u • e1))) = ρ * ∫ z, stdGas z * f z := by
  have hs : 0 < √θ := Real.sqrt_pos.mpr hθ
  have h1 : ∀ v : Vec3, maxwellian ρ (u • e1) θ v * f ((√θ)⁻¹ • (v - u • e1)) =
      (fun w : Vec3 => (ρ * (√θ ^ 3)⁻¹) * (stdGas ((√θ)⁻¹ • w) * f ((√θ)⁻¹ • w))) (v - u • e1) := fun v => by
    rw [gas_eq_std hθ]; ring
  simp_rw [h1]
  rw [integral_sub_right_eq_self (fun w : Vec3 => (ρ * (√θ ^ 3)⁻¹) * (stdGas ((√θ)⁻¹ • w) * f ((√θ)⁻¹ • w))) (u • e1),
    integral_const_mul]
  have h2 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Vec3) (fun z => stdGas z * f z) hs.le
  rw [h2, finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

lemma stdGas_gasBd : ∃ K ≥ (1 : ℝ), GasBd K stdGas := by
  have hc : (⟨1, 1, 1, 1, 2, fun _ => 0⟩ : RefConst).Good :=
    ⟨by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, fun _ => le_rfl⟩
  obtain ⟨K, hK, h⟩ := gas_two_sided hc
  refine ⟨K, hK, ?_⟩
  have := h 1 0 1 le_rfl le_rfl (by simp) le_rfl le_rfl
  simpa [stdGas] using this

lemma abs_cutAt_sub_le {Rc α : ℝ} (hR : 1 ≤ Rc) (hα : 0 ≤ α) (χ : Vec3 → ℝ) (z : Vec3) :
    |cutAt Rc χ z - χ z| ≤ Rc ^ (-α) * (ang z ^ α * |χ z|) := by
  have hR0 : 0 < Rc := by linarith
  unfold cutAt
  by_cases hz : ‖z‖ ≤ Rc
  · rw [Real.smoothTransition.one_of_one_le (by have := (div_le_one hR0).mpr hz; linarith), one_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (ang_rpow_pos z _).le (abs_nonneg _))
  · push Not at hz
    have h0 := Real.smoothTransition.nonneg (2 - ‖z‖ / Rc)
    have h1 := Real.smoothTransition.le_one (2 - ‖z‖ / Rc)
    have h2 : Rc ^ α ≤ ang z ^ α := Real.rpow_le_rpow hR0.le (hz.le.trans (norm_le_ang z)) hα
    have h3 : 1 ≤ Rc ^ (-α) * ang z ^ α := by
      rw [Real.rpow_neg hR0.le, inv_mul_eq_div, one_le_div (by positivity)]; exact h2
    have h4 : |Real.smoothTransition (2 - ‖z‖ / Rc) * χ z - χ z| ≤ |χ z| := by
      rw [show Real.smoothTransition (2 - ‖z‖ / Rc) * χ z - χ z = (Real.smoothTransition (2 - ‖z‖ / Rc) - 1) * χ z by ring, abs_mul]
      have : |Real.smoothTransition (2 - ‖z‖ / Rc) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * |χ z| := by gcongr
        _ = _ := one_mul _
    calc _ ≤ 1 * |χ z| := by rw [one_mul]; exact h4
      _ ≤ (Rc ^ (-α) * ang z ^ α) * |χ z| := by gcongr
      _ = _ := by ring

/-- Without the cut-off the integral is zero, so with it the integral is small. -/
lemma std_cutAt_small {m : ℝ} {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C ≥ (1 : ℝ), ∀ Rc ≥ (1 : ℝ), Integrable (fun z => stdGas z * cutAt Rc χ z) ∧
      |∫ z, stdGas z * cutAt Rc χ z| ≤ C * Rc ^ (-α) := by
  obtain ⟨C0, hC0⟩ := h.bound
  obtain ⟨K, hK, hKM⟩ := stdGas_gasBd
  obtain ⟨C1, hC1, h1⟩ := gas_moment (α + m) hK
  obtain ⟨C2, hC2, h2⟩ := gas_moment m hK
  obtain ⟨i1, b1⟩ := h1 _ hKM
  obtain ⟨i2, b2⟩ := h2 _ hKM
  have hC0' : 0 ≤ C0 := by
    have h5 := (abs_nonneg _).trans (hC0 0).1
    exact nonneg_of_mul_nonneg_left h5 (ang_rpow_pos 0 m)
  have hχc := h.smooth.continuous
  have iχ : Integrable (fun z => stdGas z * χ z) := by
    refine (i2.const_mul C0).mono' (hKM.meas.mul hχc.measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hKM.pos z).le, Real.norm_eq_abs]
    calc stdGas z * |χ z| ≤ stdGas z * (C0 * ang z ^ m) := mul_le_mul_of_nonneg_left (hC0 z).1 (hKM.pos z).le
      _ = _ := by ring
  refine ⟨1 + C0 * C1, by nlinarith [mul_nonneg hC0' (by linarith : 0 ≤ C1)], fun Rc hR => ?_⟩
  have hRa : 0 ≤ Rc ^ (-α) := Real.rpow_nonneg (by linarith) _
  have hb : ∀ z, ‖stdGas z * (cutAt Rc χ z - χ z)‖ ≤ Rc ^ (-α) * C0 * (ang z ^ (α + m) * stdGas z) := fun z => by
    rw [norm_mul, Real.norm_of_nonneg (hKM.pos z).le, Real.norm_eq_abs, Real.rpow_add (ang_pos z)]
    have h5 := (abs_cutAt_sub_le hR hα χ z).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC0 z).1 (ang_rpow_pos z α).le) hRa)
    calc _ ≤ stdGas z * (Rc ^ (-α) * (ang z ^ α * (C0 * ang z ^ m))) := mul_le_mul_of_nonneg_left h5 (hKM.pos z).le
      _ = _ := by ring
  have i3 : Integrable (fun z => stdGas z * (cutAt Rc χ z - χ z)) :=
    (i1.const_mul (Rc ^ (-α) * C0)).mono' (hKM.meas.mul ((measurable_cutAt Rc hχc).sub hχc).measurable).aestronglyMeasurable
      (Eventually.of_forall hb)
  have heq : ∀ z, stdGas z * cutAt Rc χ z = stdGas z * (cutAt Rc χ z - χ z) + stdGas z * χ z := fun z => by ring
  constructor
  · simp_rw [heq]; exact i3.add iχ
  · simp_rw [heq]
    rw [integral_add i3 iχ, h.orth.1, add_zero, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i1.const_mul (Rc ^ (-α) * C0)) (Eventually.of_forall hb)).trans ?_
    rw [integral_const_mul]
    calc Rc ^ (-α) * C0 * ∫ z, ang z ^ (α + m) * stdGas z ≤ Rc ^ (-α) * C0 * C1 := by gcongr
      _ ≤ _ := by nlinarith

/-- `|∫ M̄ φ dv| ≤ C A R^{-α}`. -/
lemma gas_corr_small {c : RefConst} (hc : c.Good) {m : ℝ} {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m zeta₁ χ₁)
    (h₄ : IsLinSolution m zeta₄ χ₄) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C ≥ (1 : ℝ), ∀ (β t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), IsRef c t₀ T F A r → t ∈ Icc t₀ T →
      1 ≤ cutRadius β t₀ t → |∫ v, F.gas t y v * corr F χ₁ χ₄ β t₀ t y v| ≤ C * A t y * cutRadius β t₀ t ^ (-α) := by
  obtain ⟨C1, hC1, H1⟩ := std_cutAt_small h₁ hα
  obtain ⟨C4, hC4, H4⟩ := std_cutAt_small h₄ hα
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hC := hc.one_le_C
  refine ⟨c.m⁻¹ * (c.B * C1 + C4) * c.C + 1, by have : 0 ≤ c.m⁻¹ * (c.B * C1 + C4) * c.C := by positivity
                                                linarith, fun β t₀ T t y F A r hF ht hR => ?_⟩
  obtain ⟨i1, b1⟩ := H1 _ hR
  obtain ⟨i4, b4⟩ := H4 _ hR
  set Rc := cutRadius β t₀ t with hRc
  have hθ := hF.box_θ t ht y
  have hτ := hF.box_τ t ht y
  have hθ0 : 0 < F.θ t y := by linarith
  have hτ0 : 0 < F.τ t y := by linarith
  have hA := hF.A_nonneg t ht y
  have hs := hF.slopes t ht y
  have hRa : 0 ≤ Rc ^ (-α) := Real.rpow_nonneg (by linarith) _
  have hsθ : √(F.θ t y) ≤ c.B := by
    apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith
  have heq : (∫ v, F.gas t y v * corr F χ₁ χ₄ β t₀ t y v) = (F.τ t y)⁻¹ *
      ∫ z, stdGas z * (-(√(F.θ t y) * F.a t y * cutAt Rc χ₁ z) - F.b t y * cutAt Rc χ₄ z) :=
    integral_gas_comp hθ0 (fun z => -(√(F.θ t y) * F.a t y * cutAt Rc χ₁ z) - F.b t y * cutAt Rc χ₄ z)
  have heq2 : (∫ z, stdGas z * (-(√(F.θ t y) * F.a t y * cutAt Rc χ₁ z) - F.b t y * cutAt Rc χ₄ z)) =
      -(√(F.θ t y) * F.a t y) * (∫ z, stdGas z * cutAt Rc χ₁ z) + -(F.b t y) * ∫ z, stdGas z * cutAt Rc χ₄ z := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i4.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  rw [heq, heq2, abs_mul, abs_of_pos (inv_pos.mpr hτ0)]
  have ha : |F.a t y| ≤ c.C * A t y := by
    have := abs_nonneg (deriv (F.τ t) y); have := abs_nonneg (F.b t y); linarith
  have hb : |F.b t y| ≤ c.C * A t y := by
    have := abs_nonneg (deriv (F.τ t) y); have := abs_nonneg (F.a t y); linarith
  have hτi : (F.τ t y)⁻¹ ≤ c.m⁻¹ := inv_anti₀ hm hτ.1
  have h5 : |-(√(F.θ t y) * F.a t y) * (∫ z, stdGas z * cutAt Rc χ₁ z) + -(F.b t y) * ∫ z, stdGas z * cutAt Rc χ₄ z| ≤
      (c.B * (c.C * A t y)) * (C1 * Rc ^ (-α)) + (c.C * A t y) * (C4 * Rc ^ (-α)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
  calc _ ≤ c.m⁻¹ * ((c.B * (c.C * A t y)) * (C1 * Rc ^ (-α)) + (c.C * A t y) * (C4 * Rc ^ (-α))) := by gcongr
    _ = (c.m⁻¹ * (c.B * C1 + C4) * c.C) * A t y * Rc ^ (-α) := by ring
    _ ≤ _ := by gcongr; linarith

/-! ### Differences over a collision -/

lemma ang_vPost_le (v w : Vec3) (σ : Sphere2) : ang (vPost v w σ.1) ≤ ang v + ang w := by
  have h := norm_sq_vPost_add_wPost v w σ
  have hv := ang_pos v; have hw := ang_pos w
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := ang_sq v; have h2 := ang_sq w; have h3 := ang_sq (vPost v w σ.1)
  nlinarith [sq_nonneg ‖wPost v w σ.1‖]

lemma ang_wPost_le (v w : Vec3) (σ : Sphere2) : ang (wPost v w σ.1) ≤ ang v + ang w := by
  have h := norm_sq_vPost_add_wPost v w σ
  have hv := ang_pos v; have hw := ang_pos w
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := ang_sq v; have h2 := ang_sq w; have h3 := ang_sq (wPost v w σ.1)
  nlinarith [sq_nonneg ‖vPost v w σ.1‖]

/-- The weight at a velocity `x` with `⟨x⟩ ≤ ⟨v⟩ + ⟨w⟩`. -/
lemma min_rpow_le {Rc k : ℝ} (hR : 1 ≤ Rc) (hk0 : 0 ≤ k) (hk : k ≤ 6) {x v w : Vec3} (hx : ang x ≤ ang v + ang w) :
    min (ang x) Rc ^ k ≤ 64 * (min (ang v) Rc ^ k + min (ang w) Rc ^ k) := by
  have hv := one_le_min_ang hR v
  have hw := one_le_min_ang hR w
  have hx1 := one_le_min_ang hR x
  have hpv : 0 ≤ min (ang v) Rc ^ k := Real.rpow_nonneg (by linarith) _
  have hpw : 0 ≤ min (ang w) Rc ^ k := Real.rpow_nonneg (by linarith) _
  have h2k : (2 : ℝ) ^ k ≤ 64 := by
    calc (2 : ℝ) ^ k ≤ 2 ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = 64 := by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have key : ∀ a b : Vec3, ang b ≤ ang a → ang x ≤ ang a + ang b →
      min (ang x) Rc ^ k ≤ 64 * min (ang a) Rc ^ k := fun a b hab hxab => by
    have ha := one_le_min_ang hR a
    have h1 : min (ang x) Rc ≤ 2 * min (ang a) Rc := by
      rcases le_total (ang a) Rc with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    calc _ ≤ (2 * min (ang a) Rc) ^ k := Real.rpow_le_rpow (by linarith) h1 hk0
      _ = 2 ^ k * min (ang a) Rc ^ k := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right h2k (Real.rpow_nonneg (by linarith) _)
  rcases le_total (ang w) (ang v) with h | h
  · have := key v w h hx; linarith
  · have := key w v h (by linarith); linarith

lemma collDiff_abs_le {φ : Vec3 → ℝ} {L Rc m : ℝ} (hL : 0 ≤ L) (hR : 1 ≤ Rc) (hm0 : 0 ≤ m) (hm : m ≤ 6)
    (hφ : ∀ v, |φ v| ≤ L * min (ang v) Rc ^ m) (v w : Vec3) (σ : Sphere2) :
    |collDiff φ v w σ.1| ≤ 129 * L * (min (ang v) Rc ^ m + min (ang w) Rc ^ m) := by
  have h1 := min_rpow_le hR hm0 hm (ang_vPost_le v w σ)
  have h2 := min_rpow_le hR hm0 hm (ang_wPost_le v w σ)
  have a1 := (hφ (vPost v w σ.1)).trans (mul_le_mul_of_nonneg_left h1 hL)
  have a2 := (hφ (wPost v w σ.1)).trans (mul_le_mul_of_nonneg_left h2 hL)
  have a3 := hφ v
  have a4 := hφ w
  unfold collDiff
  rw [abs_le] at *
  constructor <;> linarith

lemma collDiff_sq_le {φ : Vec3 → ℝ} {L Rc m : ℝ} (hL : 0 ≤ L) (hR : 1 ≤ Rc) (hm0 : 0 ≤ m) (hm : m ≤ 6)
    (hφ : ∀ v, |φ v| ≤ L * min (ang v) Rc ^ m) (v w : Vec3) (σ : Sphere2) :
    collDiff φ v w σ.1 ^ 2 ≤ 33282 * L ^ 2 * (min (ang v) Rc ^ (2 * m) + min (ang w) Rc ^ (2 * m)) := by
  have h := collDiff_abs_le hL hR hm0 hm hφ v w σ
  have hv := one_le_min_ang hR v
  have hw := one_le_min_ang hR w
  have e1 : ∀ x : ℝ, 1 ≤ x → x ^ (2 * m) = (x ^ m) ^ 2 := fun x hx => by
    rw [mul_comm, Real.rpow_mul (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1 _ hv, e1 _ hw, ← sq_abs]
  set a := min (ang v) Rc ^ m
  set b := min (ang w) Rc ^ m
  calc |collDiff φ v w σ.1| ^ 2 ≤ (129 * L * (a + b)) ^ 2 := by gcongr
    _ = 16641 * L ^ 2 * (a + b) ^ 2 := by ring
    _ ≤ 16641 * L ^ 2 * (2 * (a ^ 2 + b ^ 2)) := by gcongr; nlinarith [sq_nonneg (a - b)]
    _ = _ := by ring

/-! ### Integrals over the pairs of velocities -/

/-- The bound for a bilinear form with the weight `Ψ ≤ S (μ(v) + μ(w))`. -/
lemma bilin_bound {a b μ : Vec3 → ℝ} {Ψ : (Vec3 × Vec3) × Sphere2 → ℝ} {S : ℝ} (hS : 0 ≤ S) (ha : Measurable a) (hb : Measurable b)
    (hΨ : Measurable Ψ) (hμ : ∀ v, 0 ≤ μ v) (hΨb : ∀ q, |Ψ q| ≤ S * (μ q.1.1 + μ q.1.2))
    (ia : Integrable fun v => ang v * |a v|) (iaμ : Integrable fun v => ang v * μ v * |a v|)
    (ib : Integrable fun v => ang v * |b v|) (ibμ : Integrable fun v => ang v * μ v * |b v|) :
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * Ψ q) collMeasure ∧
      |∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * Ψ q ∂collMeasure| ≤
        2 * S * ((∫ v, ang v * μ v * |a v|) * (∫ v, ang v * |b v|) + (∫ v, ang v * |a v|) * ∫ v, ang v * μ v * |b v|) := by
  have j1 : Integrable (fun z : Vec3 × Vec3 => (ang z.1 * μ z.1 * |a z.1|) * (ang z.2 * |b z.2|))
      ((volume : Measure Vec3).prod volume) := iaμ.mul_prod ib
  have j2 : Integrable (fun z : Vec3 × Vec3 => (ang z.1 * |a z.1|) * (ang z.2 * μ z.2 * |b z.2|))
      ((volume : Measure Vec3).prod volume) := ia.mul_prod ibμ
  have j3 := ((j1.add j2).const_mul (2 * S)).comp_fst sphereProb
  have hpt : ∀ q : (Vec3 × Vec3) × Sphere2, ‖‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * Ψ q‖ ≤
      2 * S * ((ang q.1.1 * μ q.1.1 * |a q.1.1|) * (ang q.1.2 * |b q.1.2|) +
        (ang q.1.1 * |a q.1.1|) * (ang q.1.2 * μ q.1.2 * |b q.1.2|)) := fun q => by
    rw [norm_mul, norm_mul, norm_mul, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := norm_sub_le_two_ang_mul q.1.1 q.1.2
    have h2 := hΨb q
    have h3 := hμ q.1.1
    have h4 := hμ q.1.2
    have h5 := (ang_pos q.1.1).le
    have h6 := (ang_pos q.1.2).le
    calc _ ≤ (2 * ang q.1.1 * ang q.1.2) * (|a q.1.1| * |b q.1.2|) * (S * (μ q.1.1 + μ q.1.2)) := by gcongr
      _ = _ := by ring
  have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (a q.1.1 * b q.1.2) * Ψ q) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      ((ha.comp (measurable_fst.comp measurable_fst)).mul (hb.comp (measurable_snd.comp measurable_fst)))).mul hΨ
  refine ⟨j3.mono' hm.aestronglyMeasurable (Eventually.of_forall hpt), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le j3 (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  have h7 := integral_fun_fst (μ := (volume : Measure Vec3).prod volume) (ν := sphereProb)
    (fun z : Vec3 × Vec3 => 2 * S * ((ang z.1 * μ z.1 * |a z.1|) * (ang z.2 * |b z.2|) +
        (ang z.1 * |a z.1|) * (ang z.2 * μ z.2 * |b z.2|)))
  simp only [probReal_univ, one_smul] at h7
  refine h7.trans ?_
  rw [integral_const_mul, integral_add j1 j2]
  rw [integral_prod_mul (fun v => ang v * μ v * |a v|) (fun v => ang v * |b v|),
    integral_prod_mul (fun v => ang v * |a v|) (fun v => ang v * μ v * |b v|)]

lemma measurable_collDiff {φ : Vec3 → ℝ} (hφ : Measurable φ) :
    Measurable fun q : (Vec3 × Vec3) × Sphere2 => collDiff φ q.1.1 q.1.2 q.2.1 := by
  unfold collDiff
  have h1 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => φ (vPost q.1.1 q.1.2 q.2.1) :=
    hφ.comp (by unfold vPost; fun_prop)
  have h2 : Measurable fun q : (Vec3 × Vec3) × Sphere2 => φ (wPost q.1.1 q.1.2 q.2.1) :=
    hφ.comp (by unfold wPost; fun_prop)
  exact ((h1.add h2).sub (hφ.comp (measurable_fst.comp measurable_fst))).sub (hφ.comp (measurable_snd.comp measurable_fst))

end GasFollowsEuler.ErrAux

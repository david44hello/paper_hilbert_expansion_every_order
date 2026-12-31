-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CorrBoundsAux

public import BoltzmannRelaxation.Proofs.PartA_H_K

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Witness

@[expose] public section

/-!
# The linearized operator on functions of polynomial growth

Gaussian integrals, bounds and linearity of `linL`, its behaviour under scaling, and its weak form.
-/

namespace GasFollowsEuler.CorrAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Gaussian integrals -/

lemma stdGas_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

lemma continuous_ang : Continuous ang := by
  unfold ang angR
  fun_prop

lemma continuous_ang_rpow (k : ℝ) : Continuous (fun v : Vec3 => ang v ^ k) :=
  continuous_ang.rpow_const fun v => Or.inl (ang_pos v).ne'

lemma continuous_maxwellian (m0 temp : ℝ) (u : Vec3) : Continuous (maxwellian m0 u temp) := by
  unfold maxwellian
  fun_prop

lemma continuous_stdGas : Continuous stdGas := continuous_maxwellian 1 1 0

lemma maxwellian_moment (k : ℝ) (hk : 0 ≤ k) {m0 temp : ℝ} (hm0 : 0 < m0) (ht : 0 < temp) (u : Vec3) :
    Integrable (fun v => ang v ^ k * maxwellian m0 u temp v) := by
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound (k + 4) m0 temp u (by linarith) hm0 ht
  refine ((integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 4)).const_mul K).mono'
    ((continuous_ang_rpow k).mul (continuous_maxwellian _ _ _)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have hp := ang_pos v
  have hM := maxwellian_pos hm0 ht u v
  have h4 : 0 < ang v ^ (4 : ℝ) := Real.rpow_pos_of_pos hp _
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ h4]
  calc _ = ang v ^ (k + 4) * maxwellian m0 u temp v := by rw [Real.rpow_add hp]; ring
    _ ≤ K := hb v

lemma exp_mul_stdGas (v : Vec3) :
    Real.exp (‖v‖ ^ 2 / 4) * stdGas v = (2 * Real.pi) ^ (-(3 : ℝ) / 2) / (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2) *
      maxwellian 1 0 2 v := by
  have h2 : (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2) ≠ 0 := by positivity
  unfold stdGas maxwellian
  simp only [sub_zero, one_mul, mul_one]
  have e : Real.exp (-‖v‖ ^ 2 / (2 * 2)) = Real.exp (‖v‖ ^ 2 / 4) * Real.exp (-‖v‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  field_simp

lemma gauss_moment {k : ℝ} (hk : 0 ≤ k) : Integrable (fun v => ang v ^ k * (Real.exp (‖v‖ ^ 2 / 4) * stdGas v)) := by
  refine ((maxwellian_moment k hk one_pos two_pos 0).const_mul
    ((2 * Real.pi) ^ (-(3 : ℝ) / 2) / (2 * Real.pi * 2) ^ (-(3 : ℝ) / 2))).congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [exp_mul_stdGas]
  ring

/-- `∫ ⟨v⟩^k e^{|v|²/4} M dv`. -/
noncomputable def gMom (k : ℝ) : ℝ := ∫ v, ang v ^ k * (Real.exp (‖v‖ ^ 2 / 4) * stdGas v)

lemma gMom_nonneg (k : ℝ) : 0 ≤ gMom k := by
  refine integral_nonneg fun v => ?_
  have := ang_pos v
  have := stdGas_pos v
  positivity

lemma one_le_exp_sq (v : Vec3) : 1 ≤ Real.exp (‖v‖ ^ 2 / 4) := Real.one_le_exp (by positivity)

lemma gauss_int {k K : ℝ} (hk : 0 ≤ k) {f : Vec3 → ℝ} (hf : Measurable f) (hb : ∀ v, |f v| ≤ K * ang v ^ k) :
    Integrable (fun v => stdGas v * f v) := by
  refine ((gauss_moment hk).const_mul K).mono' (continuous_stdGas.measurable.mul hf).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have h1 := stdGas_pos v
  have h2 := one_le_exp_sq v
  have h3 := hb v
  have h4 := (abs_nonneg _).trans h3
  rw [norm_mul, Real.norm_of_nonneg h1.le, Real.norm_eq_abs]
  calc _ ≤ stdGas v * (K * ang v ^ k) := by gcongr
    _ = 1 * (stdGas v * (K * ang v ^ k)) := by ring
    _ ≤ Real.exp (‖v‖ ^ 2 / 4) * (stdGas v * (K * ang v ^ k)) := by gcongr
    _ = _ := by ring

lemma exp_tail {ρ : ℝ} (hρ : 0 ≤ ρ) {v : Vec3} (h : ρ / 2 ≤ ‖v‖) :
    1 ≤ Real.exp (‖v‖ ^ 2 / 4) * Real.exp (-(ρ ^ 2 / 16)) := by
  rw [← Real.exp_add]
  refine Real.one_le_exp ?_
  nlinarith

/-! ### Collisions -/

lemma continuous_vPost : Continuous (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
  unfold vPost
  fun_prop

lemma continuous_wPost : Continuous (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by
  unfold wPost
  fun_prop

lemma ang_vPost_le (v w : Vec3) (σ : Sphere2) : ang (vPost v w σ.1) ≤ ang v * ang w := by
  have hv := ang_pos v
  have hw := ang_pos w
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact ang_vPost_sq_le v w σ

lemma ang_wPost_le (v w : Vec3) (σ : Sphere2) : ang (wPost v w σ.1) ≤ ang v * ang w := by
  have hv := ang_pos v
  have hw := ang_pos w
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ang_sq, ang_sq, ang_sq]
  have h := norm_sq_vPost_add_wPost v w σ
  nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, sq_nonneg ‖vPost v w σ.1‖]

lemma measurable_collDiff {k : Vec3 → ℝ} (hk : Measurable k) :
    Measurable (fun q : (Vec3 × Vec3) × Sphere2 => collDiff k q.1.1 q.1.2 q.2.1) := by
  unfold collDiff
  exact (((hk.comp continuous_vPost.measurable).add (hk.comp continuous_wPost.measurable)).sub
    (hk.comp (measurable_fst.comp measurable_fst))).sub (hk.comp (measurable_snd.comp measurable_fst))

lemma collDiff_bound {k : Vec3 → ℝ} {B : ℝ} {v w : Vec3} {σ : Sphere2} (h1 : |k (vPost v w σ.1)| ≤ B)
    (h2 : |k (wPost v w σ.1)| ≤ B) (h3 : |k v| ≤ B) (h4 : |k w| ≤ B) : |collDiff k v w σ.1| ≤ 4 * B := by
  unfold collDiff
  exact (asub (asub (aadd h1 h2) h3) h4).trans (by linarith)

/-- The difference of a function that grows like `⟨v⟩^m` and vanishes for `|v| < ρ`. -/
lemma collDiff_tail {m K ρ : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {k : Vec3 → ℝ}
    (hb : ∀ v, |k v| ≤ if ρ ≤ ‖v‖ then K * ang v ^ m else 0) (v w : Vec3) (σ : Sphere2) :
    |collDiff k v w σ.1| ≤ 4 * K * (ang v * ang w) ^ m *
      ((if ρ / 2 ≤ ‖v‖ then 1 else 0) + Real.exp (‖w‖ ^ 2 / 4) * Real.exp (-(ρ ^ 2 / 16))) := by
  have hv := one_le_ang v
  have hw := one_le_ang w
  have hvw : 0 < ang v * ang w := by positivity
  have hle : ∀ x : Vec3, ang x ≤ ang v * ang w → |k x| ≤ K * (ang v * ang w) ^ m := by
    intro x hx
    refine (hb x).trans ?_
    split_ifs
    · have := (ang_pos x).le
      gcongr
    · positivity
  have h0 := collDiff_bound (hle _ (ang_vPost_le v w σ)) (hle _ (ang_wPost_le v w σ))
    (hle v (by nlinarith)) (hle w (by nlinarith))
  have he : 0 ≤ Real.exp (‖w‖ ^ 2 / 4) * Real.exp (-(ρ ^ 2 / 16)) := by positivity
  by_cases h1 : ρ / 2 ≤ ‖v‖
  · rw [ite_eq_left h1]
    refine h0.trans ?_
    have : 0 ≤ 4 * K * (ang v * ang w) ^ m := by positivity
    nlinarith
  · rw [ite_eq_right h1, zero_add]
    by_cases h2 : ρ / 2 ≤ ‖w‖ 
    · have := exp_tail hρ h2
      refine h0.trans ?_
      have : 0 ≤ 4 * K * (ang v * ang w) ^ m := by positivity
      nlinarith
    · have hz : ∀ x : Vec3, ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 → |k x| ≤ 0 := by
        intro x hx
        refine (hb x).trans ?_
        have hv0 := norm_nonneg v
        have hw0 := norm_nonneg w
        push Not at h1 h2
        have : ¬ρ ≤ ‖x‖ := by
          intro h
          have : ρ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
          nlinarith
        rw [ite_eq_right this]
      have hc := norm_sq_vPost_add_wPost v w σ
      have h3 := collDiff_bound (hz (vPost v w σ.1) (by nlinarith [sq_nonneg ‖wPost v w σ.1‖]))
        (hz (wPost v w σ.1) (by nlinarith [sq_nonneg ‖vPost v w σ.1‖])) (hz v (by nlinarith [sq_nonneg ‖w‖]))
        (hz w (by nlinarith [sq_nonneg ‖v‖]))
      rw [mul_zero] at h3
      exact h3.trans (by positivity)

lemma norm_sub_le_ang (v w : Vec3) : ‖v - w‖ ≤ 2 * (ang v * ang w) := by
  have := norm_sub_le_two_ang_mul v w
  linarith

/-! ### The operator `linL` -/

/-- The integrand of `linL`. -/
noncomputable def linI (M k : Vec3 → ℝ) (v : Vec3) (p : Vec3 × Sphere2) : ℝ :=
  ‖v - p.1‖ * M p.1 * collDiff k v p.1 p.2.1

lemma measurable_linI {M k : Vec3 → ℝ} (hM : Measurable M) (hk : Measurable k) (v : Vec3) : Measurable (linI M k v) := by
  unfold linI
  have h1 : Measurable (fun p : Vec3 × Sphere2 => ((v, p.1), p.2)) := by fun_prop
  have h2 := (measurable_collDiff hk).comp h1
  exact ((by fun_prop : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖).mul (hM.comp measurable_fst)).mul h2

lemma linI_bound {m K ρ : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {k : Vec3 → ℝ}
    (hb : ∀ v, |k v| ≤ if ρ ≤ ‖v‖ then K * ang v ^ m else 0) (v : Vec3) (p : Vec3 × Sphere2) :
    |linI stdGas k v p| ≤ 8 * K * ang v ^ (m + 1) * ((if ρ / 2 ≤ ‖v‖ then 1 else 0) + Real.exp (-(ρ ^ 2 / 16))) *
      (ang p.1 ^ (m + 1) * (Real.exp (‖p.1‖ ^ 2 / 4) * stdGas p.1)) := by
  have h1 := norm_sub_le_ang v p.1
  have h2 := collDiff_tail hm hK hρ hb v p.1 p.2
  have h3 := stdGas_pos p.1
  have hv := ang_pos v
  have hw := ang_pos p.1
  have h4 := one_le_exp_sq p.1
  set I : ℝ := if ρ / 2 ≤ ‖v‖ then 1 else 0 with hI
  have hI0 : 0 ≤ I := by rw [hI]; split_ifs <;> norm_num
  have h5 : I + Real.exp (‖p.1‖ ^ 2 / 4) * Real.exp (-(ρ ^ 2 / 16)) ≤
      Real.exp (‖p.1‖ ^ 2 / 4) * (I + Real.exp (-(ρ ^ 2 / 16))) := by nlinarith
  unfold linI
  rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_pos h3]
  calc _ ≤ 2 * (ang v * ang p.1) * stdGas p.1 * (4 * K * (ang v * ang p.1) ^ m *
        (Real.exp (‖p.1‖ ^ 2 / 4) * (I + Real.exp (-(ρ ^ 2 / 16))))) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = 8 * K * ((ang v ^ m * ang v) * (ang p.1 ^ m * ang p.1)) * (I + Real.exp (-(ρ ^ 2 / 16))) *
        (Real.exp (‖p.1‖ ^ 2 / 4) * stdGas p.1) := by
        rw [Real.mul_rpow hv.le hw.le]
        ring
    _ = _ := by
        rw [Real.rpow_add_one hv.ne', Real.rpow_add_one hw.ne']
        ring

lemma linI_integrable_tail {m K ρ : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {k : Vec3 → ℝ} (hk : Measurable k)
    (hb : ∀ v, |k v| ≤ if ρ ≤ ‖v‖ then K * ang v ^ m else 0) (v : Vec3) :
    Integrable (linI stdGas k v) (volume.prod sphereProb) := by
  have h1 := ((gauss_moment (k := m + 1) (by linarith)).comp_fst sphereProb).const_mul
    (8 * K * ang v ^ (m + 1) * ((if ρ / 2 ≤ ‖v‖ then 1 else 0) + Real.exp (-(ρ ^ 2 / 16))))
  refine h1.mono' (measurable_linI continuous_stdGas.measurable hk v).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact linI_bound hm hK hρ hb v p

lemma tail_zero {m K : ℝ} {k : Vec3 → ℝ} (hb : ∀ v, |k v| ≤ K * ang v ^ m) :
    ∀ v, |k v| ≤ if (0 : ℝ) ≤ ‖v‖ then K * ang v ^ m else 0 := by
  intro v
  rw [ite_eq_left (norm_nonneg v)]
  exact hb v

lemma growth_const_nonneg {m K : ℝ} {k : Vec3 → ℝ} (hb : ∀ v, |k v| ≤ K * ang v ^ m) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 0)) (Real.rpow_pos_of_pos (ang_pos _) _)

lemma linI_integrable {m K : ℝ} (hm : 0 ≤ m) {k : Vec3 → ℝ} (hk : Measurable k) (hb : ∀ v, |k v| ≤ K * ang v ^ m)
    (v : Vec3) : Integrable (linI stdGas k v) (volume.prod sphereProb) :=
  linI_integrable_tail hm (growth_const_nonneg hb) le_rfl hk (tail_zero hb) v

lemma linL_eq {M k : Vec3 → ℝ} {v : Vec3} (h : Integrable (linI M k v) (volume.prod sphereProb)) :
    linL M k v = -∫ p, linI M k v p ∂(volume.prod sphereProb) := by
  rw [integral_prod _ h]
  rfl

lemma linL_tail {m K ρ : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) {k : Vec3 → ℝ} (hk : Measurable k)
    (hb : ∀ v, |k v| ≤ if ρ ≤ ‖v‖ then K * ang v ^ m else 0) (v : Vec3) :
    |linL stdGas k v| ≤ 8 * gMom (m + 1) * K * ang v ^ (m + 1) *
      ((if ρ / 2 ≤ ‖v‖ then 1 else 0) + Real.exp (-(ρ ^ 2 / 16))) := by
  rw [linL_eq (linI_integrable_tail hm hK hρ hk hb v), abs_neg]
  have h1 := ((gauss_moment (k := m + 1) (by linarith)).comp_fst sphereProb).const_mul
    (8 * K * ang v ^ (m + 1) * ((if ρ / 2 ≤ ‖v‖ then 1 else 0) + Real.exp (-(ρ ^ 2 / 16))))
  have h2 := norm_integral_le_of_norm_le h1 (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact linI_bound hm hK hρ hb v p)
  rw [Real.norm_eq_abs, integral_const_mul, integral_fun_fst (μ := volume) (ν := sphereProb)
    (fun w : Vec3 => ang w ^ (m + 1) * (Real.exp (‖w‖ ^ 2 / 4) * stdGas w))] at h2
  refine h2.trans (le_of_eq ?_)
  rw [probReal_univ, one_smul]
  unfold gMom
  ring

lemma linL_comb {m K₁ K₂ : ℝ} (hm : 0 ≤ m) {k₁ k₂ : Vec3 → ℝ} (h₁ : Measurable k₁) (h₂ : Measurable k₂)
    (hb₁ : ∀ v, |k₁ v| ≤ K₁ * ang v ^ m) (hb₂ : ∀ v, |k₂ v| ≤ K₂ * ang v ^ m) (x y : ℝ) (v : Vec3) :
    linL stdGas (fun v => x * k₁ v + y * k₂ v) v = x * linL stdGas k₁ v + y * linL stdGas k₂ v := by
  have i₁ := linI_integrable hm h₁ hb₁ v
  have i₂ := linI_integrable hm h₂ hb₂ v
  have e : linI stdGas (fun v => x * k₁ v + y * k₂ v) v = fun p => x * linI stdGas k₁ v p + y * linI stdGas k₂ v p := by
    funext p
    unfold linI collDiff
    ring
  have i₃ : Integrable (linI stdGas (fun v => x * k₁ v + y * k₂ v) v) (volume.prod sphereProb) := by
    rw [e]
    exact (i₁.const_mul x).add (i₂.const_mul y)
  rw [linL_eq i₁, linL_eq i₂, linL_eq i₃, e, integral_add (i₁.const_mul x) (i₂.const_mul y), integral_const_mul,
    integral_const_mul]
  ring

lemma measurable_linL {M k : Vec3 → ℝ} (hM : Measurable M) (hk : Measurable k) : Measurable (linL M k) := by
  have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * M q.1.2 * collDiff k q.1.1 q.1.2 q.2.1) :=
    ((by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
      (hM.comp (measurable_snd.comp measurable_fst))).mul (measurable_collDiff hk)
  have h2 := h1.stronglyMeasurable.integral_prod_right' (ν := sphereProb)
  have h3 := h2.integral_prod_right' (ν := (volume : Measure Vec3))
  exact h3.measurable.neg

/-! ### Scaling -/

lemma integral_scaled {θ : ℝ} (_hθ : 0 < θ) (u : ℝ) (f : Vec3 → ℝ) :
    ∫ v, f (scaledV θ u v) = Real.sqrt θ ^ 3 * ∫ v, f v := by
  unfold scaledV
  rw [integral_sub_right_eq_self (fun v : Vec3 => f ((Real.sqrt θ)⁻¹ • v)) (u • e1),
    Measure.integral_comp_inv_smul_of_nonneg _ _ (Real.sqrt_nonneg θ)]
  simp

lemma gas_scaled {θ : ℝ} (hθ : 0 < θ) (ρ₀ u : ℝ) (v : Vec3) :
    maxwellian ρ₀ (u • e1) θ v = ρ₀ * (Real.sqrt θ ^ 3)⁻¹ * stdGas (scaledV θ u v) := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  unfold stdGas maxwellian scaledV
  have e1' : ‖(Real.sqrt θ)⁻¹ • (v - u • e1) - 0‖ ^ 2 = ‖v - u • e1‖ ^ 2 / θ := by
    rw [sub_zero, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs.le, inv_pow, hsq]
    ring
  have e2 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) = (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) * (Real.sqrt θ ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by positivity) hθ.le, mul_one]
    congr 1
    have h3 : Real.sqrt θ ^ 3 = θ ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
      norm_num
    rw [h3, ← Real.rpow_neg hθ.le]
    congr 1
    ring
  have e3 : -‖v - u • e1‖ ^ 2 / (2 * θ) = -(‖v - u • e1‖ ^ 2 / θ) / (2 * 1) := by
    field_simp
  rw [e1', e2, e3]
  ring

lemma integral_gas_scaled {θ : ℝ} (hθ : 0 < θ) (ρ₀ u : ℝ) (f : Vec3 → ℝ) :
    ∫ v, maxwellian ρ₀ (u • e1) θ v * f (scaledV θ u v) = ρ₀ * ∫ v, stdGas v * f v := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have e : ∀ v, maxwellian ρ₀ (u • e1) θ v * f (scaledV θ u v) =
      ρ₀ * (Real.sqrt θ ^ 3)⁻¹ * (fun v => stdGas v * f v) (scaledV θ u v) := by
    intro v
    rw [gas_scaled hθ]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_scaled hθ u (fun v => stdGas v * f v)]
  field_simp

lemma scaledV_sub {θ : ℝ} (hθ : 0 < θ) (u : ℝ) (v w : Vec3) :
    ‖v - w‖ = Real.sqrt θ * ‖scaledV θ u v - scaledV θ u w‖ := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  unfold scaledV
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, sub_sub_sub_cancel_right]
  field_simp

lemma scaledV_vPost {θ : ℝ} (hθ : 0 < θ) (u : ℝ) (v w σ : Vec3) :
    scaledV θ u (vPost v w σ) = vPost (scaledV θ u v) (scaledV θ u w) σ := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have h := scaledV_sub hθ u v w
  have h' : ‖scaledV θ u v - scaledV θ u w‖ = (Real.sqrt θ)⁻¹ * ‖v - w‖ := by rw [h]; field_simp
  unfold vPost
  rw [h']
  unfold scaledV
  module

lemma scaledV_wPost {θ : ℝ} (hθ : 0 < θ) (u : ℝ) (v w σ : Vec3) :
    scaledV θ u (wPost v w σ) = wPost (scaledV θ u v) (scaledV θ u w) σ := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have h := scaledV_sub hθ u v w
  have h' : ‖scaledV θ u v - scaledV θ u w‖ = (Real.sqrt θ)⁻¹ * ‖v - w‖ := by rw [h]; field_simp
  unfold wPost
  rw [h']
  unfold scaledV
  module

/-- `𝓛_{M̄}[k(c̃)] = ρ̄ θ̄^{1/2} (𝓛_M k)(c̃)`. -/
lemma linL_scaled {θ : ℝ} (hθ : 0 < θ) (ρ₀ u : ℝ) (k : Vec3 → ℝ) (v : Vec3) :
    linL (maxwellian ρ₀ (u • e1) θ) (fun v => k (scaledV θ u v)) v =
      ρ₀ * Real.sqrt θ * linL stdGas k (scaledV θ u v) := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  unfold linL
  have e : ∀ w, (∫ σ : Sphere2, ‖v - w‖ * maxwellian ρ₀ (u • e1) θ w *
      collDiff (fun v => k (scaledV θ u v)) v w σ.1 ∂sphereProb) =
      maxwellian ρ₀ (u • e1) θ w * (fun w' : Vec3 => Real.sqrt θ * ∫ σ : Sphere2, ‖scaledV θ u v - w'‖ *
        collDiff k (scaledV θ u v) w' σ.1 ∂sphereProb) (scaledV θ u w) := by
    intro w
    simp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [collDiff]
    rw [scaledV_vPost hθ, scaledV_wPost hθ, scaledV_sub hθ u v w]
    ring
  simp_rw [e]
  rw [integral_gas_scaled hθ ρ₀ u (fun w' : Vec3 => Real.sqrt θ * ∫ σ : Sphere2, ‖scaledV θ u v - w'‖ *
        collDiff k (scaledV θ u v) w' σ.1 ∂sphereProb)]
  have e' : ∀ w, stdGas w * (Real.sqrt θ * ∫ σ : Sphere2, ‖scaledV θ u v - w‖ *
        collDiff k (scaledV θ u v) w σ.1 ∂sphereProb) =
      Real.sqrt θ * ∫ σ : Sphere2, ‖scaledV θ u v - w‖ * stdGas w * collDiff k (scaledV θ u v) w σ.1 ∂sphereProb := by
    intro w
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only
    ring
  simp_rw [e']
  rw [integral_const_mul]
  ring

/-! ### Weak forms -/

lemma coll_lint {F : (Vec3 × Vec3) × Sphere2 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂collMeasure) = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, F ((v, w), σ) ∂sphereProb := by
  have hm : Measurable (fun p : Vec3 × Vec3 => ∫⁻ σ : Sphere2, F (p, σ) ∂sphereProb) := hF.lintegral_prod_right'
  rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_prod _ hm.aemeasurable

/-- The integrand of a collision integral. -/
noncomputable def collI (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  ‖q.1.1 - q.1.2‖ * H q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1)

/-- Measurability of a function of four velocities. -/
def Meas4 (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ) : Prop :=
  Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => H p.1.1 p.1.2 p.2.1 p.2.2)

lemma measurable_collI {H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (hH : Meas4 H) : Measurable (collI H) := by
  have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      ((q.1.1, q.1.2), (vPost q.1.1 q.1.2 q.2.1, wPost q.1.1 q.1.2 q.2.1))) :=
    (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => (q.1.1, q.1.2)).prodMk
      (continuous_vPost.measurable.prodMk continuous_wPost.measurable)
  exact (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul (hH.comp h2)

lemma collI_enorm (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ) (hH : Meas4 H) :
    (∫⁻ q, ‖collI H q‖ₑ ∂collMeasure) = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * ENNReal.ofReal |H v w (vPost v w σ.1) (wPost v w σ.1)| ∂sphereProb := by
  rw [coll_lint (measurable_collI hH).enorm]
  refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
  rw [Real.enorm_eq_ofReal_abs, collI, abs_mul, abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]

lemma coll_exchange {H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (hH : Meas4 H) (hi : Integrable (collI H) collMeasure) :
    Integrable (collI (fun v w v' w' => H v' w' v w)) collMeasure ∧
      ∫ q, collI (fun v w v' w' => H v' w' v w) q ∂collMeasure = ∫ q, collI H q ∂collMeasure := by
  have hH' : Meas4 (fun v w v' w' => H v' w' v w) := hH.comp measurable_swap
  refine ⟨⟨(measurable_collI hH').aestronglyMeasurable, ?_⟩, (collision_exchange_integral H hH hi).symm⟩
  have h := hi.hasFiniteIntegral
  unfold HasFiniteIntegral at h ⊢
  rw [collI_enorm _ hH] at h
  rw [collI_enorm _ hH', ← collision_exchange_lintegral (fun v w v' w' => ENNReal.ofReal |H v w v' w'|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH))]
  exact h

lemma coll_swap {H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (hH : Meas4 H) (hi : Integrable (collI H) collMeasure) :
    Integrable (collI (fun v w v' w' => H w v w' v')) collMeasure ∧
      ∫ q, collI (fun v w v' w' => H w v w' v') q ∂collMeasure = ∫ q, collI H q ∂collMeasure := by
  have hs : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => ((p.1.2, p.1.1), (p.2.2, p.2.1))) := by fun_prop
  have hH' : Meas4 (fun v w v' w' => H w v w' v') := hH.comp hs
  refine ⟨⟨(measurable_collI hH').aestronglyMeasurable, ?_⟩, (collision_swap_vw_integral H hH hi).symm⟩
  have h := hi.hasFiniteIntegral
  unfold HasFiniteIntegral at h ⊢
  rw [collI_enorm _ hH] at h
  rw [collI_enorm _ hH', ← collision_swap_vw_lintegral (fun v w v' w' => ENNReal.ofReal |H v w v' w'|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH))]
  exact h

lemma coll_fubini {H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (hi : Integrable (collI H) collMeasure) {J : Vec3 → ℝ}
    (hJ : ∀ v, J v = ∫ w : Vec3, ∫ σ : Sphere2, collI H ((v, w), σ) ∂sphereProb) :
    Integrable J ∧ ∫ v, J v = ∫ q, collI H q ∂collMeasure := by
  have h1 := hi.integral_prod_left
  have h2 := h1.integral_prod_left
  have e : J = fun v => ∫ w : Vec3, ∫ σ : Sphere2, collI H ((v, w), σ) ∂sphereProb := funext hJ
  refine ⟨by rw [e]; exact h2, ?_⟩
  rw [e, integral_prod _ hi, integral_prod _ h1]

/-- The basic integrable function: two functions with finite first moments times a bounded function. -/
lemma coll_base {g₁ g₂ : Vec3 → ℝ} (h₁ : Measurable g₁) (h₂ : Measurable g₂) (i₁ : Integrable fun v => ang v * |g₁ v|)
    (i₂ : Integrable fun v => ang v * |g₂ v|) {Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℝ} (hΦ : Meas4 Φ) {K : ℝ}
    (hK : ∀ v w v' w', |Φ v w v' w'| ≤ K) :
    Meas4 (fun v w v' w' => g₁ v * g₂ w * Φ v w v' w') ∧
      Integrable (collI (fun v w v' w' => g₁ v * g₂ w * Φ v w v' w')) collMeasure := by
  have hm : Meas4 (fun v w v' w' => g₁ v * g₂ w * Φ v w v' w') :=
    ((h₁.comp (measurable_fst.comp measurable_fst)).mul (h₂.comp (measurable_snd.comp measurable_fst))).mul hΦ
  refine ⟨hm, ?_⟩
  have h := (((i₁.mul_prod i₂).comp_fst sphereProb).const_mul (2 * K))
  refine h.mono' (measurable_collI hm).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0 0 0)
  have a1 := ang_pos q.1.1
  have a2 := ang_pos q.1.2
  rw [Real.norm_eq_abs, collI, abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
  calc _ ≤ 2 * (ang q.1.1 * ang q.1.2) * (|g₁ q.1.1| * |g₂ q.1.2| * K) := by
        gcongr
        · exact norm_sub_le_ang _ _
        · exact hK _ _ _ _
    _ = _ := by ring

lemma meas4_comp {φ : Vec3 → ℝ} (hφ : Measurable φ) : Meas4 (fun v _ _ _ => φ v) ∧ Meas4 (fun _ w _ _ => φ w) ∧
    Meas4 (fun _ _ v' _ => φ v') ∧ Meas4 (fun _ _ _ w' => φ w') :=
  ⟨hφ.comp (measurable_fst.comp measurable_fst), hφ.comp (measurable_snd.comp measurable_fst),
    hφ.comp (measurable_fst.comp measurable_snd), hφ.comp (measurable_snd.comp measurable_snd)⟩

lemma int_comb4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ f : α → ℝ} (i₁ : Integrable f₁ μ)
    (i₂ : Integrable f₂ μ) (i₃ : Integrable f₃ μ) (i₄ : Integrable f₄ μ) (x₁ x₂ x₃ x₄ : ℝ)
    (h : ∀ a, f a = x₁ * f₁ a + x₂ * f₂ a + x₃ * f₃ a + x₄ * f₄ a) :
    ∫ a, f a ∂μ = x₁ * (∫ a, f₁ a ∂μ) + x₂ * (∫ a, f₂ a ∂μ) + x₃ * (∫ a, f₃ a ∂μ) + x₄ * ∫ a, f₄ a ∂μ := by
  have j₁ := i₁.const_mul x₁
  have j₂ := i₂.const_mul x₂
  have j₃ := i₃.const_mul x₃
  have j₄ := i₄.const_mul x₄
  have j₁₂ : Integrable (fun a => x₁ * f₁ a + x₂ * f₂ a) μ := j₁.add j₂
  have j₁₃ : Integrable (fun a => x₁ * f₁ a + x₂ * f₂ a + x₃ * f₃ a) μ := j₁₂.add j₃
  simp_rw [h]
  rw [integral_add j₁₃ j₄, integral_add j₁₂ j₃, integral_add j₁ j₂, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

lemma maxwellian_ang_abs {m0 temp : ℝ} (hm0 : 0 < m0) (ht : 0 < temp) (u : Vec3) :
    Integrable fun v => ang v * |maxwellian m0 u temp v| := by
  refine (maxwellian_moment 1 (by norm_num) hm0 ht u).congr (Eventually.of_forall fun v => ?_)
  simp only
  rw [Real.rpow_one, abs_of_pos (maxwellian_pos hm0 ht u v)]

/-- **The weak form of the linearized operator**: `2 ∫ Q(M, G) φ dv = -∫ G 𝓛_M φ dv` for bounded `φ`. -/
lemma weak_linear {M G φ : Vec3 → ℝ} (hMm : Measurable M) (iM : Integrable fun v => ang v * |M v|) (hG : Measurable G)
    (iG : Integrable fun v => ang v * |G v|) (hφ : Measurable φ) {K : ℝ} (hK : ∀ v, |φ v| ≤ K) :
    2 * ∫ v, Qbilin M G v * φ v = -∫ v, G v * linL M φ v := by
  obtain ⟨p1, p2, p3, p4⟩ := meas4_comp hφ
  -- the four basic integrals, with `G(v) M(w)`
  obtain ⟨m1, i1⟩ := coll_base hG hMm iG iM p1 (fun v w v' w' => hK v)
  obtain ⟨m2, i2⟩ := coll_base hG hMm iG iM p2 (fun v w v' w' => hK w)
  obtain ⟨m3, i3⟩ := coll_base hG hMm iG iM p3 (fun v w v' w' => hK v')
  obtain ⟨m4, i4⟩ := coll_base hG hMm iG iM p4 (fun v w v' w' => hK w')
  -- the loss `φ(w) M(w) G(v)`, exchanged
  obtain ⟨s2, e2⟩ := coll_swap m2 i2
  -- the gain `φ(v') G(v) M(w)`, exchanged
  obtain ⟨s3, e3⟩ := coll_exchange m3 i3
  -- the gain `φ(w') G(v) M(w)`, swapped and exchanged
  obtain ⟨s4, e4⟩ := coll_swap m4 i4
  have m4' : Meas4 (fun v w v' w' => G w * M v * φ v') :=
    m4.comp (by fun_prop : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => ((p.1.2, p.1.1), (p.2.2, p.2.1))))
  obtain ⟨s5, e5⟩ := coll_exchange m4' s4
  have f1 := coll_fubini i1 (J := fun v => φ v * (G v * nu M v)) (fun v => by
    unfold nu collI
    simp only [integral_const, probReal_univ, one_smul]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring)
  have f2 := coll_fubini s2 (J := fun v => φ v * (M v * nu G v)) (fun v => by
    unfold nu collI
    simp only [integral_const, probReal_univ, one_smul]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring)
  have f3 := coll_fubini s3 (J := fun v => φ v * Qplus G M v) (fun v => by
    unfold Qplus collI
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only
    ring)
  have f4 := coll_fubini s5 (J := fun v => φ v * Qplus M G v) (fun v => by
    unfold Qplus collI
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only
    ring)
  -- the right side
  have pd : Meas4 (fun v w v' w' => φ v' + φ w' - φ v - φ w) := ((p3.add p4).sub p1).sub p2
  obtain ⟨_, i6⟩ := coll_base hG hMm iG iM pd (K := K + K + K + K)
    (fun v w v' w' => asub (asub (aadd (hK v') (hK w')) (hK v)) (hK w))
  have f6 := coll_fubini i6 (J := fun v => -(G v * linL M φ v)) (fun v => by
    unfold linL collI
    rw [mul_neg, neg_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [collDiff]
    ring)
  have e6 := int_comb4 (f := collI (fun v w v' w' => G v * M w * (φ v' + φ w' - φ v - φ w))) i3 i4 i1 i2 1 1 (-1) (-1)
    (fun q => by simp only [collI]; ring)
  have hl : ∀ v, 2 * (Qbilin M G v * φ v) =
      1 * (φ v * Qplus M G v) + 1 * (φ v * Qplus G M v) + (-1) * (φ v * (M v * nu G v)) +
        (-1) * (φ v * (G v * nu M v)) := by
    intro v
    unfold Qbilin
    ring
  rw [← integral_const_mul, int_comb4 f4.1 f3.1 f2.1 f1.1 1 1 (-1) (-1) hl, f1.2, f2.2, f3.2, f4.2, ← integral_neg, f6.2,
    e6, e2, e3, e5, e4]
  ring

/-- **The quadratic form**: `¼ ∫ |v - w| M M_* (Δφ)² = ∫ M φ 𝓛_M φ dv` for bounded `φ`. -/
lemma weak_quad {M φ : Vec3 → ℝ} (hMm : Measurable M) (iM : Integrable fun v => ang v * |M v|)
    (hpost : ∀ v w : Vec3, ∀ σ : Sphere2, M (vPost v w σ.1) * M (wPost v w σ.1) = M v * M w) (hφ : Measurable φ)
    {K : ℝ} (hK : ∀ v, |φ v| ≤ K) :
    ∫ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) *
      collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 ∂collMeasure = 4 * ∫ v, M v * (φ v * linL M φ v) := by
  obtain ⟨p1, p2, p3, p4⟩ := meas4_comp hφ
  have pd : Meas4 (fun v w v' w' => φ v' + φ w' - φ v - φ w) := ((p3.add p4).sub p1).sub p2
  have hd : ∀ v w v' w', |φ v' + φ w' - φ v - φ w| ≤ K + K + K + K :=
    fun v w v' w' => asub (asub (aadd (hK v') (hK w')) (hK v)) (hK w)
  have pp : Meas4 (fun v w v' w' => φ v * (φ v' + φ w' - φ v - φ w)) := p1.mul pd
  obtain ⟨m1, i1⟩ := coll_base hMm hMm iM iM pp (K := K * (K + K + K + K)) (fun v w v' w' => amul (hK v) (hd v w v' w'))
  obtain ⟨s2, e2⟩ := coll_swap m1 i1
  obtain ⟨s3, e3⟩ := coll_exchange m1 i1
  have m2 : Meas4 (fun v w v' w' => M w * M v * (φ w * (φ w' + φ v' - φ w - φ v))) :=
    m1.comp (by fun_prop : Measurable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) => ((p.1.2, p.1.1), (p.2.2, p.2.1))))
  obtain ⟨s4, e4⟩ := coll_exchange m2 s2
  have f1 := coll_fubini i1 (J := fun v => -(M v * (φ v * linL M φ v))) (fun v => by
    unfold linL collI
    rw [mul_neg, mul_neg, neg_neg, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [collDiff]
    ring)
  have hq : ∀ q : (Vec3 × Vec3) × Sphere2, ‖q.1.1 - q.1.2‖ * (M q.1.1 * M q.1.2) * collDiff φ q.1.1 q.1.2 q.2.1 ^ 2 =
      (-1) * collI (fun v w v' w' => M v' * M w' * (φ v' * (φ v + φ w - φ v' - φ w'))) q +
        (-1) * collI (fun v w v' w' => M w' * M v' * (φ w' * (φ w + φ v - φ w' - φ v'))) q +
        (-1) * collI (fun v w v' w' => M v * M w * (φ v * (φ v' + φ w' - φ v - φ w))) q +
        (-1) * collI (fun v w v' w' => M w * M v * (φ w * (φ w' + φ v' - φ w - φ v))) q := by
    intro q
    have h := hpost q.1.1 q.1.2 q.2
    simp only [collI, collDiff]
    rw [mul_comm (M (wPost q.1.1 q.1.2 q.2.1)) (M (vPost q.1.1 q.1.2 q.2.1)), h]
    ring
  have e1' : ∫ v, -(M v * (φ v * linL M φ v)) = -∫ v, M v * (φ v * linL M φ v) := integral_neg _
  rw [int_comb4 s3 s4 i1 s2 (-1) (-1) (-1) (-1) hq, e3, e4, e2, ← f1.2, e1']
  ring

/-! ### The two solutions with the cut-off -/

lemma cutAt_contDiff {ρ : ℝ} (hρ : 0 < ρ) {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 1 χ) : ContDiff ℝ 1 (cutAt ρ χ) := by
  have e : cutAt ρ χ = fun w => cutEta (‖w‖ ^ 2 / ρ ^ 2) * χ w := funext fun w => cutAt_eq hρ χ w
  rw [e]
  exact (cutEta_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)).mul hχ

lemma cutN_le_ang (m ρ : ℝ) (w : Vec3) : cutN m ρ w ≤ ang w ^ m := by
  unfold cutN
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (ang_pos w).le _

lemma cutN_le_const {m ρ : ℝ} (hm : 0 ≤ m) (hρ : 1 ≤ ρ) (w : Vec3) : cutN m ρ w ≤ (3 * ρ) ^ m := by
  unfold cutN
  split_ifs with h
  · have h1 := ang_le_one_add w
    exact Real.rpow_le_rpow (ang_pos w).le (by linarith) hm
  · positivity

/-- What the cut-off changes vanishes for `|w| < ρ`. -/
lemma cut_diff_bound {m K ρ : ℝ} (hρ : 1 ≤ ρ) {χ : Vec3 → ℝ} (h1 : ∀ w, |χ w| ≤ K * ang w ^ m)
    (h2 : ∀ w, |cutAt ρ χ w| ≤ K * cutN m ρ w) (w : Vec3) :
    |χ w - cutAt ρ χ w| ≤ if ρ ≤ ‖w‖ then 2 * K * ang w ^ m else 0 := by
  have hK := growth_const_nonneg h1
  split_ifs with h
  · refine (asub (h1 w) (h2 w)).trans ?_
    have := mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK
    linarith
  · have hρ0 : 0 < ρ := by linarith
    have : ‖w‖ ^ 2 / ρ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := norm_nonneg w
      push Not at h
      gcongr
    rw [cutAt_eq hρ0, cutEta_eq_one this, one_mul, sub_self, abs_zero]

/-- `𝓛_M χ^R` is `ζ` up to a small error. -/
lemma linSol_error {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) :
    ∃ K ≥ (1 : ℝ), ∀ ρ ≥ (1 : ℝ), ∀ w, |ζ w - linL stdGas (cutAt ρ χ) w| ≤ K * ang w ^ (m + 1) *
      ((if ρ / 2 ≤ ‖w‖ then 1 else 0) + Real.exp (-(ρ ^ 2 / 16))) := by
  obtain ⟨K, hK, hb⟩ := cut_bounds h
  have hK0 : 0 ≤ K := by linarith
  have hG := gMom_nonneg (m + 1)
  refine ⟨1 + 8 * gMom (m + 1) * (2 * K), by have : 0 ≤ 8 * gMom (m + 1) * (2 * K) := by positivity
                                             linarith, fun ρ hρ w => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have c1 : Measurable χ := h.smooth.continuous.measurable
  have c2 : Measurable (cutAt ρ χ) := (cutAt_contDiff hρ0 h.smooth).continuous.measurable
  have b1 : ∀ w, |χ w| ≤ K * ang w ^ m := fun w => (hb ρ hρ w).1
  have b2 : ∀ w, |cutAt ρ χ w| ≤ K * cutN m ρ w := fun w => (hb ρ hρ w).2.1
  have b2' : ∀ w, |cutAt ρ χ w| ≤ K * ang w ^ m := fun w =>
    (b2 w).trans (mul_le_mul_of_nonneg_left (cutN_le_ang m ρ w) hK0)
  have e := linL_comb hm c1 c2 b1 b2' 1 (-1) w
  have e2 : (fun v => 1 * χ v + -1 * cutAt ρ χ v) = fun v => χ v - cutAt ρ χ v := by
    funext v
    ring
  rw [e2, h.eq w] at e
  have t := linL_tail hm (by positivity : 0 ≤ 2 * K) hρ0.le (c1.sub c2) (cut_diff_bound hρ b1 b2) w
  have e3 : ζ w - linL stdGas (cutAt ρ χ) w = linL stdGas (fun v => χ v - cutAt ρ χ v) w := by
    rw [e]
    ring
  rw [e3]
  refine t.trans ?_
  have hw := ang_pos w
  have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then 1 else 0 := by split_ifs <;> norm_num
  gcongr
  linarith

/-- The correction as a function of the scaled velocity. -/
lemma corr_scaled (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (β t₀ t y : ℝ) (v : Vec3) :
    corr F χ₁ χ₄ β t₀ t y v = (fun w => -(Real.sqrt (F.θ t y) * F.a t y) * cutAt (cutRadius β t₀ t) χ₁ w +
      -F.b t y * cutAt (cutRadius β t₀ t) χ₄ w) (scaledV (F.θ t y) (F.u t y) v) := by
  unfold corr corrector scaledV
  ring

lemma gas_eq (F : Ref) (t y : ℝ) : F.gas t y = maxwellian (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) := rfl

lemma cutAt_bdd {m : ℝ} (hm : 0 ≤ m) {ζ χ : Vec3 → ℝ} (h : IsLinSolution m ζ χ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ K, ∀ w, |cutAt ρ χ w| ≤ K := by
  obtain ⟨K, hK, hb⟩ := cut_bounds h
  exact ⟨K * (3 * ρ) ^ m, fun w => (hb ρ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_const hm hρ w) (by linarith))⟩

/-- `𝓛_{M̄} φ` in terms of the two solutions with the cut-off. -/
lemma linL_corr {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁) (h₄ : IsLinSolution m ζ₄ χ₄)
    (F : Ref) {β t₀ t y : ℝ} (hρ : 1 ≤ cutRadius β t₀ t) (hθ : 0 < F.θ t y) (v : Vec3) :
    linL (F.gas t y) (corr F χ₁ χ₄ β t₀ t y) v = (F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt (cutRadius β t₀ t) χ₁) (scaledV (F.θ t y) (F.u t y) v) +
        -F.b t y * linL stdGas (cutAt (cutRadius β t₀ t) χ₄) (scaledV (F.θ t y) (F.u t y) v)) := by
  have hρ0 : 0 < cutRadius β t₀ t := by linarith
  obtain ⟨K₁, _, hb₁⟩ := cut_bounds h₁
  obtain ⟨K₄, _, hb₄⟩ := cut_bounds h₄
  have b1 : ∀ w, |cutAt (cutRadius β t₀ t) χ₁ w| ≤ K₁ * ang w ^ m := fun w => (hb₁ _ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_ang m _ w) (by linarith))
  have b4 : ∀ w, |cutAt (cutRadius β t₀ t) χ₄ w| ≤ K₄ * ang w ^ m := fun w => (hb₄ _ hρ w).2.1.trans
    (mul_le_mul_of_nonneg_left (cutN_le_ang m _ w) (by linarith))
  have e : corr F χ₁ χ₄ β t₀ t y = fun v => _ := funext fun v => corr_scaled F χ₁ χ₄ β t₀ t y v
  rw [e, gas_eq, linL_scaled hθ _ _ (fun w => -(Real.sqrt (F.θ t y) * F.a t y) * cutAt (cutRadius β t₀ t) χ₁ w +
      -F.b t y * cutAt (cutRadius β t₀ t) χ₄ w), linL_comb hm (cutAt_contDiff hρ0 h₁.smooth).continuous.measurable
    (cutAt_contDiff hρ0 h₄.smooth).continuous.measurable b1 b4]

lemma corr_measurable_bdd {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁)
    (h₄ : IsLinSolution m ζ₄ χ₄) (F : Ref) {β t₀ t y : ℝ} (hρ : 1 ≤ cutRadius β t₀ t) :
    Measurable (corr F χ₁ χ₄ β t₀ t y) ∧ ∃ K, ∀ v, |corr F χ₁ χ₄ β t₀ t y v| ≤ K := by
  have hρ0 : 0 < cutRadius β t₀ t := by linarith
  have e : corr F χ₁ χ₄ β t₀ t y = fun v => _ := funext fun v => corr_scaled F χ₁ χ₄ β t₀ t y v
  have hs : Measurable (scaledV (F.θ t y) (F.u t y)) := by unfold scaledV; fun_prop
  obtain ⟨K₁, hK₁⟩ := cutAt_bdd hm h₁ hρ
  obtain ⟨K₄, hK₄⟩ := cutAt_bdd hm h₄ hρ
  constructor
  · rw [e]
    exact (((cutAt_contDiff hρ0 h₁.smooth).continuous.measurable.const_mul _).add
      ((cutAt_contDiff hρ0 h₄.smooth).continuous.measurable.const_mul _)).comp hs
  · refine ⟨|-(Real.sqrt (F.θ t y) * F.a t y)| * K₁ + |-F.b t y| * K₄, fun v => ?_⟩
    rw [corr_scaled]
    exact aadd (amul le_rfl (hK₁ _)) (amul le_rfl (hK₄ _))

/-- Bounds for the reference that do not contain derivatives. -/
lemma gas_facts {c : RefConst} (hc : c.Good) {t₀ T : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} (H : IsRef c t₀ T F A r) {t : ℝ}
    (ht : t ∈ Icc t₀ T) (y : ℝ) : 0 < F.θ t y ∧ 0 < (F.τ t y)⁻¹ ∧ (F.τ t y)⁻¹ ≤ c.m⁻¹ := by
  have hm := hc.m_pos
  have h1 := (H.box_θ t ht y).1
  have h2 := (H.box_τ t ht y).1
  refine ⟨by linarith, inv_pos.mpr (by linarith), by gcongr⟩

lemma gas_measurable (F : Ref) (t y : ℝ) : Measurable (F.gas t y) := (continuous_maxwellian _ _ _).measurable

end GasFollowsEuler.CorrAux

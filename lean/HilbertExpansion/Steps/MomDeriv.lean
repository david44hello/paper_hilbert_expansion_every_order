-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Raw

public import HilbertExpansion.Steps.FirstPass

import Mathlib.Tactic

import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Derivatives of the density and the mean velocity of a truncated series
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The Maxwellian and the weights -/

private lemma md_maxw {ρ θ : ℝ} (hθ : 0 < θ) (c : Vec3) :
    maxwellian ρ 0 θ c = ρ * ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(‖c‖ ^ 2 / (2 * θ))) := by
  have h0 : 0 ≤ 2 * Real.pi * θ := by positivity
  have h1 : (2 * Real.pi * θ) ^ (-(3 / 2) : ℝ) = ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg h0 _
  have h2 : (2 * Real.pi * θ) ^ (-3 / 2 : ℝ) = ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← h1]; norm_num
  have h3 : -‖c‖ ^ 2 / (2 * θ) = -(‖c‖ ^ 2 / (2 * θ)) := neg_div _ _
  unfold maxwellian
  try simp only [sub_zero, h1, h2, h3]
  first
    | done
    | ring
    | (congr 1; ring)
    | (congr 1; congr 1; ring)
    | (congr 1 <;> [ring; (congr 1; ring)])
    | (ring_nf; done)

private lemma md_ang (c : Vec3) : 1 ≤ ang c ∧ ‖c‖ ≤ ang c ∧ ang c ≤ 1 + ‖c‖ := by
  have h : ang c = Real.sqrt (1 + ‖c‖ ^ 2) := by
    first
      | rfl
      | (unfold ang; rfl)
      | (unfold ang; rw [Real.sqrt_eq_rpow])
      | (simp [ang, Real.sqrt_eq_rpow]; done)
  have h0 := norm_nonneg c
  rw [h]
  refine ⟨Real.one_le_sqrt.mpr (by nlinarith only [h0]), Real.le_sqrt_of_sq_le (by linarith only), ?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [h0], by nlinarith only [h0]⟩

private lemma md_wt (j : Option (Fin 3)) (c : Vec3) : |wt j c| ≤ 1 + ‖c‖ := by
  have h0 := norm_nonneg c
  cases j with
  | none =>
    have h : wt none c = 1 := rfl
    rw [h, abs_one]; linarith only [h0]
  | some i =>
    have h : wt (some i) c = c i := rfl
    have h1 : ‖c i‖ ≤ ‖c‖ := PiLp.norm_apply_le c i
    rw [Real.norm_eq_abs] at h1
    rw [h]; linarith only [h1]

private lemma md_wt_cont (j : Option (Fin 3)) : Continuous (wt j) := by
  cases j with
  | none =>
    have h : wt none = fun _ => (1 : ℝ) := rfl
    rw [h]; exact continuous_const
  | some i =>
    have h : wt (some i) = fun c : Vec3 => c i := rfl
    rw [h]
    first
      | fun_prop
      | exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-! ### Powers times a Gaussian -/

private lemma md_poly (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ A ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ), (1 + r) ^ n * Real.exp (-(b * r ^ 2)) ≤ A * Real.exp (-(b / 2 * r ^ 2)) := by
  refine ⟨(n.factorial : ℝ) * Real.exp (1 + 1 / (2 * b)), by positivity, fun r hr => ?_⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1 : (1 + r) ^ n ≤ n.factorial * Real.exp (1 + r) := by
    have h0 : 0 ≤ 1 + r := by linarith only [hr]
    have h : (1 + r) ^ n / (n.factorial : ℝ) ≤ Real.exp (1 + r) := by
      first
        | exact Real.pow_div_factorial_le_exp (1 + r) h0 n
        | exact Real.pow_div_factorial_le_exp h0 n
    rw [div_le_iff₀ hf] at h
    linarith only [h]
  have h2 : r ≤ 1 / (2 * b) + b / 2 * r ^ 2 := by
    have h3 : 1 / (2 * b) + b / 2 * r ^ 2 - r = (b * r - 1) ^ 2 / (2 * b) := by
      field_simp; ring
    have h4 : 0 ≤ (b * r - 1) ^ 2 / (2 * b) := by positivity
    linarith only [h3, h4]
  calc (1 + r) ^ n * Real.exp (-(b * r ^ 2))
      ≤ n.factorial * Real.exp (1 + r) * Real.exp (-(b * r ^ 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = n.factorial * Real.exp (1 + r + -(b * r ^ 2)) := by rw [Real.exp_add (1 + r)]; ring
    _ ≤ n.factorial * Real.exp (1 + 1 / (2 * b) + -(b / 2 * r ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h2])) hf.le
    _ = n.factorial * Real.exp (1 + 1 / (2 * b)) * Real.exp (-(b / 2 * r ^ 2)) := by
        rw [Real.exp_add (1 + 1 / (2 * b))]; ring

private lemma md_int_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun c : Vec3 => Real.exp (-(b * ‖c‖ ^ 2))) := by
  have hθ : 0 < 1 / (2 * b) := by positivity
  have h := (gauss_int hθ).const_mul ((2 * Real.pi * (1 / (2 * b))) ^ (3 / 2 : ℝ))
  refine h.congr (Eventually.of_forall fun c => ?_)
  have hX : 0 < (2 * Real.pi * (1 / (2 * b))) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have he : ‖c‖ ^ 2 / (2 * (1 / (2 * b))) = b * ‖c‖ ^ 2 := by field_simp
  show (2 * Real.pi * (1 / (2 * b))) ^ (3 / 2 : ℝ) * maxwellian 1 0 (1 / (2 * b)) c = Real.exp (-(b * ‖c‖ ^ 2))
  rw [md_maxw hθ, he, one_mul, ← mul_assoc, mul_inv_cancel₀ hX.ne', one_mul]

private lemma md_int_poly (n : ℕ) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    Integrable (fun c : Vec3 => C * ((1 + ‖c‖) ^ n * Real.exp (-(b * ‖c‖ ^ 2)))) := by
  obtain ⟨A, -, hA⟩ := md_poly n hb
  refine Integrable.const_mul ?_ C
  refine Integrable.mono' ((md_int_gauss (half_pos hb)).const_mul A) ?_ (Eventually.of_forall fun c => ?_)
  · have hc : Continuous fun c : Vec3 => (1 + ‖c‖) ^ n * Real.exp (-(b * ‖c‖ ^ 2)) := by fun_prop
    exact hc.aestronglyMeasurable
  · have h0 := norm_nonneg c
    rw [Real.norm_of_nonneg (by positivity)]
    exact hA ‖c‖ h0

/-! ### Integrals with parameters -/

private lemma md_partial {G : (ℝ × ℝ) × Vec3 → ℝ} {p : ℝ × ℝ} {c : Vec3} (h : ContDiffAt ℝ 1 G (p, c)) :
    HasDerivAt (fun s => G ((s, p.2), c)) (fderiv ℝ G (p, c) ((1, 0), 0)) p.1 ∧
      HasDerivAt (fun z => G ((p.1, z), c)) (fderiv ℝ G (p, c) ((0, 1), 0)) p.2 := by
  have hd : HasFDerivAt G (fderiv ℝ G (p, c)) (p, c) := (h.differentiableAt one_ne_zero).hasFDerivAt
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => ((s, p.2), c)) (((1 : ℝ), (0 : ℝ)), (0 : Vec3)) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).prodMk (hasDerivAt_const p.1 c)
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, p.2), c)) p.1 hd h1
  · have h1 : HasDerivAt (fun z : ℝ => ((p.1, z), c)) (((0 : ℝ), (1 : ℝ)), (0 : Vec3)) p.2 :=
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).prodMk (hasDerivAt_const p.2 c)
    exact HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => ((p.1, z), c)) p.2 hd h1

/-- The derivative of `w(c) G(p, c)` with respect to `p`. -/
private noncomputable def mdL (w : Vec3 → ℝ) (G : (ℝ × ℝ) × Vec3 → ℝ) (p : ℝ × ℝ) (c : Vec3) : (ℝ × ℝ) →L[ℝ] ℝ :=
  w c • (fderiv ℝ G (p, c)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Vec3)

private lemma mdL_apply (w : Vec3 → ℝ) (G : (ℝ × ℝ) × Vec3 → ℝ) (p : ℝ × ℝ) (c : Vec3) (a : ℝ × ℝ) :
    mdL w G p c a = w c * fderiv ℝ G (p, c) (a, 0) := by
  first
    | rfl
    | (simp [mdL]; done)

private lemma mdL_norm {w : Vec3 → ℝ} {G : (ℝ × ℝ) × Vec3 → ℝ} {p : ℝ × ℝ} {c : Vec3} {b : ℝ}
    (h1 : |w c * fderiv ℝ G (p, c) ((1, 0), 0)| ≤ b) (h2 : |w c * fderiv ℝ G (p, c) ((0, 1), 0)| ≤ b) :
    ‖mdL w G p c‖ ≤ 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans h1
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hb]) fun a => ?_
  have e : a = a.1 • ((1 : ℝ), (0 : ℝ)) + a.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have e2 : mdL w G p c a = a.1 * (w c * fderiv ℝ G (p, c) ((1, 0), 0)) + a.2 * (w c * fderiv ℝ G (p, c) ((0, 1), 0)) := by
    rw [← mdL_apply w G p c (1, 0), ← mdL_apply w G p c (0, 1)]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have n1 : |a.1| ≤ ‖a‖ := norm_fst_le a
  have n2 : |a.2| ≤ ‖a‖ := norm_snd_le a
  rw [e2, Real.norm_eq_abs]
  calc _ ≤ |a.1 * (w c * fderiv ℝ G (p, c) ((1, 0), 0))| + |a.2 * (w c * fderiv ℝ G (p, c) ((0, 1), 0))| := abs_add_le _ _
    _ = |a.1| * |w c * fderiv ℝ G (p, c) ((1, 0), 0)| + |a.2| * |w c * fderiv ℝ G (p, c) ((0, 1), 0)| := by
        rw [abs_mul a.1, abs_mul a.2]
    _ ≤ ‖a‖ * b + ‖a‖ * b := add_le_add (mul_le_mul n1 h1 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul n2 h2 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * b * ‖a‖ := by ring

private lemma mdL_deriv {w : Vec3 → ℝ} {G : (ℝ × ℝ) × Vec3 → ℝ} {p : ℝ × ℝ} {c : Vec3} (h : ContDiffAt ℝ 1 G (p, c)) :
    HasFDerivAt (fun p' : ℝ × ℝ => w c * G (p', c)) (mdL w G p c) p := by
  have hd : HasFDerivAt G (fderiv ℝ G (p, c)) (p, c) := (h.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (fun p' : ℝ × ℝ => (p', c)) (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Vec3) p := hasFDerivAt_prodMk_left p c
  exact (HasFDerivAt.comp (f := fun p' : ℝ × ℝ => (p', c)) p hd h1).const_mul (w c)

private lemma md_param {G : (ℝ × ℝ) × Vec3 → ℝ} {w B : Vec3 → ℝ} (hw : Continuous w) (hB : Integrable B) {p₀ : ℝ × ℝ}
    (h : ∀ᶠ p in 𝓝 p₀, ∀ c, ContDiffAt ℝ 1 G (p, c) ∧ |w c * G (p, c)| ≤ B c ∧
      |w c * fderiv ℝ G (p, c) ((1, 0), 0)| ≤ B c ∧ |w c * fderiv ℝ G (p, c) ((0, 1), 0)| ≤ B c) :
    Integrable (fun c => w c * G (p₀, c)) ∧ ContDiffAt ℝ 1 (fun p => ∫ c, w c * G (p, c)) p₀ ∧
      HasDerivAt (fun s => ∫ c, w c * G ((s, p₀.2), c)) (∫ c, w c * fderiv ℝ G (p₀, c) ((1, 0), 0)) p₀.1 ∧
      HasDerivAt (fun z => ∫ c, w c * G ((p₀.1, z), c)) (∫ c, w c * fderiv ℝ G (p₀, c) ((0, 1), 0)) p₀.2 := by
  obtain ⟨u, hu, huo, hpu⟩ := eventually_nhds_iff.mp h
  have hun : ∀ p ∈ u, u ∈ 𝓝 p := fun p hp => huo.mem_nhds hp
  have hGc : ∀ p ∈ u, Continuous fun c => w c * G (p, c) := fun p hp =>
    hw.mul (continuous_iff_continuousAt.2 fun c =>
      ContinuousAt.comp (g := G) (f := fun c : Vec3 => (p, c)) (hu p hp c).1.continuousAt (Continuous.prodMk_right p).continuousAt)
  have hLc : ∀ p ∈ u, Continuous (mdL w G p) := fun p hp => by
    refine continuous_iff_continuousAt.2 fun c => ?_
    have h1 : ContinuousAt (fun c : Vec3 => fderiv ℝ G (p, c)) c :=
      ContinuousAt.comp (g := fderiv ℝ G) (f := fun c : Vec3 => (p, c)) ((hu p hp c).1.continuousAt_fderiv one_ne_zero)
        (Continuous.prodMk_right p).continuousAt
    have h3 : ContinuousAt (fun _ : Vec3 => ContinuousLinearMap.inl ℝ (ℝ × ℝ) Vec3) c := continuousAt_const
    have h4 : ContinuousAt (fun c : Vec3 => w c • (fderiv ℝ G (p, c)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Vec3)) c :=
      hw.continuousAt.smul (h1.clm_comp h3)
    exact h4
  have hLp : ∀ p ∈ u, ∀ c, ContinuousAt (fun p' => mdL w G p' c) p := fun p hp c => by
    have h1 : ContinuousAt (fun p' : ℝ × ℝ => fderiv ℝ G (p', c)) p :=
      ContinuousAt.comp (g := fderiv ℝ G) (f := fun p' : ℝ × ℝ => (p', c)) ((hu p hp c).1.continuousAt_fderiv one_ne_zero)
        (Continuous.prodMk_left c).continuousAt
    have h2 : ContinuousAt (fun _ : ℝ × ℝ => w c) p := continuousAt_const
    have h3 : ContinuousAt (fun _ : ℝ × ℝ => ContinuousLinearMap.inl ℝ (ℝ × ℝ) Vec3) p := continuousAt_const
    have h4 : ContinuousAt (fun p' : ℝ × ℝ => w c • (fderiv ℝ G (p', c)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Vec3)) p :=
      h2.smul (h1.clm_comp h3)
    exact h4
  have hLb : ∀ p ∈ u, ∀ c, ‖mdL w G p c‖ ≤ 2 * B c := fun p hp c => mdL_norm (hu p hp c).2.2.1 (hu p hp c).2.2.2
  have hI : ∀ p ∈ u, Integrable (fun c => w c * G (p, c)) := fun p hp =>
    Integrable.mono' hB (hGc p hp).aestronglyMeasurable (Eventually.of_forall fun c => (hu p hp c).2.1)
  have hLI : Integrable (mdL w G p₀) :=
    Integrable.mono' (hB.const_mul 2) (hLc p₀ hpu).aestronglyMeasurable (Eventually.of_forall fun c => hLb p₀ hpu c)
  have hD : ∀ p ∈ u, HasFDerivAt (fun p => ∫ c, w c * G (p, c)) (∫ c, mdL w G p c) p := fun p hp =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun p c => w c * G (p, c)) (F' := mdL w G) (bound := fun c => 2 * B c)
      (hun p hp) ((huo.eventually_mem hp).mono fun p' hp' => (hGc p' hp').aestronglyMeasurable) (hI p hp)
      (hLc p hp).aestronglyMeasurable (Eventually.of_forall fun c p' hp' => hLb p' hp' c) (hB.const_mul 2)
      (Eventually.of_forall fun c p' hp' => mdL_deriv (hu p' hp' c).1)
  have hC : ContinuousOn (fun p => ∫ c, mdL w G p c) u := fun p hp =>
    ContinuousAt.continuousWithinAt <| continuousAt_of_dominated (F := mdL w G) (bound := fun c => 2 * B c)
      ((huo.eventually_mem hp).mono fun p' hp' => (hLc p' hp').aestronglyMeasurable)
      ((huo.eventually_mem hp).mono fun p' hp' => Eventually.of_forall fun c => hLb p' hp' c) (hB.const_mul 2)
      (Eventually.of_forall fun c => hLp p hp c)
  refine ⟨hI p₀ hpu, contDiffAt_one_iff.mpr ⟨_, u, hun p₀ hpu, hC, hD⟩, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => (s, p₀.2)) ((1 : ℝ), (0 : ℝ)) p₀.1 :=
      (hasDerivAt_id p₀.1).prodMk (hasDerivAt_const p₀.1 p₀.2)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p₀.2)) p₀.1 (hD p₀ hpu) h1
    rw [ContinuousLinearMap.integral_apply hLI] at h2
    simp only [mdL_apply] at h2
    exact h2
  · have h1 : HasDerivAt (fun z : ℝ => (p₀.1, z)) ((0 : ℝ), (1 : ℝ)) p₀.2 :=
      (hasDerivAt_const p₀.2 p₀.1).prodMk (hasDerivAt_id p₀.2)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => (p₀.1, z)) p₀.2 (hD p₀ hpu) h1
    rw [ContinuousLinearMap.integral_apply hLI] at h2
    simp only [mdL_apply] at h2
    exact h2

/-! ### The function `F` as a formula -/

/-- `F` as a function of `τ`, `θ`, `ψ` and `|c|`. -/
private noncomputable def mdF (r τ θ ψ : ℝ) : ℝ :=
  τ⁻¹ * ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(r ^ 2 / (2 * θ))) * Real.exp ψ

private lemma md_maxw_eq (F : Approx) {t y : ℝ} (hθ : 0 < F.θ t y) (c : Vec3) :
    F.maxw t y c = (F.τ t y)⁻¹ * ((2 * Real.pi * F.θ t y) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(‖c‖ ^ 2 / (2 * F.θ t y))) := by
  have h : F.maxw t y c = maxwellian (F.τ t y)⁻¹ 0 (F.θ t y) c := rfl
  rw [h, md_maxw hθ]

private lemma md_gas_eq (F : Approx) {t y : ℝ} (hθ : 0 < F.θ t y) (c : Vec3) :
    F.gas t y c = mdF ‖c‖ (F.τ t y) (F.θ t y) (F.ψ t y c) := by
  have h : F.gas t y c = F.maxw t y c * Real.exp (F.ψ t y c) := rfl
  rw [h, md_maxw_eq F hθ, mdF]

private lemma mdF_deriv {τ θ ψ : ℝ → ℝ} {x τ' θ' ψ' : ℝ} (r : ℝ) (hτ : HasDerivAt τ τ' x) (hθ : HasDerivAt θ θ' x)
    (hψ : HasDerivAt ψ ψ' x) (h1 : 0 < τ x) (h2 : 0 < θ x) :
    HasDerivAt (fun s => mdF r (τ s) (θ s) (ψ s))
      (mdF r (τ x) (θ x) (ψ x) * (-(τ' * (τ x)⁻¹) - 3 / 2 * (θ' * (θ x)⁻¹) + r ^ 2 / 2 * (θ' * ((θ x)⁻¹ * (θ x)⁻¹)) + ψ')) x := by
  have hp : 0 < 2 * Real.pi * θ x := by positivity
  have hX : 0 < (2 * Real.pi * θ x) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
  have a1 : HasDerivAt (fun s => (τ s)⁻¹) ((τ x)⁻¹ * -(τ' * (τ x)⁻¹)) x := by
    refine (hτ.fun_inv h1.ne').congr_deriv ?_
    field_simp
  have a2 : HasDerivAt (fun s => ((2 * Real.pi * θ s) ^ (3 / 2 : ℝ))⁻¹)
      (((2 * Real.pi * θ x) ^ (3 / 2 : ℝ))⁻¹ * -(3 / 2 * (θ' * (θ x)⁻¹))) x := by
    refine (((hθ.const_mul (2 * Real.pi)).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hp.ne')).fun_inv hX.ne').congr_deriv ?_
    rw [Real.rpow_sub_one hp.ne']
    obtain ⟨X, hXe⟩ : ∃ X, X = (2 * Real.pi * θ x) ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
    rw [← hXe] at hX ⊢
    have hpi := Real.pi_pos
    field_simp
  have a3 : HasDerivAt (fun s => Real.exp (-(r ^ 2 / (2 * θ s))))
      (Real.exp (-(r ^ 2 / (2 * θ x))) * (r ^ 2 / 2 * (θ' * ((θ x)⁻¹ * (θ x)⁻¹)))) x := by
    have b : HasDerivAt (fun s => -(r ^ 2 / 2 * (θ s)⁻¹)) (r ^ 2 / 2 * (θ' * ((θ x)⁻¹ * (θ x)⁻¹))) x := by
      refine ((hθ.fun_inv h2.ne').const_mul (r ^ 2 / 2)).fun_neg.congr_deriv ?_
      field_simp
    have e : ∀ s, -(r ^ 2 / (2 * θ s)) = -(r ^ 2 / 2 * (θ s)⁻¹) := fun s => by
      rw [div_mul_eq_div_div, div_eq_mul_inv (r ^ 2 / 2)]
    simp only [e]
    exact b.exp
  refine (((a1.fun_mul a2).fun_mul a3).fun_mul hψ.exp).congr_deriv ?_
  unfold mdF
  ring

private lemma md_rate {K ε A r a b τ' θ' ψ' : ℝ} {q : ℕ} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA : 1 ≤ A) (hr : 0 ≤ r) (hrA : r ≤ A)
    (ha : 0 ≤ a) (ha' : a ≤ 2 * K) (hb : 0 ≤ b) (hb' : b ≤ 2 * K) (h1 : |τ'| ≤ 2 * K * ε) (h2 : |θ'| ≤ 2 * K * ε)
    (h3 : |ψ'| ≤ K * ε ^ 2 * A ^ q) :
    |-(τ' * a) - 3 / 2 * (θ' * b) + r ^ 2 / 2 * (θ' * (b * b)) + ψ'| ≤ 15 * K ^ 3 * ε * A ^ (q + 2) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hA0 : 0 ≤ A := by linarith only [hA]
  have e1 : |τ' * a| ≤ 4 * K ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg ha]
    calc |τ'| * a ≤ (2 * K * ε) * (2 * K) := mul_le_mul h1 ha' ha (by positivity)
      _ = _ := by ring
  have e2 : |θ' * b| ≤ 4 * K ^ 2 * ε := by
    rw [abs_mul, abs_of_nonneg hb]
    calc |θ'| * b ≤ (2 * K * ε) * (2 * K) := mul_le_mul h2 hb' hb (by positivity)
      _ = _ := by ring
  have e3 : |r ^ 2 / 2 * (θ' * (b * b))| ≤ 4 * K ^ 3 * ε * A ^ 2 := by
    have hr2 : r ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hr hrA 2
    have hbb : b * b ≤ (2 * K) * (2 * K) := mul_le_mul hb' hb' hb (by positivity)
    have hbb0 : 0 ≤ b * b := mul_nonneg hb hb
    rw [abs_mul, abs_mul, abs_of_nonneg hbb0, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 2)]
    calc r ^ 2 / 2 * (|θ'| * (b * b)) ≤ A ^ 2 / 2 * ((2 * K * ε) * ((2 * K) * (2 * K))) :=
          mul_le_mul (by linarith only [hr2]) (mul_le_mul h2 hbb hbb0 (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hKK : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have hK1 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have hAq : 1 ≤ A ^ q := one_le_pow₀ hA
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = K ^ 3 * ε * A ^ (q + 2) := ⟨_, rfl⟩
  have hZe : Z = K ^ 3 * ε * (A ^ q * A ^ 2) := by rw [hZ, pow_add]
  have hKe : 0 ≤ K ^ 3 * ε := by positivity
  have f1 : K ^ 2 * ε ≤ Z := by
    rw [hZe]
    calc K ^ 2 * ε ≤ K ^ 3 * ε := mul_le_mul_of_nonneg_right hKK hε.le
      _ = K ^ 3 * ε * (1 * 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hAq hA2 zero_le_one (by positivity)) hKe
  have f2 : K ^ 3 * ε * A ^ 2 ≤ Z := by
    rw [hZe]
    calc K ^ 3 * ε * A ^ 2 = K ^ 3 * ε * (1 * A ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAq (by positivity)) hKe
  have f3 : K * ε ^ 2 * A ^ q ≤ Z := by
    rw [hZe]
    have g1 : K * ε ^ 2 ≤ K ^ 3 * ε := by
      calc K * ε ^ 2 = K * ε * ε := by ring
        _ ≤ K * ε * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
        _ = K * ε := mul_one _
        _ ≤ _ := mul_le_mul_of_nonneg_right hK1 hε.le
    calc K * ε ^ 2 * A ^ q = K * ε ^ 2 * (A ^ q * 1) := by ring
      _ ≤ _ := mul_le_mul g1 (mul_le_mul_of_nonneg_left hA2 (by positivity)) (by positivity) hKe
  have hfin : 15 * K ^ 3 * ε * A ^ (q + 2) = 15 * Z := by rw [hZ]; ring
  rw [hfin]
  have u1 := abs_le.mp e1
  have u2 := abs_le.mp e2
  have u3 := abs_le.mp e3
  have u4 := abs_le.mp h3
  rw [abs_le]
  constructor
  · linarith only [u1.2, u2.2, u3.1, u4.1, f1, f2, f3]
  · linarith only [u1.1, u2.1, u3.2, u4.2, f1, f2, f3]

/-! ### The bounds in a neighbourhood -/

private lemma md_field {k : ℝ → ℝ → ℝ} {t y K η : ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) (hK : 1 ≤ K) (hη : 0 < η)
    (hb : K⁻¹ ≤ k t y ∧ k t y ≤ K) (h1 : |deriv (fun s => k s y) t| ≤ K * η ∧ |deriv (k t) y| ≤ K * η) :
    ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ContDiffAt ℝ 1 (Function.uncurry k) p ∧ ((2 * K)⁻¹ ≤ k p.1 p.2 ∧ k p.1 p.2 ≤ 2 * K) ∧
      |deriv (fun s => k s p.2) p.1| ≤ 2 * K * η ∧ |deriv (k p.1) p.2| ≤ 2 * K * η := by
  have hK0 : 0 < K := by linarith only [hK]
  have hKη : 0 < K * η := mul_pos hK0 hη
  have hi : (2 * K)⁻¹ < K⁻¹ := inv_strictAnti₀ hK0 (by linarith only [hK0])
  have h2 : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry k) (t, y) :=
    h.of_le (by first | norm_num | exact le_rfl | simp)
  obtain ⟨d1, d2⟩ := mix_partials (n := 1) h2
  have c1' : ContinuousAt (fun p : ℝ × ℝ => deriv (fun s => k s p.2) p.1) (t, y) := d1.continuousAt
  have c2' : ContinuousAt (fun p : ℝ × ℝ => deriv (k p.1) p.2) (t, y) := d2.continuousAt
  have c1 : Tendsto (fun p : ℝ × ℝ => |deriv (fun s => k s p.2) p.1|) (𝓝 (t, y)) (𝓝 |deriv (fun s => k s y) t|) :=
    (continuous_abs.continuousAt.comp c1').tendsto
  have c2 : Tendsto (fun p : ℝ × ℝ => |deriv (k p.1) p.2|) (𝓝 (t, y)) (𝓝 |deriv (k t) y|) :=
    (continuous_abs.continuousAt.comp c2').tendsto
  have c0 : Tendsto (fun p : ℝ × ℝ => k p.1 p.2) (𝓝 (t, y)) (𝓝 (k t y)) := h.continuousAt.tendsto
  have e0 : ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ContDiffAt ℝ 1 (Function.uncurry k) p :=
    (h.of_le one_le_two : ContDiffAt ℝ 1 (Function.uncurry k) (t, y)).eventually (by simp)
  filter_upwards [e0, c0.eventually_const_lt (lt_of_lt_of_le hi hb.1), c0.eventually_lt_const (show k t y < 2 * K by linarith only [hb.2, hK0]),
    c1.eventually_lt_const (show |deriv (fun s => k s y) t| < 2 * K * η by linarith only [h1.1, hKη]),
    c2.eventually_lt_const (show |deriv (k t) y| < 2 * K * η by linarith only [h1.2, hKη])] with p p0 p1 p2 p3 p4
  exact ⟨p0, ⟨p1.le, p2.le⟩, p3.le, p4.le⟩

private lemma md_cut {R : ℝ} (hR : 0 < R) (c : Vec3) : ContDiffAt ℝ 1 (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / R)) c := by
  by_cases hc : c = 0
  · have h : (fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / R)) =ᶠ[𝓝 c] fun _ => 1 := by
      have hlt : ∀ᶠ c' : Vec3 in 𝓝 c, ‖c'‖ < R :=
        (continuous_norm.tendsto c).eventually_lt_const (by rw [hc, norm_zero]; exact hR)
      filter_upwards [hlt] with c' hc'
      have h1 : ‖c'‖ / R ≤ 1 := (div_le_one hR).mpr hc'.le
      exact Real.smoothTransition.one_of_one_le (by linarith only [h1])
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have h1 : ContDiffAt ℝ 1 (fun c : Vec3 => 2 - ‖c‖ / R) c :=
      contDiffAt_const.sub ((contDiffAt_norm ℝ hc).div_const R)
    have h2 : ContDiff ℝ 1 Real.smoothTransition := by
      first
        | exact Real.smoothTransition.contDiff (n := 1)
        | exact_mod_cast Real.smoothTransition.contDiff (n := 1)
        | fun_prop
    exact ContDiffAt.comp (g := Real.smoothTransition) (f := fun c : Vec3 => 2 - ‖c‖ / R) c h2.contDiffAt h1

private lemma md_psi {K ε b δ x : ℝ} {q : ℕ} (hK : 1 ≤ K) (hb : 0 ≤ b) (hbq : b * q ≤ 1 / 2) (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (c : Vec3) (hx : |x| ≤ K * ε * ang c ^ q) :
    |Real.smoothTransition (2 - ‖c‖ / (δ * ε ^ (-b))) * x| ≤ K * 3 ^ q := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  obtain ⟨hε0, hε1⟩ := Set.mem_Ioc.mp hε
  have hR := one_le_R hb hε
  have hRE := eps_R_pow (b := b) hε0 1 q
  obtain ⟨R, hRe⟩ : ∃ R, R = ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRe] at hR hRE ⊢
  have hR0 : 0 < R := by linarith only [hR]
  have hRs : 0 < δ * R := mul_pos hδ hR0
  have hRs' : δ * R ≤ R := by nlinarith only [hδ1, hR0]
  by_cases hc : 2 ≤ ‖c‖ / (δ * R)
  · have hz : Real.smoothTransition (2 - ‖c‖ / (δ * R)) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hc])
    rw [hz, zero_mul, abs_zero]
    positivity
  · have hc1 : ‖c‖ < 2 * (δ * R) := (div_lt_iff₀ hRs).mp (not_le.mp hc)
    have ha := md_ang c
    have ha3 : ang c ≤ 3 * R := by linarith only [ha.2.2, hc1, hRs', hR]
    have ha0 : 0 ≤ ang c := by linarith only [ha.1]
    have h1 : ang c ^ q ≤ 3 ^ q * R ^ q := by rw [← mul_pow]; exact pow_le_pow_left₀ ha0 ha3 q
    have h2 : ε * R ^ q ≤ 1 := by
      rw [pow_one] at hRE
      rw [hRE]
      refine Real.rpow_le_one hε0.le hε1 ?_
      push_cast
      linarith only [hbq]
    have hS0 := Real.smoothTransition.nonneg (2 - ‖c‖ / (δ * R))
    have hS1 := Real.smoothTransition.le_one (2 - ‖c‖ / (δ * R))
    rw [abs_mul, abs_of_nonneg hS0]
    calc _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hS1 (abs_nonneg _)
      _ = |x| := one_mul _
      _ ≤ K * ε * ang c ^ q := hx
      _ ≤ K * ε * (3 ^ q * R ^ q) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK0 hε0.le)
      _ = K * 3 ^ q * (ε * R ^ q) := by ring
      _ ≤ K * 3 ^ q * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = K * 3 ^ q := mul_one _

/-- `F` is smooth at a point where its fields and `ψ⁰` are smooth. -/
private lemma md_smooth {F : Approx} {p : ℝ × ℝ} {c : Vec3} (hR : 0 < F.Rs) (hτ : ContDiffAt ℝ 1 (Function.uncurry F.τ) p)
    (hθ : ContDiffAt ℝ 1 (Function.uncurry F.θ) p) (h1 : 0 < F.τ p.1 p.2) (h2 : 0 < F.θ p.1 p.2)
    (hψ : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.ψ₀ z.1.1 z.1.2 z.2) (p, c)) :
    ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (p, c) := by
  have f1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => z.1) (p, c) := contDiffAt_fst
  have f2 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => z.2) (p, c) := contDiffAt_snd
  have t1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.τ z.1.1 z.1.2) (p, c) :=
    ContDiffAt.comp (g := Function.uncurry F.τ) (f := fun z : (ℝ × ℝ) × Vec3 => z.1) (p, c) hτ f1
  have t2 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.θ z.1.1 z.1.2) (p, c) :=
    ContDiffAt.comp (g := Function.uncurry F.θ) (f := fun z : (ℝ × ℝ) × Vec3 => z.1) (p, c) hθ f1
  have t3 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => Real.smoothTransition (2 - ‖z.2‖ / F.Rs)) (p, c) :=
    ContDiffAt.comp (g := fun c : Vec3 => Real.smoothTransition (2 - ‖c‖ / F.Rs)) (f := fun z : (ℝ × ℝ) × Vec3 => z.2) (p, c)
      (md_cut hR c) f2
  have t4 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => ‖z.2‖ ^ 2) (p, c) := f2.norm_sq ℝ
  have hp : 0 < 2 * Real.pi * F.θ p.1 p.2 := by positivity
  have t0 : ContDiffAt ℝ 1 (fun _ : (ℝ × ℝ) × Vec3 => 2 * Real.pi) (p, c) := contDiffAt_const
  have t0' : ContDiffAt ℝ 1 (fun _ : (ℝ × ℝ) × Vec3 => (2 : ℝ)) (p, c) := contDiffAt_const
  have t5 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => (2 * Real.pi * F.θ z.1.1 z.1.2) ^ (3 / 2 : ℝ)) (p, c) :=
    (t0.mul t2).rpow_const_of_ne hp.ne'
  have g1 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => (F.τ z.1.1 z.1.2)⁻¹) (p, c) := t1.fun_inv h1.ne'
  have g2 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => ((2 * Real.pi * F.θ z.1.1 z.1.2) ^ (3 / 2 : ℝ))⁻¹) (p, c) :=
    t5.fun_inv (Real.rpow_pos_of_pos hp _).ne'
  have g3 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => ‖z.2‖ ^ 2 / (2 * F.θ z.1.1 z.1.2)) (p, c) :=
    t4.fun_div (t0'.mul t2) (mul_pos two_pos h2).ne'
  have g4 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => Real.exp (-(‖z.2‖ ^ 2 / (2 * F.θ z.1.1 z.1.2)))) (p, c) := g3.neg.exp
  have g5 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.ψ z.1.1 z.1.2 z.2) (p, c) := t3.mul hψ
  have t6 : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => mdF ‖z.2‖ (F.τ z.1.1 z.1.2) (F.θ z.1.1 z.1.2) (F.ψ z.1.1 z.1.2 z.2)) (p, c) :=
    ((g1.mul g2).mul g4).mul g5.exp
  have hpos : ∀ᶠ z : (ℝ × ℝ) × Vec3 in 𝓝 (p, c), 0 < F.θ z.1.1 z.1.2 := t2.continuousAt.tendsto.eventually_const_lt h2
  refine t6.congr_of_eventuallyEq ?_
  filter_upwards [hpos] with z hz
  exact md_gas_eq F hz z.2

/-- The rate of `F` along a line, where only one of the two variables changes. -/
private lemma md_line {K ε x : ℝ} {q : ℕ} {τ θ g : ℝ → ℝ} {G : ℝ → ℝ} {S : ℝ} {c : Vec3} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS : 0 ≤ S) (hS1 : S ≤ 1) (hτ : DifferentiableAt ℝ τ x) (hθ : DifferentiableAt ℝ θ x) (hg : DifferentiableAt ℝ g x)
    (b1 : (2 * K)⁻¹ ≤ τ x) (b2 : (2 * K)⁻¹ ≤ θ x) (d1 : |deriv τ x| ≤ 2 * K * ε) (d2 : |deriv θ x| ≤ 2 * K * ε)
    (d3 : |deriv g x| ≤ K * ε ^ 2 * ang c ^ q) (hG : ∀ s, 0 < θ s → G s = mdF ‖c‖ (τ s) (θ s) (S * g s)) :
    |deriv G x| ≤ 15 * K ^ 3 * ε * ang c ^ (q + 2) * G x := by
  have hK2 : 0 < 2 * K := by linarith only [hK]
  have h1 : 0 < τ x := lt_of_lt_of_le (inv_pos.mpr hK2) b1
  have h2 : 0 < θ x := lt_of_lt_of_le (inv_pos.mpr hK2) b2
  have ha := md_ang c
  have hd := mdF_deriv ‖c‖ hτ.hasDerivAt hθ.hasDerivAt (hg.hasDerivAt.const_mul S) h1 h2
  have he : G =ᶠ[𝓝 x] fun s => mdF ‖c‖ (τ s) (θ s) (S * g s) := by
    filter_upwards [hθ.continuousAt.tendsto.eventually_const_lt h2] with s hs
    exact hG s hs
  rw [he.deriv_eq, hd.deriv, hG x h2]
  have hF : 0 ≤ mdF ‖c‖ (τ x) (θ x) (S * g x) := by
    have hp : 0 < 2 * Real.pi * θ x := by positivity
    have := Real.rpow_pos_of_pos hp (3 / 2 : ℝ)
    unfold mdF
    positivity
  have d3' : |S * deriv g x| ≤ K * ε ^ 2 * ang c ^ q := by
    rw [abs_mul, abs_of_nonneg hS]
    calc S * |deriv g x| ≤ 1 * |deriv g x| := mul_le_mul_of_nonneg_right hS1 (abs_nonneg _)
      _ = |deriv g x| := one_mul _
      _ ≤ _ := d3
  have hr := md_rate (q := q) hK hε hε1 ha.1 (norm_nonneg c) ha.2.1 (inv_pos.mpr h1).le (inv_le_of_inv_le₀ hK2 b1)
    (inv_pos.mpr h2).le (inv_le_of_inv_le₀ hK2 b2) d1 d2 d3'
  rw [abs_mul, abs_of_nonneg hF]
  exact (mul_le_mul_of_nonneg_left hr hF).trans_eq (mul_comm _ _)

private lemma md_gauss_le {K τ θ r : ℝ} (hK : 1 ≤ K) (b1 : (2 * K)⁻¹ ≤ τ) (b2 : (2 * K)⁻¹ ≤ θ) (b3 : θ ≤ 2 * K) :
    τ⁻¹ * ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(r ^ 2 / (2 * θ))) ≤
      2 * K * ((2 * Real.pi * (2 * K)⁻¹) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-((4 * K)⁻¹ * r ^ 2)) := by
  have hK2 : 0 < 2 * K := by linarith only [hK]
  have h1 : 0 < τ := lt_of_lt_of_le (inv_pos.mpr hK2) b1
  have h2 : 0 < θ := lt_of_lt_of_le (inv_pos.mpr hK2) b2
  have hpi := Real.pi_pos
  have p1 : 0 < 2 * Real.pi * (2 * K)⁻¹ := by positivity
  have p2 : 2 * Real.pi * (2 * K)⁻¹ ≤ 2 * Real.pi * θ := mul_le_mul_of_nonneg_left b2 (by positivity)
  have p3 := Real.rpow_pos_of_pos p1 (3 / 2 : ℝ)
  have p4 : (2 * Real.pi * (2 * K)⁻¹) ^ (3 / 2 : ℝ) ≤ (2 * Real.pi * θ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow p1.le p2 (by norm_num)
  have p5 : ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ ≤ ((2 * Real.pi * (2 * K)⁻¹) ^ (3 / 2 : ℝ))⁻¹ := inv_anti₀ p3 p4
  have p6 : 0 < ((2 * Real.pi * θ) ^ (3 / 2 : ℝ))⁻¹ := inv_pos.mpr (lt_of_lt_of_le p3 p4)
  have p7 : (4 * K)⁻¹ * r ^ 2 ≤ r ^ 2 / (2 * θ) := by
    have p0 : (4 * K)⁻¹ ≤ (2 * θ)⁻¹ := inv_anti₀ (by positivity) (by linarith only [b3])
    rw [div_eq_mul_inv]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left p0 (sq_nonneg r))
  have p8 : τ⁻¹ ≤ 2 * K := inv_le_of_inv_le₀ hK2 b1
  exact mul_le_mul (mul_le_mul p8 p5 p6.le hK2.le) (Real.exp_le_exp.mpr (neg_le_neg p7)) (Real.exp_pos _).le
    (mul_nonneg hK2.le (p6.le.trans p5))

/-- The function `F = M e^ψ` near a point of the strip: it is positive, `ψ` is bounded, and `F` and its derivatives are at most a power of `⟨c⟩` times a
Gaussian that does not depend on the point. -/
theorem pre_gas (K C₀ : ℝ) (q : ℕ) : ∃ C ≥ (1 : ℝ), ∃ β > (0 : ℝ), ∀ k : Consts, k.Same K C₀ q → ∀ (T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx), IsPre k T ε U F →
    ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ∀ c : Vec3,
      ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (p, c) ∧ 0 < F.gas p.1 p.2 c ∧ |F.ψ p.1 p.2 c| ≤ C ∧
        F.gas p.1 p.2 c ≤ C * Real.exp (-(β * ‖c‖ ^ 2)) ∧ C⁻¹ * F.maxw p.1 p.2 c ≤ F.gas p.1 p.2 c ∧ F.gas p.1 p.2 c ≤ C * F.maxw p.1 p.2 c ∧
        |deriv (fun s => F.gas s p.2 c) p.1| ≤ C * ε * ang c ^ (k.q + 2) * F.gas p.1 p.2 c ∧
        |deriv (fun z => F.gas p.1 z c) p.2| ≤ C * ε * ang c ^ (k.q + 2) * F.gas p.1 p.2 c := by
  by_cases hK : 1 ≤ K
  swap
  · refine ⟨1, le_rfl, 1, one_pos, fun k hk T ε U F hF => ?_⟩
    have h := hF.good.one_le_K
    rw [hk.1] at h
    exact absurd h hK
  have hK0 : 0 < K := by linarith only [hK]
  have hpi := Real.pi_pos
  obtain ⟨P, hP⟩ : ∃ P, P = K * 3 ^ q := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * K * ((2 * Real.pi * (2 * K)⁻¹) ^ (3 / 2 : ℝ))⁻¹ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    have := Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * (2 * K)⁻¹) (3 / 2 : ℝ)
    rw [hD]; positivity
  have hE1 : 1 ≤ Real.exp P := Real.one_le_exp hP0
  have hDE : 0 ≤ D * Real.exp P := mul_nonneg hD0 (Real.exp_pos _).le
  have hK3 : 0 ≤ 15 * K ^ 3 := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = P + Real.exp P + D * Real.exp P + 15 * K ^ 3 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith only [hC, hP0, hE1, hDE, hK3]
  have hCP : P ≤ C := by linarith only [hC, hE1, hDE, hK3]
  have hCE : Real.exp P ≤ C := by linarith only [hC, hP0, hDE, hK3]
  have hCD : D * Real.exp P ≤ C := by linarith only [hC, hP0, hE1, hK3]
  have hCK : 15 * K ^ 3 ≤ C := by linarith only [hC, hP0, hE1, hDE]
  refine ⟨C, hC1, (4 * K)⁻¹, by positivity, fun k hk T ε U F hF t ht y => ?_⟩
  obtain ⟨hkK, -, hkq⟩ := hk
  have hbτ := hF.box_τ t ht y
  have hbθ := hF.box_θ t ht y
  have h1τ := hF.first_τ t ht y
  have h1θ := hF.first_θ t ht y
  have hψn := hF.ψ_near t ht y
  have hbq := hF.hbq
  rw [hkK] at hbτ hbθ h1τ h1θ hψn
  rw [hkq] at hψn hbq
  rw [hkq]
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hRe : F.Rs = k.δ * ε ^ (-k.b) := hF.radius
  have hR : 0 < F.Rs := by rw [hRe]; exact mul_pos hF.good.δ_pos (Real.rpow_pos_of_pos hε _)
  filter_upwards [md_field (hF.smooth_τ t ht y) hK hε hbτ h1τ, md_field (hF.smooth_θ t ht y) hK hε hbθ h1θ, hψn]
    with p ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hp c
  obtain ⟨c1, c2, c3, c4⟩ := hp c
  have hK2 : 0 < 2 * K := by linarith only [hK]
  have hτ0 : 0 < F.τ p.1 p.2 := lt_of_lt_of_le (inv_pos.mpr hK2) a2.1
  have hθ0 : 0 < F.θ p.1 p.2 := lt_of_lt_of_le (inv_pos.mpr hK2) b2.1
  have hgas : F.gas p.1 p.2 c = F.maxw p.1 p.2 c * Real.exp (F.ψ p.1 p.2 c) := rfl
  have hM0 : 0 < F.maxw p.1 p.2 c := by
    have := Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * F.θ p.1 p.2) (3 / 2 : ℝ)
    rw [md_maxw_eq F hθ0]; positivity
  have hMle : F.maxw p.1 p.2 c ≤ D * Real.exp (-((4 * K)⁻¹ * ‖c‖ ^ 2)) := by
    rw [md_maxw_eq F hθ0, hD]
    exact md_gauss_le hK a2.1 b2.1 b2.2
  have hψ0 : |F.ψ₀ p.1 p.2 c| ≤ K * ε * ang c ^ q := le_trans (le_add_of_nonneg_right (norm_nonneg _)) c2
  have hψ : |F.ψ p.1 p.2 c| ≤ P := by
    have h : F.ψ p.1 p.2 c = Real.smoothTransition (2 - ‖c‖ / (k.δ * ε ^ (-k.b))) * F.ψ₀ p.1 p.2 c := by
      rw [← hRe]; rfl
    rw [h, hP]
    exact md_psi hK hF.good.b_pos.le hbq (Set.mem_Ioc.mpr ⟨hε, hε1⟩) hF.good.δ_pos hF.good.δ_le c hψ0
  have hψ' := abs_le.mp hψ
  have hexp1 : Real.exp (F.ψ p.1 p.2 c) ≤ Real.exp P := Real.exp_le_exp.mpr hψ'.2
  have hexp2 : C⁻¹ ≤ Real.exp (F.ψ p.1 p.2 c) := by
    calc C⁻¹ ≤ (Real.exp P)⁻¹ := inv_anti₀ (Real.exp_pos _) hCE
      _ = Real.exp (-P) := (Real.exp_neg P).symm
      _ ≤ _ := Real.exp_le_exp.mpr hψ'.1
  have hG0 : 0 < F.gas p.1 p.2 c := by rw [hgas]; exact mul_pos hM0 (Real.exp_pos _)
  have hS0 := Real.smoothTransition.nonneg (2 - ‖c‖ / F.Rs)
  have hS1 := Real.smoothTransition.le_one (2 - ‖c‖ / F.Rs)
  have hup : 15 * K ^ 3 * ε * ang c ^ (q + 2) * F.gas p.1 p.2 c ≤ C * ε * ang c ^ (q + 2) * F.gas p.1 p.2 c := by
    have hang : 0 ≤ ang c := by linarith only [(md_ang c).1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hε.le) (pow_nonneg hang _)) hG0.le
  have sτ := mix_sections (k := F.τ) (t := p.1) (y := p.2) (a1.differentiableAt one_ne_zero)
  have sθ := mix_sections (k := F.θ) (t := p.1) (y := p.2) (b1.differentiableAt one_ne_zero)
  have sψ := md_partial c1
  refine ⟨md_smooth hR a1 b1 hτ0 hθ0 c1, hG0, hψ.trans hCP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgas]
    calc F.maxw p.1 p.2 c * Real.exp (F.ψ p.1 p.2 c) ≤ (D * Real.exp (-((4 * K)⁻¹ * ‖c‖ ^ 2))) * Real.exp P :=
          mul_le_mul hMle hexp1 (Real.exp_pos _).le (mul_nonneg hD0 (Real.exp_pos _).le)
      _ = (D * Real.exp P) * Real.exp (-((4 * K)⁻¹ * ‖c‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCD (Real.exp_pos _).le
  · rw [hgas]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hexp2 hM0.le)
  · rw [hgas]
    exact (mul_le_mul_of_nonneg_left (hexp1.trans hCE) hM0.le).trans_eq (mul_comm _ _)
  · refine le_trans ?_ hup
    exact md_line (τ := fun s => F.τ s p.2) (θ := fun s => F.θ s p.2) (g := fun s => F.ψ₀ s p.2 c) (G := fun s => F.gas s p.2 c)
      hK hε hε1 hS0 hS1 sτ.1 sθ.1 sψ.1.differentiableAt a2.1 b2.1 a3 b3 c3 (fun s hs => md_gas_eq F hs c)
  · refine le_trans ?_ hup
    exact md_line (τ := fun z => F.τ p.1 z) (θ := fun z => F.θ p.1 z) (g := fun z => F.ψ₀ p.1 z c) (G := fun z => F.gas p.1 z c)
      hK hε hε1 hS0 hS1 sτ.2 sθ.2 sψ.2.differentiableAt a2.1 b2.1 a4 b4 c4 (fun z hz => md_gas_eq F hz c)

private lemma md_dom {C ε r w g d a E : ℝ} {n : ℕ} (hC : 1 ≤ C) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 ≤ r) (hw : |w| ≤ 1 + r) (hg : 0 ≤ g)
    (hgE : g ≤ C * E) (hE : 0 ≤ E) (ha : 0 ≤ a) (ha1 : a ≤ 1 + r) (hd : |d| ≤ C * ε * a ^ n * g) :
    |w * g| ≤ C ^ 2 * ((1 + r) ^ (n + 1) * E) ∧ |w * d| ≤ C ^ 2 * ((1 + r) ^ (n + 1) * E) := by
  have hr1 : 1 ≤ 1 + r := by linarith only [hr]
  have hr0 : 0 ≤ 1 + r := by linarith only [hr]
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hp : 1 ≤ (1 + r) ^ n := one_le_pow₀ hr1
  constructor
  · rw [abs_mul, abs_of_nonneg hg]
    calc |w| * g ≤ (1 + r) * (C * E) := mul_le_mul hw hgE hg hr0
      _ = (1 * 1) * (C * ((1 + r) * E)) := by ring
      _ ≤ (C * (1 + r) ^ n) * (C * ((1 + r) * E)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC hp zero_le_one hC0) (by positivity)
      _ = _ := by ring
  · rw [abs_mul]
    have h1 : C * ε * a ^ n ≤ C * 1 * (1 + r) ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hε1 hC0) (pow_le_pow_left₀ ha ha1 n) (by positivity) (by positivity)
    calc |w| * |d| ≤ (1 + r) * (C * ε * a ^ n * g) := mul_le_mul hw hd (abs_nonneg _) hr0
      _ ≤ (1 + r) * ((C * 1 * (1 + r) ^ n) * (C * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 hgE hg (by positivity)) hr0
      _ = _ := by ring

/-- The density and the mean velocity can be differentiated under the integral. -/
theorem pre_defect {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (hF : IsPre k T ε U F) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ)
    (j : Option (Fin 3)) :
    Integrable (fun c => wt j c * F.gas t y c) ∧ ContDiffAt ℝ 1 (Function.uncurry (F.defect j)) (t, y) ∧
      deriv (fun s => F.defect j s y) t = (∫ c, wt j c * deriv (fun s => F.gas s y c) t) - (if j = none then deriv (fun s => F.ρ s y) t else 0) ∧
      deriv (F.defect j t) y = (∫ c, wt j c * deriv (fun z => F.gas t z c) y) - (if j = none then deriv (F.ρ t) y else 0) := by
  obtain ⟨C, hC1, β, hβ, hall⟩ := pre_gas k.K k.C₀ k.q
  have hev := hall k ⟨rfl, rfl, rfl⟩ T ε U F hF t ht y
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  obtain ⟨i1, i2, i3, i4⟩ := md_param (G := fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) (w := wt j)
    (B := fun c => C ^ 2 * ((1 + ‖c‖) ^ (k.q + 2 + 1) * Real.exp (-(β * ‖c‖ ^ 2)))) (p₀ := (t, y))
    (md_wt_cont j) (md_int_poly _ hβ _) (by
      filter_upwards [hev] with p hp c
      obtain ⟨e1, e2, -, e4, -, -, e7, e8⟩ := hp c
      have hpar := md_partial e1
      have ha := md_ang c
      have ha0 : 0 ≤ ang c := by linarith only [ha.1]
      rw [← hpar.1.deriv, ← hpar.2.deriv]
      have m1 := md_dom hC1 hε.le hε1 (norm_nonneg c) (md_wt j c) e2.le e4 (Real.exp_pos _).le ha0 ha.2.2 e7
      have m2 := md_dom hC1 hε.le hε1 (norm_nonneg c) (md_wt j c) e2.le e4 (Real.exp_pos _).le ha0 ha.2.2 e8
      exact ⟨e1, m1.1, m1.2, m2.2⟩)
  have hcd : ∀ c, ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) ((t, y), c) := fun c => (hev.self_of_nhds c).1
  have j3 : (∫ c, wt j c * fderiv ℝ (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) ((t, y), c) ((1, 0), 0)) =
      ∫ c, wt j c * deriv (fun s => F.gas s y c) t := by
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    exact congrArg (fun a => wt j c * a) (md_partial (hcd c)).1.deriv.symm
  have j4 : (∫ c, wt j c * fderiv ℝ (fun z : (ℝ × ℝ) × Vec3 => F.gas z.1.1 z.1.2 z.2) ((t, y), c) ((0, 1), 0)) =
      ∫ c, wt j c * deriv (fun z => F.gas t z c) y := by
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    exact congrArg (fun a => wt j c * a) (md_partial (hcd c)).2.deriv.symm
  have i2' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => ∫ c, wt j c * F.gas p.1 p.2 c) (t, y) := i2
  have i3' : HasDerivAt (fun s => ∫ c, wt j c * F.gas s y c) (∫ c, wt j c * deriv (fun s => F.gas s y c) t) t := i3.congr_deriv j3
  have i4' : HasDerivAt (fun z => ∫ c, wt j c * F.gas t z c) (∫ c, wt j c * deriv (fun z => F.gas t z c) y) y := i4.congr_deriv j4
  clear i2 i3 i4 j3 j4
  refine ⟨i1, ?_⟩
  have hτ0 : F.τ t y ≠ 0 := by
    have h1 := hF.good.one_le_K
    exact (lt_of_lt_of_le (inv_pos.mpr (by linarith only [h1])) (hF.box_τ t ht y).1).ne'
  have hτ1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => F.τ p.1 p.2) (t, y) := (hF.smooth_τ t ht y).of_le one_le_two
  have hρ : ContDiffAt ℝ 1 (Function.uncurry F.ρ) (t, y) := by
    have h : Function.uncurry F.ρ = fun p : ℝ × ℝ => (F.τ p.1 p.2)⁻¹ := rfl
    rw [h]
    exact hτ1.fun_inv hτ0
  have sρ := mix_sections (k := F.ρ) (t := t) (y := y) (hρ.differentiableAt one_ne_zero)
  cases j with
  | none =>
    have hdef : ∀ s z, F.defect none s z = (∫ c, wt none c * F.gas s z c) - F.ρ s z := fun s z => by
      have h : F.defect none s z = (∫ c, wt none c * F.gas s z c) - (if (none : Option (Fin 3)) = none then F.ρ s z else 0) := rfl
      rw [h, if_pos rfl]
    refine ⟨?_, ?_, ?_⟩
    · have h : Function.uncurry (F.defect none) = fun p : ℝ × ℝ => (∫ c, wt none c * F.gas p.1 p.2 c) - Function.uncurry F.ρ p :=
        funext fun p => hdef p.1 p.2
      rw [h]
      exact i2'.sub hρ
    · have h : (fun s => F.defect none s y) = fun s => (∫ c, wt none c * F.gas s y c) - F.ρ s y := funext fun s => hdef s y
      rw [h, if_pos rfl]
      exact (i3'.fun_sub sρ.1.hasDerivAt).deriv
    · have h : F.defect none t = fun z => (∫ c, wt none c * F.gas t z c) - F.ρ t z := funext fun z => hdef t z
      rw [h, if_pos rfl]
      exact (i4'.fun_sub sρ.2.hasDerivAt).deriv
  | some i =>
    have hdef : ∀ s z, F.defect (some i) s z = ∫ c, wt (some i) c * F.gas s z c := fun s z => by
      have h : F.defect (some i) s z = (∫ c, wt (some i) c * F.gas s z c) - (if some i = none then F.ρ s z else 0) := rfl
      rw [h, if_neg (Option.some_ne_none i), sub_zero]
    refine ⟨?_, ?_, ?_⟩
    · have h : Function.uncurry (F.defect (some i)) = fun p : ℝ × ℝ => ∫ c, wt (some i) c * F.gas p.1 p.2 c :=
        funext fun p => hdef p.1 p.2
      rw [h]
      exact i2'
    · have h : (fun s => F.defect (some i) s y) = fun s => ∫ c, wt (some i) c * F.gas s y c := funext fun s => hdef s y
      rw [h, if_neg (Option.some_ne_none i), sub_zero]
      exact i3'.deriv
    · have h : F.defect (some i) t = fun z => ∫ c, wt (some i) c * F.gas t z c := funext fun z => hdef t z
      rw [h, if_neg (Option.some_ne_none i), sub_zero]
      exact i4'.deriv

end HilbertExpansion

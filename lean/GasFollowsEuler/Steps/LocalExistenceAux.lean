-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Proofs.PartA_Main

public import BoltzmannRelaxation.Proofs.PartG

public import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Carleman's representation of the gain term

The representation that Zhu cites is proved here, so that the local existence of solutions needs no cited theorem.
-/

namespace GasFollowsEuler.LocalAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Integrals in one variable -/

lemma half_angle (K : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (-1 : ℝ) 1, K u) = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * t) * K (2 * t ^ 2 - 1) := by
  have himg : (fun t : ℝ => 2 * t ^ 2 - 1) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      constructor <;> nlinarith [ht.1, ht.2]
    · intro hu
      have h0 : 0 < (u + 1) / 2 := by linarith [hu.1]
      refine ⟨Real.sqrt ((u + 1) / 2), ⟨Real.sqrt_pos.mpr h0, ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos]; linarith [hu.2]
      · simp only [Real.sq_sqrt h0.le]; ring
  have hinj : InjOn (fun t : ℝ => 2 * t ^ 2 - 1) (Ioo (0 : ℝ) 1) := by
    intro s hs t ht h
    have h1 : s ^ 2 = t ^ 2 := by simp only at h; linarith
    exact (pow_left_inj₀ hs.1.le ht.1.le (by norm_num)).mp h1
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => 2 * t ^ 2 - 1) (4 * t) (Ioo (0 : ℝ) 1) t := by
    intro t _
    have h := (((hasDerivAt_id t).pow 2).const_mul 2).sub_const 1
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp; ring
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj K
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [abs_of_pos (by linarith [ht.1] : 0 < 4 * t)]

lemma pos_part_Ioo (J : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (4 * t) * J t) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * t) * J t := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  by_cases h0 : 0 < t
  · by_cases h1 : t < 1
    · rw [indicator_of_mem (show t ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, h1⟩),
        indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨h0, h1⟩)]
    · rw [indicator_of_notMem (show t ∉ Ioo (-1 : ℝ) 1 from fun h => h1 h.2),
        indicator_of_notMem (show t ∉ Ioo (0 : ℝ) 1 from fun h => h1 h.2)]
  · rw [indicator_of_notMem (s := Ioo (0 : ℝ) 1) fun h => h0 h.1]
    by_cases h : t ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem h, ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    · rw [indicator_of_notMem h]

lemma quarter_scale {s : ℝ} (hs : 0 < s) (a b : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ 3 * u) * (a (s * u) * b (s * Real.sqrt (1 - u ^ 2)))) =
      ∫⁻ x in Ioo (0 : ℝ) s, ENNReal.ofReal (s * x) * (a x * b (Real.sqrt (s ^ 2 - x ^ 2))) := by
  have himg : (fun u : ℝ => s * u) '' Ioo (0 : ℝ) 1 = Ioo 0 s := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mul_pos hs hu.1, by nlinarith [hu.2]⟩
    · intro hx
      refine ⟨x / s, ⟨div_pos hx.1 hs, (div_lt_one hs).mpr hx.2⟩, ?_⟩
      simp only; field_simp
  have hinj : InjOn (fun u : ℝ => s * u) (Ioo (0 : ℝ) 1) := fun u _ t _ h =>
    mul_left_cancel₀ hs.ne' h
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ => s * u) s (Ioo (0 : ℝ) 1) u := by
    intro u _
    have h := (hasDerivAt_id u).const_mul s
    exact (h.congr_deriv (mul_one s)).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj
    (fun x => ENNReal.ofReal (s * x) * (a x * b (Real.sqrt (s ^ 2 - x ^ 2))))
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have h1 : Real.sqrt (s ^ 2 - (s * u) ^ 2) = s * Real.sqrt (1 - u ^ 2) := by
    rw [show s ^ 2 - (s * u) ^ 2 = s ^ 2 * (1 - u ^ 2) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  simp only [h1, abs_of_pos hs]
  rw [← mul_assoc (ENNReal.ofReal s), ← ENNReal.ofReal_mul hs.le]
  congr 2; ring

lemma quarter_shift {x : ℝ} (hx : 0 < x) (c : ℝ≥0∞) (b : ℝ → ℝ≥0∞) (hb : Measurable b) :
    (∫⁻ s in Ioi x, ENNReal.ofReal (s * x) * (c * b (Real.sqrt (s ^ 2 - x ^ 2)))) =
      ENNReal.ofReal x * c * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal y * b y := by
  have hpos : ∀ y : ℝ, 0 < x ^ 2 + y ^ 2 := fun y => by positivity
  have himg : (fun y : ℝ => Real.sqrt (x ^ 2 + y ^ 2)) '' Ioi (0 : ℝ) = Ioi x := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : 0 < y := hy
      exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    · intro hs
      have hs' : x < s := hs
      have h0 : 0 < s ^ 2 - x ^ 2 := by nlinarith
      refine ⟨Real.sqrt (s ^ 2 - x ^ 2), Real.sqrt_pos.mpr h0, ?_⟩
      simp only [Real.sq_sqrt h0.le]
      rw [show x ^ 2 + (s ^ 2 - x ^ 2) = s ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hinj : InjOn (fun y : ℝ => Real.sqrt (x ^ 2 + y ^ 2)) (Ioi (0 : ℝ)) := by
    intro y hy t ht h
    have hy' : 0 < y := hy
    have ht' : 0 < t := ht
    have h1 := (Real.sqrt_inj (hpos y).le (hpos t).le).mp h
    exact (pow_left_inj₀ hy'.le ht'.le (by norm_num)).mp (by linarith : y ^ 2 = t ^ 2)
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ => Real.sqrt (x ^ 2 + y ^ 2))
      (y / Real.sqrt (x ^ 2 + y ^ 2)) (Ioi (0 : ℝ)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => x ^ 2 + y ^ 2) (2 * y) y := by
      have h2 := ((hasDerivAt_id y).pow 2).const_add (x ^ 2)
      refine h2.congr_deriv ?_
      simp
    refine ((h1.sqrt (hpos y).ne').congr_deriv ?_).hasDerivWithinAt
    field_simp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun s => ENNReal.ofReal (s * x) * (c * b (Real.sqrt (s ^ 2 - x ^ 2))))
  rw [himg] at h
  rw [h, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 0 < y := hy
  have hS : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (hpos y)
  have h1 : Real.sqrt (Real.sqrt (x ^ 2 + y ^ 2) ^ 2 - x ^ 2) = y := by
    rw [Real.sq_sqrt (hpos y).le, show x ^ 2 + y ^ 2 - x ^ 2 = y ^ 2 by ring, Real.sqrt_sq hy'.le]
  simp only [h1, abs_of_pos (div_pos hy' hS)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos hy' hS).le,
    show y / Real.sqrt (x ^ 2 + y ^ 2) * (Real.sqrt (x ^ 2 + y ^ 2) * x) = x * y by field_simp,
    ENNReal.ofReal_mul hx.le]
  ring

/-- Polar coordinates in the quadrant. -/
lemma quarter_polar (a b : ℝ → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (s ^ 3 * u) * (a (s * u) * b (s * Real.sqrt (1 - u ^ 2)))) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal x * a x * (ENNReal.ofReal y * b y) := by
  let G : ℝ → ℝ → ℝ≥0∞ := fun s x => ENNReal.ofReal (s * x) * (a x * b (Real.sqrt (s ^ 2 - x ^ 2)))
  let D : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have hGm : Measurable (fun q : ℝ × ℝ => G q.1 q.2) := by simp only [G]; fun_prop
  have h1 : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (s ^ 3 * u) * (a (s * u) * b (s * Real.sqrt (1 - u ^ 2)))) =
      ∫⁻ s : ℝ, ∫⁻ x : ℝ, D.indicator (fun q => G q.1 q.2) (s, x) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), quarter_scale hs, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Ioo 0 s
      · rw [indicator_of_mem hx, indicator_of_mem (show (s, x) ∈ D from hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (show (s, x) ∉ D from hx)]
    · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
      symm
      rw [lintegral_eq_zero_iff' (by
        exact ((hGm.indicator hD).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      refine Eventually.of_forall fun x => ?_
      exact indicator_of_notMem (fun h : (s, x) ∈ D => hs (h.1.trans h.2)) _
  rw [h1, lintegral_lintegral_swap (f := fun s x => D.indicator (fun q => G q.1 q.2) (s, x))
    (hGm.indicator hD).aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), lintegral_const_mul _ (by fun_prop),
      ← quarter_shift hx (a x) b hb, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : x < s
    · rw [indicator_of_mem (show s ∈ Ioi x from hs), indicator_of_mem (show (s, x) ∈ D from ⟨hx, hs⟩)]
    · rw [indicator_of_notMem (show s ∉ Ioi x from hs), indicator_of_notMem (fun h : (s, x) ∈ D => hs h.2)]
  · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    rw [lintegral_eq_zero_iff' (by
      exact ((hGm.indicator hD).comp (measurable_id.prodMk measurable_const)).aemeasurable)]
    refine Eventually.of_forall fun s => ?_
    exact indicator_of_notMem (fun h : (s, x) ∈ D => hx h.1) _

/-! ### Pairs of points of the sphere -/

lemma sphere_norm (e : Sphere2) : ‖e.1‖ = 1 := by simp

lemma frame_inner (ω : Sphere2) (θ s t : ℝ) :
    inner ℝ ω.1 (s • orthoDir ω θ + t • ω.1) = t := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, orthoDir_inner_eq_zero,
    real_inner_self_eq_norm_sq, sphere_norm]
  ring

/-- The reflection `σ = 2 (e·ω) ω - e`. -/
lemma sphere_reflect (e : Sphere2) (K : Vec3 → ℝ≥0∞) (hK : Measurable K) :
    (∫⁻ σ : Sphere2, K σ.1 ∂sphereArea) =
      ∫⁻ ω : Sphere2, ENNReal.ofReal (4 * inner ℝ e.1 ω.1) * K ((2 * inner ℝ e.1 ω.1) • ω.1 - e.1) ∂sphereArea := by
  have hm : Measurable (fun x : Vec3 => ENNReal.ofReal (4 * inner ℝ e.1 x) * K ((2 * inner ℝ e.1 x) • x - e.1)) := by
    fun_prop
  rw [sphereArea_around e K hK, sphereArea_around e _ hm, half_angle]
  simp only [frame_inner]
  have h1 : ∀ t : ℝ, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (4 * t) *
      K ((2 * t) • (Real.sqrt (1 - t ^ 2) • orthoDir e θ + t • e.1) - e.1)) =
      ENNReal.ofReal (4 * t) * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        K ((2 * t) • (Real.sqrt (1 - t ^ 2) • orthoDir e θ + t • e.1) - e.1) := fun t =>
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp only [h1]
  rw [pos_part_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h2 : Real.sqrt (1 - (2 * t ^ 2 - 1) ^ 2) = 2 * t * Real.sqrt (1 - t ^ 2) := by
    rw [show 1 - (2 * t ^ 2 - 1) ^ 2 = (2 * t) ^ 2 * (1 - t ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith [ht.1])]
  simp only [h2]
  congr 1
  refine lintegral_congr fun θ => ?_
  congr 1
  rw [smul_add, smul_smul, smul_smul, sub_smul, one_smul, add_sub_assoc]
  congr 3
  ring

lemma sphere_pair (F : Vec3 → Vec3 → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ e : Sphere2, ∫⁻ σ : Sphere2, F ((1 / 2 : ℝ) • (e.1 + σ.1)) ((1 / 2 : ℝ) • (e.1 - σ.1)) ∂sphereArea ∂sphereArea) =
      ∫⁻ ω : Sphere2, (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * u) * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        F (u • ω.1) (Real.sqrt (1 - u ^ 2) • orthoDir ω θ)) ∂sphereArea := by
  have hF' : ∀ {X : Type} [MeasurableSpace X] {a b : X → Vec3}, Measurable a → Measurable b →
      Measurable (fun x => F (a x) (b x)) := fun ha hb => hF.comp (ha.prodMk hb)
  have h1 : ∀ e : Sphere2,
      (∫⁻ σ : Sphere2, F ((1 / 2 : ℝ) • (e.1 + σ.1)) ((1 / 2 : ℝ) • (e.1 - σ.1)) ∂sphereArea) =
      ∫⁻ ω : Sphere2, ENNReal.ofReal (4 * inner ℝ e.1 ω.1) *
        F ((inner ℝ e.1 ω.1) • ω.1) (e.1 - (inner ℝ e.1 ω.1) • ω.1) ∂sphereArea := by
    intro e
    rw [sphere_reflect e (fun x => F ((1 / 2 : ℝ) • (e.1 + x)) ((1 / 2 : ℝ) • (e.1 - x)))
      (hF' (by fun_prop) (by fun_prop))]
    refine lintegral_congr fun ω => ?_
    have h2 : (1 / 2 : ℝ) • (e.1 + ((2 * inner ℝ e.1 ω.1) • ω.1 - e.1)) = (inner ℝ e.1 ω.1) • ω.1 := by
      rw [add_sub_cancel, smul_smul, ← mul_assoc]; norm_num
    have h3 : (1 / 2 : ℝ) • (e.1 - ((2 * inner ℝ e.1 ω.1) • ω.1 - e.1)) = e.1 - (inner ℝ e.1 ω.1) • ω.1 := by
      rw [show e.1 - ((2 * inner ℝ e.1 ω.1) • ω.1 - e.1) = (2 : ℝ) • e.1 - (2 * inner ℝ e.1 ω.1) • ω.1 by
        rw [two_smul]; abel, smul_sub, smul_smul, smul_smul, ← mul_assoc]
      norm_num
    rw [h2, h3]
  simp only [h1]
  have hm : Measurable (fun q : Sphere2 × Sphere2 => ENNReal.ofReal (4 * inner ℝ q.1.1 q.2.1) *
      F ((inner ℝ q.1.1 q.2.1) • q.2.1) (q.1.1 - (inner ℝ q.1.1 q.2.1) • q.2.1)) := by
    have hi : Measurable (fun q : Sphere2 × Sphere2 => (inner ℝ q.1.1 q.2.1 : ℝ)) := by fun_prop
    exact (hi.const_mul 4).ennreal_ofReal.mul (hF' (by fun_prop) (by fun_prop))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hm2 : Measurable (fun x : Vec3 => ENNReal.ofReal (4 * inner ℝ x ω.1) *
      F ((inner ℝ x ω.1) • ω.1) (x - (inner ℝ x ω.1) • ω.1)) :=
    (by fun_prop : Measurable fun x : Vec3 => ENNReal.ofReal (4 * inner ℝ x ω.1)).mul
      (hF' (by fun_prop) (by fun_prop))
  rw [sphereArea_around ω _ hm2, ← pos_part_Ioo]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  have h4 : inner ℝ (Real.sqrt (1 - u ^ 2) • orthoDir ω θ + u • ω.1) ω.1 = u := by
    rw [real_inner_comm]; exact frame_inner ω θ _ u
  rw [h4, add_sub_cancel_right]

/-! ### Carleman's representation -/

/-- The integrand in the coordinates of the representation. -/
noncomputable def carlF (G H : Vec3 → ℝ≥0∞) (v : Vec3) (s : ℝ) (x y : Vec3) : ℝ≥0∞ :=
  G (v + s • x) * H (v + s • y)

lemma carl_inner {G H : Vec3 → ℝ≥0∞} (v : Vec3) (ω : Sphere2) {s : ℝ} (hs : 0 < s) :
    (∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - (v + s • ω.1)‖ *
      (G (vPost v (v + s • ω.1) σ.1) * H (wPost v (v + s • ω.1) σ.1)) ∂sphereProb) =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ * (ENNReal.ofReal s * ∫⁻ σ : Sphere2,
        carlF G H v s ((1 / 2 : ℝ) • (ω.1 + σ.1)) ((1 / 2 : ℝ) • (ω.1 - σ.1)) ∂sphereArea) := by
  have hn : ‖v - (v + s • ω.1)‖ = s := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg hs.le]
  have h1 : ∀ σ : Sphere2, vPost v (v + s • ω.1) σ.1 = v + s • ((1 / 2 : ℝ) • (ω.1 + σ.1)) := by
    intro σ
    unfold vPost
    rw [hn]
    module
  have h2 : ∀ σ : Sphere2, wPost v (v + s • ω.1) σ.1 = v + s • ((1 / 2 : ℝ) • (ω.1 - σ.1)) := by
    intro σ
    unfold wPost
    rw [hn]
    module
  simp only [hn, h1, h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold sphereProb carlF
  rw [lintegral_smul_measure, sphereArea_univ_eq, smul_eq_mul]
  ring

lemma carl_polar {G H : Vec3 → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) (v : Vec3) :
    (∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (G (vPost v w σ.1) * H (wPost v w σ.1)) ∂sphereProb) =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ * ∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 3) *
        ∫⁻ σ : Sphere2, carlF G H v s ((1 / 2 : ℝ) • (ω.1 + σ.1)) ((1 / 2 : ℝ) • (ω.1 - σ.1)) ∂sphereArea)
          ∂sphereArea := by
  let T : Vec3 → ℝ≥0∞ := fun w =>
    ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ * (G (vPost v w σ.1) * H (wPost v w σ.1)) ∂sphereProb
  have hTm : Measurable T := by
    have h : Measurable (fun q : Vec3 × Sphere2 =>
        ENNReal.ofReal ‖v - q.1‖ * (G (vPost v q.1 q.2.1) * H (wPost v q.1 q.2.1))) := by
      have h1 : Measurable (fun q : Vec3 × Sphere2 => vPost v q.1 q.2.1) := by unfold vPost; fun_prop
      have h2 : Measurable (fun q : Vec3 × Sphere2 => wPost v q.1 q.2.1) := by unfold wPost; fun_prop
      exact (by fun_prop : Measurable fun q : Vec3 × Sphere2 => ENNReal.ofReal ‖v - q.1‖).mul
        ((hG.comp h1).mul (hH.comp h2))
    exact h.lintegral_prod_right'
  have h1 : ∀ w, T w = (ENNReal.ofReal ‖v - w‖ * T w) / ENNReal.ofReal ‖v - w‖ := by
    intro w
    by_cases h0 : ‖v - w‖ = 0
    · have : T w = 0 := by
        simp only [T, h0, ENNReal.ofReal_zero, zero_mul, lintegral_zero]
      rw [this, mul_zero, ENNReal.zero_div]
    · have hp : 0 < ‖v - w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  change (∫⁻ w, T w) = _
  rw [lintegral_congr h1, lintegral_div_norm_eq_sphere_radial v (fun w => ENNReal.ofReal ‖v - w‖ * T w)
    ((by fun_prop : Measurable fun w : Vec3 => ENNReal.ofReal ‖v - w‖).mul hTm),
    ← lintegral_const_mul' _ _ (by
      exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_const_mul' _ _ (by
      exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  have hn : ‖v - (v + s • ω.1)‖ = s := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg hs'.le]
  simp only [T]
  rw [carl_inner v ω hs', hn, show s ^ 3 = s * (s * s) by ring, ENNReal.ofReal_mul hs'.le,
    ENNReal.ofReal_mul hs'.le]
  ring

lemma carl_meas {G H : Vec3 → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) (v : Vec3)
    {X : Type*} [MeasurableSpace X] {s : X → ℝ} {x y : X → Vec3} (hs : Measurable s) (hx : Measurable x)
    (hy : Measurable y) : Measurable (fun k => carlF G H v (s k) (x k) (y k)) := by
  unfold carlF
  exact (hG.comp (by fun_prop)).mul (hH.comp (by fun_prop))

lemma swap_four {M : ℝ → Sphere2 → ℝ → ℝ → ℝ≥0∞}
    (hM : Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ => M k.1.1.1 k.1.1.2 k.1.2 k.2)) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ ω : Sphere2, (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
      M s ω u θ) ∂sphereArea) =
      ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) 1,
        M s ω u θ) ∂sphereArea := by
  have hM' : ∀ {X : Type} [MeasurableSpace X] {s : X → ℝ} {ω : X → Sphere2} {u θ : X → ℝ}, Measurable s →
      Measurable ω → Measurable u → Measurable θ → Measurable (fun x => M (s x) (ω x) (u x) (θ x)) :=
    fun hs hω hu hθ => hM.comp (((hs.prodMk hω).prodMk hu).prodMk hθ)
  have h2 : Measurable (fun q : (ℝ × Sphere2) × ℝ => ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), M q.1.1 q.1.2 q.2 θ) :=
    hM.lintegral_prod_right'
  have h2' : Measurable (fun q : ℝ × Sphere2 => ∫⁻ u in Ioo (0 : ℝ) 1,
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), M q.1 q.2 u θ) :=
    h2.lintegral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))
  rw [lintegral_lintegral_swap (f := fun (s : ℝ) (ω : Sphere2) => ∫⁻ u in Ioo (0 : ℝ) 1,
    ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), M s ω u θ) h2'.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have h3 : ∀ s : ℝ, (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), M s ω u θ) =
      ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ u in Ioo (0 : ℝ) 1, M s ω u θ := fun s =>
    lintegral_lintegral_swap (f := fun u θ => M s ω u θ)
      (hM' measurable_const measurable_const measurable_fst measurable_snd).aemeasurable
  simp only [h3]
  have h4 : Measurable (fun k : (ℝ × ℝ) × ℝ => M k.1.1 ω k.2 k.1.2) :=
    hM' (by fun_prop) measurable_const (by fun_prop) (by fun_prop)
  have h5 : Measurable (fun k : ℝ × ℝ => ∫⁻ u in Ioo (0 : ℝ) 1, M k.1 ω u k.2) :=
    h4.lintegral_prod_right' (ν := volume.restrict (Ioo (0 : ℝ) 1))
  exact lintegral_lintegral_swap (f := fun s θ => ∫⁻ u in Ioo (0 : ℝ) 1, M s ω u θ) h5.aemeasurable

/-- The integrand in the coordinates `(s, ω, u, θ)`. -/
noncomputable def carlM (G H : Vec3 → ℝ≥0∞) (v : Vec3) (s : ℝ) (ω : Sphere2) (u θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ 3) * (ENNReal.ofReal (4 * u) *
    carlF G H v s (u • ω.1) (Real.sqrt (1 - u ^ 2) • orthoDir ω θ))

lemma carlM_meas_flat {G H : Vec3 → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) (v : Vec3) :
    Measurable (fun q : ℝ × Vec3 × ℝ × Vec3 => ENNReal.ofReal (q.1 ^ 3) * (ENNReal.ofReal (4 * q.2.2.1) *
      (G (v + q.1 • (q.2.2.1 • q.2.1)) * H (v + q.1 • (Real.sqrt (1 - q.2.2.1 ^ 2) • q.2.2.2))))) := by
  have h1 : Measurable (fun q : ℝ × Vec3 × ℝ × Vec3 => v + q.1 • (q.2.2.1 • q.2.1)) := by fun_prop
  have h2 : Measurable (fun q : ℝ × Vec3 × ℝ × Vec3 => v + q.1 • (Real.sqrt (1 - q.2.2.1 ^ 2) • q.2.2.2)) := by
    fun_prop
  have h3 : Measurable (fun q : ℝ × Vec3 × ℝ × Vec3 => ENNReal.ofReal (q.1 ^ 3)) := by fun_prop
  have h4 : Measurable (fun q : ℝ × Vec3 × ℝ × Vec3 => ENNReal.ofReal (4 * q.2.2.1)) := by fun_prop
  exact h3.mul (h4.mul ((hG.comp h1).mul (hH.comp h2)))

lemma carlM_meas {G H : Vec3 → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) (v : Vec3) :
    Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ => carlM G H v k.1.1.1 k.1.1.2 k.1.2 k.2) := by
  have hs : Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ => k.1.1.1) := measurable_fst.fst.fst
  have hω : Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ => k.1.1.2) := measurable_fst.fst.snd
  have hu : Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ => k.1.2) := measurable_fst.snd
  have hθ : Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ => k.2) := measurable_snd
  have horth : Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ => orthoDir k.1.1.2 k.2) := by
    have h := measurable_orthoDir.comp (hω.prodMk hθ)
    exact h
  have hc : Measurable (fun k : ((ℝ × Sphere2) × ℝ) × ℝ =>
      ((k.1.1.1, (k.1.1.2.1, (k.1.2, orthoDir k.1.1.2 k.2))) : ℝ × Vec3 × ℝ × Vec3)) :=
    hs.prodMk (hω.subtypeVal.prodMk (hu.prodMk horth))
  have h := (carlM_meas_flat hG hH v).comp hc
  exact h

lemma carl_radius {G H : Vec3 → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) (v : Vec3) (s : ℝ) :
    (∫⁻ ω : Sphere2, ENNReal.ofReal (s ^ 3) *
      (∫⁻ σ : Sphere2, carlF G H v s ((1 / 2 : ℝ) • (ω.1 + σ.1)) ((1 / 2 : ℝ) • (ω.1 - σ.1)) ∂sphereArea)
        ∂sphereArea) =
      ∫⁻ ω : Sphere2, (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        carlM G H v s ω u θ) ∂sphereArea := by
  have hF : Measurable (Function.uncurry (carlF G H v s)) :=
    carl_meas hG hH v measurable_const measurable_fst measurable_snd
  have h := sphere_pair (carlF G H v s) hF
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

lemma carl_frame {G H : Vec3 → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) (v : Vec3) :
    (∫⁻ ω : Sphere2, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 3) *
        ∫⁻ σ : Sphere2, carlF G H v s ((1 / 2 : ℝ) • (ω.1 + σ.1)) ((1 / 2 : ℝ) • (ω.1 - σ.1)) ∂sphereArea)
          ∂sphereArea) =
      ENNReal.ofReal 4 * ∫⁻ ω : Sphere2, (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ 3 * u) *
          (G (v + (s * u) • ω.1) * H (v + (s * Real.sqrt (1 - u ^ 2)) • orthoDir ω θ))) ∂sphereArea := by
  -- the pairs of points of the sphere for a fixed radius
  have hA0 : Measurable (fun k : (Sphere2 × ℝ) × Sphere2 =>
      carlF G H v k.1.2 ((1 / 2 : ℝ) • (k.1.1.1 + k.2.1)) ((1 / 2 : ℝ) • (k.1.1.1 - k.2.1))) :=
    carl_meas hG hH v (by fun_prop) (by fun_prop) (by fun_prop)
  have hA1 : Measurable (fun q : Sphere2 × ℝ => ∫⁻ σ : Sphere2,
      carlF G H v q.2 ((1 / 2 : ℝ) • (q.1.1 + σ.1)) ((1 / 2 : ℝ) • (q.1.1 - σ.1)) ∂sphereArea) :=
    hA0.lintegral_prod_right'
  have hA : Measurable (fun q : Sphere2 × ℝ => ENNReal.ofReal (q.2 ^ 3) *
      ∫⁻ σ : Sphere2, carlF G H v q.2 ((1 / 2 : ℝ) • (q.1.1 + σ.1)) ((1 / 2 : ℝ) • (q.1.1 - σ.1)) ∂sphereArea) :=
    (by fun_prop : Measurable fun q : Sphere2 × ℝ => ENNReal.ofReal (q.2 ^ 3)).mul hA1
  rw [lintegral_lintegral_swap (f := fun (ω : Sphere2) (s : ℝ) => ENNReal.ofReal (s ^ 3) *
      ∫⁻ σ : Sphere2, carlF G H v s ((1 / 2 : ℝ) • (ω.1 + σ.1)) ((1 / 2 : ℝ) • (ω.1 - σ.1)) ∂sphereArea)
      hA.aemeasurable, lintegral_congr (carl_radius hG hH v), swap_four (carlM_meas hG hH v),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun θ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  unfold carlM carlF
  rw [smul_smul, smul_smul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ s ^ 3)]
  ring

/-- **Carleman's representation** of the gain term. -/
theorem carleman_holds : ZhuCarlemanZ5 := by
  intro g h hgm hhm hg hh v
  let G : Vec3 → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  let H : Vec3 → ℝ≥0∞ := fun x => ENNReal.ofReal (h x)
  have hG : Measurable G := hgm.ennreal_ofReal
  have hH : Measurable H := hhm.ennreal_ofReal
  have horth := measurable_orthoDir
  have h1 : QplusENN g h v = ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
      ENNReal.ofReal ‖v - w‖ * (G (vPost v w σ.1) * H (wPost v w σ.1)) ∂sphereProb := by
    unfold QplusENN
    refine lintegral_congr fun w => lintegral_congr fun σ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (hg _)]
  have hc : (ENNReal.ofReal (4 * Real.pi))⁻¹ * ENNReal.ofReal 4 = ENNReal.ofReal (1 / Real.pi) := by
    have hpi := Real.pi_pos
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [h1, carl_polar hG hH, carl_frame hG hH, ← mul_assoc, hc]
  congr 1
  refine lintegral_congr fun ω => lintegral_congr fun θ => ?_
  rw [quarter_polar (fun x => G (v + x • ω.1)) (fun y => H (v + y • orthoDir ω θ))
    (hG.comp (by fun_prop)) (hH.comp (by fun_prop))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hs' : 0 < s := hs
  have hr' : 0 < r := hr
  simp only [G, H]
  rw [ENNReal.ofReal_mul (mul_nonneg hs'.le (hg _)), ENNReal.ofReal_mul hs'.le, ENNReal.ofReal_mul hr'.le]

end GasFollowsEuler.LocalAux

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartA_Main

@[expose] public section

/-!
# Collision integrals for one time and one point

The estimates of Zhu's Lemmas 3.1 and 3.2 that are local in `(t, x)`: `h` is a function of the velocity, `g` a Gaussian with
`g g_* = g' g'_*`, and `(h - 2 g)_+` is the part of `h` above twice the Gaussian.
-/

namespace GasFollowsEuler

namespace StripTools

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Notation -/

/-- Both velocities before the collision and the direction. -/
abbrev Coll := (Vec3 × Vec3) × Sphere2

/-- The first velocity. -/
def cV (q : Coll) : Vec3 := q.1.1

/-- The second velocity. -/
def cW (q : Coll) : Vec3 := q.1.2

/-- The first velocity after the collision. -/
noncomputable def cV' (q : Coll) : Vec3 := vPost q.1.1 q.1.2 q.2.1

/-- The second velocity after the collision. -/
noncomputable def cW' (q : Coll) : Vec3 := wPost q.1.1 q.1.2 q.2.1

@[fun_prop] theorem measurable_cV : Measurable cV := by unfold cV; fun_prop

@[fun_prop] theorem measurable_cW : Measurable cW := by unfold cW; fun_prop

@[fun_prop] theorem measurable_cV' : Measurable cV' := by unfold cV' vPost; fun_prop

@[fun_prop] theorem measurable_cW' : Measurable cW' := by unfold cW' wPost; fun_prop

/-- The relative speed. -/
noncomputable def cN (q : Coll) : ℝ≥0∞ := ENNReal.ofReal ‖cV q - cW q‖

@[fun_prop] theorem measurable_cN : Measurable cN := by unfold cN; fun_prop

/-- `(h - 2 g)_+`. -/
noncomputable def pos (g h : Vec3 → ℝ) (v : Vec3) : ℝ := max (h v - 2 * g v) 0

/-- `(h - g)_+`. -/
noncomputable def exc (g h : Vec3 → ℝ) (v : Vec3) : ℝ := max (h v - g v) 0

/-- `∫ |v - w| h h_*`. -/
noncomputable def collN (h : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (‖v - w‖ * (h v * h w))

/-- `∫ |v₁ - w₁| h h_*`. -/
noncomputable def coll1 (h : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - v 0| * (h v * h w))

/-- `∫ |v - w| |h' h'_* - h h_*|` for one `v`. -/
noncomputable def imbAt (h : Vec3 → ℝ) (v : Vec3) : ℝ≥0∞ := ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
  ENNReal.ofReal (‖v - w‖ * |h (vPost v w σ.1) * h (wPost v w σ.1) - h v * h w|) ∂sphereProb

/-- `∫ |v - w| |h' h'_* - h h_*|`. -/
noncomputable def imb (h : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, imbAt h v

/-- The same over the set `{h ≥ 2 g}`. -/
noncomputable def imbOn (g h : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, {v | 2 * g v ≤ h v}.indicator (imbAt h) v

/-- `∫ ⟨v⟩² (h - g)_+`. -/
noncomputable def exMass (g h : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ 2 * exc g h v)

/-- `∫ ⟨v⟩ 2 g`. -/
noncomputable def gM (g : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (ang v * (2 * g v))

/-! ### Integrals over all collisions -/

theorem iter3 {Φ : Coll → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂collMeasure = ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, Φ ((v, w), σ) ∂sphereProb := by
  rw [lintegral_prod _ hΦ.aemeasurable, lintegral_prod _ hΦ.lintegral_prod_right'.aemeasurable]

theorem iter2 {Φ : Vec3 × Vec3 → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, Φ (cV q, cW q) ∂collMeasure = ∫⁻ v : Vec3, ∫⁻ w : Vec3, Φ (v, w) := by
  rw [iter3 (Φ := fun q => Φ (cV q, cW q)) (hΦ.comp (by fun_prop))]
  refine lintegral_congr fun v => lintegral_congr fun w => ?_
  simp [cV, cW]

theorem exchange {Φ : (Vec3 × Vec3) × (Vec3 × Vec3) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, cN q * Φ ((cV q, cW q), (cV' q, cW' q)) ∂collMeasure =
      ∫⁻ q, cN q * Φ ((cV' q, cW' q), (cV q, cW q)) ∂collMeasure := by
  rw [iter3 (Φ := fun q => cN q * Φ ((cV q, cW q), (cV' q, cW' q))) (measurable_cN.mul (hΦ.comp (by fun_prop))),
    iter3 (Φ := fun q => cN q * Φ ((cV' q, cW' q), (cV q, cW q))) (measurable_cN.mul (hΦ.comp (by fun_prop)))]
  exact collision_exchange_lintegral (fun v w v' w' => Φ ((v, w), (v', w'))) hΦ

/-- `∫ |v - w| ρ₁ ρ₂_*`. -/
noncomputable def pair (ρ₁ ρ₂ : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ q, cN q * ENNReal.ofReal (ρ₁ (cV q) * ρ₂ (cW q)) ∂collMeasure

theorem pair_post {ρ₁ ρ₂ : Vec3 → ℝ} (h₁ : Measurable ρ₁) (h₂ : Measurable ρ₂) :
    ∫⁻ q, cN q * ENNReal.ofReal (ρ₁ (cV' q) * ρ₂ (cW' q)) ∂collMeasure = pair ρ₁ ρ₂ :=
  (exchange (Φ := fun p => ENNReal.ofReal (ρ₁ p.1.1 * ρ₂ p.1.2)) (by fun_prop)).symm

theorem pair_def (ρ₁ ρ₂ : Vec3 → ℝ) :
    ∫⁻ q, cN q * ENNReal.ofReal (ρ₁ (cV q) * ρ₂ (cW q)) ∂collMeasure = pair ρ₁ ρ₂ := rfl

theorem collN_eq {h : Vec3 → ℝ} (hh : Measurable h) : collN h = pair h h := by
  unfold collN pair
  rw [← iter2 (Φ := fun p => ENNReal.ofReal (‖p.1 - p.2‖ * (h p.1 * h p.2))) (by fun_prop)]
  refine lintegral_congr fun q => ?_
  rw [cN, ← ENNReal.ofReal_mul (norm_nonneg _)]

theorem pair_le {ρ₁ ρ₂ : Vec3 → ℝ} (h₁ : Measurable ρ₁) (h₂ : Measurable ρ₂) (h₁0 : ∀ v, 0 ≤ ρ₁ v) (h₂0 : ∀ v, 0 ≤ ρ₂ v) :
    pair ρ₁ ρ₂ ≤ 2 * (∫⁻ v : Vec3, ENNReal.ofReal (ang v * ρ₁ v)) * ∫⁻ v : Vec3, ENNReal.ofReal (ang v * ρ₂ v) := by
  have hang : Measurable ang := measurable_ang
  have h1 : ∀ q, cN q * ENNReal.ofReal (ρ₁ (cV q) * ρ₂ (cW q)) ≤
      2 * ENNReal.ofReal (ang (cV q) * ρ₁ (cV q)) * ENNReal.ofReal (ang (cW q) * ρ₂ (cW q)) := by
    intro q
    have h2 := norm_sub_le_two_ang_mul (cV q) (cW q)
    have h3 := mul_nonneg (h₁0 (cV q)) (h₂0 (cW q))
    have h4 := ang_pos (cV q)
    have h7 : 2 * ENNReal.ofReal (ang (cV q) * ρ₁ (cV q)) * ENNReal.ofReal (ang (cW q) * ρ₂ (cW q)) =
        ENNReal.ofReal (2 * (ang (cV q) * ρ₁ (cV q)) * (ang (cW q) * ρ₂ (cW q))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg h4.le (h₁0 _))),
        ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
    rw [h7, cN, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖cV q - cW q‖ * (ρ₁ (cV q) * ρ₂ (cW q)) ≤ (2 * ang (cV q) * ang (cW q)) * (ρ₁ (cV q) * ρ₂ (cW q)) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by ring
  refine (lintegral_mono h1).trans ?_
  rw [iter2 (Φ := fun p => 2 * ENNReal.ofReal (ang p.1 * ρ₁ p.1) * ENNReal.ofReal (ang p.2 * ρ₂ p.2)) (by fun_prop)]
  have h6 : Measurable fun v : Vec3 => ENNReal.ofReal (ang v * ρ₂ v) := by fun_prop
  simp_rw [lintegral_const_mul _ h6]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]

/-! ### Pointwise facts -/

section facts

variable {g h : Vec3 → ℝ}

theorem pos_nonneg (v : Vec3) : 0 ≤ pos g h v := le_max_right _ _

theorem exc_nonneg (v : Vec3) : 0 ≤ exc g h v := le_max_right _ _

theorem pos_le_exc (hg0 : ∀ v, 0 ≤ g v) (v : Vec3) : pos g h v ≤ exc g h v :=
  max_le_max (by linarith [hg0 v]) le_rfl

theorem le_add_pos (v : Vec3) : h v ≤ 2 * g v + pos g h v := by
  have := le_max_left (h v - 2 * g v) 0
  unfold pos; linarith

theorem pos_le (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v) (v : Vec3) : pos g h v ≤ h v :=
  max_le (by linarith [hg0 v]) (hh0 v)

@[fun_prop] theorem measurable_pos (hg : Measurable g) (hh : Measurable h) : Measurable (pos g h) := by
  unfold pos; fun_prop

/-- `h` on the set `{h ≥ 2 g}`. -/
noncomputable def big (g h : Vec3 → ℝ) : Vec3 → ℝ := {v | 2 * g v ≤ h v}.indicator h

theorem big_nonneg (hh0 : ∀ v, 0 ≤ h v) (v : Vec3) : 0 ≤ big g h v := indicator_nonneg (fun v _ => hh0 v) v

theorem measurableSet_big (hg : Measurable g) (hh : Measurable h) : MeasurableSet {v | 2 * g v ≤ h v} :=
  measurableSet_le (by fun_prop) hh

theorem measurable_big (hg : Measurable g) (hh : Measurable h) : Measurable (big g h) :=
  hh.indicator (measurableSet_big hg hh)

theorem big_le (v : Vec3) : big g h v ≤ 2 * exc g h v := by
  unfold big
  by_cases hv : v ∈ {v | 2 * g v ≤ h v}
  · rw [indicator_of_mem hv]
    have h1 : 2 * g v ≤ h v := hv
    have := le_max_left (h v - g v) 0
    unfold exc; linarith
  · rw [indicator_of_notMem hv]
    exact mul_nonneg (by norm_num) (exc_nonneg v)

theorem ang_mul_le {ρ : Vec3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hρ : ∀ v, ρ v ≤ c * exc g h v) :
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v * ρ v) ≤ ENNReal.ofReal c * exMass g h := by
  unfold exMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := one_le_ang v
  have h2 := exc_nonneg (g := g) (h := h) v
  have h3 : ang v * ρ v ≤ ang v * (c * exc g h v) := mul_le_mul_of_nonneg_left (hρ v) (by linarith)
  have h4 : ang v * (c * exc g h v) ≤ ang v ^ 2 * (c * exc g h v) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc h2)
    nlinarith
  linarith

end facts

/-! ### Sums of integrals -/

theorem lint_add {Φ Ψ : Coll → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, (Φ q + Ψ q) ∂collMeasure = (∫⁻ q, Φ q ∂collMeasure) + ∫⁻ q, Ψ q ∂collMeasure :=
  lintegral_add_left hΦ _

/-! ### The inequalities for the entropy production -/

theorem amgm {lam y z : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal |z - y| ≤ ENNReal.ofReal (lam / 4) * (ENNReal.ofReal y + ENNReal.ofReal z) +
      ENNReal.ofReal (1 / (2 * lam)) * dissipTerm y z := by
  unfold dissipTerm
  split_ifs with h1 h2
  · rw [h1.1, h1.2]; simp
  · rw [ENNReal.mul_top (by simpa using hlam)]; simp
  · push Not at h2
    obtain ⟨hy', hz'⟩ := h2
    set P := (y - z) * Real.log (y / z) with hP
    have h3 : 2 * (y - z) ^ 2 ≤ (y + z) * P := two_mul_sub_sq_le_entropy_prod hy' hz'
    have hP0 : 0 ≤ P := by
      have h4 : 0 ≤ (y + z) * P := le_trans (by positivity) h3
      exact nonneg_of_mul_nonneg_right h4 (by linarith)
    rw [← ENNReal.ofReal_add hy hz, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq ?_ (by positivity))
    have h5 : (lam / 4 * (y + z)) * (1 / (2 * lam) * P) = (y + z) * P / 8 := by field_simp; ring
    nlinarith [sq_nonneg (lam / 4 * (y + z) - 1 / (2 * lam) * P)]

theorem ratio {a y z : ℝ} (ha : 2 ≤ a) (hy : 0 ≤ y) :
    ENNReal.ofReal z ≤ ENNReal.ofReal a * ENNReal.ofReal y + ENNReal.ofReal (2 / Real.log a) * dissipTerm y z := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  rw [← ENNReal.ofReal_mul (by linarith)]
  by_cases hle : z ≤ a * y
  · exact (ENNReal.ofReal_le_ofReal hle).trans le_self_add
  push Not at hle
  have hz' : 0 < z := lt_of_le_of_lt (by positivity) hle
  unfold dissipTerm
  split_ifs with h1 h2
  · exact absurd h1.2 hz'.ne'
  · rw [ENNReal.mul_top (by simpa using div_pos two_pos hlog)]; simp
  · push Not at h2
    obtain ⟨hy', -⟩ := h2
    refine le_trans ?_ le_add_self
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.log a ≤ Real.log (z / y) := Real.log_le_log (by linarith) (by rw [le_div_iff₀ hy']; exact hle.le)
    have h4 : Real.log (y / z) = -Real.log (z / y) := by rw [← Real.log_inv, inv_div]
    have h5 : z / 2 ≤ z - y := by nlinarith
    have h6 : z / 2 * Real.log a ≤ (z - y) * Real.log (z / y) :=
      mul_le_mul h5 h3 hlog.le (by linarith)
    rw [h4]
    calc z = 2 / Real.log a * (z / 2 * Real.log a) := by field_simp
      _ ≤ 2 / Real.log a * ((z - y) * Real.log (z / y)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 2 / Real.log a * ((y - z) * -Real.log (z / y)) := by ring

@[fun_prop] theorem measurable_dissip {X : Type*} [MeasurableSpace X] {Y Z : X → ℝ} (hY : Measurable Y)
    (hZ : Measurable Z) : Measurable fun q => dissipTerm (Y q) (Z q) := by
  unfold dissipTerm
  refine Measurable.ite ((measurableSet_eq_fun hY measurable_const).inter (measurableSet_eq_fun hZ measurable_const))
    measurable_const (Measurable.ite ((measurableSet_le hY measurable_const).union (measurableSet_le hZ measurable_const))
      measurable_const ?_)
  fun_prop

theorem entProd_eq {h : Vec3 → ℝ} (hh : Measurable h) :
    ∫⁻ q, cN q * dissipTerm (h (cV q) * h (cW q)) (h (cV' q) * h (cW' q)) ∂collMeasure = 4 * entProd h := by
  rw [iter3 (by fun_prop)]
  unfold entProd
  rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rfl

theorem consts {lam : ℝ} (hlam : 0 < lam) (X Y : ℝ≥0∞) :
    ENNReal.ofReal (lam / 4) * X + ENNReal.ofReal (lam / 4) * X + ENNReal.ofReal (1 / (2 * lam)) * (4 * Y) =
      ENNReal.ofReal (lam / 2) * X + ENNReal.ofReal (2 / lam) * Y := by
  have h1 : ENNReal.ofReal (lam / 2) = ENNReal.ofReal (lam / 4) + ENNReal.ofReal (lam / 4) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have h2 : ENNReal.ofReal (2 / lam) = ENNReal.ofReal (1 / (2 * lam)) * 4 := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; norm_num
  rw [h1, h2]; ring

/-! ### The direction of the collision -/

/-- The first component of the direction. -/
noncomputable def cS (q : Coll) : ℝ≥0∞ := ENNReal.ofReal |q.2.1 0|

@[fun_prop] theorem measurable_cS : Measurable cS := by unfold cS; fun_prop

theorem cS_le (q : Coll) : cS q ≤ 1 := by
  have h1 : ‖q.2.1‖ = 1 := by simp
  have h2 : |q.2.1 0| ≤ ‖q.2.1‖ := by simpa using PiLp.norm_apply_le q.2.1 0
  rw [h1] at h2
  exact ENNReal.ofReal_le_one.mpr h2

theorem sphere_mean : ∫⁻ σ : Sphere2, ENNReal.ofReal |σ.1 0| ∂sphereProb = 1 / 2 := by
  have h0 : stdBasis 0 ≠ 0 := by
    intro h; have := stdBasis_norm 0; rw [h] at this; simp at this
  have h1 := sphere_dot_uniform (stdBasis 0) h0 (fun β => ENNReal.ofReal |β|) (by fun_prop)
  simp only [inner_stdBasis_left, stdBasis_norm, div_one] at h1
  have h2 : ∫⁻ β in Ioo (-1 : ℝ) 1, ENNReal.ofReal |β| = 1 := by
    have hi : IntervalIntegrable (fun β : ℝ => |β|) volume (-1) 1 := (continuous_abs).intervalIntegrable _ _
    rw [← ofReal_integral_eq_lintegral_ofReal (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi))
      (Eventually.of_forall fun β => abs_nonneg _), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (continuous_abs.intervalIntegrable _ _)
        (continuous_abs.intervalIntegrable _ _)]
    have h3 : ∫ β in (-1 : ℝ)..0, |β| = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun β => -β)
        (fun β hβ => by rw [uIcc_of_le (by norm_num)] at hβ; exact abs_of_nonpos hβ.2),
        intervalIntegral.integral_neg, integral_id]
      norm_num
    have h4 : ∫ β in (0 : ℝ)..1, |β| = 1 / 2 := by
      rw [intervalIntegral.integral_congr (g := fun β => β)
        (fun β hβ => by rw [uIcc_of_le (by norm_num)] at hβ; exact abs_of_nonneg hβ.1)]
      simp
    rw [h3, h4]; norm_num
  rw [h2, mul_one] at h1
  unfold sphereProb
  rw [lintegral_smul_measure, h1, sphereArea_univ_eq, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have h5 : (4 * Real.pi)⁻¹ * (2 * Real.pi) = 1 / 2 := by field_simp; norm_num
  rw [h5, ENNReal.ofReal_div_of_pos (by norm_num)]; simp

theorem half {Φ : Vec3 × Vec3 → ℝ≥0∞} (hΦ : Measurable Φ) :
    2 * ∫⁻ q, cN q * (cS q * Φ (cV q, cW q)) ∂collMeasure = ∫⁻ q, cN q * Φ (cV q, cW q) ∂collMeasure := by
  rw [iter3 (by fun_prop), iter3 (by fun_prop), ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun v => ?_
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun w => ?_
  have h1 : ∀ σ : Sphere2, cN ((v, w), σ) * (cS ((v, w), σ) * Φ (cV ((v, w), σ), cW ((v, w), σ))) =
      (ENNReal.ofReal ‖v - w‖ * Φ (v, w)) * ENNReal.ofReal |σ.1 0| := by
    intro σ; simp only [cN, cS, cV, cW]; ring
  have h2 : ∀ σ : Sphere2, cN ((v, w), σ) * Φ (cV ((v, w), σ), cW ((v, w), σ)) =
      ENNReal.ofReal ‖v - w‖ * Φ (v, w) := fun σ => rfl
  simp_rw [h1, h2]
  rw [lintegral_const_mul _ (by fun_prop), sphere_mean, lintegral_const, measure_univ, mul_one, mul_comm, mul_assoc,
    one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- `|v₁ - w₁| / |v - w|`. -/
noncomputable def cR (p : Vec3 × Vec3) : ℝ≥0∞ := ENNReal.ofReal (|p.1 0 - p.2 0| / ‖p.1 - p.2‖)

@[fun_prop] theorem measurable_cR : Measurable cR := by unfold cR; fun_prop

theorem cN_cR (q : Coll) : cN q * cR (cV q, cW q) = ENNReal.ofReal |cW q 0 - cV q 0| := by
  unfold cN cR
  rw [← ENNReal.ofReal_mul (norm_nonneg _), abs_sub_comm]
  congr 1
  by_cases h : cV q = cW q
  · simp [h]
  · have : ‖cV q - cW q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    field_simp

theorem cN_cS (q : Coll) : cN q * cS q = cN q * cR (cV' q, cW' q) := by
  have h1 : cV' q - cW' q = ‖cV q - cW q‖ • q.2.1 := by
    unfold cV' cW' vPost wPost cV cW
    rw [add_sub_sub_cancel, ← add_smul]; congr 1; ring
  have h2 : ‖q.2.1‖ = 1 := by simp
  unfold cN cS cR
  rw [← PiLp.sub_apply, h1]
  by_cases h : ‖cV q - cW q‖ = 0
  · simp [h]
  · congr 2
    rw [norm_smul, h2, mul_one, norm_norm, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
    field_simp

/-- The exchange of the velocities for the first component of the relative velocity. -/
theorem exchange1 {ρ : Vec3 → ℝ} (hρ : Measurable ρ) :
    ∫⁻ q, cN q * (cS q * ENNReal.ofReal (ρ (cV' q) * ρ (cW' q))) ∂collMeasure =
      ∫⁻ q, ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (ρ (cV q) * ρ (cW q)) ∂collMeasure := by
  have h1 := exchange (Φ := fun p => cR p.2 * ENNReal.ofReal (ρ p.2.1 * ρ p.2.2)) (by fun_prop)
  simp_rw [← mul_assoc, cN_cS]
  simp_rw [← mul_assoc, cN_cR] at h1
  exact h1

theorem exchange2 {ρ : Vec3 → ℝ} (hρ : Measurable ρ) :
    ∫⁻ q, cN q * (cS q * ENNReal.ofReal (ρ (cV q) * ρ (cW q))) ∂collMeasure =
      ∫⁻ q, ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (ρ (cV' q) * ρ (cW' q)) ∂collMeasure := by
  have h1 := exchange (Φ := fun p => cR p.2 * ENNReal.ofReal (ρ p.1.1 * ρ p.1.2)) (by fun_prop)
  simp_rw [← mul_assoc, cN_cS]
  simp_rw [← mul_assoc, cN_cR] at h1
  exact h1

theorem coll1_eq {h : Vec3 → ℝ} (hh : Measurable h) :
    coll1 h = ∫⁻ q, ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (h (cV q) * h (cW q)) ∂collMeasure := by
  unfold coll1
  rw [← iter2 (Φ := fun p => ENNReal.ofReal (|p.2 0 - p.1 0| * (h p.1 * h p.2))) (by fun_prop)]
  refine lintegral_congr fun q => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]

theorem abs_comp_le (q : Coll) : ENNReal.ofReal |cW q 0 - cV q 0| ≤ cN q := by
  unfold cN
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_sub_rev, ← PiLp.sub_apply]
  simpa using PiLp.norm_apply_le (cW q - cV q) 0

/-! ### The estimates -/

section main

variable {g h : Vec3 → ℝ}

theorem imb_le (hh : Measurable h) (hh0 : ∀ v, 0 ≤ h v) {lam : ℝ} (hlam : 0 < lam) :
    imb h ≤ ENNReal.ofReal (lam / 2) * collN h + ENNReal.ofReal (2 / lam) * entProd h := by
  have h1 : imb h = ∫⁻ q, cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)| ∂collMeasure := by
    rw [iter3 (by fun_prop)]
    refine lintegral_congr fun v => lintegral_congr fun w => lintegral_congr fun σ => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _)]; rfl
  have h2 : ∀ q, cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)| ≤
      ENNReal.ofReal (lam / 4) * (cN q * ENNReal.ofReal (h (cV q) * h (cW q))) +
      ENNReal.ofReal (lam / 4) * (cN q * ENNReal.ofReal (h (cV' q) * h (cW' q))) +
      ENNReal.ofReal (1 / (2 * lam)) * (cN q * dissipTerm (h (cV q) * h (cW q)) (h (cV' q) * h (cW' q))) := by
    intro q
    refine (mul_le_mul_right (amgm hlam (mul_nonneg (hh0 (cV q)) (hh0 (cW q)))
      (mul_nonneg (hh0 (cV' q)) (hh0 (cW' q)))) (cN q)).trans (le_of_eq ?_)
    ring
  rw [h1]
  refine (lintegral_mono h2).trans ?_
  rw [lint_add (by fun_prop), lint_add (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    pair_post hh hh, pair_def h h, entProd_eq hh, collN_eq hh]
  exact le_of_eq (consts hlam _ _)

theorem imbOn_eq (hg : Measurable g) (hh : Measurable h) :
    imbOn g h = ∫⁻ q, {q : Coll | 2 * g (cV q) ≤ h (cV q)}.indicator
      (fun q => cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)|) q ∂collMeasure := by
  have hS : MeasurableSet {q : Coll | 2 * g (cV q) ≤ h (cV q)} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [iter3 (Measurable.indicator (by fun_prop) hS)]
  unfold imbOn
  refine lintegral_congr fun v => ?_
  by_cases hv : 2 * g v ≤ h v
  · rw [indicator_of_mem (show v ∈ {v | 2 * g v ≤ h v} from hv)]
    unfold imbAt
    refine lintegral_congr fun w => lintegral_congr fun σ => ?_
    rw [indicator_of_mem (show ((v, w), σ) ∈ {q : Coll | 2 * g (cV q) ≤ h (cV q)} from hv),
      ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  · rw [indicator_of_notMem (show v ∉ {v | 2 * g v ≤ h v} from hv)]
    have h1 : ∀ (w : Vec3) (σ : Sphere2), {q : Coll | 2 * g (cV q) ≤ h (cV q)}.indicator
        (fun q => cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)|) ((v, w), σ) = 0 := fun w σ =>
      indicator_of_notMem (show ((v, w), σ) ∉ {q : Coll | 2 * g (cV q) ≤ h (cV q)} from hv) _
    simp [h1]

theorem pair_big (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v) :
    pair (big g h) (fun v => 2 * g v) ≤ 4 * (exMass g h * gM g) := by
  refine (pair_le (measurable_big hg hh) (by fun_prop) (big_nonneg hh0)
    (fun v => mul_nonneg (by norm_num) (hg0 v))).trans ?_
  have h1 := ang_mul_le (g := g) (h := h) (ρ := big g h) (c := 2) (by norm_num) big_le
  rw [ENNReal.ofReal_ofNat] at h1
  calc 2 * (∫⁻ v : Vec3, ENNReal.ofReal (ang v * big g h v)) * ∫⁻ v : Vec3, ENNReal.ofReal (ang v * (2 * g v)) ≤
      2 * (2 * exMass g h) * gM g := by gcongr; exact le_rfl
    _ = 4 * (exMass g h * gM g) := by ring

theorem ang_pos_le (hg0 : ∀ v, 0 ≤ g v) :
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v * pos g h v) ≤ exMass g h := by
  have h1 := ang_mul_le (g := g) (h := h) (ρ := pos g h) (c := 1) (by norm_num)
    (fun v => by rw [one_mul]; exact pos_le_exc hg0 v)
  rwa [ENNReal.ofReal_one, one_mul] at h1

theorem pair_pos_left (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) :
    pair (pos g h) (fun v => 2 * g v) ≤ 2 * (exMass g h * gM g) := by
  refine (pair_le (by fun_prop) (by fun_prop) pos_nonneg (fun v => mul_nonneg (by norm_num) (hg0 v))).trans ?_
  rw [mul_assoc]
  gcongr
  · exact ang_pos_le hg0
  · exact le_rfl

theorem pair_pos_right (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) :
    pair (fun v => 2 * g v) (pos g h) ≤ 2 * (exMass g h * gM g) := by
  refine (pair_le (by fun_prop) (by fun_prop) (fun v => mul_nonneg (by norm_num) (hg0 v)) pos_nonneg).trans ?_
  rw [mul_assoc, mul_comm (exMass g h)]
  gcongr
  · exact le_rfl
  · exact ang_pos_le hg0

theorem pair_gauss (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) :
    pair (fun v => 2 * g v) (fun v => 2 * g v) ≤ 2 * gM g ^ 2 := by
  refine (pair_le (by fun_prop) (by fun_prop) (fun v => mul_nonneg (by norm_num) (hg0 v))
    (fun v => mul_nonneg (by norm_num) (hg0 v))).trans ?_
  rw [mul_assoc, sq]
  exact le_rfl

/-- Products before a collision, on the set where `h ≥ 2 g`. -/
theorem prod_pre (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v) {v w : Vec3} (hv : 2 * g v ≤ h v) :
    ENNReal.ofReal (h v * h w) ≤ ENNReal.ofReal (pos g h v * pos g h w) + ENNReal.ofReal (big g h v * (2 * g w)) +
      ENNReal.ofReal (2 * g v * pos g h w) := by
  have h1 : big g h v = h v := indicator_of_mem (show v ∈ {v | 2 * g v ≤ h v} from hv) h
  have h2 : pos g h v = h v - 2 * g v := max_eq_left (by linarith)
  have h3 := le_add_pos (g := g) (h := h) w
  have h4 := pos_nonneg (g := g) (h := h) w
  have h5 := pos_nonneg (g := g) (h := h) v
  have h6 := hg0 v
  have h7 := hg0 w
  have h8 := hh0 v
  rw [h1, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [h2]
  nlinarith

/-- Products after a collision, on the set where `h ≥ 2 g`. -/
theorem prod_post (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v) {v w v' w' : Vec3} (hv : 2 * g v ≤ h v)
    (hc : g v' * g w' = g v * g w) :
    ENNReal.ofReal (h v' * h w') ≤ ENNReal.ofReal (pos g h v' * pos g h w') + ENNReal.ofReal (pos g h v' * (2 * g w')) +
      ENNReal.ofReal (2 * g v' * pos g h w') + ENNReal.ofReal (big g h v * (2 * g w)) := by
  have h1 : big g h v = h v := indicator_of_mem (show v ∈ {v | 2 * g v ≤ h v} from hv) h
  have h2 := le_add_pos (g := g) (h := h) v'
  have h3 := le_add_pos (g := g) (h := h) w'
  have h4 := pos_nonneg (g := g) (h := h) v'
  have h5 := pos_nonneg (g := g) (h := h) w'
  have h6 := hg0 v'
  have h7 := hg0 w'
  have h8 := hh0 v
  have h9 := hh0 w'
  have h10 := hg0 w
  rw [h1, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h11 : h v' * h w' ≤ (2 * g v' + pos g h v') * (2 * g w' + pos g h w') :=
    mul_le_mul h2 h3 h9 (by positivity)
  have h12 : 2 * g v * (2 * g w) ≤ h v * (2 * g w) := mul_le_mul_of_nonneg_right hv (by positivity)
  nlinarith

theorem imbOn_le (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v)
    (hcons : ∀ (v w : Vec3) (σ : Sphere2), g (vPost v w σ.1) * g (wPost v w σ.1) = g v * g w)
    {lam : ℝ} (hlam : 0 < lam) :
    imbOn g h ≤ ENNReal.ofReal (lam / 2) * (collN (pos g h) + 8 * (exMass g h * gM g)) +
      ENNReal.ofReal (2 / lam) * entProd h := by
  have hbm := measurable_big hg hh
  have h2 : ∀ q, {q : Coll | 2 * g (cV q) ≤ h (cV q)}.indicator
        (fun q => cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)|) q ≤
      ENNReal.ofReal (lam / 4) * (cN q * ENNReal.ofReal (pos g h (cV q) * pos g h (cW q)) +
        cN q * ENNReal.ofReal (big g h (cV q) * (2 * g (cW q))) +
        cN q * ENNReal.ofReal (2 * g (cV q) * pos g h (cW q))) +
      ENNReal.ofReal (lam / 4) * (cN q * ENNReal.ofReal (pos g h (cV' q) * pos g h (cW' q)) +
        cN q * ENNReal.ofReal (pos g h (cV' q) * (2 * g (cW' q))) +
        cN q * ENNReal.ofReal (2 * g (cV' q) * pos g h (cW' q)) +
        cN q * ENNReal.ofReal (big g h (cV q) * (2 * g (cW q)))) +
      ENNReal.ofReal (1 / (2 * lam)) * (cN q * dissipTerm (h (cV q) * h (cW q)) (h (cV' q) * h (cW' q))) := by
    intro q
    by_cases hq : 2 * g (cV q) ≤ h (cV q)
    · rw [indicator_of_mem (show q ∈ {q : Coll | 2 * g (cV q) ≤ h (cV q)} from hq)]
      have h3 := prod_pre hg0 hh0 (w := cW q) hq
      have h4 := prod_post hg0 hh0 (w := cW q) (v' := cV' q) (w' := cW' q) hq (hcons q.1.1 q.1.2 q.2)
      calc _ ≤ cN q * (ENNReal.ofReal (lam / 4) * (ENNReal.ofReal (h (cV q) * h (cW q)) +
              ENNReal.ofReal (h (cV' q) * h (cW' q))) +
              ENNReal.ofReal (1 / (2 * lam)) * dissipTerm (h (cV q) * h (cW q)) (h (cV' q) * h (cW' q))) := by
            gcongr
            exact amgm hlam (mul_nonneg (hh0 (cV q)) (hh0 (cW q))) (mul_nonneg (hh0 (cV' q)) (hh0 (cW' q)))
        _ ≤ cN q * (ENNReal.ofReal (lam / 4) * ((ENNReal.ofReal (pos g h (cV q) * pos g h (cW q)) +
              ENNReal.ofReal (big g h (cV q) * (2 * g (cW q))) + ENNReal.ofReal (2 * g (cV q) * pos g h (cW q))) +
              (ENNReal.ofReal (pos g h (cV' q) * pos g h (cW' q)) + ENNReal.ofReal (pos g h (cV' q) * (2 * g (cW' q))) +
              ENNReal.ofReal (2 * g (cV' q) * pos g h (cW' q)) + ENNReal.ofReal (big g h (cV q) * (2 * g (cW q))))) +
              ENNReal.ofReal (1 / (2 * lam)) * dissipTerm (h (cV q) * h (cW q)) (h (cV' q) * h (cW' q))) := by
            gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem (show q ∉ {q : Coll | 2 * g (cV q) ≤ h (cV q)} from hq)]; exact zero_le
  rw [imbOn_eq hg hh]
  refine (lintegral_mono h2).trans ?_
  rw [lint_add (by fun_prop), lint_add (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lint_add (by fun_prop), lint_add (by fun_prop), lint_add (by fun_prop), lint_add (by fun_prop),
    lint_add (by fun_prop), entProd_eq hh, pair_def (pos g h) (pos g h), pair_def (big g h) (fun v => 2 * g v),
    pair_def (fun v => 2 * g v) (pos g h), pair_post (ρ₁ := pos g h) (ρ₂ := pos g h) (by fun_prop) (by fun_prop),
    pair_post (ρ₁ := pos g h) (ρ₂ := fun v => 2 * g v) (by fun_prop) (by fun_prop),
    pair_post (ρ₁ := fun v => 2 * g v) (ρ₂ := pos g h) (by fun_prop) (by fun_prop),
    collN_eq (h := pos g h) (by fun_prop)]
  have p1 := pair_big hg hh hg0 hh0
  have p2 := pair_pos_left hg hh hg0
  have p3 := pair_pos_right hg hh hg0
  set X := pair (pos g h) (pos g h)
  set M := exMass g h * gM g
  calc _ ≤ ENNReal.ofReal (lam / 4) * (X + 4 * M + 2 * M) + ENNReal.ofReal (lam / 4) * (X + 2 * M + 2 * M + 4 * M) +
        ENNReal.ofReal (1 / (2 * lam)) * (4 * entProd h) := by gcongr
    _ ≤ ENNReal.ofReal (lam / 4) * (X + 8 * M) + ENNReal.ofReal (lam / 4) * (X + 8 * M) +
        ENNReal.ofReal (1 / (2 * lam)) * (4 * entProd h) := by
      gcongr ENNReal.ofReal (lam / 4) * ?_ + ENNReal.ofReal (lam / 4) * ?_ + _
      · calc X + 4 * M + 2 * M = X + 6 * M := by ring
          _ ≤ X + 8 * M := by gcongr; norm_num
      · exact le_of_eq (by ring)
    _ = _ := consts hlam _ _

theorem collN_pos_le (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v)
    (hcons : ∀ (v w : Vec3) (σ : Sphere2), g (vPost v w σ.1) * g (wPost v w σ.1) = g v * g w) :
    collN (pos g h) ≤ 2 * imbOn g h + 2 * coll1 (pos g h) + 16 * (exMass g h * gM g) := by
  have hbm := measurable_big hg hh
  have hS : MeasurableSet {q : Coll | 2 * g (cV q) ≤ h (cV q)} := measurableSet_le (by fun_prop) (by fun_prop)
  have h2 : ∀ q, cN q * (cS q * ENNReal.ofReal (pos g h (cV q) * pos g h (cW q))) ≤
      {q : Coll | 2 * g (cV q) ≤ h (cV q)}.indicator
        (fun q => cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)|) q +
      cN q * (cS q * ENNReal.ofReal (pos g h (cV' q) * pos g h (cW' q))) +
      cN q * ENNReal.ofReal (pos g h (cV' q) * (2 * g (cW' q))) +
      cN q * ENNReal.ofReal (2 * g (cV' q) * pos g h (cW' q)) +
      cN q * ENNReal.ofReal (big g h (cV q) * (2 * g (cW q))) := by
    intro q
    by_cases hq : 2 * g (cV q) ≤ h (cV q)
    · rw [indicator_of_mem (show q ∈ {q : Coll | 2 * g (cV q) ≤ h (cV q)} from hq)]
      have h4 := prod_post hg0 hh0 (w := cW q) (v' := cV' q) (w' := cW' q) hq (hcons q.1.1 q.1.2 q.2)
      have h5 : ENNReal.ofReal (pos g h (cV q) * pos g h (cW q)) ≤
          ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)| + ENNReal.ofReal (h (cV' q) * h (cW' q)) := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (hh0 _) (hh0 _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h6 : pos g h (cV q) * pos g h (cW q) ≤ h (cV q) * h (cW q) :=
          mul_le_mul (pos_le hg0 hh0 _) (pos_le hg0 hh0 _) (pos_nonneg _) (hh0 _)
        have h7 := neg_abs_le (h (cV' q) * h (cW' q) - h (cV q) * h (cW q))
        linarith
      have h8 := cS_le q
      calc _ ≤ cN q * (cS q * (ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)| +
              (ENNReal.ofReal (pos g h (cV' q) * pos g h (cW' q)) + ENNReal.ofReal (pos g h (cV' q) * (2 * g (cW' q))) +
              ENNReal.ofReal (2 * g (cV' q) * pos g h (cW' q)) + ENNReal.ofReal (big g h (cV q) * (2 * g (cW q)))))) := by
            gcongr
            exact h5.trans (add_le_add le_rfl h4)
        _ = cN q * (cS q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)|) +
              cN q * (cS q * ENNReal.ofReal (pos g h (cV' q) * pos g h (cW' q))) +
              cN q * (cS q * ENNReal.ofReal (pos g h (cV' q) * (2 * g (cW' q)))) +
              cN q * (cS q * ENNReal.ofReal (2 * g (cV' q) * pos g h (cW' q))) +
              cN q * (cS q * ENNReal.ofReal (big g h (cV q) * (2 * g (cW q)))) := by ring
        _ ≤ _ := by
            gcongr <;> exact mul_le_of_le_one_left zero_le h8
    · have h9 : pos g h (cV q) = 0 := max_eq_right (by linarith)
      rw [h9]; simp
  rw [collN_eq (h := pos g h) (by fun_prop), coll1_eq (h := pos g h) (by fun_prop), imbOn_eq hg hh]
  unfold pair
  rw [← half (Φ := fun p => ENNReal.ofReal (pos g h p.1 * pos g h p.2)) (by fun_prop)]
  have hIm : Measurable ({q : Coll | 2 * g (cV q) ≤ h (cV q)}.indicator
      (fun q => cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)|)) :=
    Measurable.indicator (by fun_prop) hS
  generalize ({q : Coll | 2 * g (cV q) ≤ h (cV q)}.indicator
      (fun q => cN q * ENNReal.ofReal |h (cV' q) * h (cW' q) - h (cV q) * h (cW q)|)) = I at h2 hIm ⊢
  have h3 := lintegral_mono (μ := collMeasure) h2
  rw [lint_add (by fun_prop), lint_add (by fun_prop), lint_add (by fun_prop), lint_add (by fun_prop),
    exchange1 (ρ := pos g h) (by fun_prop),
    pair_post (ρ₁ := pos g h) (ρ₂ := fun v => 2 * g v) (by fun_prop) (by fun_prop),
    pair_post (ρ₁ := fun v => 2 * g v) (ρ₂ := pos g h) (by fun_prop) (by fun_prop),
    pair_def (big g h) (fun v => 2 * g v)] at h3
  have p1 := pair_big hg hh hg0 hh0
  have p2 := pair_pos_left hg hh hg0
  have p3 := pair_pos_right hg hh hg0
  refine (mul_le_mul_right h3 2).trans ?_
  set M := exMass g h * gM g
  calc _ ≤ 2 * ((∫⁻ q, I q ∂collMeasure) +
          (∫⁻ q, ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (pos g h (cV q) * pos g h (cW q)) ∂collMeasure) +
          2 * M + 2 * M + 4 * M) := by gcongr
    _ = _ := by ring

theorem prod_all (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v) (v w : Vec3) :
    ENNReal.ofReal (h v * h w) ≤ ENNReal.ofReal (pos g h v * pos g h w) + ENNReal.ofReal (pos g h v * (2 * g w)) +
      ENNReal.ofReal (2 * g v * pos g h w) + ENNReal.ofReal (2 * g v * (2 * g w)) := by
  have h2 := le_add_pos (g := g) (h := h) v
  have h3 := le_add_pos (g := g) (h := h) w
  have h4 := pos_nonneg (g := g) (h := h) v
  have h5 := pos_nonneg (g := g) (h := h) w
  have h6 := hg0 v
  have h7 := hg0 w
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h11 : h v * h w ≤ (2 * g v + pos g h v) * (2 * g w + pos g h w) := mul_le_mul h2 h3 (hh0 w) (by positivity)
  linarith

theorem collN_le (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v) :
    collN h ≤ collN (pos g h) + 4 * (exMass g h * gM g) + 2 * gM g ^ 2 := by
  have h2 : ∀ q, cN q * ENNReal.ofReal (h (cV q) * h (cW q)) ≤
      cN q * ENNReal.ofReal (pos g h (cV q) * pos g h (cW q)) + cN q * ENNReal.ofReal (pos g h (cV q) * (2 * g (cW q))) +
      cN q * ENNReal.ofReal (2 * g (cV q) * pos g h (cW q)) + cN q * ENNReal.ofReal (2 * g (cV q) * (2 * g (cW q))) := by
    intro q
    rw [← mul_add, ← mul_add, ← mul_add]
    gcongr
    exact prod_all hg0 hh0 _ _
  rw [collN_eq hh, collN_eq (h := pos g h) (by fun_prop)]
  refine (lintegral_mono h2).trans ?_
  rw [lint_add (by fun_prop), lint_add (by fun_prop), lint_add (by fun_prop),
    pair_def (pos g h) (pos g h), pair_def (pos g h) (fun v => 2 * g v), pair_def (fun v => 2 * g v) (pos g h),
    pair_def (fun v => 2 * g v) (fun v => 2 * g v)]
  have p1 := pair_gauss hg hg0
  have p2 := pair_pos_left hg hh hg0
  have p3 := pair_pos_right hg hh hg0
  set M := exMass g h * gM g
  calc _ ≤ pair (pos g h) (pos g h) + 2 * M + 2 * M + 2 * gM g ^ 2 := by gcongr
    _ = _ := by ring

theorem coll1_le (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v) :
    coll1 h ≤ coll1 (pos g h) + 4 * (exMass g h * gM g) + 2 * gM g ^ 2 := by
  have h2 : ∀ q, ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (h (cV q) * h (cW q)) ≤
      ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (pos g h (cV q) * pos g h (cW q)) +
      cN q * ENNReal.ofReal (pos g h (cV q) * (2 * g (cW q))) +
      cN q * ENNReal.ofReal (2 * g (cV q) * pos g h (cW q)) + cN q * ENNReal.ofReal (2 * g (cV q) * (2 * g (cW q))) := by
    intro q
    refine (mul_le_mul_right (prod_all hg0 hh0 (cV q) (cW q)) _).trans ?_
    rw [mul_add, mul_add, mul_add]
    have := abs_comp_le q
    gcongr
  rw [coll1_eq hh, coll1_eq (h := pos g h) (by fun_prop)]
  refine (lintegral_mono h2).trans ?_
  rw [lint_add (by fun_prop), lint_add (by fun_prop), lint_add (by fun_prop),
    pair_def (pos g h) (fun v => 2 * g v), pair_def (fun v => 2 * g v) (pos g h),
    pair_def (fun v => 2 * g v) (fun v => 2 * g v)]
  have p1 := pair_gauss hg hg0
  have p2 := pair_pos_left hg hh hg0
  have p3 := pair_pos_right hg hh hg0
  set M := exMass g h * gM g
  calc _ ≤ (∫⁻ q, ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (pos g h (cV q) * pos g h (cW q)) ∂collMeasure) +
        2 * M + 2 * M + 2 * gM g ^ 2 := by gcongr
    _ = _ := by ring

theorem collN_le_ratio (hh : Measurable h) (hh0 : ∀ v, 0 ≤ h v) {a : ℝ} (ha : 2 ≤ a) :
    collN h ≤ ENNReal.ofReal (2 * a) * coll1 h + ENNReal.ofReal (16 / Real.log a) * entProd h := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have h2 : ∀ q, ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (h (cV' q) * h (cW' q)) ≤
      ENNReal.ofReal a * (ENNReal.ofReal |cW q 0 - cV q 0| * ENNReal.ofReal (h (cV q) * h (cW q))) +
      ENNReal.ofReal (2 / Real.log a) * (cN q * dissipTerm (h (cV q) * h (cW q)) (h (cV' q) * h (cW' q))) := by
    intro q
    refine (mul_le_mul_right (ratio (z := h (cV' q) * h (cW' q)) ha (mul_nonneg (hh0 (cV q)) (hh0 (cW q)))) _).trans ?_
    rw [mul_add]
    have := abs_comp_le q
    refine add_le_add (le_of_eq (by ring)) ?_
    calc _ ≤ cN q * (ENNReal.ofReal (2 / Real.log a) * dissipTerm (h (cV q) * h (cW q)) (h (cV' q) * h (cW' q))) := by
          gcongr
      _ = _ := by ring
  rw [collN_eq hh]
  unfold pair
  rw [← half (Φ := fun p => ENNReal.ofReal (h p.1 * h p.2)) (by fun_prop), exchange2 hh]
  refine (mul_le_mul_right (lintegral_mono h2) 2).trans ?_
  rw [lint_add (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    entProd_eq hh, ← coll1_eq hh, ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
  have h3 : ENNReal.ofReal (16 / Real.log a) = 8 * ENNReal.ofReal (2 / Real.log a) := by
    rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [h3]
  exact le_of_eq (by ring)

theorem ae_decay {p W : ℝ} (hh0 : ∀ v, 0 ≤ h v) (hW : 0 ≤ W) (hb : weightedSupENNVel p h ≤ ENNReal.ofReal W) :
    ∀ᵐ v : Vec3 ∂volume, h v ≤ W * ang v ^ (-p) := by
  filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
    (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |h v|))] with v hv
  have h1 := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hb)
  rw [abs_of_nonneg (hh0 v)] at h1
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p), mul_comm]
  exact h1

theorem ang_decay {p W : ℝ} (hh0 : ∀ v, 0 ≤ h v) (hW : 0 ≤ W) (hb : weightedSupENNVel p h ≤ ENNReal.ofReal W) :
    ∫⁻ v : Vec3, ENNReal.ofReal (ang v * h v) ≤
      ENNReal.ofReal W * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1))) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_decay hh0 hW hb] with v hv
  rw [← ENNReal.ofReal_mul hW]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := ang_pos v
  have h2 : ang v ^ (-(p - 1)) = ang v * ang v ^ (-p) := by
    rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add h1, Real.rpow_one]
  rw [h2]
  calc ang v * h v ≤ ang v * (W * ang v ^ (-p)) := mul_le_mul_of_nonneg_left hv h1.le
    _ = _ := by ring

theorem collN_pos_finite {p W : ℝ} (hg : Measurable g) (hh : Measurable h) (hg0 : ∀ v, 0 ≤ g v) (hh0 : ∀ v, 0 ≤ h v)
    (hW : 0 ≤ W) (hb : weightedSupENNVel p h ≤ ENNReal.ofReal W) :
    collN (pos g h) ≤ exMass g h * (2 * (ENNReal.ofReal W * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1))))) := by
  rw [collN_eq (h := pos g h) (by fun_prop)]
  refine (pair_le (by fun_prop) (by fun_prop) pos_nonneg pos_nonneg).trans ?_
  have h1 := ang_pos_le (g := g) (h := h) hg0
  have h2 : ∫⁻ v : Vec3, ENNReal.ofReal (ang v * pos g h v) ≤ ∫⁻ v : Vec3, ENNReal.ofReal (ang v * h v) :=
    lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pos_le hg0 hh0 v) (ang_pos v).le)
  have h3 := h2.trans (ang_decay hh0 hW hb)
  calc _ ≤ 2 * exMass g h * (ENNReal.ofReal W * ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1)))) := by gcongr
    _ = _ := by ring

theorem assoc_mp : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Vec3) (β := Vec3) (γ := Sphere2)).symm
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb))
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s u hs hu => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu),
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu))]
  have hinner : ∀ v : Vec3, ((volume : Measure Vec3).prod sphereProb)
        (Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u))) =
      (volume : Measure Vec3) (Prod.mk v ⁻¹' s) * sphereProb u := by
    intro v
    have hset : Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u)) = (Prod.mk v ⁻¹' s) ×ˢ u := by
      ext ⟨w, σ⟩; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs]

theorem abs_Q_le {p W : ℝ} (hp : 6 < p) (hh : Measurable h) (hh0 : ∀ v, 0 ≤ h v)
    (hW : 0 ≤ W) (hb : weightedSupENNVel p h ≤ ENNReal.ofReal W) :
    ∀ᵐ v : Vec3 ∂volume, ENNReal.ofReal |Q h v| ≤ imbAt h v := by
  obtain ⟨hint_g, hint_l, _, _⟩ := integrable_mul_Qplus_and_loss hp hW hW zero_le_one
    (ψ := fun _ : Vec3 => (1 : ℝ))
    hh hh measurable_const hh0 hh0 hb hb (fun v => by
      simp only [abs_one, one_mul]
      have h1 : 1 ≤ ang v := one_le_ang v
      nlinarith)
  have hgain_ae : ∀ᵐ v : Vec3 ∂volume, Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * (h (vPost v ws.1 ws.2.1) * h (wPost v ws.1 ws.2.1))) ((volume : Measure Vec3).prod sphereProb) := by
    have hg_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_g
    exact ((assoc_mp.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hg_clean).prod_right_ae
  have hloss_ae : ∀ᵐ v : Vec3 ∂volume, Integrable (fun ws : Vec3 × Sphere2 => ‖v - ws.1‖ * (h v * h ws.1))
      ((volume : Measure Vec3).prod sphereProb) := by
    have hl_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_l
    exact ((assoc_mp.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hl_clean).prod_right_ae
  filter_upwards [hgain_ae, hloss_ae] with v hgv hlv
  have hQp : Qplus h h v = ∫ ws : Vec3 × Sphere2, ‖v - ws.1‖ * (h (vPost v ws.1 ws.2.1) * h (wPost v ws.1 ws.2.1))
      ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hgv]; rfl
  have hLs : h v * nu h v = ∫ ws : Vec3 × Sphere2, ‖v - ws.1‖ * (h v * h ws.1)
      ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hlv]
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]
    simp; ring
  have hQ_eq : Q h v = ∫ ws : Vec3 × Sphere2,
      ‖v - ws.1‖ * (h (vPost v ws.1 ws.2.1) * h (wPost v ws.1 ws.2.1) - h v * h ws.1)
      ∂((volume : Measure Vec3).prod sphereProb) := by
    unfold Q
    rw [hQp, hLs, ← integral_sub hgv hlv]
    congr 1; ext ws; ring
  have hdiff_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * (h (vPost v ws.1 ws.2.1) * h (wPost v ws.1 ws.2.1) - h v * h ws.1))
      ((volume : Measure Vec3).prod sphereProb) :=
    (hgv.sub hlv).congr (Eventually.of_forall fun ws => by dsimp only [Pi.sub_apply]; ring)
  have hmeas_ws : Measurable (fun ws : Vec3 × Sphere2 =>
      ENNReal.ofReal (‖v - ws.1‖ * |h (vPost v ws.1 ws.2.1) * h (wPost v ws.1 ws.2.1) - h v * h ws.1|)) := by
    have hvp : Measurable (fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1) := by unfold vPost; fun_prop
    have hwp : Measurable (fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1) := by unfold wPost; fun_prop
    fun_prop
  calc ENNReal.ofReal |Q h v| ≤ ∫⁻ ws : Vec3 × Sphere2,
        ENNReal.ofReal (‖v - ws.1‖ * |h (vPost v ws.1 ws.2.1) * h (wPost v ws.1 ws.2.1) - h v * h ws.1|)
        ∂((volume : Measure Vec3).prod sphereProb) := by
        rw [hQ_eq, ← Real.eNorm_eq_ofReal_abs]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun ws => ?_))
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ = imbAt h v := by rw [lintegral_prod _ hmeas_ws.aemeasurable]; rfl

end main

end StripTools

end GasFollowsEuler

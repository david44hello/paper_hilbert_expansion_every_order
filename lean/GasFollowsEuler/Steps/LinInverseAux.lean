-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CorrLinearAux

public import BoltzmannRelaxation.Proofs.PartB_L1

public import Mathlib.MeasureTheory.Integral.Gamma

public import Mathlib.MeasureTheory.Integral.Pi

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Preparations for the inverse of the linearized operator

Functions of polynomial growth, the moments of the Maxwellian, the collision frequency, and the projection to the
collision invariants.
-/

-- the lemmas of `CorrLinearAux` stand in this namespace or directly in `GasFollowsEuler`

namespace GasFollowsEuler.CorrAux

end GasFollowsEuler.CorrAux

namespace GasFollowsEuler.LinInv

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler GasFollowsEuler.CorrAux

open scoped ENNReal Topology

/-! ### Functions of polynomial growth -/

/-- `f` is measurable and `|f| ≤ K ⟨v⟩^m`. -/
structure Gr (m K : ℝ) (f : Vec3 → ℝ) : Prop where
  meas : Measurable f
  bd : ∀ v, |f v| ≤ K * ang v ^ m

lemma wpos (m : ℝ) (v : Vec3) : 0 < ang v ^ m := Real.rpow_pos_of_pos (ang_pos v) m

lemma Gr.nonneg {m K : ℝ} {f : Vec3 → ℝ} (h : Gr m K f) : 0 ≤ K := growth_const_nonneg h.bd

lemma Gr.mono {m K K' : ℝ} {f : Vec3 → ℝ} (h : Gr m K f) (hK : K ≤ K') : Gr m K' f :=
  ⟨h.meas, fun v => (h.bd v).trans (mul_le_mul_of_nonneg_right hK (wpos m v).le)⟩

lemma Gr.up {m m' K : ℝ} {f : Vec3 → ℝ} (h : Gr m K f) (hm : m ≤ m') : Gr m' K f :=
  ⟨h.meas, fun v => (h.bd v).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_ang v) hm) h.nonneg)⟩

lemma Gr.add {m K L : ℝ} {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr m L g) : Gr m (K + L) (fun v => f v + g v) :=
  ⟨hf.meas.add hg.meas, fun v => (aadd (hf.bd v) (hg.bd v)).trans (le_of_eq (by ring))⟩

lemma Gr.sub {m K L : ℝ} {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr m L g) : Gr m (K + L) (fun v => f v - g v) :=
  ⟨hf.meas.sub hg.meas, fun v => (asub (hf.bd v) (hg.bd v)).trans (le_of_eq (by ring))⟩

lemma Gr.smul {m K : ℝ} {f : Vec3 → ℝ} (hf : Gr m K f) (c : ℝ) : Gr m (|c| * K) (fun v => c * f v) :=
  ⟨hf.meas.const_mul c, fun v => by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.bd v) (abs_nonneg c)⟩

lemma Gr.mul {m n K L : ℝ} {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr n L g) :
    Gr (m + n) (K * L) (fun v => f v * g v) :=
  ⟨hf.meas.mul hg.meas, fun v => by
    rw [Real.rpow_add (ang_pos v)]
    exact (amul (hf.bd v) (hg.bd v)).trans (le_of_eq (by ring))⟩

lemma Gr.int {m K : ℝ} {f : Vec3 → ℝ} (hf : Gr m K f) (hm : 0 ≤ m) : Integrable (fun v => stdGas v * f v) :=
  gauss_int hm hf.meas hf.bd

lemma gr_const (c : ℝ) : Gr 0 |c| (fun _ => c) := ⟨measurable_const, fun v => by simp⟩

lemma measurable_coord (i : Fin 3) : Measurable (fun v : Vec3 => v i) := by fun_prop

lemma coord_le (v : Vec3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

lemma gr_coord (i : Fin 3) : Gr 1 1 (fun v => v i) := ⟨measurable_coord i, fun v => by
  rw [Real.rpow_one, one_mul]
  exact (coord_le v i).trans (norm_le_ang v)⟩

lemma gr_sq : Gr 2 1 (fun v : Vec3 => ‖v‖ ^ 2) := ⟨by fun_prop, fun v => by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul, ang_sq, abs_of_nonneg (sq_nonneg _)]
  linarith⟩

/-- A polynomial of the second degree that is a collision invariant. -/
noncomputable def inv (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) (v : Vec3) : ℝ :=
  a + (b 0 * v 0 + b 1 * v 1 + b 2 * v 2) + d * ‖v‖ ^ 2

lemma gr_inv (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) : Gr 2 (|a| + (|b 0| + |b 1| + |b 2|) + |d|) (inv a b d) := by
  have h (i : Fin 3) := ((gr_coord i).smul (b i)).up (show (1 : ℝ) ≤ 2 by norm_num)
  have := (((gr_const a).up (show (0 : ℝ) ≤ 2 by norm_num)).add (((h 0).add (h 1)).add (h 2))).add (gr_sq.smul d)
  unfold inv
  simpa only [mul_one] using this

lemma inv_coll (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) (v w : Vec3) (σ : Sphere2) : collDiff (inv a b d) v w σ.1 = 0 := by
  have h1 := norm_sq_vPost_add_wPost v w σ
  have h2 (i : Fin 3) : vPost v w σ.1 i + wPost v w σ.1 i = v i + w i := by
    have := congrArg (fun z : Vec3 => z i) (vPost_add_wPost v w σ.1)
    simpa using this
  unfold collDiff inv
  linear_combination d * h1 + b 0 * h2 0 + b 1 * h2 1 + b 2 * h2 2

/-! ### Moments of the Maxwellian -/

/-- The half-line integral `∫₀^∞ x^q e^{-x²/2} dx`. -/
noncomputable def halfI (q : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-(1 / 2) * x ^ (2 : ℝ))

lemma halfI_step {q : ℝ} (hq : -1 < q) : halfI (q + 2) = (q + 1) * halfI q := by
  unfold halfI
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num),
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq (by norm_num)]
  have e : (q + 2 + 1) / 2 = (q + 1) / 2 + 1 := by ring
  rw [e, Real.Gamma_add_one (by linarith : (q + 1) / 2 ≠ 0), show -(q + 2 + 1) / 2 = -(q + 1) / 2 + (-1 : ℝ) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_neg_one]
  ring

/-- The moments of the normal distribution. -/
noncomputable def mom (n : ℕ) : ℝ := ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ n

lemma mom_even (n : ℕ) : mom (2 * n) = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * halfI (2 * n)) := by
  unfold mom halfI
  rw [← integral_comp_abs (f := fun x : ℝ => x ^ (2 * (n : ℝ)) * Real.exp (-(1 / 2) * x ^ (2 : ℝ))),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul |x|, pow_mul x, sq_abs, mul_assoc]
  congr 1
  rw [mul_comm]
  congr 2
  push_cast
  ring

lemma mom_zero : mom 0 = 1 := by
  unfold mom
  simp only [pow_zero, mul_one]
  rw [integral_const_mul]
  have h := integral_gaussian (1 / 2)
  have e : ∀ x : ℝ, Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2) * x ^ 2) := fun x => by congr 1; ring
  simp_rw [e]
  rw [h, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ (by positivity)

lemma mom_two : mom 2 = 1 := by
  have h0 := mom_even 0
  have h1 := mom_even 1
  have h := halfI_step (q := 0) (by norm_num)
  simp only [mul_zero, Nat.cast_zero, Nat.cast_one, mul_one] at h0 h1
  rw [zero_add, zero_add, one_mul] at h
  rw [h1, h, ← h0, mom_zero]

lemma mom_four : mom 4 = 3 := by
  have h1 := mom_even 1
  have h2 := mom_even 2
  have h := halfI_step (q := 2) (by norm_num)
  norm_num at h1 h2 h
  have h3 := mom_two
  rw [h2, h]
  rw [h1] at h3
  linear_combination 3 * h3

lemma mom_odd (n : ℕ) : mom (2 * n + 1) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ (2 * n + 1))
    volume
  have e : ∀ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-x) ^ 2 / 2) * (-x) ^ (2 * n + 1) =
      -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ (2 * n + 1)) := by
    intro x
    rw [neg_sq, Odd.neg_pow ⟨n, rfl⟩]
    ring
  simp_rw [e] at h
  rw [integral_neg] at h
  unfold mom
  linarith

lemma std_prod (v : Vec3) : stdGas v = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v 0 ^ 2 / 2)) *
    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v 1 ^ 2 / 2)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-v 2 ^ 2 / 2)) := by
  unfold stdGas maxwellian
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 := by
    rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    congr 1
    norm_num
  have h2 : Real.exp (-‖v - 0‖ ^ 2 / (2 * 1)) =
      Real.exp (-v 0 ^ 2 / 2) * Real.exp (-v 1 ^ 2 / 2) * Real.exp (-v 2 ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, sub_zero, norm_sq_vec3]
    congr 1
    ring
  rw [h1, h2]
  ring

/-- The integral of a monomial. -/
lemma mono_int (n : Fin 3 → ℕ) : ∫ v, stdGas v * (v 0 ^ n 0 * v 1 ^ n 1 * v 2 ^ n 2) = mom (n 0) * mom (n 1) * mom (n 2) := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.measurableEmbedding _)
    (fun x : Fin 3 → ℝ => ∏ i, ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x i ^ 2 / 2) * x i ^ n i))
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ n i),
    Fin.prod_univ_three] at h1
  unfold mom
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Fin.prod_univ_three]
  rw [std_prod]
  simp only [MeasurableEquiv.coe_toLp_symm]
  ring

lemma mom_one : mom 1 = 0 := mom_odd 0

lemma mom_three : mom 3 = 0 := mom_odd 1

/-- `∫ M f dv`. -/
noncomputable def avg (f : Vec3 → ℝ) : ℝ := ∫ v, stdGas v * f v

lemma avg_add {m n K L : ℝ} {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr n L g) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    avg (fun v => f v + g v) = avg f + avg g := by
  unfold avg
  rw [← integral_add (hf.int hm) (hg.int hn)]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma avg_sub {m n K L : ℝ} {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr n L g) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    avg (fun v => f v - g v) = avg f - avg g := by
  unfold avg
  rw [← integral_sub (hf.int hm) (hg.int hn)]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma avg_smul (c : ℝ) (f : Vec3 → ℝ) : avg (fun v => c * f v) = c * avg f := by
  unfold avg
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun v => by ring)

lemma avg_congr {f g : Vec3 → ℝ} (h : ∀ v, f v = g v) : avg f = avg g := by rw [funext h]

lemma avg_mono_le {m n K L : ℝ} {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr n L g) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (h : ∀ v, f v ≤ g v) : avg f ≤ avg g :=
  integral_mono (hf.int hm) (hg.int hn) fun v => mul_le_mul_of_nonneg_left (h v) (stdGas_pos v).le

lemma avg_nonneg {f : Vec3 → ℝ} (h : ∀ v, 0 ≤ f v) : 0 ≤ avg f :=
  integral_nonneg fun v => mul_nonneg (stdGas_pos v).le (h v)

lemma avg_mono' (n : Fin 3 → ℕ) : avg (fun v => v 0 ^ n 0 * v 1 ^ n 1 * v 2 ^ n 2) = mom (n 0) * mom (n 1) * mom (n 2) :=
  mono_int n

lemma avg_one : avg (fun _ => 1) = 1 := by
  have h := avg_mono' ![0, 0, 0]
  simpa [mom_zero] using h

lemma avg_coord (i : Fin 3) : avg (fun v => v i) = 0 := by
  fin_cases i
  · simpa [mom_zero, mom_one] using avg_mono' ![1, 0, 0]
  · simpa [mom_zero, mom_one] using avg_mono' ![0, 1, 0]
  · simpa [mom_zero, mom_one] using avg_mono' ![0, 0, 1]

lemma avg_coord2 (i j : Fin 3) : avg (fun v => v i * v j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · simpa [mom_zero, mom_one, mom_two, sq] using avg_mono' ![2, 0, 0]
  · simpa [mom_zero, mom_one, mom_two] using avg_mono' ![1, 1, 0]
  · simpa [mom_zero, mom_one, mom_two] using avg_mono' ![1, 0, 1]
  · rw [avg_congr fun v => mul_comm _ _]
    simpa [mom_zero, mom_one, mom_two] using avg_mono' ![1, 1, 0]
  · simpa [mom_zero, mom_one, mom_two, sq] using avg_mono' ![0, 2, 0]
  · simpa [mom_zero, mom_one, mom_two] using avg_mono' ![0, 1, 1]
  · rw [avg_congr fun v => mul_comm _ _]
    simpa [mom_zero, mom_one, mom_two] using avg_mono' ![1, 0, 1]
  · rw [avg_congr fun v => mul_comm _ _]
    simpa [mom_zero, mom_one, mom_two] using avg_mono' ![0, 1, 1]
  · simpa [mom_zero, mom_one, mom_two, sq] using avg_mono' ![0, 0, 2]

/-- An odd function has the mean zero. -/
lemma avg_odd {f : Vec3 → ℝ} (h : ∀ v, f (-v) = -f v) : avg f = 0 := by
  have h1 := integral_neg_eq_self (fun v : Vec3 => stdGas v * f v) volume
  have e : ∀ v, stdGas (-v) * f (-v) = -(stdGas v * f v) := by
    intro v
    rw [h]
    unfold stdGas maxwellian
    simp
  simp_rw [e] at h1
  rw [integral_neg] at h1
  unfold avg
  linarith

lemma gr_mono4 (n : Fin 3 → ℕ) : Gr (n 0 + n 1 + n 2 : ℝ) 1 (fun v => v 0 ^ n 0 * v 1 ^ n 1 * v 2 ^ n 2) := by
  have h (i : Fin 3) : Gr (n i) 1 (fun v => v i ^ n i) := ⟨(measurable_coord i).pow_const _, fun v => by
    rw [one_mul, Real.rpow_natCast, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((coord_le v i).trans (norm_le_ang v)) _⟩
  have := ((h 0).mul (h 1)).mul (h 2)
  simpa only [mul_one] using this

lemma avg_sum3 (n₁ n₂ n₃ : Fin 3 → ℕ) {f : Vec3 → ℝ}
    (h : ∀ v : Vec3, f v = v 0 ^ n₁ 0 * v 1 ^ n₁ 1 * v 2 ^ n₁ 2 + v 0 ^ n₂ 0 * v 1 ^ n₂ 1 * v 2 ^ n₂ 2 +
      v 0 ^ n₃ 0 * v 1 ^ n₃ 1 * v 2 ^ n₃ 2) :
    avg f = mom (n₁ 0) * mom (n₁ 1) * mom (n₁ 2) + mom (n₂ 0) * mom (n₂ 1) * mom (n₂ 2) +
      mom (n₃ 0) * mom (n₃ 1) * mom (n₃ 2) := by
  have g₁ := gr_mono4 n₁
  have g₂ := gr_mono4 n₂
  have g₃ := gr_mono4 n₃
  set m := max (max (n₁ 0 + n₁ 1 + n₁ 2 : ℝ) (n₂ 0 + n₂ 1 + n₂ 2 : ℝ)) (n₃ 0 + n₃ 1 + n₃ 2 : ℝ) with hm
  have hm0 : 0 ≤ m := le_trans (by positivity) (le_max_right _ _)
  have g₁₂ := (g₁.up (m' := m) ((le_max_left _ _).trans (le_max_left _ _))).add
    (g₂.up (m' := m) ((le_max_right _ _).trans (le_max_left _ _)))
  rw [avg_congr h, avg_add g₁₂ g₃ hm0 (by positivity), avg_add g₁ g₂ (by positivity) (by positivity), avg_mono', avg_mono',
    avg_mono']

lemma avg_coord2_sq (i j : Fin 3) : avg (fun v => v i * v j * ‖v‖ ^ 2) = if i = j then 5 else 0 := by
  have m1 := mom_one
  have m3 := mom_three
  have key : ∀ (n₁ n₂ n₃ : Fin 3 → ℕ), (∀ v : Vec3, v i * v j * ‖v‖ ^ 2 = v 0 ^ n₁ 0 * v 1 ^ n₁ 1 * v 2 ^ n₁ 2 +
      v 0 ^ n₂ 0 * v 1 ^ n₂ 1 * v 2 ^ n₂ 2 + v 0 ^ n₃ 0 * v 1 ^ n₃ 1 * v 2 ^ n₃ 2) →
      avg (fun v => v i * v j * ‖v‖ ^ 2) = mom (n₁ 0) * mom (n₁ 1) * mom (n₁ 2) + mom (n₂ 0) * mom (n₂ 1) * mom (n₂ 2) +
      mom (n₃ 0) * mom (n₃ 1) * mom (n₃ 2) := fun n₁ n₂ n₃ h => avg_sum3 n₁ n₂ n₃ h
  fin_cases i <;> fin_cases j
  · rw [key ![4, 0, 0] ![2, 2, 0] ![2, 0, 2] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [mom_zero, mom_two, mom_four]; norm_num
  · rw [key ![3, 1, 0] ![1, 3, 0] ![1, 1, 2] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [m1]
  · rw [key ![3, 0, 1] ![1, 2, 1] ![1, 0, 3] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [m1]
  · rw [key ![3, 1, 0] ![1, 3, 0] ![1, 1, 2] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [m1]
  · rw [key ![2, 2, 0] ![0, 4, 0] ![0, 2, 2] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [mom_zero, mom_two, mom_four]; norm_num
  · rw [key ![2, 1, 1] ![0, 3, 1] ![0, 1, 3] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [m1]
  · rw [key ![3, 0, 1] ![1, 2, 1] ![1, 0, 3] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [m1]
  · rw [key ![2, 1, 1] ![0, 3, 1] ![0, 1, 3] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [m1]
  · rw [key ![2, 0, 2] ![0, 2, 2] ![0, 0, 4] (fun v => by rw [norm_sq_vec3]; simp; ring)]
    simp [mom_zero, mom_two, mom_four]; norm_num

lemma avg_add3 {m K : ℝ} (hm : 0 ≤ m) {f : Fin 3 → Vec3 → ℝ} (hf : ∀ i, Gr m K (f i)) :
    avg (fun v => f 0 v + f 1 v + f 2 v) = avg (f 0) + avg (f 1) + avg (f 2) := by
  rw [avg_add ((hf 0).add (hf 1)) (hf 2) hm hm, avg_add (hf 0) (hf 1) hm hm]

lemma gr_coord2 (i j : Fin 3) : Gr 2 1 (fun v => v i * v j) := by
  have := (gr_coord i).mul (gr_coord j)
  norm_num at this
  exact this

lemma avg_sq : avg (fun v => ‖v‖ ^ 2) = 3 := by
  rw [avg_congr (g := fun v => v 0 * v 0 + v 1 * v 1 + v 2 * v 2) (fun v => by rw [norm_sq_vec3]; ring),
    avg_add3 (by norm_num) (f := fun i v => v i * v i) (fun i => gr_coord2 i i), avg_coord2, avg_coord2, avg_coord2]
  norm_num

lemma avg_four : avg (fun v => ‖v‖ ^ 2 * ‖v‖ ^ 2) = 15 := by
  rw [avg_congr (g := fun v => v 0 * v 0 * ‖v‖ ^ 2 + v 1 * v 1 * ‖v‖ ^ 2 + v 2 * v 2 * ‖v‖ ^ 2)
      (fun v => by nth_rewrite 1 [norm_sq_vec3]; ring),
    avg_add3 (by norm_num) (f := fun i v => v i * v i * ‖v‖ ^ 2) (fun i => (gr_coord2 i i).mul gr_sq), avg_coord2_sq,
    avg_coord2_sq, avg_coord2_sq]
  norm_num

/-! ### The projection to the invariants -/

lemma le_sum3 (b : Fin 3 → ℝ) (i : Fin 3) : |b i| ≤ |b 0| + |b 1| + |b 2| := by
  have h0 := abs_nonneg (b 0)
  have h1 := abs_nonneg (b 1)
  have h2 := abs_nonneg (b 2)
  fin_cases i <;> simp <;> linarith

lemma avg_inv (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) : avg (inv a b d) = a + 3 * d := by
  unfold inv
  have hb (i : Fin 3) := ((gr_coord i).smul (b i)).mono (show |b i| * 1 ≤ |b 0| + |b 1| + |b 2| by
    linarith [le_sum3 b i])
  have h3 := avg_add3 (by norm_num) hb
  rw [avg_add (((gr_const a).up (show (0 : ℝ) ≤ 1 by norm_num)).add (((hb 0).add (hb 1)).add (hb 2))) (gr_sq.smul d)
    (by norm_num) (by norm_num), avg_add (gr_const a) (((hb 0).add (hb 1)).add (hb 2)) le_rfl (by norm_num), h3,
    avg_smul, avg_smul, avg_smul, avg_smul, avg_sq, avg_coord, avg_coord, avg_coord]
  have := avg_smul a (fun _ => 1)
  rw [avg_one] at this
  simp only [mul_one] at this
  rw [this]
  ring

lemma avg_inv_coord (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) (i : Fin 3) : avg (fun v => inv a b d v * v i) = b i := by
  have hb (j : Fin 3) := ((gr_coord2 j i).smul (b j)).mono (show |b j| * 1 ≤ |b 0| + |b 1| + |b 2| by
    linarith [le_sum3 b j])
  have h3 := avg_add3 (by norm_num) hb
  have g1 : Gr 1 (|a| * 1) (fun v => a * v i) := (gr_coord i).smul a
  have g2 : Gr (2 + 1) (|d| * (1 * 1)) (fun v => d * (‖v‖ ^ 2 * v i)) := (gr_sq.mul (gr_coord i)).smul d
  rw [avg_congr (g := fun v => (a * v i + (b 0 * (v 0 * v i) + b 1 * (v 1 * v i) + b 2 * (v 2 * v i))) +
      d * (‖v‖ ^ 2 * v i)) (fun v => by unfold inv; ring),
    avg_add ((g1.up (show (1 : ℝ) ≤ 2 by norm_num)).add (((hb 0).add (hb 1)).add (hb 2))) g2 (by norm_num) (by norm_num),
    avg_add g1 (((hb 0).add (hb 1)).add (hb 2)) (by norm_num) (by norm_num), h3, avg_smul, avg_smul, avg_smul, avg_smul,
    avg_smul, avg_coord, avg_coord2, avg_coord2, avg_coord2, avg_odd (f := fun v => ‖v‖ ^ 2 * v i) (fun v => by simp)]
  fin_cases i <;> simp

lemma avg_inv_sq (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) : avg (fun v => inv a b d v * ‖v‖ ^ 2) = 3 * a + 15 * d := by
  have hb (j : Fin 3) := (((gr_coord j).mul gr_sq).smul (b j)).mono (show |b j| * (1 * 1) ≤ |b 0| + |b 1| + |b 2| by
    linarith [le_sum3 b j])
  have h3 := avg_add3 (by norm_num) hb
  have g1 : Gr 2 (|a| * 1) (fun v => a * ‖v‖ ^ 2) := gr_sq.smul a
  have g2 : Gr (2 + 2) (|d| * (1 * 1)) (fun v => d * (‖v‖ ^ 2 * ‖v‖ ^ 2)) := (gr_sq.mul gr_sq).smul d
  have ho (j : Fin 3) := avg_odd (f := fun v => v j * ‖v‖ ^ 2) (fun v => by simp)
  rw [avg_congr (g := fun v => (a * ‖v‖ ^ 2 + (b 0 * (v 0 * ‖v‖ ^ 2) + b 1 * (v 1 * ‖v‖ ^ 2) + b 2 * (v 2 * ‖v‖ ^ 2))) +
      d * (‖v‖ ^ 2 * ‖v‖ ^ 2)) (fun v => by unfold inv; ring),
    avg_add ((g1.up (show (2 : ℝ) ≤ 1 + 2 by norm_num)).add (((hb 0).add (hb 1)).add (hb 2))) g2 (by norm_num) (by norm_num),
    avg_add g1 (((hb 0).add (hb 1)).add (hb 2)) (by norm_num) (by norm_num), h3, avg_smul, avg_smul, avg_smul, avg_smul,
    avg_smul, avg_sq, avg_four, ho, ho, ho]
  ring

/-- The coefficient of `|v|²` in the projection. -/
noncomputable def cD (f : Vec3 → ℝ) : ℝ := (avg (fun v => f v * ‖v‖ ^ 2) - 3 * avg f) / 6

/-- The orthogonal projection to the invariants. -/
noncomputable def proj (f : Vec3 → ℝ) : Vec3 → ℝ := inv (avg f - 3 * cD f) (fun i => avg (fun v => f v * v i)) (cD f)

lemma orth_iff {f : Vec3 → ℝ} : OrthInv stdGas f ↔
    avg f = 0 ∧ (∀ i, avg (fun v => f v * v i) = 0) ∧ avg (fun v => f v * ‖v‖ ^ 2) = 0 := by
  unfold OrthInv avg
  simp only [mul_assoc]

lemma orth_proj {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) : OrthInv stdGas (fun v => f v - proj f v) := by
  rw [orth_iff]
  have hp := gr_inv (avg f - 3 * cD f) (fun i => avg (fun v => f v * v i)) (cD f)
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [avg_sub hf (g := proj f) hp hm (by norm_num)]
    unfold proj
    rw [avg_inv]
    ring
  · rw [avg_congr (g := fun v => f v * v i - proj f v * v i) (fun v => by ring),
      avg_sub (hf.mul (gr_coord i)) (g := fun v => proj f v * v i) (hp.mul (gr_coord i)) (by linarith) (by norm_num)]
    unfold proj
    rw [avg_inv_coord]
    ring
  · rw [avg_congr (g := fun v => f v * ‖v‖ ^ 2 - proj f v * ‖v‖ ^ 2) (fun v => by ring),
      avg_sub (hf.mul gr_sq) (g := fun v => proj f v * ‖v‖ ^ 2) (hp.mul gr_sq) (by linarith) (by norm_num)]
    unfold proj
    rw [avg_inv_sq]
    unfold cD
    ring

lemma gr_proj {f : Vec3 → ℝ} {L : ℝ} (h0 : |avg f| ≤ L) (h1 : ∀ i, |avg (fun v => f v * v i)| ≤ L)
    (h2 : |avg (fun v => f v * ‖v‖ ^ 2)| ≤ L) : Gr 2 (7 * L) (proj f) := by
  refine (gr_inv _ _ _).mono ?_
  have hL := (abs_nonneg _).trans h0
  have hd : |cD f| ≤ 2 / 3 * L := by
    unfold cD
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)]
    have : |3 * avg f| ≤ 3 * L := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    exact (asub h2 this).trans (by linarith)
  have ha : |avg f - 3 * cD f| ≤ 3 * L := by
    have : |3 * cD f| ≤ 3 * (2 / 3 * L) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    exact (asub h0 this).trans (by linarith)
  linarith [h1 0, h1 1, h1 2]

/-- An orthogonal function has the mean zero against each invariant. -/
lemma orth_inv {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (ho : OrthInv stdGas f) (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) :
    avg (fun v => f v * inv a b d v) = 0 := by
  obtain ⟨h0, h1, h2⟩ := orth_iff.mp ho
  have hb (i : Fin 3) := ((hf.mul (gr_coord i)).smul (b i)).mono (show |b i| * (K * 1) ≤ (|b 0| + |b 1| + |b 2|) * K by
    have := hf.nonneg
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (le_sum3 b i) this)
  have h3 := avg_add3 (by linarith) hb
  have g1 : Gr m (|a| * K) (fun v => a * f v) := hf.smul a
  have g2 : Gr (m + 2) (|d| * (K * 1)) (fun v => d * (f v * ‖v‖ ^ 2)) := (hf.mul gr_sq).smul d
  rw [avg_congr (g := fun v => (a * f v + (b 0 * (f v * v 0) + b 1 * (f v * v 1) + b 2 * (f v * v 2))) +
      d * (f v * ‖v‖ ^ 2)) (fun v => by unfold inv; ring),
    avg_add ((g1.up (show m ≤ m + 1 by linarith)).add (((hb 0).add (hb 1)).add (hb 2))) g2 (by linarith) (by linarith),
    avg_add g1 (((hb 0).add (hb 1)).add (hb 2)) hm (by linarith), h3, avg_smul, avg_smul, avg_smul, avg_smul, avg_smul, h0, h2,
    h1, h1, h1]
  ring

/-! ### The collision frequency -/

lemma nu_int (v : Vec3) : Integrable (fun w => ‖v - w‖ * stdGas w) := by
  have h : Gr 1 (2 * ang v) (fun w => ‖v - w‖) := ⟨by fun_prop, fun w => by
    rw [Real.rpow_one, abs_of_nonneg (norm_nonneg _)]
    linarith [norm_sub_le_ang v w]⟩
  exact (h.int (by norm_num)).congr (Eventually.of_forall fun w => mul_comm _ _)

lemma nu_eq (v : Vec3) : nu stdGas v = avg (fun w => ‖v - w‖) := by
  unfold nu avg
  exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)

lemma gr_dist (v : Vec3) : Gr 1 (2 * ang v) (fun w => ‖v - w‖) := ⟨by fun_prop, fun w => by
  rw [Real.rpow_one, abs_of_nonneg (norm_nonneg _)]
  linarith [norm_sub_le_ang v w]⟩

lemma gr_norm : Gr 1 1 (fun w : Vec3 => ‖w‖) := ⟨by fun_prop, fun w => by
  rw [Real.rpow_one, abs_of_nonneg (norm_nonneg _), one_mul]
  exact norm_le_ang w⟩

lemma nu_upper : ∃ C : ℝ, 0 < C ∧ ∀ v, nu stdGas v ≤ C * ang v := by
  have h1 : Gr 1 1 ang := ⟨continuous_ang.measurable, fun v => by rw [Real.rpow_one, abs_of_pos (ang_pos v), one_mul]⟩
  have h0 : 0 ≤ avg ang := avg_nonneg fun v => (ang_pos v).le
  refine ⟨2 * avg ang + 1, by positivity, fun v => ?_⟩
  rw [nu_eq]
  have h2 := avg_mono_le (gr_dist v) (h1.smul (2 * ang v)) (by norm_num) (by norm_num) (fun w => by
    have := norm_sub_le_ang v w
    linarith)
  rw [avg_smul] at h2
  have := ang_pos v
  nlinarith

lemma std_neg (v : Vec3) : stdGas (-v) = stdGas v := by
  unfold stdGas maxwellian
  simp

lemma nu_lower : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ang v ≤ nu stdGas v := by
  have hμ : 0 < avg (fun w => ‖w‖) := by
    have hi := gr_norm.int (by norm_num)
    have hc : Continuous fun v : Vec3 => stdGas v * ‖v‖ := continuous_stdGas.mul continuous_norm
    have h0 : ∀ v : Vec3, 0 ≤ stdGas v * ‖v‖ := fun v => mul_nonneg (stdGas_pos v).le (norm_nonneg v)
    unfold avg
    rw [integral_pos_iff_support_of_nonneg h0 hi]
    refine (isOpen_ne_fun hc continuous_const).measure_pos volume ⟨e1, ?_⟩
    change stdGas e1 * ‖e1‖ ≠ 0
    rw [e1_norm, mul_one]
    exact (stdGas_pos _).ne'
  set μ := avg (fun w => ‖w‖) with hμd
  have hsymm : ∀ v, avg (fun w => ‖v + w‖) = nu stdGas v := by
    intro v
    rw [nu_eq]
    have h1 := integral_neg_eq_self (fun w : Vec3 => stdGas w * ‖v - w‖) volume
    unfold avg
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [std_neg, sub_neg_eq_add]
  have gp (v : Vec3) : Gr 1 (2 * ang v) (fun w => ‖v + w‖) := ⟨by fun_prop, fun w => by
    have h := (gr_dist v).bd (-w)
    simp only [sub_neg_eq_add] at h
    have e : ang (-w) = ang w := by unfold ang; rw [norm_neg]
    rwa [e] at h⟩
  have h2 : ∀ v, 2 * nu stdGas v = avg (fun w => ‖v - w‖ + ‖v + w‖) := by
    intro v
    rw [avg_add (gr_dist v) (gp v) (by norm_num) (by norm_num), hsymm, ← nu_eq]
    ring
  refine ⟨min 1 μ / 2, by positivity, fun v => ?_⟩
  have h3 : 2 * ‖v‖ ≤ 2 * nu stdGas v := by
    rw [h2]
    have := avg_mono_le (gr_const (2 * ‖v‖)) ((gr_dist v).add (gp v)) (by norm_num) (by norm_num) (fun w => by
      have := norm_add_le (v - w) (v + w)
      rw [show v - w + (v + w) = (2 : ℝ) • v by rw [two_smul]; abel, norm_smul] at this
      simpa using this)
    rw [avg_congr (g := fun _ => (2 * ‖v‖) * 1) (fun v => by ring), avg_smul, avg_one] at this
    linarith
  have h4 : 2 * μ ≤ 2 * nu stdGas v := by
    rw [h2]
    have := avg_mono_le (gr_norm.smul 2) ((gr_dist v).add (gp v)) (by norm_num) (by norm_num) (fun w => by
      have := norm_sub_le (v + w) (v - w)
      rw [show v + w - (v - w) = (2 : ℝ) • w by rw [two_smul]; abel, norm_smul] at this
      simpa [add_comm] using this)
    rw [avg_smul] at this
    linarith
  have h5 := ang_le_one_add v
  have h6 : min 1 μ ≤ 1 := min_le_left _ _
  have h7 : min 1 μ ≤ μ := min_le_right _ _
  have h8 : 0 < min 1 μ := lt_min one_pos hμ
  have h9 := norm_nonneg v
  nlinarith

lemma nu_pos (v : Vec3) : 0 < nu stdGas v := by
  obtain ⟨c, hc, h⟩ := nu_lower
  exact (mul_pos hc (ang_pos v)).trans_le (h v)

lemma measurable_nu : Measurable (nu stdGas) := by
  have h1 : Measurable (fun q : Vec3 × Vec3 => ‖q.1 - q.2‖ * stdGas q.2) :=
    (by fun_prop : Measurable fun q : Vec3 × Vec3 => ‖q.1 - q.2‖).mul (continuous_stdGas.measurable.comp measurable_snd)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable

lemma gr_nu : ∃ C : ℝ, 0 < C ∧ Gr 1 C (nu stdGas) := by
  obtain ⟨C, hC, h⟩ := nu_upper
  exact ⟨C, hC, measurable_nu, fun v => by rw [Real.rpow_one, abs_of_pos (nu_pos v)]; exact h v⟩

/-- Division by the collision frequency gains one power. -/
lemma gr_div_nu {m K c : ℝ} {f : Vec3 → ℝ} (hc : 0 < c) (h : ∀ v, c * ang v ≤ nu stdGas v) (hf : Gr (m + 1) K f) :
    Gr m (K / c) (fun v => f v / nu stdGas v) := ⟨hf.meas.div measurable_nu, fun v => by
  have hv := ang_pos v
  have hn := nu_pos v
  have hK := hf.nonneg
  have hb := hf.bd v
  rw [Real.rpow_add_one hv.ne'] at hb
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hw := wpos m v
  calc _ ≤ K * (ang v ^ m * ang v) := hb
    _ = K / c * ang v ^ m * (c * ang v) := by field_simp
    _ ≤ K / c * ang v ^ m * nu stdGas v := by have := h v; gcongr⟩

/-! ### The gain operator -/

/-- `K f = ν f - 𝓛_M f`. -/
noncomputable def gain (f : Vec3 → ℝ) (v : Vec3) : ℝ := nu stdGas v * f v - linL stdGas f v

lemma linL_split (f : Vec3 → ℝ) (v : Vec3) : linL stdGas f v = nu stdGas v * f v - gain f v := by
  unfold gain
  ring

lemma gain_eq {m K : ℝ} (hm : 0 ≤ m) {f : Vec3 → ℝ} (hf : Gr m K f) (v : Vec3) :
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * (f (vPost v p.1 p.2.1) + f (wPost v p.1 p.2.1) - f p.1))
      (volume.prod sphereProb) ∧
    gain f v = ∫ p : Vec3 × Sphere2, ‖v - p.1‖ * stdGas p.1 * (f (vPost v p.1 p.2.1) + f (wPost v p.1 p.2.1) - f p.1)
      ∂(volume.prod sphereProb) := by
  have h1 := linI_integrable hm hf.meas hf.bd v
  have h2 : Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * f v) (volume.prod sphereProb) :=
    ((nu_int v).comp_fst sphereProb).mul_const (f v)
  have e : (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * stdGas p.1 * (f (vPost v p.1 p.2.1) + f (wPost v p.1 p.2.1) - f p.1)) =
      fun p => linI stdGas f v p + ‖v - p.1‖ * stdGas p.1 * f v := by
    funext p
    unfold linI collDiff
    ring
  refine ⟨by rw [e]; exact h1.add h2, ?_⟩
  rw [e, integral_add h1 h2]
  unfold gain
  rw [linL_eq h1, integral_mul_const, integral_fun_fst (μ := volume) (ν := sphereProb) (fun w : Vec3 => ‖v - w‖ * stdGas w),
    probReal_univ, one_smul]
  unfold nu
  ring

lemma gr_linL {m : ℝ} (hm : 0 ≤ m) : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (f : Vec3 → ℝ), Gr m K f → Gr (m + 1) (C * K) (linL stdGas f) := by
  have hg := gMom_nonneg (m + 1)
  refine ⟨16 * gMom (m + 1) + 1, by positivity, fun K f hf => ⟨measurable_linL continuous_stdGas.measurable hf.meas, fun v => ?_⟩⟩
  have h := linL_tail hm hf.nonneg le_rfl hf.meas (tail_zero hf.bd) v
  have hv := norm_nonneg v
  norm_num at h
  refine h.trans ?_
  have hK := hf.nonneg
  have := wpos (m + 1) v
  have h2 : 0 ≤ K * ang v ^ (m + 1) := by positivity
  nlinarith

lemma linL_sub {m K L : ℝ} (hm : 0 ≤ m) {f g : Vec3 → ℝ} (hf : Gr m K f) (hg : Gr m L g) (v : Vec3) :
    linL stdGas (fun v => f v - g v) v = linL stdGas f v - linL stdGas g v := by
  have := linL_comb hm hf.meas hg.meas hf.bd hg.bd 1 (-1) v
  rw [show (fun v => f v - g v) = fun v => 1 * f v + -1 * g v by funext v; ring, this]
  ring

lemma linL_inv (a : ℝ) (b : Fin 3 → ℝ) (d : ℝ) (v : Vec3) : linL stdGas (inv a b d) v = 0 := by
  unfold linL
  simp only [inv_coll, mul_zero, integral_zero, neg_zero]

end GasFollowsEuler.LinInv

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Defs

public import BoltzmannRelaxation.Witness

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.PartA_Main

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

public import Mathlib.Analysis.Normed.Module.WeakDual

public import Mathlib.Analysis.InnerProductSpace.Dual

public import Mathlib.MeasureTheory.Function.L2Space

public import Mathlib.MeasureTheory.Function.ContinuousMapDense

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public import Mathlib.Analysis.Calculus.BumpFunction.Normed

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

/-!
# Compactness

Lemmas from the proof of convergence in `L¹` in Section 5 of the companion paper: weak limits, free transport, collision
invariants and lower semicontinuity of the entropy production.
-/

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal Topology RealInnerProductSpace

/-! ### Helper equivalences and Gaussian / Maxwellian moment formulas -/

/-- Volume-preserving measurable equivalence `Vec3 ≃ᵐ ℝ × (ℝ × ℝ)` sending `v ↦ (v 0, (v 1, v 2))`. -/
noncomputable def vec3EquivProd : Vec3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))

lemma vec3EquivProd_mp : MeasurePreserving vec3EquivProd (volume : Measure Vec3) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod h2
  have hFin : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))))
      volume volume := by
    simpa only [MeasurableEquiv.coe_trans, Measure.volume_eq_prod] using h3.comp h1
  exact hFin.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

lemma vec3EquivProd_apply (v : Vec3) : vec3EquivProd v = (v 0, (v 1, v 2)) := rfl

lemma vec3EquivProd_symm_apply (q : ℝ × (ℝ × ℝ)) :
    vec3EquivProd.symm q 0 = q.1 ∧
    vec3EquivProd.symm q 1 = q.2.1 ∧
    vec3EquivProd.symm q 2 = q.2.2 := by
  have h := vec3EquivProd_apply (vec3EquivProd.symm q)
  rw [vec3EquivProd.apply_symm_apply] at h
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

lemma integral_sq_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have hint0 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq ha
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul (2 / a)).mono'
      (by fun_prop : Measurable fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
    have hexp_pos : 0 < Real.exp ((a / 2) * x ^ 2) := Real.exp_pos _
    have hsplit : Real.exp (-a * x ^ 2) =
        Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h2 : x ^ 2 * (Real.exp ((a / 2) * x ^ 2))⁻¹ ≤ 2 / a := by
      rw [mul_inv_le_iff₀ hexp_pos]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / a)
      have hsimp : (2 / a) * (a / 2 * x ^ 2) = x ^ 2 := by field_simp
      linarith
    calc x ^ 2 * (Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹)
        = (x ^ 2 * (Real.exp ((a / 2) * x ^ 2))⁻¹) * Real.exp (-(a / 2) * x ^ 2) := by ring
      _ ≤ (2 / a) * Real.exp (-(a / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => -(t / (2 * a)) * Real.exp (-a * t ^ 2))
        (x ^ 2 * Real.exp (-a * x ^ 2) - (2 * a)⁻¹ * Real.exp (-a * x ^ 2)) x := by
    intro x
    have hd1 : HasDerivAt (fun t : ℝ => -(t / (2 * a))) (-(2 * a)⁻¹) x := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_id x).mul_const (-(2 * a)⁻¹))
    have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        (Real.exp (-a * x ^ 2) * (-2 * a * x)) x := by
      have hpoly : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (-a) using 1; ring
      exact hpoly.exp
    convert hd1.mul hd2 using 1
    field_simp
    ring
  have hdiff_int : Integrable
      (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2) - (2 * a)⁻¹ * Real.exp (-a * x ^ 2)) volume :=
    hint2.sub (hint0.const_mul _)
  have h_eq : ∀ R : ℝ,
      (∫ x in (-R)..R, (x ^ 2 * Real.exp (-a * x ^ 2) - (2 * a)⁻¹ * Real.exp (-a * x ^ 2))) =
        -(R / a) * Real.exp (-a * R ^ 2) := by
    intro R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hdiff_int.intervalIntegrable)]
    simp only [neg_sq]
    ring
  have htend1 : Tendsto
      (fun R : ℝ => ∫ x in (-R)..R,
        (x ^ 2 * Real.exp (-a * x ^ 2) - (2 * a)⁻¹ * Real.exp (-a * x ^ 2)))
      atTop (nhds (∫ x : ℝ, (x ^ 2 * Real.exp (-a * x ^ 2) - (2 * a)⁻¹ * Real.exp (-a * x ^ 2)))) :=
    intervalIntegral_tendsto_integral hdiff_int tendsto_neg_atTop_atBot tendsto_id
  have htend2 : Tendsto (fun R : ℝ => -(R / a) * Real.exp (-a * R ^ 2)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ => (a ^ 2 * R)⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (div_pos hR ha),
        abs_of_pos (Real.exp_pos _)]
      have h1 : a * R ^ 2 ≤ Real.exp (a * R ^ 2) := by
        linarith [Real.add_one_le_exp (a * R ^ 2)]
      have hexp_inv : Real.exp (-a * R ^ 2) = (Real.exp (a * R ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp_inv]
      have hle : (Real.exp (a * R ^ 2))⁻¹ ≤ (a * R ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) h1
      calc (R / a) * (Real.exp (a * R ^ 2))⁻¹
          ≤ (R / a) * (a * R ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (a ^ 2 * R)⁻¹ := by field_simp
    · have h1 : Tendsto (fun R : ℝ => a ^ 2 * R) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) tendsto_id
      exact tendsto_inv_atTop_zero.comp h1
  have hzero : ∫ x : ℝ, (x ^ 2 * Real.exp (-a * x ^ 2) - (2 * a)⁻¹ * Real.exp (-a * x ^ 2)) = 0 :=
    tendsto_nhds_unique htend1 (htend2.congr (fun R => (h_eq R).symm))
  rw [integral_sub hint2 (hint0.const_mul _), integral_const_mul, integral_gaussian a] at hzero
  linarith [show (2 * a)⁻¹ * Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / a) / (2 * a) by ring]

lemma integral_exp_neg_mul_sq_vec3_eq {a : ℝ} (ha : 0 < a) :
    ∫ v : Vec3, Real.exp (-a * ‖v‖ ^ 2) = (Real.pi / a) ^ ((3 : ℝ) / 2) := by
  let g : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    Real.exp (-a * q.1 ^ 2) * (Real.exp (-a * q.2.1 ^ 2) * Real.exp (-a * q.2.2 ^ 2))
  have heq : (fun v : Vec3 => Real.exp (-a * ‖v‖ ^ 2)) = fun v : Vec3 => g (vec3EquivProd v) := by
    ext v
    simp only [g, vec3EquivProd_apply, norm_sq_vec3, ← Real.exp_add]
    congr 1; ring
  rw [heq, vec3EquivProd_mp.integral_comp']
  have hprod : ∫ q : ℝ × (ℝ × ℝ), g q =
      (∫ x : ℝ, Real.exp (-a * x ^ 2)) *
        ((∫ y : ℝ, Real.exp (-a * y ^ 2)) * (∫ z : ℝ, Real.exp (-a * z ^ 2))) := by
    dsimp only [g]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2))
        (g := fun yz : ℝ × ℝ => Real.exp (-a * yz.1 ^ 2) * Real.exp (-a * yz.2 ^ 2)),
      Measure.volume_eq_prod,
      integral_prod_mul (f := fun y : ℝ => Real.exp (-a * y ^ 2))
        (g := fun z : ℝ => Real.exp (-a * z ^ 2))]
  rw [hprod, integral_gaussian a, Real.sqrt_eq_rpow]
  rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
  norm_num

lemma integral_maxwellian {ρ temp : ℝ} (htemp : 0 < temp) (u : Vec3) :
    ∫ v : Vec3, maxwellian ρ u temp v = ρ := by
  unfold maxwellian
  rw [integral_const_mul]
  have hshift : (∫ v : Vec3, Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) =
      ∫ v : Vec3, Real.exp (-(1 / (2 * temp)) * ‖v‖ ^ 2) := by
    have h1 := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun v : Vec3 => Real.exp (-‖v‖ ^ 2 / (2 * temp))) u
    rw [h1]
    congr 1; ext v; congr 1; ring
  rw [hshift, integral_exp_neg_mul_sq_vec3_eq (by positivity : 0 < 1 / (2 * temp))]
  have hsimp : Real.pi / (1 / (2 * temp)) = 2 * Real.pi * temp := by field_simp
  rw [hsimp]
  have hpos : 0 < 2 * Real.pi * temp := by positivity
  rw [mul_assoc, ← Real.rpow_add hpos]
  norm_num

lemma integral_maxwellian_smul {ρ temp : ℝ} (htemp : 0 < temp) (u : Vec3) :
    ∫ v : Vec3, maxwellian ρ u temp v • v = ρ • u := by
  have hint_m : Integrable (maxwellian ρ u temp) volume := by
    unfold maxwellian
    have h0 : Integrable (fun v : Vec3 => Real.exp (-(1 / (2 * temp)) * ‖v‖ ^ 2)) volume :=
      integrable_exp_neg_mul_sq_vec3 (by positivity)
    have h1 : Integrable (fun v : Vec3 => Real.exp (-‖v - u‖ ^ 2 / (2 * temp))) volume := by
      have := h0.comp_sub_right u
      refine this.congr (Eventually.of_forall fun v => ?_)
      ring_nf
    exact h1.const_mul _
  have hcoord : ∀ i : Fin 3, ∫ v : Vec3, maxwellian ρ u temp v * (v i - u i) = 0 := by
    intro i
    have hshift := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
      (fun v : Vec3 => maxwellian ρ 0 temp v * v i) u
    have heq : (fun v : Vec3 => maxwellian ρ u temp v * (v i - u i)) =
        fun v : Vec3 => maxwellian ρ 0 temp (v - u) * (v - u) i := by
      ext v; unfold maxwellian; simp
    rw [heq, hshift]
    set a : ℝ := 1 / (2 * temp)
    set c0 : ℝ := ρ * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
    have heq2 : (fun v : Vec3 => maxwellian ρ 0 temp v * v i) =
        fun v : Vec3 => c0 * (v i * Real.exp (-a * ‖v‖ ^ 2)) := by
      ext v; unfold maxwellian; simp only [sub_zero, a, c0]; ring_nf
    rw [heq2, integral_const_mul]
    have h1d_zero : ∫ x : ℝ, x * Real.exp (-a * x ^ 2) = 0 := by
      have hodd : ∫ x : ℝ, (-x) * Real.exp (-a * (-x) ^ 2) =
          ∫ x : ℝ, x * Real.exp (-a * x ^ 2) :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => x * Real.exp (-a * x ^ 2))
      have hodd' : -(∫ x : ℝ, x * Real.exp (-a * x ^ 2)) = ∫ x : ℝ, x * Real.exp (-a * x ^ 2) := by
        simpa only [neg_sq, ← neg_mul_eq_neg_mul, integral_neg] using hodd
      linarith
    have hzero_vec : ∫ v : Vec3, v i * Real.exp (-a * ‖v‖ ^ 2) = 0 := by
      fin_cases i
      · change ∫ v : Vec3, v 0 * Real.exp (-a * ‖v‖ ^ 2) = 0
        let f0 : ℝ × (ℝ × ℝ) → ℝ := fun q =>
          (q.1 * Real.exp (-a * q.1 ^ 2)) * (Real.exp (-a * q.2.1 ^ 2) * Real.exp (-a * q.2.2 ^ 2))
        have hc : (fun v : Vec3 => v 0 * Real.exp (-a * ‖v‖ ^ 2)) = fun v => f0 (vec3EquivProd v) := by
          ext v; simp only [f0, vec3EquivProd_apply, norm_sq_vec3]
          rw [show Real.exp (-a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) =
            Real.exp (-a * v 0 ^ 2) * (Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring
        rw [hc, vec3EquivProd_mp.integral_comp']
        dsimp only [f0]
        rw [Measure.volume_eq_prod,
          integral_prod_mul (f := fun x : ℝ => x * Real.exp (-a * x ^ 2))
            (g := fun yz : ℝ × ℝ => Real.exp (-a * yz.1 ^ 2) * Real.exp (-a * yz.2 ^ 2)),
          h1d_zero, zero_mul]
      · change ∫ v : Vec3, v 1 * Real.exp (-a * ‖v‖ ^ 2) = 0
        let f1 : ℝ × (ℝ × ℝ) → ℝ := fun q =>
          Real.exp (-a * q.1 ^ 2) * ((q.2.1 * Real.exp (-a * q.2.1 ^ 2)) * Real.exp (-a * q.2.2 ^ 2))
        have hc : (fun v : Vec3 => v 1 * Real.exp (-a * ‖v‖ ^ 2)) = fun v => f1 (vec3EquivProd v) := by
          ext v; simp only [f1, vec3EquivProd_apply, norm_sq_vec3]
          rw [show Real.exp (-a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) =
            Real.exp (-a * v 0 ^ 2) * (Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring
        rw [hc, vec3EquivProd_mp.integral_comp']
        dsimp only [f1]
        rw [Measure.volume_eq_prod,
          integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2))
            (g := fun yz : ℝ × ℝ => (yz.1 * Real.exp (-a * yz.1 ^ 2)) * Real.exp (-a * yz.2 ^ 2)),
          Measure.volume_eq_prod,
          integral_prod_mul (f := fun y : ℝ => y * Real.exp (-a * y ^ 2))
            (g := fun z : ℝ => Real.exp (-a * z ^ 2)),
          h1d_zero, zero_mul, mul_zero]
      · change ∫ v : Vec3, v 2 * Real.exp (-a * ‖v‖ ^ 2) = 0
        let f2 : ℝ × (ℝ × ℝ) → ℝ := fun q =>
          Real.exp (-a * q.1 ^ 2) * (Real.exp (-a * q.2.1 ^ 2) * (q.2.2 * Real.exp (-a * q.2.2 ^ 2)))
        have hc : (fun v : Vec3 => v 2 * Real.exp (-a * ‖v‖ ^ 2)) = fun v => f2 (vec3EquivProd v) := by
          ext v; simp only [f2, vec3EquivProd_apply, norm_sq_vec3]
          rw [show Real.exp (-a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) =
            Real.exp (-a * v 0 ^ 2) * (Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring
        rw [hc, vec3EquivProd_mp.integral_comp']
        dsimp only [f2]
        rw [Measure.volume_eq_prod,
          integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2))
            (g := fun yz : ℝ × ℝ => Real.exp (-a * yz.1 ^ 2) * (yz.2 * Real.exp (-a * yz.2 ^ 2))),
          Measure.volume_eq_prod,
          integral_prod_mul (f := fun y : ℝ => Real.exp (-a * y ^ 2))
            (g := fun z : ℝ => z * Real.exp (-a * z ^ 2)),
          h1d_zero, mul_zero, mul_zero]
    rw [hzero_vec, mul_zero]
  have hint_mv : Integrable (fun v : Vec3 => maxwellian ρ u temp v • v) volume := by
    obtain ⟨KM, _, hKM⟩ :=
      maxwellian_weighted_bound 7 (|ρ| + 1) temp u (by norm_num) (by positivity) htemp
    refine ((integrable_ang_rpow_neg (by norm_num : (3 : ℝ) < 6)).const_mul KM).mono'
      (by unfold maxwellian; fun_prop : Measurable fun v : Vec3 =>
        maxwellian ρ u temp v • v).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hle : |maxwellian ρ u temp v| ≤ maxwellian (|ρ| + 1) u temp v := by
      unfold maxwellian
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)),
        abs_of_pos (Real.exp_pos _)]
      gcongr; linarith
    have hv : ‖v‖ ≤ ang v := by
      unfold ang angR
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hKM' := hKM v
    have hang_pos : 0 < ang v := ang_pos v
    calc |maxwellian ρ u temp v| * ‖v‖
        ≤ maxwellian (|ρ| + 1) u temp v * ang v :=
          mul_le_mul hle hv (norm_nonneg v) (le_of_lt (maxwellian_pos (by positivity) htemp u v))
      _ = (ang v ^ (7 : ℝ) * maxwellian (|ρ| + 1) u temp v) * ang v ^ (-6 : ℝ) := by
          have hrpow_id : ang v ^ (7 : ℝ) * ang v ^ (-6 : ℝ) = ang v := by
            rw [← Real.rpow_add hang_pos]; norm_num
          calc maxwellian (|ρ| + 1) u temp v * ang v
              = maxwellian (|ρ| + 1) u temp v * (ang v ^ (7 : ℝ) * ang v ^ (-6 : ℝ)) := by
                rw [hrpow_id]
            _ = (ang v ^ (7 : ℝ) * maxwellian (|ρ| + 1) u temp v) * ang v ^ (-6 : ℝ) := by ring
      _ ≤ KM * ang v ^ (-6 : ℝ) :=
          mul_le_mul_of_nonneg_right hKM' (Real.rpow_nonneg hang_pos.le _)
  ext i
  have heval : (∫ v : Vec3, maxwellian ρ u temp v • v) i =
      ∫ v : Vec3, maxwellian ρ u temp v * v i := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_mv
    simpa [EuclideanSpace.proj, smul_eq_mul] using hproj.symm
  rw [heval, PiLp.smul_apply, smul_eq_mul]
  have h1 : Integrable (fun v : Vec3 => maxwellian ρ u temp v * v i) volume := by
    simpa [EuclideanSpace.proj, smul_eq_mul] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_mv
  have h2 : Integrable (fun v : Vec3 => maxwellian ρ u temp v * u i) volume :=
    hint_m.mul_const (u i)
  have hsub := integral_sub h1 h2
  have hzero : ∫ v : Vec3, (maxwellian ρ u temp v * v i - maxwellian ρ u temp v * u i) = 0 := by
    simpa [mul_sub] using hcoord i
  rw [hzero, integral_mul_const, integral_maxwellian htemp u] at hsub
  linarith

lemma integral_maxwellian_norm_sub_sq {ρ temp : ℝ} (htemp : 0 < temp) (u : Vec3) :
    ∫ v : Vec3, ‖v - u‖ ^ 2 * maxwellian ρ u temp v = 3 * ρ * temp := by
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
    (fun v : Vec3 => ‖v‖ ^ 2 * maxwellian ρ 0 temp v) u
  have heq : (fun v : Vec3 => ‖v - u‖ ^ 2 * maxwellian ρ u temp v) =
      fun v : Vec3 => ‖v - u‖ ^ 2 * maxwellian ρ 0 temp (v - u) := by
    ext v; unfold maxwellian; simp
  rw [heq, hshift]
  unfold maxwellian
  simp only [sub_zero]
  set a : ℝ := 1 / (2 * temp)
  have ha : 0 < a := by positivity
  set c0 : ℝ := ρ * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)
  have heq2 : (fun v : Vec3 => ‖v‖ ^ 2 * (c0 * Real.exp (-‖v‖ ^ 2 / (2 * temp)))) =
      fun v : Vec3 => c0 * (‖v‖ ^ 2 * Real.exp (-a * ‖v‖ ^ 2)) := by
    ext v; simp only [a]; ring_nf
  rw [heq2, integral_const_mul]
  let g1 : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    (q.1 ^ 2 * Real.exp (-a * q.1 ^ 2)) * (Real.exp (-a * q.2.1 ^ 2) * Real.exp (-a * q.2.2 ^ 2))
  let g2 : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    Real.exp (-a * q.1 ^ 2) * ((q.2.1 ^ 2 * Real.exp (-a * q.2.1 ^ 2)) * Real.exp (-a * q.2.2 ^ 2))
  let g3 : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    Real.exp (-a * q.1 ^ 2) * (Real.exp (-a * q.2.1 ^ 2) * (q.2.2 ^ 2 * Real.exp (-a * q.2.2 ^ 2)))
  have hcomp : (fun v : Vec3 => ‖v‖ ^ 2 * Real.exp (-a * ‖v‖ ^ 2)) =
      fun v : Vec3 => (g1 (vec3EquivProd v) + g2 (vec3EquivProd v)) + g3 (vec3EquivProd v) := by
    ext v
    simp only [g1, g2, g3, vec3EquivProd_apply, norm_sq_vec3]
    have hexp : Real.exp (-a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) =
        Real.exp (-a * v 0 ^ 2) * (Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hcomp, vec3EquivProd_mp.integral_comp' (g := fun q => (g1 q + g2 q) + g3 q)]
  have hint0 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq ha
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul (2 / a)).mono'
      (by fun_prop : Measurable fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
    have hexp_pos : 0 < Real.exp ((a / 2) * x ^ 2) := Real.exp_pos _
    have hsplit : Real.exp (-a * x ^ 2) =
        Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h2 : x ^ 2 * (Real.exp ((a / 2) * x ^ 2))⁻¹ ≤ 2 / a := by
      rw [mul_inv_le_iff₀ hexp_pos]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / a)
      have hsimp : (2 / a) * (a / 2 * x ^ 2) = x ^ 2 := by field_simp
      linarith
    calc x ^ 2 * (Real.exp (-(a / 2) * x ^ 2) * (Real.exp ((a / 2) * x ^ 2))⁻¹)
        = (x ^ 2 * (Real.exp ((a / 2) * x ^ 2))⁻¹) * Real.exp (-(a / 2) * x ^ 2) := by ring
      _ ≤ (2 / a) * Real.exp (-(a / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
  have hI1 : Integrable g1 volume := by
    simpa only [g1, Measure.volume_eq_prod] using hint2.mul_prod (hint0.mul_prod hint0)
  have hI2 : Integrable g2 volume := by
    simpa only [g2, Measure.volume_eq_prod] using hint0.mul_prod (hint2.mul_prod hint0)
  have hI3 : Integrable g3 volume := by
    simpa only [g3, Measure.volume_eq_prod] using hint0.mul_prod (hint0.mul_prod hint2)
  have hI12 : Integrable (fun q => g1 q + g2 q) volume := hI1.add hI2
  rw [integral_add hI12 hI3, integral_add hI1 hI2]
  have hJ1 : ∫ q : ℝ × (ℝ × ℝ), g1 q =
      (Real.sqrt (Real.pi / a) / (2 * a)) * (Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / a)) := by
    dsimp only [g1]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2))
        (g := fun yz : ℝ × ℝ => Real.exp (-a * yz.1 ^ 2) * Real.exp (-a * yz.2 ^ 2)),
      Measure.volume_eq_prod,
      integral_prod_mul (f := fun y : ℝ => Real.exp (-a * y ^ 2))
        (g := fun z : ℝ => Real.exp (-a * z ^ 2)),
      integral_sq_mul_exp_neg_sq ha, integral_gaussian a]
  have hJ2 : ∫ q : ℝ × (ℝ × ℝ), g2 q =
      Real.sqrt (Real.pi / a) * ((Real.sqrt (Real.pi / a) / (2 * a)) * Real.sqrt (Real.pi / a)) := by
    dsimp only [g2]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2))
        (g := fun yz : ℝ × ℝ => (yz.1 ^ 2 * Real.exp (-a * yz.1 ^ 2)) * Real.exp (-a * yz.2 ^ 2)),
      Measure.volume_eq_prod,
      integral_prod_mul (f := fun y : ℝ => y ^ 2 * Real.exp (-a * y ^ 2))
        (g := fun z : ℝ => Real.exp (-a * z ^ 2)),
      integral_sq_mul_exp_neg_sq ha, integral_gaussian a]
  have hJ3 : ∫ q : ℝ × (ℝ × ℝ), g3 q =
      Real.sqrt (Real.pi / a) * (Real.sqrt (Real.pi / a) * (Real.sqrt (Real.pi / a) / (2 * a))) := by
    dsimp only [g3]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2))
        (g := fun yz : ℝ × ℝ => Real.exp (-a * yz.1 ^ 2) * (yz.2 ^ 2 * Real.exp (-a * yz.2 ^ 2))),
      Measure.volume_eq_prod,
      integral_prod_mul (f := fun y : ℝ => Real.exp (-a * y ^ 2))
        (g := fun z : ℝ => z ^ 2 * Real.exp (-a * z ^ 2)),
      integral_sq_mul_exp_neg_sq ha, integral_gaussian a]
  rw [hJ1, hJ2, hJ3]
  have hpi : Real.pi / a = 2 * Real.pi * temp := by simp only [a]; field_simp
  have h2a : 2 * a = temp⁻¹ := by simp only [a]; field_simp
  rw [hpi, h2a]
  have hpos : 0 < 2 * Real.pi * temp := by positivity
  have hcube : Real.sqrt (2 * Real.pi * temp) *
      (Real.sqrt (2 * Real.pi * temp) * Real.sqrt (2 * Real.pi * temp)) =
      (2 * Real.pi * temp) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    norm_num
  have hcancel : (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * temp) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  calc c0 * (Real.sqrt (2 * Real.pi * temp) / temp⁻¹ *
          (Real.sqrt (2 * Real.pi * temp) * Real.sqrt (2 * Real.pi * temp)) +
        Real.sqrt (2 * Real.pi * temp) *
          (Real.sqrt (2 * Real.pi * temp) / temp⁻¹ * Real.sqrt (2 * Real.pi * temp)) +
        Real.sqrt (2 * Real.pi * temp) *
          (Real.sqrt (2 * Real.pi * temp) * (Real.sqrt (2 * Real.pi * temp) / temp⁻¹)))
      = 3 * ρ * temp *
          ((2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) *
            (Real.sqrt (2 * Real.pi * temp) *
              (Real.sqrt (2 * Real.pi * temp) * Real.sqrt (2 * Real.pi * temp)))) := by
        simp only [c0, div_inv_eq_mul]; ring
    _ = 3 * ρ * temp := by rw [hcube, hcancel, mul_one]

/-! ### Helper lemmas for Step 4 -/

/-! ### Helpers A & B: Weak-* compactness and free-transport limit -/

/-- Space-time measure `dt dx dv` on `(0, 1) × 𝕋 × ℝ³`. -/
noncomputable abbrev stMeasure : Measure (ℝ × Torus1 × Vec3) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod volume

lemma stMeasure_eq_restrict :
    stMeasure = (volume : Measure (ℝ × Torus1 × Vec3)).restrict (Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  unfold stMeasure
  rw [Measure.volume_eq_prod (α := ℝ) (β := Torus1 × Vec3), Measure.restrict_prod_eq_prod_univ]

/-- Weighted finite space-time measure `ν = ⟨v⟩⁻⁴ stMeasure`, equivalent to `stMeasure`. -/
noncomputable def stWeightMeasure : Measure (ℝ × Torus1 × Vec3) :=
  stMeasure.withDensity (fun txv => ENNReal.ofReal (ang txv.2.2 ^ (-4 : ℝ)))

lemma stWeightMeasure_isFinite : IsFiniteMeasure stWeightMeasure := by
  constructor
  unfold stWeightMeasure stMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (fun txv : ℝ × Torus1 × Vec3 => ENNReal.ofReal (ang txv.2.2 ^ (-4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((measurable_ang.comp measurable_snd.snd).pow_const _)
  rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
  have hinner : ∀ t : ℝ,
      ∫⁻ xv : Torus1 × Vec3, ENNReal.ofReal (ang xv.2 ^ (-4 : ℝ)) =
        ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-4 : ℝ)) := by
    intro _
    rw [Measure.volume_eq_prod (α := Torus1) (β := Vec3),
      MeasureTheory.lintegral_prod (fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ (-4 : ℝ)))
        (ENNReal.measurable_ofReal.comp ((measurable_ang.comp measurable_snd).pow_const _)).aemeasurable]
    simp only [lintegral_const, volume_torus1_univ, mul_one]
  have hinner_eq : (∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ xv : Torus1 × Vec3, ENNReal.ofReal (ang xv.2 ^ (-4 : ℝ))) =
      ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-4 : ℝ)) := by
    rw [lintegral_congr hinner, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  rw [hinner_eq]
  exact lintegral_ang_rpow_neg_lt_top (by norm_num)

/-- `Lp ℝ 2 stWeightMeasure` is separable, proved via compact exhaustions `K_n` and
`ContinuousMap.toLp_denseRange`. -/
lemma separableSpace_L2_stWeightMeasure :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 stWeightMeasure) := by
  classical
  have : IsFiniteMeasure stWeightMeasure := stWeightMeasure_isFinite
  let K : ℕ → Set (ℝ × Torus1 × Vec3) := fun n =>
    Icc (0 : ℝ) 1 ×ˢ (Set.univ ×ˢ Metric.closedBall (0 : Vec3) (n : ℝ))
  have hK_compact : ∀ n, IsCompact (K n) := fun n =>
    isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall (0 : Vec3) (n : ℝ)))
  have hK_closed : ∀ n, IsClosed (K n) := fun n => (hK_compact n).isClosed
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n => (hK_closed n).measurableSet
  let indLp : ℕ → Lp ℝ 2 stWeightMeasure → Lp ℝ 2 stWeightMeasure := fun n F =>
    ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).toLp
      ((K n).indicator (F : ℝ × Torus1 × Vec3 → ℝ))
  -- For each `n`, construct a countable set `S_n ⊆ Lp ℝ 2 stWeightMeasure` approximating `indLp n F`
  have hDn : ∀ n : ℕ, ∃ S : Set (Lp ℝ 2 stWeightMeasure), S.Countable ∧
      ∀ F : Lp ℝ 2 stWeightMeasure, ∀ ε : ℝ, 0 < ε →
        ∃ G ∈ S, dist (indLp n F) G < ε := by
    intro n
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_compact n)
    let νn : Measure (K n) := stWeightMeasure.comap Subtype.val
    have hme := MeasurableEmbedding.subtypeVal (hK_meas n)
    have hνn_fin : IsFiniteMeasure νn := by
      constructor
      have h1 : νn Set.univ = stWeightMeasure (Subtype.val '' (Set.univ : Set (K n))) :=
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s hs => hme.measurableSet_image.mpr hs) _ MeasurableSet.univ
      rw [h1, Set.image_univ, Subtype.range_coe]
      exact measure_lt_top stWeightMeasure (K n)
    have h_dense_C := ContinuousMap.toLp_denseRange (α := K n) ℝ νn (p := 2) ℝ (by norm_num)
    obtain ⟨C0, hC0_cnt, hC0_dense⟩ := TopologicalSpace.exists_countable_dense C(K n, ℝ)
    let extFn : C(K n, ℝ) → (ℝ × Torus1 × Vec3 → ℝ) := fun φ x =>
      if hx : x ∈ K n then φ ⟨x, hx⟩ else 0
    have hext_memLp : ∀ φ : C(K n, ℝ), MemLp (extFn φ) 2 stWeightMeasure := by
      intro φ
      have hm_sub : Measurable (fun x : K n => φ x) := φ.continuous.measurable
      have hmeas : Measurable (extFn φ) :=
        Measurable.dite (f := fun x : K n => φ x) (g := fun _ : ((K n)ᶜ : Set _) => (0 : ℝ))
          hm_sub measurable_const (hK_meas n)
      refine MemLp.of_bound hmeas.aestronglyMeasurable ‖φ‖ (Eventually.of_forall fun x => ?_)
      dsimp only [extFn]
      split_ifs with hx
      · exact ContinuousMap.norm_coe_le_norm φ ⟨x, hx⟩
      · simp [norm_nonneg]
    let toL2 : C(K n, ℝ) → Lp ℝ 2 stWeightMeasure := fun φ => (hext_memLp φ).toLp (extFn φ)
    refine ⟨toL2 '' C0, hC0_cnt.image toL2, fun F ε hε => ?_⟩
    let Fsub : K n → ℝ := fun x => (F : ℝ × Torus1 × Vec3 → ℝ) x.1
    have hmp_sub : MeasurePreserving (Subtype.val : K n → ℝ × Torus1 × Vec3) νn
        (stWeightMeasure.restrict (K n)) := by
      refine ⟨measurable_subtypeVal, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_subtypeVal hs, Measure.restrict_apply hs]
      have hcomap := Measure.comap_apply (Subtype.val : K n → ℝ × Torus1 × Vec3) Subtype.val_injective
        (fun t ht => hme.measurableSet_image.mpr ht) stWeightMeasure (measurable_subtypeVal hs)
      rw [hcomap, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have hFsub_memLp : MemLp Fsub 2 νn :=
      ((Lp.memLp F).restrict (K n)).comp_measurePreserving hmp_sub
    let FsubLp : Lp ℝ 2 νn := hFsub_memLp.toLp Fsub
    have hcont_toLp : Continuous (ContinuousMap.toLp (p := 2) (μ := νn) (E := ℝ) ℝ) :=
      (ContinuousMap.toLp (p := 2) (μ := νn) (E := ℝ) ℝ).continuous
    have hdense_im : Dense (ContinuousMap.toLp (p := 2) (μ := νn) ℝ '' C0) :=
      h_dense_C.dense_image hcont_toLp hC0_dense
    rw [Metric.dense_iff] at hdense_im
    obtain ⟨y, hy_ball, ⟨φ, hφC0, rfl⟩⟩ := hdense_im FsubLp ε hε
    have hdist_sub : dist FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ) < ε := by
      rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
    refine ⟨toL2 φ, ⟨φ, hφC0, rfl⟩, ?_⟩
    have hdist_eq : dist (indLp n F) (toL2 φ) =
        dist FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq_eq : ‖indLp n F - toL2 φ‖ ^ 2 =
          ‖FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        have hL : ∫ x, inner ℝ ((indLp n F - toL2 φ : Lp ℝ 2 stWeightMeasure) x)
              ((indLp n F - toL2 φ : Lp ℝ 2 stWeightMeasure) x) ∂stWeightMeasure =
            ∫ x in K n, ((F : ℝ × Torus1 × Vec3 → ℝ) x - extFn φ x) ^ 2 ∂stWeightMeasure := by
          rw [← integral_indicator (hK_meas n)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (indLp n F) (toL2 φ),
            ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).coeFn_toLp,
            (hext_memLp φ).coeFn_toLp] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
          by_cases hx : x ∈ K n
          · simp [hx, sq]
          · simp [hx, extFn]
        have hR : ∫ x : K n, inner ℝ ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x)
              ((FsubLp - ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ : Lp ℝ 2 νn) x) ∂νn =
            ∫ x : K n, ((F : ℝ × Torus1 × Vec3 → ℝ) x.1 - extFn φ x.1) ^ 2 ∂νn := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub FsubLp (ContinuousMap.toLp (p := 2) (μ := νn) ℝ φ),
            hFsub_memLp.coeFn_toLp,
            ContinuousMap.coeFn_toLp (p := 2) (μ := νn) (𝕜 := ℝ) φ] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
          simp [Fsub, extFn, x.2, sq]
        rw [hL, hR]
        exact (hmp_sub.integral_comp hme (fun x => ((F : ℝ × Torus1 × Vec3 → ℝ) x - extFn φ x) ^ 2)).symm
      rw [← Real.sqrt_sq (norm_nonneg (indLp n F - toL2 φ)), hsq_eq,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hdist_eq]
    exact hdist_sub
  choose S hS_cnt hS_approx using hDn
  refine ⟨⟨⋃ n : ℕ, S n, Set.countable_iUnion hS_cnt, ?_⟩⟩
  rw [Metric.dense_iff]
  intro F ε hε
  -- Show `dist F (indLp n F) → 0` as `n → ∞` via `‖D‖² = ∫ D²` and DCT
  have hUnion_ae : ∀ᵐ x : ℝ × Torus1 × Vec3 ∂stWeightMeasure, ∃ n : ℕ, x ∈ K n := by
    have h1 : ∀ᵐ x : ℝ × Torus1 × Vec3 ∂stMeasure, x.1 ∈ Ioo (0 : ℝ) 1 := by
      rw [stMeasure_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with x hx
      exact hx.1
    have h2 : ∀ᵐ x : ℝ × Torus1 × Vec3 ∂stWeightMeasure, x.1 ∈ Ioo (0 : ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le h1
    filter_upwards [h2] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x.2.2‖
    exact ⟨n, ⟨le_of_lt hx.1, le_of_lt hx.2⟩, trivial,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩
  have hsq_tend : Tendsto (fun n : ℕ =>
      ∫ x, ((F : ℝ × Torus1 × Vec3 → ℝ) x - (K n).indicator (F : ℝ × Torus1 × Vec3 → ℝ) x) ^ 2 ∂stWeightMeasure)
      atTop (nhds 0) := by
    have hdom_tend := tendsto_integral_of_dominated_convergence
      (fun x => ((F : ℝ × Torus1 × Vec3 → ℝ) x) ^ 2)
      (F := fun n x => ((F : ℝ × Torus1 × Vec3 → ℝ) x - (K n).indicator (F : ℝ × Torus1 × Vec3 → ℝ) x) ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun n => ((Lp.aestronglyMeasurable F).sub
        ((Lp.aestronglyMeasurable F).indicator (hK_meas n))).pow 2)
      (Lp.memLp F).integrable_sq
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ K n <;> simp [hx, sq_nonneg])
      (by
        filter_upwards [hUnion_ae] with x ⟨n0, hn0⟩
        refine tendsto_atTop_of_eventually_const (i₀ := n0) fun n hn => ?_
        have hxK : x ∈ K n := ⟨hn0.1, trivial,
          Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hn) hn0.2.2⟩
        simp [hxK])
    simpa using hdom_tend
  have hnorm_eq : ∀ n : ℕ, dist F (indLp n F) =
      Real.sqrt (∫ x, ((F : ℝ × Torus1 × Vec3 → ℝ) x -
        (K n).indicator (F : ℝ × Torus1 × Vec3 → ℝ) x) ^ 2 ∂stWeightMeasure) := by
    intro n
    rw [dist_eq_norm]
    have hsq : ‖F - indLp n F‖ ^ 2 =
        ∫ x, ((F : ℝ × Torus1 × Vec3 → ℝ) x -
          (K n).indicator (F : ℝ × Torus1 × Vec3 → ℝ) x) ^ 2 ∂stWeightMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub F (indLp n F),
        ((Lp.memLp F).indicator (hK_meas n).nullMeasurableSet).coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
      simp [sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have htend_dist : Tendsto (fun n => dist F (indLp n F)) atTop (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun n => (hnorm_eq n).symm
  obtain ⟨n, hn⟩ := (htend_dist.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
  obtain ⟨G, hGS, hGdist⟩ := hS_approx n F (ε / 2) (half_pos hε)
  refine ⟨G, ?_, Set.mem_iUnion.mpr ⟨n, hGS⟩⟩
  rw [Metric.mem_ball]
  calc dist G F = dist F G := dist_comm _ _
    _ ≤ dist F (indLp n F) + dist (indLp n F) G := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn hGdist
    _ = ε := add_halves ε

/-- **Helper A (`weak_star_compact_planar_seq`):**
Any sequence `g_n ≥ 0` on `(0, 1) × 𝕋 × ℝ³` uniformly bounded in `‖·‖_p` (`p > 6`) has a
subsequence converging weakly-`*` in `L^∞((0, 1) × 𝕋 × ℝ³)` (tested against all `L¹` functions)
to a measurable `G ≥ 0` satisfying the same pointwise weighted bound `⟨v⟩^p G ≤ W`. -/
lemma weak_star_compact_planar_seq
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (g : ℕ → ℝ → Torus1 × Vec3 → ℝ)
    (hg_meas : ∀ n, Measurable (Function.uncurry (g n)))
    (hg_nonneg : ∀ n t xv, 0 ≤ g n t xv)
    (hg_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN1D p (g n t) ≤ ENNReal.ofReal W) :
    ∃ (φ : ℕ → ℕ) (G : ℝ → Torus1 × Vec3 → ℝ),
      StrictMono φ ∧
      Measurable (Function.uncurry G) ∧
      (∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W) ∧
      (∀ ψ : ℝ × Torus1 × Vec3 → ℝ,
        IntegrableOn ψ (Ioo (0 : ℝ) 1 ×ˢ Set.univ) volume →
        Tendsto
          (fun k => ∫ txv in Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Torus1 × Vec3)),
            g (φ k) txv.1 txv.2 * ψ txv)
          atTop
          (nhds (∫ txv in Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Torus1 × Vec3)),
            G txv.1 txv.2 * ψ txv))) := by
  have : IsFiniteMeasure stWeightMeasure := stWeightMeasure_isFinite
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 stWeightMeasure) :=
    separableSpace_L2_stWeightMeasure
  let hfn : ℕ → ℝ × Torus1 × Vec3 → ℝ := fun n txv => ang txv.2.2 ^ p * g n txv.1 txv.2
  have hh_meas : ∀ n, Measurable (hfn n) := fun n =>
    ((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hg_meas n)
  have hh_bd_st : ∀ n, ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stMeasure, 0 ≤ hfn n txv ∧ hfn n txv ≤ W := by
    intro n
    have hset : MeasurableSet {txv : ℝ × Torus1 × Vec3 | 0 ≤ hfn n txv ∧ hfn n txv ≤ W} :=
      (measurableSet_le measurable_const (hh_meas n)).inter
        (measurableSet_le (hh_meas n) measurable_const)
    unfold stMeasure
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hae := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |g n t xv|))
    filter_upwards [hae] with xv hxv
    have hnn : 0 ≤ g n t xv := hg_nonneg n t xv
    have h1 : ang xv.2 ^ p * g n t xv ≤ W := by
      have h2 := le_trans hxv (hg_bd n t ht)
      rw [abs_of_nonneg hnn] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    exact ⟨mul_nonneg (Real.rpow_nonneg (ang_pos xv.2).le p) hnn, h1⟩
  have hh_bd_ν : ∀ n, ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stWeightMeasure, 0 ≤ hfn n txv ∧ hfn n txv ≤ W :=
    fun n => (withDensity_absolutelyContinuous _ _).ae_le (hh_bd_st n)
  have hh_memLp : ∀ n, MemLp (hfn n) 2 stWeightMeasure := fun n =>
    MemLp.of_bound (hh_meas n).aestronglyMeasurable W
      ((hh_bd_ν n).mono fun _ ⟨h1, h2⟩ => by rw [Real.norm_of_nonneg h1]; exact h2)
  let hLp : ℕ → Lp ℝ 2 stWeightMeasure := fun n => (hh_memLp n).toLp (hfn n)
  let R : ℝ := (stWeightMeasure Set.univ).toReal ^ (1 / 2 : ℝ) * W
  have hhLp_norm : ∀ n, ‖hLp n‖ ≤ R := by
    intro n
    rw [Lp.norm_def]
    have hle : eLpNorm (hLp n) 2 stWeightMeasure ≤ stWeightMeasure Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal W := by
      rw [eLpNorm_congr_ae (hh_memLp n).coeFn_toLp]
      simpa using eLpNorm_le_of_ae_bound (p := 2) (hh_meas n).aestronglyMeasurable
        ((hh_bd_ν n).mono fun _ ⟨h1, h2⟩ => by rw [Real.norm_of_nonneg h1]; exact h2)
    have hfin : stWeightMeasure Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal W ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top stWeightMeasure _))
        ENNReal.ofReal_ne_top
    calc (eLpNorm (hLp n) 2 stWeightMeasure).toReal
        ≤ (stWeightMeasure Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal W).toReal :=
          ENNReal.toReal_mono hfin hle
      _ = R := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hW]
  let toW : Lp ℝ 2 stWeightMeasure → WeakDual ℝ (Lp ℝ 2 stWeightMeasure) :=
    fun F => (WeakDual.toStrongDual.symm : StrongDual ℝ (Lp ℝ 2 stWeightMeasure) → _)
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 stWeightMeasure) F)
  have hmem_ball : ∀ n, toW (hLp n) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 stWeightMeasure)) R := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, toW,
      LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    exact hhLp_norm n
  have hcomp := WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 stWeightMeasure) 0 R
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := hcomp hmem_ball
  let HLp : Lp ℝ 2 stWeightMeasure :=
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 stWeightMeasure)).symm (WeakDual.toStrongDual L)
  have hinner_lim : ∀ u : Lp ℝ 2 stWeightMeasure,
      Tendsto (fun k => ∫ txv, hfn (φ k) txv * (u : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure)
        atTop (nhds (∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (u : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure)) := by
    intro u
    have h1 : Tendsto (fun k => (toW (hLp (φ k))) u) atTop (nhds (L u)) :=
      ((WeakDual.continuous_eval continuous_id u).tendsto L).comp hφ_lim
    have hL_eq : L u = ∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (u : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure := by
      have h2 : L u = (InnerProductSpace.toDual ℝ (Lp ℝ 2 stWeightMeasure) HLp) u := by
        simp [HLp]
      rw [h2, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun txv => ?_)
      simp [RCLike.inner_apply, mul_comm]
    have hstep_eq : ∀ k, (toW (hLp (φ k))) u =
        ∫ txv, hfn (φ k) txv * (u : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure := by
      intro k
      have h2 : (toW (hLp (φ k))) u = (InnerProductSpace.toDual ℝ (Lp ℝ 2 stWeightMeasure) (hLp (φ k))) u := rfl
      rw [h2, InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hh_memLp (φ k)).coeFn_toLp] with txv htxv
      dsimp only [hLp]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [htxv, mul_comm]
    simp_rw [hstep_eq, hL_eq] at h1
    exact h1
  -- Recover a measurable representative of `HLp` and prove `0 ≤ HLp ≤ W` a.e.
  let Hm : ℝ × Torus1 × Vec3 → ℝ := (Lp.aestronglyMeasurable HLp).mk (HLp : ℝ × Torus1 × Vec3 → ℝ)
  have hHm_meas : Measurable Hm := (Lp.aestronglyMeasurable HLp).stronglyMeasurable_mk.measurable
  have hHm_ae : (HLp : ℝ × Torus1 × Vec3 → ℝ) =ᵐ[stWeightMeasure] Hm :=
    (Lp.aestronglyMeasurable HLp).ae_eq_mk
  have hHm_nonneg : ∀ᵐ txv ∂stWeightMeasure, 0 ≤ Hm txv := by
    let Sneg : Set (ℝ × Torus1 × Vec3) := {txv | Hm txv < 0}
    have hSneg_m : MeasurableSet Sneg := measurableSet_lt hHm_meas measurable_const
    let ind : ℝ × Torus1 × Vec3 → ℝ := Sneg.indicator (fun _ => (1 : ℝ))
    have hind_mem : MemLp ind 2 stWeightMeasure :=
      MemLp.of_bound (measurable_const.indicator hSneg_m).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by by_cases hx : x ∈ Sneg <;> simp [ind, hx])
    have hlim := hinner_lim (hind_mem.toLp ind)
    have hge0 : 0 ≤ ∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (hind_mem.toLp ind : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure := by
      refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      refine integral_nonneg_of_ae ?_
      filter_upwards [hh_bd_ν (φ k), hind_mem.coeFn_toLp] with txv ⟨hnn, _⟩ hind
      rw [hind]
      exact mul_nonneg hnn (Set.indicator_nonneg (fun _ _ => zero_le_one) txv)
    have heq_neg : ∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (hind_mem.toLp ind : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure =
        ∫ txv in Sneg, Hm txv ∂stWeightMeasure := by
      rw [← integral_indicator hSneg_m]
      refine integral_congr_ae ?_
      filter_upwards [hHm_ae, hind_mem.coeFn_toLp] with txv h1 h2
      rw [h1, h2]
      by_cases hx : txv ∈ Sneg <;> simp [ind, hx]
    rw [heq_neg] at hge0
    have hHm_int : IntegrableOn Hm Sneg stWeightMeasure :=
      ((Lp.memLp HLp).integrable one_le_two).congr hHm_ae |>.integrableOn
    have hneg_zero : (fun txv => -Hm txv) =ᵐ[stWeightMeasure.restrict Sneg] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hHm_int.neg).mp ?_
      · filter_upwards [ae_restrict_mem hSneg_m] with txv htxv
        exact neg_nonneg.mpr (le_of_lt htxv)
      · change ∫ txv in Sneg, -Hm txv ∂stWeightMeasure = 0
        rw [integral_neg]
        have hle0 : ∫ txv in Sneg, Hm txv ∂stWeightMeasure ≤ 0 :=
          integral_nonpos_of_ae (ae_restrict_mem hSneg_m |>.mono fun _ h => le_of_lt h)
        linarith
    have hSneg_null : stWeightMeasure Sneg = 0 := by
      have h1 : ∀ᵐ txv ∂stWeightMeasure.restrict Sneg, False := by
        filter_upwards [ae_restrict_mem hSneg_m, hneg_zero] with txv h1 h2
        simp only [Pi.zero_apply, neg_eq_zero] at h2
        exact (ne_of_lt h1) h2
      rw [ae_iff] at h1
      simpa [Measure.restrict_apply_univ] using h1
    rw [ae_iff]
    simpa [Sneg] using hSneg_null
  have hHm_le_W : ∀ᵐ txv ∂stWeightMeasure, Hm txv ≤ W := by
    let Sbig : Set (ℝ × Torus1 × Vec3) := {txv | W < Hm txv}
    have hSbig_m : MeasurableSet Sbig := measurableSet_lt measurable_const hHm_meas
    let ind : ℝ × Torus1 × Vec3 → ℝ := Sbig.indicator (fun _ => (1 : ℝ))
    have hind_mem : MemLp ind 2 stWeightMeasure :=
      MemLp.of_bound (measurable_const.indicator hSbig_m).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by by_cases hx : x ∈ Sbig <;> simp [ind, hx])
    have hlim := hinner_lim (hind_mem.toLp ind)
    have hleW : ∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (hind_mem.toLp ind : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure ≤
        W * (stWeightMeasure Sbig).toReal := by
      refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      have h1 : ∫ txv, hfn (φ k) txv * (hind_mem.toLp ind : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure ≤
          ∫ txv, W * ind txv ∂stWeightMeasure := by
        refine integral_mono_ae ?_ ?_ ?_
        · exact ((hh_memLp (φ k)).integrable_mul (Lp.memLp (hind_mem.toLp ind)))
        · exact (hind_mem.integrable one_le_two).const_mul W
        · filter_upwards [hh_bd_ν (φ k), hind_mem.coeFn_toLp] with txv ⟨_, h2⟩ h3
          rw [h3]
          exact mul_le_mul_of_nonneg_right h2 (Set.indicator_nonneg (fun _ _ => zero_le_one) txv)
      refine le_trans h1 ?_
      rw [integral_const_mul]
      have hind1 : ∫ txv, ind txv ∂stWeightMeasure = (stWeightMeasure Sbig).toReal := by
        dsimp only [ind]
        rw [integral_indicator hSbig_m, setIntegral_const, smul_eq_mul, mul_one]
        rfl
      rw [hind1]
    have heq_big : ∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (hind_mem.toLp ind : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure =
        ∫ txv in Sbig, Hm txv ∂stWeightMeasure := by
      rw [← integral_indicator hSbig_m]
      refine integral_congr_ae ?_
      filter_upwards [hHm_ae, hind_mem.coeFn_toLp] with txv h1 h2
      rw [h1, h2]
      by_cases hx : txv ∈ Sbig <;> simp [ind, hx]
    rw [heq_big] at hleW
    have hHm_int : IntegrableOn Hm Sbig stWeightMeasure :=
      ((Lp.memLp HLp).integrable one_le_two).congr hHm_ae |>.integrableOn
    have hsub_zero : (fun txv => Hm txv - W) =ᵐ[stWeightMeasure.restrict Sbig] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hHm_int.sub (integrableOn_const (measure_ne_top _ _)))).mp ?_
      · filter_upwards [ae_restrict_mem hSbig_m] with txv htxv
        exact sub_nonneg.mpr (le_of_lt htxv)
      · have hsub_eval : ∫ txv in Sbig, (Hm txv - W) ∂stWeightMeasure =
            (∫ txv in Sbig, Hm txv ∂stWeightMeasure) - W * (stWeightMeasure Sbig).toReal := by
          rw [integral_sub hHm_int (integrableOn_const (measure_ne_top _ _))]
          simp [Measure.real, mul_comm]
        have hge0 : 0 ≤ ∫ txv in Sbig, (Hm txv - W) ∂stWeightMeasure :=
          integral_nonneg_of_ae (ae_restrict_mem hSbig_m |>.mono fun _ h => sub_nonneg.mpr (le_of_lt h))
        change ∫ txv in Sbig, (Hm txv - W) ∂stWeightMeasure = 0
        rw [hsub_eval] at hge0 ⊢
        linarith
    have hSbig_null : stWeightMeasure Sbig = 0 := by
      have h1 : ∀ᵐ txv ∂stWeightMeasure.restrict Sbig, False := by
        filter_upwards [ae_restrict_mem hSbig_m, hsub_zero] with txv h1 h2
        simp only [Pi.zero_apply, sub_eq_zero] at h2
        exact (ne_of_gt h1) h2
      rw [ae_iff] at h1
      simpa [Measure.restrict_apply_univ] using h1
    rw [ae_iff]
    simpa [Sbig] using hSbig_null
  -- Clamp `Hm` into `[0, W]` and define `G(t, xv) = ang(v)^{-p} * clamp(Hm)`
  let Hc : ℝ × Torus1 × Vec3 → ℝ := fun txv => max 0 (min W (Hm txv))
  have hHc_meas : Measurable Hc := measurable_const.max (measurable_const.min hHm_meas)
  have hHc_ae : (HLp : ℝ × Torus1 × Vec3 → ℝ) =ᵐ[stWeightMeasure] Hc := by
    filter_upwards [hHm_ae, hHm_nonneg, hHm_le_W] with txv h1 h2 h3
    rw [h1]
    simp [Hc, min_eq_right h3, max_eq_right h2]
  let G : ℝ → Torus1 × Vec3 → ℝ := fun t xv => ang xv.2 ^ (-p) * Hc (t, xv)
  have hG_meas : Measurable (Function.uncurry G) :=
    ((measurable_ang.comp measurable_snd.snd).pow_const (-p)).mul hHc_meas
  have hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W := by
    intro t xv
    have hang_pos : 0 < ang xv.2 := ang_pos xv.2
    have hHc_nn : 0 ≤ Hc (t, xv) := le_max_left 0 _
    have hHc_le : Hc (t, xv) ≤ W := max_le hW (min_le_left W _)
    refine ⟨mul_nonneg (Real.rpow_nonneg hang_pos.le (-p)) hHc_nn, ?_⟩
    have hcancel : ang xv.2 ^ p * (ang xv.2 ^ (-p) * Hc (t, xv)) = Hc (t, xv) := by
      rw [← mul_assoc, ← Real.rpow_add hang_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [show ang xv.2 ^ p * G t xv = Hc (t, xv) from hcancel]
    exact hHc_le
  -- First prove weak-* convergence for bounded measurable `ψ`
  have hlim_bdd : ∀ (ψ : ℝ × Torus1 × Vec3 → ℝ) (M : ℝ),
      Measurable ψ → 0 ≤ M → (∀ txv, |ψ txv| ≤ M) →
      Tendsto (fun k => ∫ txv, g (φ k) txv.1 txv.2 * ψ txv ∂stMeasure)
        atTop (nhds (∫ txv, G txv.1 txv.2 * ψ txv ∂stMeasure)) := by
    intro ψ M hψ_m hM hψ_bd
    let ufn : ℝ × Torus1 × Vec3 → ℝ := fun txv => ang txv.2.2 ^ (4 - p) * ψ txv
    have hu_meas : Measurable ufn :=
      ((measurable_ang.comp measurable_snd.snd).pow_const (4 - p)).mul hψ_m
    have hu_mem : MemLp ufn 2 stWeightMeasure := by
      refine MemLp.of_bound hu_meas.aestronglyMeasurable M (Eventually.of_forall fun txv => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ang_pos txv.2.2) _)]
      have hle1 : ang txv.2.2 ^ (4 - p) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang txv.2.2) (by linarith)
      calc ang txv.2.2 ^ (4 - p) * |ψ txv| ≤ 1 * M := mul_le_mul hle1 (hψ_bd txv) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have hlim_u := hinner_lim (hu_mem.toLp ufn)
    have hweight_meas : Measurable (fun txv : ℝ × Torus1 × Vec3 => ENNReal.ofReal (ang txv.2.2 ^ (-4 : ℝ))) :=
      ENNReal.measurable_ofReal.comp ((measurable_ang.comp measurable_snd.snd).pow_const _)
    have hstep_eq : ∀ k, ∫ txv, hfn (φ k) txv * (hu_mem.toLp ufn : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure =
        ∫ txv, g (φ k) txv.1 txv.2 * ψ txv ∂stMeasure := by
      intro k
      have h1 : ∫ txv, hfn (φ k) txv * (hu_mem.toLp ufn : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure =
          ∫ txv, hfn (φ k) txv * ufn txv ∂stWeightMeasure :=
        integral_congr_ae (hu_mem.coeFn_toLp.mono fun txv h => by dsimp only; rw [h])
      rw [h1]
      unfold stWeightMeasure
      rw [integral_withDensity_eq_integral_toReal_smul hweight_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun txv => ?_)
      have hang_pos : 0 < ang txv.2.2 := ang_pos txv.2.2
      dsimp only [hfn, ufn]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hang_pos.le _), smul_eq_mul]
      have hpow : ang txv.2.2 ^ (-4 : ℝ) * ang txv.2.2 ^ p * ang txv.2.2 ^ (4 - p) = 1 := by
        rw [← Real.rpow_add hang_pos, ← Real.rpow_add hang_pos]
        have : (-4 : ℝ) + p + (4 - p) = 0 := by ring
        rw [this, Real.rpow_zero]
      calc ang txv.2.2 ^ (-4 : ℝ) * (ang txv.2.2 ^ p * g (φ k) txv.1 txv.2 * (ang txv.2.2 ^ (4 - p) * ψ txv))
          = (ang txv.2.2 ^ (-4 : ℝ) * ang txv.2.2 ^ p * ang txv.2.2 ^ (4 - p)) *
              (g (φ k) txv.1 txv.2 * ψ txv) := by ring
        _ = g (φ k) txv.1 txv.2 * ψ txv := by rw [hpow, one_mul]
    have hlim_eq : ∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (hu_mem.toLp ufn : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure =
        ∫ txv, G txv.1 txv.2 * ψ txv ∂stMeasure := by
      have h1 : ∫ txv, (HLp : ℝ × Torus1 × Vec3 → ℝ) txv * (hu_mem.toLp ufn : ℝ × Torus1 × Vec3 → ℝ) txv ∂stWeightMeasure =
          ∫ txv, Hc txv * ufn txv ∂stWeightMeasure :=
        integral_congr_ae (hHc_ae.and hu_mem.coeFn_toLp |>.mono fun txv ⟨h1, h2⟩ => by dsimp only; rw [h1, h2])
      rw [h1]
      unfold stWeightMeasure
      rw [integral_withDensity_eq_integral_toReal_smul hweight_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun txv => ?_)
      have hang_pos : 0 < ang txv.2.2 := ang_pos txv.2.2
      dsimp only [G, ufn]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hang_pos.le _), smul_eq_mul]
      have hpow : ang txv.2.2 ^ (-4 : ℝ) * ang txv.2.2 ^ (4 - p) = ang txv.2.2 ^ (-p) := by
        rw [← Real.rpow_add hang_pos]; congr 1; ring
      calc ang txv.2.2 ^ (-4 : ℝ) * (Hc txv * (ang txv.2.2 ^ (4 - p) * ψ txv))
          = (ang txv.2.2 ^ (-4 : ℝ) * ang txv.2.2 ^ (4 - p)) * (Hc txv * ψ txv) := by ring
        _ = ang txv.2.2 ^ (-p) * Hc txv * ψ txv := by rw [hpow]; ring
    simp_rw [hstep_eq, hlim_eq] at hlim_u
    exact hlim_u
  -- Extend from bounded measurable `ψ` to all `ψ ∈ L¹(stMeasure)` by truncation
  refine ⟨φ, G, hφ_mono, hG_meas, hG_bd, fun ψ hψ_int => ?_⟩
  unfold IntegrableOn at hψ_int
  rw [← stMeasure_eq_restrict] at hψ_int ⊢
  let ψm : ℝ × Torus1 × Vec3 → ℝ := hψ_int.aestronglyMeasurable.mk ψ
  have hψm_m : Measurable ψm := hψ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψm_ae : ψ =ᵐ[stMeasure] ψm := hψ_int.aestronglyMeasurable.ae_eq_mk
  have hψm_int : Integrable ψm stMeasure := hψ_int.congr hψm_ae
  have hcongr_k : ∀ k, ∫ txv, g (φ k) txv.1 txv.2 * ψ txv ∂stMeasure =
      ∫ txv, g (φ k) txv.1 txv.2 * ψm txv ∂stMeasure :=
    fun k => integral_congr_ae (hψm_ae.mono fun txv h => by dsimp only; rw [h])
  have hcongr_G : ∫ txv, G txv.1 txv.2 * ψ txv ∂stMeasure =
      ∫ txv, G txv.1 txv.2 * ψm txv ∂stMeasure :=
    integral_congr_ae (hψm_ae.mono fun txv h => by dsimp only; rw [h])
  simp_rw [hcongr_k, hcongr_G]
  have hg_le_W : ∀ n, ∀ᵐ txv ∂stMeasure, |g n txv.1 txv.2| ≤ W := by
    intro n
    filter_upwards [hh_bd_st n] with txv ⟨_, h2⟩
    have hnn : 0 ≤ g n txv.1 txv.2 := hg_nonneg n txv.1 txv.2
    rw [abs_of_nonneg hnn]
    have h1 : 1 ≤ ang txv.2.2 ^ p := Real.one_le_rpow (one_le_ang txv.2.2) (by linarith)
    nlinarith
  have hG_le_W : ∀ txv : ℝ × Torus1 × Vec3, |G txv.1 txv.2| ≤ W := by
    intro txv
    have ⟨hnn, h2⟩ := hG_bd txv.1 txv.2
    rw [abs_of_nonneg hnn]
    have h1 : 1 ≤ ang txv.2.2 ^ p := Real.one_le_rpow (one_le_ang txv.2.2) (by linarith)
    nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ψM : ℕ → ℝ × Torus1 × Vec3 → ℝ := fun M txv => max (-(M : ℝ)) (min (M : ℝ) (ψm txv))
  have hψM_m : ∀ M, Measurable (ψM M) := fun M =>
    measurable_const.max (measurable_const.min hψm_m)
  have hψM_bd : ∀ M txv, |ψM M txv| ≤ (M : ℝ) := fun M txv => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have htail_tend : Tendsto (fun M : ℕ => ∫ txv, |ψm txv - ψM M txv| ∂stMeasure) atTop (nhds 0) := by
    have hdom : ∀ M : ℕ, ∀ᵐ txv ∂stMeasure, ‖|ψm txv - ψM M txv|‖ ≤ 2 * |ψm txv| := by
      intro M
      filter_upwards with txv
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hle : |ψM M txv| ≤ |ψm txv| := by
        rw [abs_le]
        constructor
        · by_cases h1 : (M : ℝ) ≤ |ψm txv|
          · exact le_trans (neg_le_neg h1) (le_max_left _ _)
          · push Not at h1
            have h2 := neg_abs_le (ψm txv)
            have h3 : -(M : ℝ) ≤ min (M : ℝ) (ψm txv) := le_min (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by linarith)
            dsimp only [ψM]
            rw [max_eq_right h3]
            exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) M, abs_nonneg (ψm txv)]) h2
        · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M, abs_nonneg (ψm txv)])
            (le_trans (min_le_right _ _) (le_abs_self _))
      linarith [abs_sub (ψm txv) (ψM M txv)]
    have hpt : ∀ᵐ txv ∂stMeasure, Tendsto (fun M : ℕ => |ψm txv - ψM M txv|) atTop (nhds 0) := by
      filter_upwards with txv
      obtain ⟨M0, hM0⟩ := exists_nat_ge |ψm txv|
      refine tendsto_atTop_of_eventually_const (i₀ := M0) fun M hM => ?_
      have hM' : |ψm txv| ≤ (M : ℝ) := le_trans hM0 (Nat.cast_le.mpr hM)
      have ⟨h1, h2⟩ := abs_le.mp hM'
      simp [ψM, min_eq_right h2, max_eq_right h1]
    simpa using tendsto_integral_of_dominated_convergence (fun txv => 2 * |ψm txv|)
      (fun M => (continuous_abs.measurable.comp (hψm_m.sub (hψM_m M))).aestronglyMeasurable)
      (hψm_int.abs.const_mul 2) hdom hpt
  obtain ⟨M, hM_tail⟩ := (htail_tend.eventually
    (Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / (3 * (W + 1)) by positivity))).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hM_tail
  have hM_W : W * ∫ txv, |ψm txv - ψM M txv| ∂stMeasure < ε / 3 := by
    calc W * ∫ txv, |ψm txv - ψM M txv| ∂stMeasure
        ≤ (W + 1) * ∫ txv, |ψm txv - ψM M txv| ∂stMeasure :=
          mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
      _ < (W + 1) * (ε / (3 * (W + 1))) := mul_lt_mul_of_pos_left hM_tail (by linarith)
      _ = ε / 3 := by field_simp
  have hlim_M := Metric.tendsto_atTop.mp (hlim_bdd (ψM M) M (hψM_m M) (Nat.cast_nonneg M) (hψM_bd M))
    (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hlim_M
  refine ⟨N, fun k hk => ?_⟩
  have hmid := hN k hk
  rw [Real.dist_eq] at hmid ⊢
  have hψM_int : Integrable (ψM M) stMeasure :=
    hψm_int.norm.mono' (hψM_m M).aestronglyMeasurable (Eventually.of_forall fun txv => by
      rw [Real.norm_eq_abs]
      by_cases h1 : (M : ℝ) ≤ |ψm txv|
      · exact le_trans (hψM_bd M txv) h1
      · push Not at h1
        have ⟨h2, h3⟩ := abs_le.mp (le_of_lt h1)
        simp [ψM, min_eq_right h3, max_eq_right h2])
  have hint_gk_ψm : Integrable (fun txv => g (φ k) txv.1 txv.2 * ψm txv) stMeasure :=
    (hψm_int.norm.const_mul W).mono' ((hg_meas (φ k)).mul hψm_m).aestronglyMeasurable
      ((hg_le_W (φ k)).mono fun txv h => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have hint_gk_ψM : Integrable (fun txv => g (φ k) txv.1 txv.2 * ψM M txv) stMeasure :=
    (hψM_int.norm.const_mul W).mono' ((hg_meas (φ k)).mul (hψM_m M)).aestronglyMeasurable
      ((hg_le_W (φ k)).mono fun txv h => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have hint_G_ψm : Integrable (fun txv => G txv.1 txv.2 * ψm txv) stMeasure :=
    (hψm_int.norm.const_mul W).mono' (hG_meas.mul hψm_m).aestronglyMeasurable
      (Eventually.of_forall fun txv => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hG_le_W txv) (abs_nonneg _))
  have hint_G_ψM : Integrable (fun txv => G txv.1 txv.2 * ψM M txv) stMeasure :=
    (hψM_int.norm.const_mul W).mono' (hG_meas.mul (hψM_m M)).aestronglyMeasurable
      (Eventually.of_forall fun txv => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hG_le_W txv) (abs_nonneg _))
  have herr1 : |∫ txv, g (φ k) txv.1 txv.2 * ψm txv ∂stMeasure -
      ∫ txv, g (φ k) txv.1 txv.2 * ψM M txv ∂stMeasure| ≤ W * ∫ txv, |ψm txv - ψM M txv| ∂stMeasure := by
    rw [← integral_sub hint_gk_ψm hint_gk_ψM]
    calc |∫ txv, (g (φ k) txv.1 txv.2 * ψm txv - g (φ k) txv.1 txv.2 * ψM M txv) ∂stMeasure|
        ≤ ∫ txv, |g (φ k) txv.1 txv.2 * ψm txv - g (φ k) txv.1 txv.2 * ψM M txv| ∂stMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ txv, W * |ψm txv - ψM M txv| ∂stMeasure := by
          refine integral_mono_ae (hint_gk_ψm.sub hint_gk_ψM).abs ((hψm_int.sub hψM_int).abs.const_mul W) ?_
          filter_upwards [hg_le_W (φ k)] with txv h
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = W * ∫ txv, |ψm txv - ψM M txv| ∂stMeasure := integral_const_mul _ _
  have herr2 : |∫ txv, G txv.1 txv.2 * ψm txv ∂stMeasure -
      ∫ txv, G txv.1 txv.2 * ψM M txv ∂stMeasure| ≤ W * ∫ txv, |ψm txv - ψM M txv| ∂stMeasure := by
    rw [← integral_sub hint_G_ψm hint_G_ψM]
    calc |∫ txv, (G txv.1 txv.2 * ψm txv - G txv.1 txv.2 * ψM M txv) ∂stMeasure|
        ≤ ∫ txv, |G txv.1 txv.2 * ψm txv - G txv.1 txv.2 * ψM M txv| ∂stMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ txv, W * |ψm txv - ψM M txv| ∂stMeasure := by
          refine integral_mono_ae (hint_G_ψm.sub hint_G_ψM).abs ((hψm_int.sub hψM_int).abs.const_mul W) ?_
          filter_upwards with txv
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right (hG_le_W txv) (abs_nonneg _)
      _ = W * ∫ txv, |ψm txv - ψM M txv| ∂stMeasure := integral_const_mul _ _
  have htri : |∫ txv, g (φ k) txv.1 txv.2 * ψm txv ∂stMeasure -
      ∫ txv, G txv.1 txv.2 * ψm txv ∂stMeasure| ≤
      |∫ txv, g (φ k) txv.1 txv.2 * ψm txv ∂stMeasure -
        ∫ txv, g (φ k) txv.1 txv.2 * ψM M txv ∂stMeasure| +
      |∫ txv, g (φ k) txv.1 txv.2 * ψM M txv ∂stMeasure -
        ∫ txv, G txv.1 txv.2 * ψM M txv ∂stMeasure| +
      |∫ txv, G txv.1 txv.2 * ψm txv ∂stMeasure -
        ∫ txv, G txv.1 txv.2 * ψM M txv ∂stMeasure| := by
    have h1 := abs_sub_le (∫ txv, g (φ k) txv.1 txv.2 * ψm txv ∂stMeasure)
      (∫ txv, g (φ k) txv.1 txv.2 * ψM M txv ∂stMeasure)
      (∫ txv, G txv.1 txv.2 * ψm txv ∂stMeasure)
    have h2 := abs_sub_le (∫ txv, g (φ k) txv.1 txv.2 * ψM M txv ∂stMeasure)
      (∫ txv, G txv.1 txv.2 * ψM M txv ∂stMeasure)
      (∫ txv, G txv.1 txv.2 * ψm txv ∂stMeasure)
    rw [abs_sub_comm (∫ txv, G txv.1 txv.2 * ψM M txv ∂stMeasure)] at h2
    linarith
  linarith

/-! ### Helpers C & D: Velocity averaging, Stone–Weierstrass double averages, and `Q⁺` `L¹` convergence -/

/-- Space-time `(t, x)` measure on `(0, 1) × 𝕋`. -/
noncomputable abbrev txMeasure : Measure (ℝ × Torus1) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod volume

lemma txMeasure_univ : txMeasure Set.univ = 1 := by
  unfold txMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioo,
    volume_torus1_univ]
  norm_num

/-- Uniform velocity tail bound: for `p > 6`, `W ≥ 0`, `C ≥ 0`, any `h : Vec3 → ℝ` with `0 ≤ h`
and `ang v ^ p * h v ≤ W` a.e., `∫_{‖v‖ ≥ R} h(v) * (C * ang v) dv ≤ C * W * ∫_{‖v‖ ≥ R} ang^{1-p}`. -/
lemma vel_ang_tail_tendsto_zero {p : ℝ} (hp : 6 < p) :
    Tendsto (fun R : ℝ => ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) atTop (nhds 0) := by
  have hint : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
    have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by
      ext v; congr 1; ring
    rw [h1]
    exact integrable_ang_rpow_neg (by linarith)
  have h1 : Tendsto (fun R : ℝ => ∫ v : Vec3, ({v : Vec3 | R ≤ ‖v‖}).indicator (fun v => ang v ^ (1 - p)) v)
      atTop (nhds 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun v : Vec3 => ang v ^ (1 - p))
      (F := fun (R : ℝ) (v : Vec3) => ({v : Vec3 | R ≤ ‖v‖}).indicator (fun v => ang v ^ (1 - p)) v)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun R =>
        ((measurable_ang.pow_const (1 - p)).indicator
          (measurableSet_le measurable_const continuous_norm.measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun R => Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun w _ => Real.rpow_nonneg (ang_pos w).le _) v)]
        by_cases h : R ≤ ‖v‖
        · simp [h]
        · simp [h, Real.rpow_nonneg (ang_pos v).le])
      hint
      (Eventually.of_forall fun v => by
        refine tendsto_atTop_of_eventually_const (i₀ := ‖v‖ + 1) fun R hR => ?_
        have hnot : ¬ (R ≤ ‖v‖) := by linarith
        simp [hnot])
    simpa using hdom
  refine h1.congr fun R => ?_
  rw [integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]

/-- **Helper C2 (`vel_avg_conv_of_ang_bound`):**
Transfer `L¹((0, 1) × 𝕋)` convergence of velocity averages from `gn` to `fn` (using
`‖fn - gn‖_{L¹} → 0`), and extend from `C_c` to any continuous `φ : ℝ³ → ℝ` with `|φ v| ≤ C ⟨v⟩`. -/
lemma vel_avg_conv_of_ang_bound
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn gn : ℕ → ℝ → Torus1 × Vec3 → ℝ) (G : ℝ → Torus1 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hgn_meas : ∀ n, Measurable (Function.uncurry (gn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN1D p (fn n t) ≤ ENNReal.ofReal W)
    (hgn_bd : ∀ n t xv, 0 ≤ gn n t xv ∧ gn n t xv ≤ W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (hdiff_L1 : Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure)
      atTop (nhds 0))
    (hglps_cc : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (nhds 0))
    {φ : Vec3 → ℝ} (hφ_cont : Continuous φ)
    {C : ℝ} (hC : 0 ≤ C) (hφ_bd : ∀ v : Vec3, |φ v| ≤ C * ang v) :
    Tendsto
      (fun n => ∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
      atTop (nhds 0) := by
  -- Helper: a.e. in `(t, x)`, `fn n t (x, ·)` satisfies `ang^p * fn ≤ W` a.e. in `v`
  have hfn_ae_slice : ∀ n, ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      ∀ᵐ v : Vec3 ∂volume, ang v ^ p * fn n tx.1 (tx.2, v) ≤ W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus1 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
        (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus1) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
        rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    exact Measure.ae_ae_of_ae_prod h2
  have hG_le_W : ∀ t xv, G t xv ≤ W := fun t xv => by
    have ⟨hnn, h2⟩ := hG_bd t xv
    have h1 : 1 ≤ ang xv.2 ^ p := Real.one_le_rpow (one_le_ang xv.2) (by linarith)
    nlinarith
  -- Step 1: For compactly supported continuous `ψ`, `fn` inherits `L¹((0, 1) × 𝕋)` convergence
  have hfn_cc : ∀ ψ : Vec3 → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ∂txMeasure)
        atTop (nhds 0) := by
    intro ψ hψ_cont hψ_supp
    obtain ⟨M, hM_bd⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    have hψ_le : ∀ v, |ψ v| ≤ M' := fun v => by
      by_cases hv : v ∈ tsupport ψ
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM_bd v hv) (le_max_left M 0)
      · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]; exact hM'_nn
    have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_supp
    have hbound : ∀ n : ℕ,
        (∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ∂txMeasure) ≤
        ENNReal.ofReal M' *
          (∫⁻ txv : ℝ × Torus1 × Vec3, ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure) +
        (∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ∂txMeasure) := by
      intro n
      have hsplit_st : (∫⁻ txv : ℝ × Torus1 × Vec3,
          ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure) =
          ∫⁻ tx : ℝ × Torus1, ∫⁻ v : Vec3,
            ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)| ∂volume ∂txMeasure := by
        have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
          (volume : Measure Torus1) (volume : Measure Vec3)
        have hm_abs : Measurable (fun txv : ℝ × Torus1 × Vec3 =>
            ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hfn_meas n).sub (hgn_meas n)))
        unfold stMeasure txMeasure
        rw [Measure.volume_eq_prod (α := Torus1) (β := Vec3)]
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.prodAssoc).measurableEmbedding]
        exact MeasureTheory.lintegral_prod _ (hm_abs.comp (MeasurableEquiv.prodAssoc).measurable).aemeasurable
      rw [hsplit_st, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hm_inner : Measurable (fun tx : ℝ × Torus1 =>
          ENNReal.ofReal M' * ∫⁻ v : Vec3, ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)|) := by
        have hm1 : Measurable (fun p : (ℝ × Torus1) × Vec3 =>
            ENNReal.ofReal |fn n p.1.1 (p.1.2, p.2) - gn n p.1.1 (p.1.2, p.2)|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            (((hfn_meas n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).sub
             ((hgn_meas n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))))
        exact measurable_const.mul hm1.lintegral_prod_right'
      rw [← lintegral_add_left hm_inner]
      refine lintegral_mono_ae ?_
      filter_upwards [hfn_ae_slice n] with tx htx
      have hfn_le_W : ∀ᵐ v : Vec3 ∂volume, fn n tx.1 (tx.2, v) ≤ W := by
        filter_upwards [htx] with v hv
        have h1 : 1 ≤ ang v ^ p := Real.one_le_rpow (one_le_ang v) (by linarith)
        nlinarith [hfn_nn n tx.1 (tx.2, v)]
      have hint1 : Integrable (fun v : Vec3 => (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v) volume := by
        refine (hψ_int.abs.const_mul W).mono' ?_ ?_
        · exact ((((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
            ((hgn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
            hψ_cont.measurable).aestronglyMeasurable
        · filter_upwards [hfn_le_W] with v hv
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          exact ⟨by linarith [hfn_nn n tx.1 (tx.2, v), (hgn_bd n tx.1 (tx.2, v)).2],
                 by linarith [(hgn_bd n tx.1 (tx.2, v)).1]⟩
      have hint2 : Integrable (fun v : Vec3 => (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v) volume := by
        refine (hψ_int.abs.const_mul W).mono' ?_ ?_
        · exact ((((hgn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
            (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
            hψ_cont.measurable).aestronglyMeasurable
        · filter_upwards with v
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          exact ⟨by linarith [(hgn_bd n tx.1 (tx.2, v)).1, hG_le_W tx.1 (tx.2, v)],
                 by linarith [(hgn_bd n tx.1 (tx.2, v)).2, (hG_bd tx.1 (tx.2, v)).1]⟩
      have hsplit_int : ∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v =
          (∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v) +
          (∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v) := by
        rw [← integral_add hint1 hint2]
        congr 1; ext v; ring
      have htri : |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| ≤
          |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| +
          |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| := by
        rw [hsplit_int]; exact abs_add_le _ _
      have hfirst : ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| ≤
          ENNReal.ofReal M' * ∫⁻ v : Vec3, ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)| := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v|
            ≤ ENNReal.ofReal (∫ v : Vec3, |(fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v|) :=
              ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
          _ = ∫⁻ v : Vec3, ENNReal.ofReal |(fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| :=
              ofReal_integral_eq_lintegral_ofReal hint1.abs (Eventually.of_forall fun _ => abs_nonneg _)
          _ ≤ ∫⁻ v : Vec3, ENNReal.ofReal M' * ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)| := by
              refine lintegral_mono fun v => ?_
              rw [abs_mul, ← ENNReal.ofReal_mul hM'_nn, mul_comm M']
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hψ_le v) (abs_nonneg _))
      calc ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v|
          ≤ ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)) * ψ v| +
            ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| := by
              rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
              exact ENNReal.ofReal_le_ofReal htri
        _ ≤ ENNReal.ofReal M' * (∫⁻ v : Vec3, ENNReal.ofReal |fn n tx.1 (tx.2, v) - gn n tx.1 (tx.2, v)|) +
            ENNReal.ofReal |∫ v : Vec3, (gn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * ψ v| :=
              add_le_add hfirst le_rfl
    have h1 : Tendsto (fun n => ENNReal.ofReal M' *
        ∫⁻ txv : ℝ × Torus1 × Vec3, ENNReal.ofReal |fn n txv.1 txv.2 - gn n txv.1 txv.2| ∂stMeasure)
        atTop (nhds (ENNReal.ofReal M' * 0)) :=
      (ENNReal.Tendsto.const_mul hdiff_L1 (Or.inr ENNReal.ofReal_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add (hglps_cc ψ hψ_cont hψ_supp)) (fun _ => zero_le) hbound
  -- Step 2: Extend from `C_c` to continuous `φ` with `|φ v| ≤ C * ang v` via bump truncation
  have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
    have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by
      ext v; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  have htail := vel_ang_tail_tendsto_zero hp
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp htail) (r / (4 * (C * W + 1))) (by positivity)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htail_R : 2 * C * W * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 2 := by
    have h1 := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)] at h1
    have h2 : (2 * (C * W + 1)) * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 2 := by
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity : 0 ≤ 2 * (C * W + 1))
      have hsimp : 2 * (C * W + 1) * (r / (4 * (C * W + 1))) = r / 2 := by field_simp; ring
      linarith
    have hnn : 0 ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
      integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    nlinarith
  let b : ContDiffBump (0 : Vec3) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := by linarith }
  let φR : Vec3 → ℝ := fun v => b v * φ v
  have hφR_cont : Continuous φR := b.continuous.mul hφ_cont
  have hφR_supp : HasCompactSupport φR := b.hasCompactSupport.mul_right
  have hlim_R := hfn_cc φR hφR_cont hφR_supp
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim_R) (ENNReal.ofReal (r / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hr_pos))
  refine ⟨N, fun n hn => le_trans ?_ hr_le⟩
  have hpoint : ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ≤
        ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| +
        ENNReal.ofReal (r / 2) := by
    filter_upwards [hfn_ae_slice n] with tx htx
    have hdom_fn : Integrable (fun v : Vec3 => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v) volume := by
      refine (hint_ang.const_mul (2 * C * W)).mono' ?_ ?_
      · exact ((((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          hφ_cont.measurable).aestronglyMeasurable
      · filter_upwards [htx] with v hv
        rw [Real.norm_eq_abs, abs_mul]
        have hang_pos : 0 < ang v := ang_pos v
        have hfn_v : fn n tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
          rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
          linarith [mul_comm (fn n tx.1 (tx.2, v)) (ang v ^ p)]
        have hG_v : G tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
          rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
          linarith [mul_comm (G tx.1 (tx.2, v)) (ang v ^ p), (hG_bd tx.1 (tx.2, v)).2]
        have hdiff_v : |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| ≤ 2 * W * ang v ^ (-p) := by
          rw [abs_le]
          exact ⟨by linarith [hfn_nn n tx.1 (tx.2, v)], by linarith [(hG_bd tx.1 (tx.2, v)).1]⟩
        have hpow : ang v ^ (-p) * ang v = ang v ^ (1 - p) := by
          rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hang_pos]; congr 1; ring
        calc |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| * |φ v|
            ≤ (2 * W * ang v ^ (-p)) * (C * ang v) :=
              mul_le_mul hdiff_v (hφ_bd v) (abs_nonneg _) (by positivity)
          _ = 2 * C * W * (ang v ^ (-p) * ang v) := by ring
          _ = 2 * C * W * ang v ^ (1 - p) := by rw [hpow]
    have hdom_φR : Integrable (fun v : Vec3 => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v) volume := by
      refine hdom_fn.norm.mono' ?_ ?_
      · exact ((((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          hφR_cont.measurable).aestronglyMeasurable
      · filter_upwards with v
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        rw [abs_mul, abs_of_nonneg b.nonneg]
        have := mul_le_mul_of_nonneg_right (b.le_one (x := v)) (abs_nonneg (φ v))
        rw [one_mul] at this
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have htail_est : |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)| ≤ r / 2 := by
      calc |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)|
          ≤ ∫ v : Vec3, |(fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ v : Vec3, ({v : Vec3 | R ≤ ‖v‖}).indicator (fun v => 2 * C * W * ang v ^ (1 - p)) v := by
            refine integral_mono_ae ?_ ?_ ?_
            · have hsub : (fun v : Vec3 => |(fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)|) =
                  (fun v => |(fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v -
                    (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v|) := by ext v; congr 1; ring
              rw [hsub]; exact (hdom_fn.sub hdom_φR).abs
            · exact (hint_ang.const_mul (2 * C * W)).indicator
                (measurableSet_le measurable_const continuous_norm.measurable)
            · filter_upwards [htx] with v hv
              by_cases hR_v : R ≤ ‖v‖
              · rw [Set.indicator_of_mem (show v ∈ {v : Vec3 | R ≤ ‖v‖} from hR_v), abs_mul]
                have hang_pos : 0 < ang v := ang_pos v
                have hfn_v : fn n tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
                  rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
                  linarith [mul_comm (fn n tx.1 (tx.2, v)) (ang v ^ p)]
                have hG_v : G tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
                  rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
                  linarith [mul_comm (G tx.1 (tx.2, v)) (ang v ^ p), (hG_bd tx.1 (tx.2, v)).2]
                have hdiff_v : |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| ≤ 2 * W * ang v ^ (-p) := by
                  rw [abs_le]
                  exact ⟨by linarith [hfn_nn n tx.1 (tx.2, v)], by linarith [(hG_bd tx.1 (tx.2, v)).1]⟩
                have h1mb : |φ v - φR v| ≤ C * ang v := by
                  dsimp only [φR]
                  rw [show φ v - b v * φ v = (1 - b v) * φ v by ring, abs_mul,
                    abs_of_nonneg (sub_nonneg.mpr b.le_one)]
                  have hle1 : 1 - b v ≤ 1 := by linarith [b.nonneg (x := v)]
                  calc (1 - b v) * |φ v| ≤ 1 * (C * ang v) :=
                        mul_le_mul hle1 (hφ_bd v) (abs_nonneg _) zero_le_one
                    _ = C * ang v := one_mul _
                have hpow : ang v ^ (-p) * ang v = ang v ^ (1 - p) := by
                  rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
                    ← Real.rpow_add hang_pos]; congr 1; ring
                calc |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| * |φ v - φR v|
                    ≤ (2 * W * ang v ^ (-p)) * (C * ang v) :=
                      mul_le_mul hdiff_v h1mb (abs_nonneg _) (by positivity)
                  _ = 2 * C * W * ang v ^ (1 - p) := by rw [← hpow]; ring
              · push Not at hR_v
                have hmem : v ∈ Metric.closedBall (0 : Vec3) b.rIn := by
                  simpa [b, Metric.mem_closedBall, dist_zero_right] using le_of_lt hR_v
                have hb1 : b v = 1 := b.one_of_mem_closedBall hmem
                have hnot : v ∉ {v : Vec3 | R ≤ ‖v‖} := not_le.mpr hR_v
                simp [φR, hb1, Set.indicator_of_notMem hnot]
        _ = 2 * C * W * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) := by
            rw [integral_indicator (measurableSet_le measurable_const continuous_norm.measurable),
              integral_const_mul]
        _ ≤ r / 2 := htail_R
    have hsplit_eq : (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v) =
        (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v) +
        (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)) := by
      rw [← integral_add hdom_φR (by
        have hsub : (fun v : Vec3 => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (φ v - φR v)) =
            (fun v => (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v -
              (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v) := by ext v; ring
        rw [hsub]; exact hdom_fn.sub hdom_φR)]
      congr 1; ext v; ring
    have htri : |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ≤
        |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| + r / 2 := by
      rw [hsplit_eq]
      exact le_trans (abs_add_le _ _) (add_le_add le_rfl htail_est)
    rw [← ENNReal.ofReal_add (abs_nonneg _) (half_pos hr_pos).le]
    exact ENNReal.ofReal_le_ofReal htri
  calc (∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
      ≤ ∫⁻ tx : ℝ × Torus1,
          (ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| +
            ENNReal.ofReal (r / 2)) ∂txMeasure := lintegral_mono_ae hpoint
    _ = (∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φR v| ∂txMeasure) +
        ENNReal.ofReal (r / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, txMeasure_univ, mul_one]
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add (hN n hn) le_rfl
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr_pos).le (half_pos hr_pos).le, add_halves]

/-- **Helper C3 (`vel_double_avg_conv`):**
Via Stone–Weierstrass on `B(0, R + 1) × B(0, R + 1)`, for any continuous `Ψ : ℝ³ × ℝ³ → ℝ` with
`|Ψ(v, w)| ≤ C ⟨v⟩ ⟨w⟩`, the quadratic velocity averages
`∫∫ (f_n(v) f_n(w) - G(v) G(w)) Ψ(v, w) dv dw` converge to `0` in `L¹((0, 1) × 𝕋)`. -/
lemma vel_double_avg_conv
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus1 × Vec3 → ℝ) (G : ℝ → Torus1 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN1D p (fn n t) ≤ ENNReal.ofReal W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (havg : ∀ (φ : Vec3 → ℝ) (C : ℝ), Continuous φ → 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (nhds 0))
    {Ψ : Vec3 × Vec3 → ℝ} (hΨ_cont : Continuous Ψ)
    {C : ℝ} (hC : 0 ≤ C) (hΨ_bd : ∀ v w : Vec3, |Ψ (v, w)| ≤ C * ang v * ang w) :
    Tendsto
      (fun n => ∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
            Ψ (v, w)| ∂txMeasure)
      atTop (nhds 0) := by
  have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
    have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by
      ext v; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  let I1 : ℝ := ∫ v : Vec3, ang v ^ (1 - p)
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  -- Helper: a.e. slice weighted bound for `fn n`
  have hfn_ae_slice : ∀ n, ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      ∀ᵐ v : Vec3 ∂volume, ang v ^ p * fn n tx.1 (tx.2, v) ≤ W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus1 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
        (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus1) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    exact Measure.ae_ae_of_ae_prod h2
  -- Helper: single-slice bound `|∫ h(v) * a(v)| ≤ M * W * I1` when `|a| ≤ M`
  have hslice_int_bd : ∀ (h a : Vec3 → ℝ) (M : ℝ),
      Measurable h → (∀ v, 0 ≤ h v) → (∀ᵐ v, ang v ^ p * h v ≤ W) →
      Continuous a → 0 ≤ M → (∀ v, |a v| ≤ M) →
      Integrable (fun v => h v * a v) volume ∧ |∫ v, h v * a v| ≤ M * W * I1 := by
    intro h a M hh_m hh_nn hh_bd ha_c hM ha_bd
    have hint : Integrable (fun v => h v * a v) volume := by
      refine (hint_ang.const_mul (M * W)).mono' (hh_m.mul ha_c.measurable).aestronglyMeasurable ?_
      filter_upwards [hh_bd] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn v)]
      have hang_pos : 0 < ang v := ang_pos v
      have h1 : h v ≤ W * ang v ^ (-p) := by
        rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
        linarith [mul_comm (h v) (ang v ^ p)]
      have h2 : ang v ^ (-p) ≤ ang v ^ (1 - p) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
      calc h v * |a v| ≤ (W * ang v ^ (-p)) * M :=
            mul_le_mul h1 (ha_bd v) (abs_nonneg _) (by positivity)
        _ ≤ (W * ang v ^ (1 - p)) * M := by gcongr
        _ = M * W * ang v ^ (1 - p) := by ring
    refine ⟨hint, ?_⟩
    calc |∫ v, h v * a v| ≤ ∫ v, |h v * a v| := abs_integral_le_integral_abs
      _ ≤ ∫ v, M * W * ang v ^ (1 - p) := by
          refine integral_mono_ae hint.abs (hint_ang.const_mul (M * W)) ?_
          filter_upwards [hh_bd] with v hv
          rw [abs_mul, abs_of_nonneg (hh_nn v)]
          have hang_pos : 0 < ang v := ang_pos v
          have h1 : h v ≤ W * ang v ^ (-p) := by
            rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
            linarith [mul_comm (h v) (ang v ^ p)]
          have h2 : ang v ^ (-p) ≤ ang v ^ (1 - p) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
          calc h v * |a v| ≤ (W * ang v ^ (-p)) * M :=
                mul_le_mul h1 (ha_bd v) (abs_nonneg _) (by positivity)
            _ ≤ (W * ang v ^ (1 - p)) * M := by gcongr
            _ = M * W * ang v ^ (1 - p) := by ring
      _ = M * W * I1 := integral_const_mul _ _
  -- Step 1: Product functions `(v, w) ↦ a(v) * b(w)` with `a, b` bounded continuous
  have hprod_conv : ∀ (a b : Vec3 → ℝ) (Ma Mb : ℝ),
      Continuous a → Continuous b → 0 ≤ Ma → 0 ≤ Mb →
      (∀ v, |a v| ≤ Ma) → (∀ w, |b w| ≤ Mb) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a v * b w)| ∂txMeasure)
        atTop (nhds 0) := by
    intro a b Ma Mb ha_c hb_c hMa hMb ha_bd hb_bd
    have ha_ang : ∀ v, |a v| ≤ Ma * ang v := fun v =>
      le_trans (ha_bd v) (by nlinarith [one_le_ang v])
    have hb_ang : ∀ w, |b w| ≤ Mb * ang w := fun w =>
      le_trans (hb_bd w) (by nlinarith [one_le_ang w])
    have hlim_a := havg a Ma ha_c hMa ha_ang
    have hlim_b := havg b Mb hb_c hMb hb_ang
    have hbound : ∀ n : ℕ,
        (∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a v * b w)| ∂txMeasure) ≤
        ENNReal.ofReal (Mb * W * I1) *
          (∫⁻ tx : ℝ × Torus1,
            ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| ∂txMeasure) +
        ENNReal.ofReal (Ma * W * I1) *
          (∫⁻ tx : ℝ × Torus1,
            ENNReal.ofReal |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w| ∂txMeasure) := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hm_b : Measurable (fun tx : ℝ × Torus1 =>
          ENNReal.ofReal (Ma * W * I1) *
            ENNReal.ofReal |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w|) := by
        have hm1 : Measurable (fun tx : ℝ × Torus1 =>
            ∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w) :=
          (((((hfn_meas n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).sub
            (hG_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).mul
            (hb_c.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
        exact measurable_const.mul (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm1))
      rw [← lintegral_add_right _ hm_b]
      refine lintegral_mono_ae ?_
      filter_upwards [hfn_ae_slice n] with tx htx
      have hfn_m : Measurable (fun v : Vec3 => fn n tx.1 (tx.2, v)) :=
        (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hG_m : Measurable (fun v : Vec3 => G tx.1 (tx.2, v)) :=
        hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      obtain ⟨hfa_int, _⟩ := hslice_int_bd _ a Ma hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx ha_c hMa ha_bd
      obtain ⟨hfb_int, hfb_bd⟩ := hslice_int_bd _ b Mb hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx hb_c hMb hb_bd
      obtain ⟨hGa_int, hGa_bd⟩ := hslice_int_bd _ a Ma hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
        (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) ha_c hMa ha_bd
      obtain ⟨hGb_int, _⟩ := hslice_int_bd _ b Mb hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
        (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) hb_c hMb hb_bd
      have hfac : (∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a v * b w)) =
          (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v) *
            (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) +
          (∫ v : Vec3, G tx.1 (tx.2, v) * a v) *
            (∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w) := by
        have hinner : ∀ v : Vec3,
            (∫ w : Vec3, (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a v * b w)) =
            (fn n tx.1 (tx.2, v) * a v) * (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) -
            (G tx.1 (tx.2, v) * a v) * (∫ w : Vec3, G tx.1 (tx.2, w) * b w) := by
          intro v
          have hrew : (fun w : Vec3 => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a v * b w)) =
              (fun w => (fn n tx.1 (tx.2, v) * a v) * (fn n tx.1 (tx.2, w) * b w) -
                (G tx.1 (tx.2, v) * a v) * (G tx.1 (tx.2, w) * b w)) := by ext w; ring
          rw [hrew, integral_sub (hfb_int.const_mul _) (hGb_int.const_mul _),
            integral_const_mul, integral_const_mul]
        simp_rw [hinner]
        rw [integral_sub (hfa_int.mul_const _) (hGa_int.mul_const _),
          integral_mul_const, integral_mul_const]
        have hsub_a : (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v) =
            (∫ v : Vec3, fn n tx.1 (tx.2, v) * a v) - (∫ v : Vec3, G tx.1 (tx.2, v) * a v) := by
          rw [← integral_sub hfa_int hGa_int]; congr 1; ext v; ring
        have hsub_b : (∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w) =
            (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) - (∫ w : Vec3, G tx.1 (tx.2, w) * b w) := by
          rw [← integral_sub hfb_int hGb_int]; congr 1; ext w; ring
        rw [hsub_a, hsub_b]; ring
      rw [hfac]
      have htri : |(∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v) *
              (∫ w : Vec3, fn n tx.1 (tx.2, w) * b w) +
            (∫ v : Vec3, G tx.1 (tx.2, v) * a v) *
              (∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w)| ≤
          (Mb * W * I1) * |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| +
          (Ma * W * I1) * |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w| := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hfb_bd (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hGa_bd (abs_nonneg _)
      calc ENNReal.ofReal _
          ≤ ENNReal.ofReal ((Mb * W * I1) * |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| +
              (Ma * W * I1) * |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w|) :=
            ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal (Mb * W * I1) * ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * a v| +
            ENNReal.ofReal (Ma * W * I1) * ENNReal.ofReal |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * b w| := by
            have h1nn : 0 ≤ Mb * W * I1 := mul_nonneg (mul_nonneg hMb hW) hI1_nn
            have h2nn : 0 ≤ Ma * W * I1 := mul_nonneg (mul_nonneg hMa hW) hI1_nn
            rw [ENNReal.ofReal_add (mul_nonneg h1nn (abs_nonneg _)) (mul_nonneg h2nn (abs_nonneg _)),
              ENNReal.ofReal_mul h1nn, ENNReal.ofReal_mul h2nn]
    have h1 := ENNReal.Tendsto.const_mul hlim_a (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (Mb * W * I1))
    have h2 := ENNReal.Tendsto.const_mul hlim_b (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (Ma * W * I1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ => zero_le) hbound
  -- Step 2: Finite sums of bounded continuous products
  have hsum_conv : ∀ (m : ℕ) (a b : Fin m → Vec3 → ℝ),
      (∀ i, Continuous (a i) ∧ Continuous (b i) ∧ (∃ M, 0 ≤ M ∧ ∀ v, |a i v| ≤ M) ∧
        (∃ M, 0 ≤ M ∧ ∀ w, |b i w| ≤ M)) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (∑ i : Fin m, a i v * b i w)| ∂txMeasure)
        atTop (nhds 0) := by
    intro m a b hab
    have hbound : ∀ n : ℕ,
        (∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (∑ i : Fin m, a i v * b i w)| ∂txMeasure) ≤
        ∑ i : Fin m, ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)| ∂txMeasure := by
      intro n
      have hm_all : ∀ i : Fin m, Measurable (fun tx : ℝ × Torus1 =>
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)|) := fun i => by
        have hm_i : Measurable (fun tx : ℝ × Torus1 =>
            ∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) := by
          have h1 : Measurable (fun p : ((ℝ × Torus1) × Vec3) × Vec3 =>
              (fn n p.1.1.1 (p.1.1.2, p.1.2) * fn n p.1.1.1 (p.1.1.2, p.2) -
                G p.1.1.1 (p.1.1.2, p.1.2) * G p.1.1.1 (p.1.1.2, p.2)) *
                (a i p.1.2 * b i p.2)) := by
            have hfm1 : Measurable (fun p : ((ℝ × Torus1) × Vec3) × Vec3 => fn n p.1.1.1 (p.1.1.2, p.1.2)) :=
              (hfn_meas n).comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_fst.snd))
            have hfm2 : Measurable (fun p : ((ℝ × Torus1) × Vec3) × Vec3 => fn n p.1.1.1 (p.1.1.2, p.2)) :=
              (hfn_meas n).comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd))
            have hGm1 : Measurable (fun p : ((ℝ × Torus1) × Vec3) × Vec3 => G p.1.1.1 (p.1.1.2, p.1.2)) :=
              hG_meas.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_fst.snd))
            have hGm2 : Measurable (fun p : ((ℝ × Torus1) × Vec3) × Vec3 => G p.1.1.1 (p.1.1.2, p.2)) :=
              hG_meas.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd))
            exact ((hfm1.mul hfm2).sub (hGm1.mul hGm2)).mul
              (((hab i).1.measurable.comp measurable_fst.snd).mul
               ((hab i).2.1.measurable.comp measurable_snd))
          exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
        exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm_i)
      have hlint_sum : ∀ S : Finset (Fin m),
          (∫⁻ tx : ℝ × Torus1, ∑ i ∈ S, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)| ∂txMeasure) =
          ∑ i ∈ S, ∫⁻ tx : ℝ × Torus1, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)| ∂txMeasure := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
          simp_rw [Finset.sum_insert hi]
          rw [lintegral_add_left (hm_all i), ih]
      rw [← hlint_sum Finset.univ]
      refine lintegral_mono_ae ?_
      filter_upwards [hfn_ae_slice n] with tx htx
      have hfn_m : Measurable (fun v : Vec3 => fn n tx.1 (tx.2, v)) :=
        (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hG_m : Measurable (fun v : Vec3 => G tx.1 (tx.2, v)) :=
        hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hint_term : ∀ i : Fin m,
          (∀ v : Vec3, Integrable (fun w : Vec3 =>
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)) volume) ∧
          Integrable (fun v : Vec3 => ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)) volume := by
        intro i
        obtain ⟨ha_c, hb_c, ⟨Ma, hMa, ha_bd⟩, ⟨Mb, hMb, hb_bd⟩⟩ := hab i
        obtain ⟨hfa_int, _⟩ := hslice_int_bd _ (a i) Ma hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx ha_c hMa ha_bd
        obtain ⟨hfb_int, _⟩ := hslice_int_bd _ (b i) Mb hfn_m (fun v => hfn_nn n tx.1 (tx.2, v)) htx hb_c hMb hb_bd
        obtain ⟨hGa_int, _⟩ := hslice_int_bd _ (a i) Ma hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
          (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) ha_c hMa ha_bd
        obtain ⟨hGb_int, _⟩ := hslice_int_bd _ (b i) Mb hG_m (fun v => (hG_bd tx.1 (tx.2, v)).1)
          (Eventually.of_forall fun v => (hG_bd tx.1 (tx.2, v)).2) hb_c hMb hb_bd
        have h1 : ∀ v : Vec3, Integrable (fun w : Vec3 =>
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w)) volume := fun v => by
          have hrew : (fun w : Vec3 => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a i v * b i w)) =
              (fun w => (fn n tx.1 (tx.2, v) * a i v) * (fn n tx.1 (tx.2, w) * b i w) -
                (G tx.1 (tx.2, v) * a i v) * (G tx.1 (tx.2, w) * b i w)) := by ext w; ring
          rw [hrew]; exact (hfb_int.const_mul _).sub (hGb_int.const_mul _)
        refine ⟨h1, ?_⟩
        have h2 : (fun v : Vec3 => ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) =
            (fun v => (fn n tx.1 (tx.2, v) * a i v) * (∫ w, fn n tx.1 (tx.2, w) * b i w) -
              (G tx.1 (tx.2, v) * a i v) * (∫ w, G tx.1 (tx.2, w) * b i w)) := by
          ext v
          have hrew : (fun w : Vec3 => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) -
                G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * (a i v * b i w)) =
              (fun w => (fn n tx.1 (tx.2, v) * a i v) * (fn n tx.1 (tx.2, w) * b i w) -
                (G tx.1 (tx.2, v) * a i v) * (G tx.1 (tx.2, w) * b i w)) := by ext w; ring
          rw [hrew, integral_sub (hfb_int.const_mul _) (hGb_int.const_mul _),
            integral_const_mul, integral_const_mul]
        rw [h2]; exact (hfa_int.mul_const _).sub (hGa_int.mul_const _)
      have hpull : (∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (∑ i : Fin m, a i v * b i w)) =
          ∑ i : Fin m, ∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              (a i v * b i w) := by
        simp_rw [Finset.mul_sum]
        have hinner : ∀ (v : Vec3) (S : Finset (Fin m)),
            (∫ w : Vec3, ∑ i ∈ S,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) =
            ∑ i ∈ S, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w) := by
          classical
          intro v S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i S hi ih =>
            have hsum_int : Integrable (fun w : Vec3 => ∑ j ∈ S,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) volume := by
              clear ih hi
              induction S using Finset.induction_on with
              | empty => simp
              | @insert j S' hj ih' =>
                have : (fun w : Vec3 => ∑ k ∈ insert j S',
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w)) =
                    fun w => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a j v * b j w) + ∑ k ∈ S',
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w) := by ext w; exact Finset.sum_insert hj
                rw [this]; exact ((hint_term j).1 v).add ih'
            have hrew : (fun w : Vec3 => ∑ j ∈ insert i S,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) =
                fun w => (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a i v * b i w) + ∑ j ∈ S,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w) := by ext w; exact Finset.sum_insert hi
            rw [hrew, integral_add ((hint_term i).1 v) hsum_int, ih, Finset.sum_insert hi]
        simp_rw [hinner _ Finset.univ]
        have houter : ∀ S : Finset (Fin m),
            (∫ v : Vec3, ∑ i ∈ S, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)) =
            ∑ i ∈ S, ∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w) := by
          classical
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert i S hi ih =>
            have hsum_int : Integrable (fun v : Vec3 => ∑ j ∈ S, ∫ w : Vec3,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) volume := by
              clear ih hi
              induction S using Finset.induction_on with
              | empty => simp
              | @insert j S' hj ih' =>
                have : (fun v : Vec3 => ∑ k ∈ insert j S', ∫ w : Vec3,
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w)) =
                    fun v => (∫ w : Vec3, (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a j v * b j w)) + ∑ k ∈ S', ∫ w : Vec3,
                    (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                      (a k v * b k w) := by ext v; exact Finset.sum_insert hj
                rw [this]; exact (hint_term j).2.add ih'
            have hrew : (fun v : Vec3 => ∑ j ∈ insert i S, ∫ w : Vec3,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w)) =
                fun v => (∫ w : Vec3, (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a i v * b i w)) + ∑ j ∈ S, ∫ w : Vec3,
                (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                  (a j v * b j w) := by ext v; exact Finset.sum_insert hi
            rw [hrew, integral_add (hint_term i).2 hsum_int, ih, Finset.sum_insert hi]
        exact houter Finset.univ
      rw [hpull, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    have hsum0 : ∀ S : Finset (Fin m), Tendsto (fun n => ∑ i ∈ S, ∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
            (a i v * b i w)| ∂txMeasure) atTop (nhds 0) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        have hi_lim : Tendsto (fun n => ∫⁻ tx : ℝ × Torus1,
            ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)| ∂txMeasure) atTop (nhds 0) := by
          obtain ⟨ha_c, hb_c, ⟨Ma, hMa, ha_bd⟩, ⟨Mb, hMb, hb_bd⟩⟩ := hab i
          exact hprod_conv (a i) (b i) Ma Mb ha_c hb_c hMa hMb ha_bd hb_bd
        have hadd : Tendsto (fun n =>
            (∫⁻ tx : ℝ × Torus1, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a i v * b i w)| ∂txMeasure) +
            ∑ j ∈ S, ∫⁻ tx : ℝ × Torus1, ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
              (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
                (a j v * b j w)| ∂txMeasure) atTop (nhds (0 + 0)) := hi_lim.add ih
        rw [add_zero] at hadd
        exact hadd.congr fun n => (Finset.sum_insert hi).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hsum0 Finset.univ) (fun _ => zero_le) hbound
  -- Step 3: General `Ψ` via bump cutoff `b_R(v) b_R(w)` + Stone–Weierstrass on `B(0, R+1)²`
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  -- Pick `R ≥ 1` so velocity tail `{‖v‖ ≥ R ∨ ‖w‖ ≥ R}` contributes `≤ r / 3`
  have htail := vel_ang_tail_tendsto_zero hp
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp htail) (r / (12 * (C * W ^ 2 * I1 + 1))) (by positivity)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htail_R : 4 * C * W ^ 2 * I1 * (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) ≤ r / 3 := by
    have h1 := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)] at h1
    have h2 : 4 * (C * W ^ 2 * I1 + 1) * (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) ≤ r / 3 := by
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity : 0 ≤ 4 * (C * W ^ 2 * I1 + 1))
      have hsimp : 4 * (C * W ^ 2 * I1 + 1) * (r / (12 * (C * W ^ 2 * I1 + 1))) = r / 3 := by field_simp; ring
      linarith
    have hnn : 0 ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
      integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    nlinarith
  let bR : ContDiffBump (0 : Vec3) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := by linarith }
  -- Stone–Weierstrass on `K × K` where `K = closedBall 0 (R + 1)`
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall (0 : Vec3) (R + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let S : Set C(K × K, ℝ) :=
    {f | (∃ a : Vec3 → ℝ, Continuous a ∧ (∃ M, 0 ≤ M ∧ ∀ v, |a v| ≤ M) ∧ ∀ q : K × K, f q = a q.1.1) ∨
         (∃ b : Vec3 → ℝ, Continuous b ∧ (∃ M, 0 ≤ M ∧ ∀ w, |b w| ≤ M) ∧ ∀ q : K × K, f q = b q.2.1)}
  let A : Subalgebra ℝ C(K × K, ℝ) := Algebra.adjoin ℝ S
  have hA_sep : A.SeparatesPoints := by
    intro q1 q2 hne
    by_cases h1 : q1.1 ≠ q2.1
    · let a : Vec3 → ℝ := fun v => dist v q1.1.1 / (1 + dist v q1.1.1)
      have ha_c : Continuous a := by
        refine (continuous_id.dist continuous_const).div (continuous_const.add (continuous_id.dist continuous_const)) ?_
        intro v; linarith [dist_nonneg (x := v) (y := q1.1.1)]
      have ha_bd : ∀ v, |a v| ≤ 1 := fun v => by
        dsimp only [a]
        rw [abs_of_nonneg (div_nonneg dist_nonneg (by linarith [dist_nonneg (x := v) (y := q1.1.1)]))]
        rw [div_le_one (by linarith [dist_nonneg (x := v) (y := q1.1.1)])]
        linarith
      let f : C(K × K, ℝ) := ⟨fun q => a q.1.1, ha_c.comp (continuous_subtypeVal.comp continuous_fst)⟩
      refine ⟨f, Set.mem_image_of_mem _ (Algebra.subset_adjoin (Or.inl ⟨a, ha_c, ⟨1, zero_le_one, ha_bd⟩, fun _ => rfl⟩)), ?_⟩
      change a q1.1.1 ≠ a q2.1.1
      dsimp only [a]
      rw [dist_self, zero_div]
      have hpos : 0 < dist q2.1.1 q1.1.1 := dist_pos.mpr (fun h => h1 (Subtype.ext h.symm))
      exact ne_of_lt (div_pos hpos (by linarith))
    · push Not at h1
      have h2 : q1.2 ≠ q2.2 := fun h2 => hne (Prod.ext h1 h2)
      let b : Vec3 → ℝ := fun w => dist w q1.2.1 / (1 + dist w q1.2.1)
      have hb_c : Continuous b := by
        refine (continuous_id.dist continuous_const).div (continuous_const.add (continuous_id.dist continuous_const)) ?_
        intro w; linarith [dist_nonneg (x := w) (y := q1.2.1)]
      have hb_bd : ∀ w, |b w| ≤ 1 := fun w => by
        dsimp only [b]
        rw [abs_of_nonneg (div_nonneg dist_nonneg (by linarith [dist_nonneg (x := w) (y := q1.2.1)]))]
        rw [div_le_one (by linarith [dist_nonneg (x := w) (y := q1.2.1)])]
        linarith
      let f : C(K × K, ℝ) := ⟨fun q => b q.2.1, hb_c.comp (continuous_subtypeVal.comp continuous_snd)⟩
      refine ⟨f, Set.mem_image_of_mem _ (Algebra.subset_adjoin (Or.inr ⟨b, hb_c, ⟨1, zero_le_one, hb_bd⟩, fun _ => rfl⟩)), ?_⟩
      change b q1.2.1 ≠ b q2.2.1
      dsimp only [b]
      rw [dist_self, zero_div]
      have hpos : 0 < dist q2.2.1 q1.2.1 := dist_pos.mpr (fun h => h2 (Subtype.ext h.symm))
      exact ne_of_lt (div_pos hpos (by linarith))
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  let ΨK : C(K × K, ℝ) := ⟨fun q => Ψ (q.1.1, q.2.1),
    hΨ_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  have hΨK_mem : ΨK ∈ closure (A : Set C(K × K, ℝ)) := by
    have : ΨK ∈ (A.topologicalClosure : Set C(K × K, ℝ)) := by rw [hA_dense]; trivial
    exact this
  let δ_sw : ℝ := r / (6 * (W ^ 2 * I1 ^ 2 + 1))
  have hδ_sw_pos : 0 < δ_sw := by positivity
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hΨK_mem δ_sw hδ_sw_pos
  -- Decompose `P ∈ A` into a finite sum of bounded continuous products
  have hP_repr : ∃ (m : ℕ) (a b : Fin m → Vec3 → ℝ),
      (∀ i, Continuous (a i) ∧ Continuous (b i) ∧ (∃ M, 0 ≤ M ∧ ∀ v, |a i v| ≤ M) ∧
        (∃ M, 0 ≤ M ∧ ∀ w, |b i w| ≤ M)) ∧
      ∀ q : K × K, P q = ∑ i : Fin m, a i q.1.1 * b i q.2.1 := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP_mem
    · intro f hf
      rcases hf with ⟨a, ha_c, ha_bd, hf_eq⟩ | ⟨b, hb_c, hb_bd, hf_eq⟩
      · exact ⟨1, fun _ => a, fun _ => fun _ => 1,
          fun _ => ⟨ha_c, continuous_const, ha_bd, ⟨1, zero_le_one, fun _ => by simp⟩⟩,
          fun q => by simp [hf_eq q]⟩
      · exact ⟨1, fun _ => fun _ => 1, fun _ => b,
          fun _ => ⟨continuous_const, hb_c, ⟨1, zero_le_one, fun _ => by simp⟩, hb_bd⟩,
          fun q => by simp [hf_eq q]⟩
    · intro c
      exact ⟨1, fun _ => fun _ => c, fun _ => fun _ => 1,
        fun _ => ⟨continuous_const, continuous_const, ⟨|c|, abs_nonneg c, fun _ => le_rfl⟩,
          ⟨1, zero_le_one, fun _ => by simp⟩⟩,
        fun q => by simp⟩
    · rintro f1 f2 _ _ ⟨m1, a1, b1, h1, heq1⟩ ⟨m2, a2, b2, h2, heq2⟩
      refine ⟨m1 + m2, Fin.append a1 a2, Fin.append b1 b2, fun i => ?_, fun q => ?_⟩
      · refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
        · simpa [Fin.append_left] using h1 i1
        · simpa [Fin.append_right] using h2 i2
      · simp only [FunLike.coe_add, Pi.add_apply, heq1 q, heq2 q]
        rw [Fin.sum_univ_add]
        congr 1
        · exact Finset.sum_congr rfl fun i1 _ => by simp [Fin.append_left]
        · exact Finset.sum_congr rfl fun i2 _ => by simp [Fin.append_right]
    · rintro f1 f2 _ _ ⟨m1, a1, b1, h1, heq1⟩ ⟨m2, a2, b2, h2, heq2⟩
      let e := finProdFinEquiv (m := m1) (n := m2)
      refine ⟨m1 * m2,
        fun k v => a1 (e.symm k).1 v * a2 (e.symm k).2 v,
        fun k w => b1 (e.symm k).1 w * b2 (e.symm k).2 w,
        fun k => ?_, fun q => ?_⟩
      · obtain ⟨ha1_c, hb1_c, ⟨M1a, hM1a, ha1_b⟩, ⟨M1b, hM1b, hb1_b⟩⟩ := h1 (e.symm k).1
        obtain ⟨ha2_c, hb2_c, ⟨M2a, hM2a, ha2_b⟩, ⟨M2b, hM2b, hb2_b⟩⟩ := h2 (e.symm k).2
        refine ⟨ha1_c.mul ha2_c, hb1_c.mul hb2_c,
          ⟨M1a * M2a, mul_nonneg hM1a hM2a, fun v => by rw [abs_mul]; exact mul_le_mul (ha1_b v) (ha2_b v) (abs_nonneg _) hM1a⟩,
          ⟨M1b * M2b, mul_nonneg hM1b hM2b, fun w => by rw [abs_mul]; exact mul_le_mul (hb1_b w) (hb2_b w) (abs_nonneg _) hM1b⟩⟩
      · simp only [FunLike.coe_mul, Pi.mul_apply, heq1 q, heq2 q, Finset.sum_mul_sum]
        have hcomp : (∑ k : Fin (m1 * m2),
            a1 (e.symm k).1 q.1.1 * a2 (e.symm k).2 q.1.1 *
              (b1 (e.symm k).1 q.2.1 * b2 (e.symm k).2 q.2.1)) =
            ∑ ij : Fin m1 × Fin m2,
              a1 ij.1 q.1.1 * a2 ij.2 q.1.1 * (b1 ij.1 q.2.1 * b2 ij.2 q.2.1) :=
          Equiv.sum_comp e.symm (fun ij : Fin m1 × Fin m2 =>
            a1 ij.1 q.1.1 * a2 ij.2 q.1.1 * (b1 ij.1 q.2.1 * b2 ij.2 q.2.1))
        rw [hcomp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨m, a, b, hab, hP_eq⟩ := hP_repr
  let aR : Fin m → Vec3 → ℝ := fun i v => bR v * a i v
  let bRfn : Fin m → Vec3 → ℝ := fun i w => bR w * b i w
  have habR : ∀ i, Continuous (aR i) ∧ Continuous (bRfn i) ∧
      (∃ M, 0 ≤ M ∧ ∀ v, |aR i v| ≤ M) ∧ (∃ M, 0 ≤ M ∧ ∀ w, |bRfn i w| ≤ M) := by
    intro i
    obtain ⟨ha_c, hb_c, ⟨Ma, hMa, ha_bd⟩, ⟨Mb, hMb, hb_bd⟩⟩ := hab i
    refine ⟨bR.continuous.mul ha_c, bR.continuous.mul hb_c,
      ⟨Ma, hMa, fun v => by
        dsimp only [aR]; rw [abs_mul, abs_of_nonneg bR.nonneg]
        calc bR v * |a i v| ≤ 1 * Ma := mul_le_mul bR.le_one (ha_bd v) (abs_nonneg _) zero_le_one
          _ = Ma := one_mul _⟩,
      ⟨Mb, hMb, fun w => by
        dsimp only [bRfn]; rw [abs_mul, abs_of_nonneg bR.nonneg]
        calc bR w * |b i w| ≤ 1 * Mb := mul_le_mul bR.le_one (hb_bd w) (abs_nonneg _) zero_le_one
          _ = Mb := one_mul _⟩⟩
  let Φ : Vec3 × Vec3 → ℝ := fun vw => ∑ i : Fin m, aR i vw.1 * bRfn i vw.2
  have hΦ_approx : ∀ v w : Vec3, |bR v * bR w * Ψ (v, w) - Φ (v, w)| ≤ δ_sw := by
    intro v w
    by_cases hv : v ∈ K
    · by_cases hw : w ∈ K
      · have hP_vw : Φ (v, w) = bR v * bR w * P (⟨v, hv⟩, ⟨w, hw⟩) := by
          dsimp only [Φ, aR, bRfn]
          rw [hP_eq (⟨v, hv⟩, ⟨w, hw⟩), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hP_vw, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg bR.nonneg bR.nonneg)]
        have hdiff_le : |Ψ (v, w) - P (⟨v, hv⟩, ⟨w, hw⟩)| ≤ δ_sw := by
          have h1 : dist (ΨK (⟨v, hv⟩, ⟨w, hw⟩)) (P (⟨v, hv⟩, ⟨w, hw⟩)) ≤ dist ΨK P :=
            ContinuousMap.dist_apply_le_dist _
          rw [Real.dist_eq] at h1
          exact le_trans h1 (le_of_lt hP_dist)
        calc bR v * bR w * |Ψ (v, w) - P (⟨v, hv⟩, ⟨w, hw⟩)|
            ≤ (1 * 1) * δ_sw :=
              mul_le_mul (mul_le_mul bR.le_one bR.le_one bR.nonneg zero_le_one) hdiff_le (abs_nonneg _) (by norm_num)
          _ = δ_sw := by ring
      · have hbw0 : bR w = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          rw [bR.tsupport_eq]; exact hw
        simp [Φ, bRfn, hbw0, hδ_sw_pos.le]
    · have hbv0 : bR v = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rw [bR.tsupport_eq]; exact hv
      simp [Φ, aR, hbv0, hδ_sw_pos.le]
  have hlim_Φ := hsum_conv m aR bRfn habR
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim_Φ) (ENNReal.ofReal (r / 3))
    (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨N, fun n hn => le_trans ?_ hr_le⟩
  have hpoint : ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
        (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
          Ψ (v, w)| ≤
      ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
        (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
          Φ (v, w)| + ENNReal.ofReal (2 * r / 3) := by
    filter_upwards [hfn_ae_slice n] with tx htx
    -- Bound the difference `Ψ - Φ` by `|(1 - bR v * bR w) Ψ| + δ_sw`
    have hdiff_pt : ∀ v w : Vec3,
        |Ψ (v, w) - Φ (v, w)| ≤
          ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang v * ang w) v +
          ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang v * ang w) w + δ_sw := by
      intro v w
      have h1 : |Ψ (v, w) - Φ (v, w)| ≤ |(1 - bR v * bR w) * Ψ (v, w)| + |bR v * bR w * Ψ (v, w) - Φ (v, w)| := by
        have := abs_add_le ((1 - bR v * bR w) * Ψ (v, w)) (bR v * bR w * Ψ (v, w) - Φ (v, w))
        simpa [sub_mul, one_mul] using this
      refine le_trans h1 (add_le_add ?_ (hΦ_approx v w))
      by_cases hv : R ≤ ‖v‖
      · rw [Set.indicator_of_mem (show v ∈ {v : Vec3 | R ≤ ‖v‖} from hv), abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (by nlinarith [bR.le_one (x := v), bR.le_one (x := w), bR.nonneg (x := v), bR.nonneg (x := w)]))]
        have hle1 : 1 - bR v * bR w ≤ 1 := by nlinarith [bR.nonneg (x := v), bR.nonneg (x := w)]
        have hnn2 : 0 ≤ ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang v * ang w) w :=
          Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg hC (ang_pos v).le) (ang_pos w).le) w
        calc (1 - bR v * bR w) * |Ψ (v, w)| ≤ 1 * (C * ang v * ang w) :=
              mul_le_mul hle1 (hΨ_bd v w) (abs_nonneg _) zero_le_one
          _ ≤ C * ang v * ang w + ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang v * ang w) w := by linarith
      · by_cases hw : R ≤ ‖w‖
        · rw [Set.indicator_of_mem (show w ∈ {w : Vec3 | R ≤ ‖w‖} from hw), abs_mul,
            abs_of_nonneg (sub_nonneg.mpr (by nlinarith [bR.le_one (x := v), bR.le_one (x := w), bR.nonneg (x := v), bR.nonneg (x := w)]))]
          have hle1 : 1 - bR v * bR w ≤ 1 := by nlinarith [bR.nonneg (x := v), bR.nonneg (x := w)]
          have hnn1 : 0 ≤ ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang v * ang w) v :=
            Set.indicator_nonneg (fun _ _ => mul_nonneg (mul_nonneg hC (ang_pos v).le) (ang_pos w).le) v
          calc (1 - bR v * bR w) * |Ψ (v, w)| ≤ 1 * (C * ang v * ang w) :=
                mul_le_mul hle1 (hΨ_bd v w) (abs_nonneg _) zero_le_one
            _ ≤ ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang v * ang w) v + C * ang v * ang w := by linarith
        · push Not at hv hw
          have hbv1 : bR v = 1 := bR.one_of_mem_closedBall (by simpa [bR, Metric.mem_closedBall, dist_zero_right] using le_of_lt hv)
          have hbw1 : bR w = 1 := bR.one_of_mem_closedBall (by simpa [bR, Metric.mem_closedBall, dist_zero_right] using le_of_lt hw)
          have hnv : v ∉ {v : Vec3 | R ≤ ‖v‖} := not_le.mpr hv
          have hnw : w ∉ {w : Vec3 | R ≤ ‖w‖} := not_le.mpr hw
          simp [hbv1, hbw1, Set.indicator_of_notMem hnv, Set.indicator_of_notMem hnw]
    -- Check integrability of `Ψ` and `Φ` kernels on `(v, w)`
    have hD_bd : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume,
        |fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)| ≤
          2 * W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by
      filter_upwards [htx] with v hv
      filter_upwards [htx] with w hw
      have hfn_v : fn n tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
        rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, v)) (ang v ^ p)]
      have hfn_w : fn n tx.1 (tx.2, w) ≤ W * ang w ^ (-p) := by
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, w)) (ang w ^ p)]
      have hG_v : G tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
        rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p)]
        linarith [mul_comm (G tx.1 (tx.2, v)) (ang v ^ p), (hG_bd tx.1 (tx.2, v)).2]
      have hG_w : G tx.1 (tx.2, w) ≤ W * ang w ^ (-p) := by
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)]
        linarith [mul_comm (G tx.1 (tx.2, w)) (ang w ^ p), (hG_bd tx.1 (tx.2, w)).2]
      have h1 : fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) ≤ W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by
        calc fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w)
            ≤ (W * ang v ^ (-p)) * (W * ang w ^ (-p)) :=
              mul_le_mul hfn_v hfn_w (hfn_nn n tx.1 (tx.2, w))
                (mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _))
          _ = W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by ring
      have h2 : G tx.1 (tx.2, v) * G tx.1 (tx.2, w) ≤ W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by
        calc G tx.1 (tx.2, v) * G tx.1 (tx.2, w)
            ≤ (W * ang v ^ (-p)) * (W * ang w ^ (-p)) :=
              mul_le_mul hG_v hG_w (hG_bd tx.1 (tx.2, w)).1
                (mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _))
          _ = W ^ 2 * ang v ^ (-p) * ang w ^ (-p) := by ring
      rw [abs_le]
      exact ⟨by nlinarith [hfn_nn n tx.1 (tx.2, v), hfn_nn n tx.1 (tx.2, w),
                 (hG_bd tx.1 (tx.2, v)).1, (hG_bd tx.1 (tx.2, w)).1],
             by nlinarith [hfn_nn n tx.1 (tx.2, v), hfn_nn n tx.1 (tx.2, w),
                 (hG_bd tx.1 (tx.2, v)).1, (hG_bd tx.1 (tx.2, w)).1]⟩
    have hΦ_cont : Continuous Φ := by
      unfold Φ
      have h1 : ∀ i : Fin m, Continuous (fun vw : Vec3 × Vec3 => aR i vw.1 * bRfn i vw.2) :=
        fun i => ((habR i).1.comp continuous_fst).mul ((habR i).2.1.comp continuous_snd)
      have hsum : ∀ S : Finset (Fin m), Continuous (fun vw : Vec3 × Vec3 => ∑ i ∈ S, aR i vw.1 * bRfn i vw.2) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i S hi ih =>
          have : (fun vw : Vec3 × Vec3 => ∑ j ∈ insert i S, aR j vw.1 * bRfn j vw.2) =
              fun vw => aR i vw.1 * bRfn i vw.2 + ∑ j ∈ S, aR j vw.1 * bRfn j vw.2 := by
            ext vw; exact Finset.sum_insert hi
          rw [this]; exact (h1 i).add ih
      exact hsum Finset.univ
    have hΦ_bd : ∃ MΦ : ℝ, 0 ≤ MΦ ∧ ∀ v w, |Φ (v, w)| ≤ MΦ := by
      choose Ma hMa ha_b using fun i => (habR i).2.2.1
      choose Mb hMb hb_b using fun i => (habR i).2.2.2
      refine ⟨∑ i : Fin m, Ma i * Mb i, Finset.sum_nonneg fun i _ => mul_nonneg (hMa i) (hMb i), fun v w => ?_⟩
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]; exact mul_le_mul (ha_b i v) (hb_b i w) (abs_nonneg _) (hMa i)
    obtain ⟨MΦ, hMΦ, hΦ_le⟩ := hΦ_bd
    have hpow_ang : ∀ v : Vec3, ang v ^ (-p) * ang v = ang v ^ (1 - p) := fun v => by
      rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (ang_pos v)]; congr 1; ring
    have hfn_m : Measurable (fun v : Vec3 => fn n tx.1 (tx.2, v)) :=
      (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hG_m : Measurable (fun v : Vec3 => G tx.1 (tx.2, v)) :=
      hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    -- Integrability of `D(v,w) * Ψ(v,w)` and `D(v,w) * Φ(v,w)` on `Vec3 × Vec3`
    have hint_prod_Ψ : Integrable (fun vw : Vec3 × Vec3 =>
        (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
          G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw) (volume.prod volume) := by
      have hdom := ((hint_ang.const_mul (2 * C * W ^ 2)).mul_prod hint_ang)
      refine hdom.mono' ?_ ?_
      · exact ((((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
          ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))).mul
          hΨ_cont.measurable).aestronglyMeasurable
      · have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
            |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
              2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) := by
          have hm : MeasurableSet {vw : Vec3 × Vec3 |
              |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
                2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)} :=
            measurableSet_le
              (continuous_abs.measurable.comp
                (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
                 ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))))
              ((measurable_const.mul ((measurable_ang.comp measurable_fst).pow_const (-p))).mul
                ((measurable_ang.comp measurable_snd).pow_const (-p)))
          rw [Measure.ae_prod_iff_ae_ae hm]; exact hD_bd
        filter_upwards [hprod_ae] with vw hvw
        rw [Real.norm_eq_abs, abs_mul]
        calc |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| * |Ψ vw|
            ≤ (2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)) * (C * ang vw.1 * ang vw.2) :=
              mul_le_mul hvw (hΨ_bd vw.1 vw.2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos vw.1).le _))
                  (Real.rpow_nonneg (ang_pos vw.2).le _))
          _ = (2 * C * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
          _ = (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow_ang, hpow_ang]
    have hint_prod_Φ : Integrable (fun vw : Vec3 × Vec3 =>
        (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
          G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Φ vw) (volume.prod volume) := by
      have hdom := ((hint_ang.const_mul (2 * MΦ * W ^ 2)).mul_prod hint_ang)
      refine hdom.mono' ?_ ?_
      · exact ((((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
          ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))).mul
          hΦ_cont.measurable).aestronglyMeasurable
      · have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
            |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
              2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) := by
          have hm : MeasurableSet {vw : Vec3 × Vec3 |
              |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
                2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)} :=
            measurableSet_le
              (continuous_abs.measurable.comp
                (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
                 ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))))
              ((measurable_const.mul ((measurable_ang.comp measurable_fst).pow_const (-p))).mul
                ((measurable_ang.comp measurable_snd).pow_const (-p)))
          rw [Measure.ae_prod_iff_ae_ae hm]; exact hD_bd
        filter_upwards [hprod_ae] with vw hvw
        rw [Real.norm_eq_abs, abs_mul]
        have hle1 : ang vw.1 ^ (-p) ≤ ang vw.1 ^ (1 - p) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.1) (by linarith)
        have hle2 : ang vw.2 ^ (-p) ≤ ang vw.2 ^ (1 - p) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.2) (by linarith)
        calc |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| * |Φ vw|
            ≤ (2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)) * MΦ :=
              mul_le_mul hvw (hΦ_le vw.1 vw.2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos vw.1).le _))
                  (Real.rpow_nonneg (ang_pos vw.2).le _))
          _ ≤ (2 * W ^ 2 * ang vw.1 ^ (1 - p) * ang vw.2 ^ (1 - p)) * MΦ := by
              have hnn1 := Real.rpow_nonneg (ang_pos vw.1).le (-p)
              have hnn2 := Real.rpow_nonneg (ang_pos vw.2).le (-p)
              have hnn1' := Real.rpow_nonneg (ang_pos vw.1).le (1 - p)
              refine mul_le_mul_of_nonneg_right ?_ hMΦ
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2 hnn2
                (mul_nonneg (by positivity) hnn1')
          _ = (2 * MΦ * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by ring
    have hdiff_est : |(∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)) -
        (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Φ (v, w))| ≤
        2 * r / 3 := by
      rw [← integral_prod _ hint_prod_Ψ, ← integral_prod _ hint_prod_Φ,
        ← integral_sub hint_prod_Ψ hint_prod_Φ]
      have hrew : (fun vw : Vec3 × Vec3 =>
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw -
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Φ vw) =
          (fun vw => (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw)) := by ext vw; ring
      rw [hrew]
      let g1 : Vec3 → ℝ := ({v : Vec3 | R ≤ ‖v‖}).indicator (fun v => ang v ^ (1 - p))
      have hg1_int : Integrable g1 volume :=
        hint_ang.indicator (measurableSet_le measurable_const continuous_norm.measurable)
      have hint_m1 : Integrable (fun vw : Vec3 × Vec3 => (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p)) (volume.prod volume) :=
        (hg1_int.const_mul (2 * C * W ^ 2)).mul_prod hint_ang
      have hint_m2 : Integrable (fun vw : Vec3 × Vec3 => (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2) (volume.prod volume) :=
        (hint_ang.const_mul (2 * C * W ^ 2)).mul_prod hg1_int
      have hint_m3 : Integrable (fun vw : Vec3 × Vec3 => (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p)) (volume.prod volume) :=
        (hint_ang.const_mul (2 * δ_sw * W ^ 2)).mul_prod hint_ang
      have hint_12 : Integrable (fun vw : Vec3 × Vec3 =>
          (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) +
          (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2) (volume.prod volume) :=
        hint_m1.add hint_m2
      have hmaj_int : Integrable (fun vw : Vec3 × Vec3 =>
          (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) +
          (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2 +
          (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p)) (volume.prod volume) :=
        hint_12.add hint_m3
      have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
          |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
            G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
            2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) := by
        have hm : MeasurableSet {vw : Vec3 × Vec3 |
            |fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)| ≤
              2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p)} :=
          measurableSet_le
            (continuous_abs.measurable.comp
              (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).sub
               ((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd))))
            ((measurable_const.mul ((measurable_ang.comp measurable_fst).pow_const (-p))).mul
              ((measurable_ang.comp measurable_snd).pow_const (-p)))
        rw [Measure.ae_prod_iff_ae_ae hm]; exact hD_bd
      calc |∫ vw : Vec3 × Vec3, (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw) ∂volume.prod volume|
          ≤ ∫ vw : Vec3 × Vec3, |(fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw)| ∂volume.prod volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ vw : Vec3 × Vec3,
              ((2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) +
               (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2 +
               (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p)) ∂volume.prod volume := by
            refine integral_mono_ae ?_ hmaj_int ?_
            · have hrew_abs : (fun vw : Vec3 × Vec3 =>
                  |(fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                    G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * (Ψ vw - Φ vw)|) =
                  (fun vw => |(fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                    G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw -
                    (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
                    G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Φ vw|) := by ext vw; congr 1; ring
              rw [hrew_abs]; exact (hint_prod_Ψ.sub hint_prod_Φ).abs
            · filter_upwards [hprod_ae] with vw hvw
              rw [abs_mul]
              have hstep := mul_le_mul hvw (hdiff_pt vw.1 vw.2) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos vw.1).le _))
                  (Real.rpow_nonneg (ang_pos vw.2).le _))
              refine le_trans hstep ?_
              have hle1 : ang vw.1 ^ (-p) ≤ ang vw.1 ^ (1 - p) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.1) (by linarith)
              have hle2 : ang vw.2 ^ (-p) ≤ ang vw.2 ^ (1 - p) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_ang vw.2) (by linarith)
              have ht1 : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) *
                  ({v : Vec3 | R ≤ ‖v‖}).indicator (fun _ => C * ang vw.1 * ang vw.2) vw.1 =
                  (2 * C * W ^ 2 * g1 vw.1) * ang vw.2 ^ (1 - p) := by
                by_cases hv : R ≤ ‖vw.1‖
                · have hvm : vw.1 ∈ {v : Vec3 | R ≤ ‖v‖} := hv
                  simp only [g1, Set.indicator_of_mem hvm]
                  calc 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * (C * ang vw.1 * ang vw.2)
                      = (2 * C * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
                    _ = (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow_ang, hpow_ang]
                · have hvn : vw.1 ∉ {v : Vec3 | R ≤ ‖v‖} := hv
                  simp [g1, Set.indicator_of_notMem hvn]
              have ht2 : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) *
                  ({w : Vec3 | R ≤ ‖w‖}).indicator (fun _ => C * ang vw.1 * ang vw.2) vw.2 =
                  (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * g1 vw.2 := by
                by_cases hw : R ≤ ‖vw.2‖
                · have hwm : vw.2 ∈ {w : Vec3 | R ≤ ‖w‖} := hw
                  simp only [g1, Set.indicator_of_mem hwm]
                  calc 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * (C * ang vw.1 * ang vw.2)
                      = (2 * C * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
                    _ = (2 * C * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow_ang, hpow_ang]
                · have hwn : vw.2 ∉ {w : Vec3 | R ≤ ‖w‖} := hw
                  simp [g1, Set.indicator_of_notMem hwn]
              have ht3 : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * δ_sw ≤
                  (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by
                have hnn1 := Real.rpow_nonneg (ang_pos vw.1).le (-p)
                have hnn2 := Real.rpow_nonneg (ang_pos vw.2).le (-p)
                have hnn1' := Real.rpow_nonneg (ang_pos vw.1).le (1 - p)
                have hprod_le : 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) ≤
                    2 * W ^ 2 * ang vw.1 ^ (1 - p) * ang vw.2 ^ (1 - p) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2 hnn2
                    (mul_nonneg (by positivity) hnn1')
                calc 2 * W ^ 2 * ang vw.1 ^ (-p) * ang vw.2 ^ (-p) * δ_sw
                    ≤ 2 * W ^ 2 * ang vw.1 ^ (1 - p) * ang vw.2 ^ (1 - p) * δ_sw :=
                      mul_le_mul_of_nonneg_right hprod_le hδ_sw_pos.le
                  _ = (2 * δ_sw * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by ring
              rw [mul_add, mul_add, ht1, ht2]
              linarith
        _ = 4 * C * W ^ 2 * I1 * (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) +
            2 * δ_sw * W ^ 2 * I1 ^ 2 := by
            rw [integral_add hint_12 hint_m3, integral_add hint_m1 hint_m2,
              integral_prod_mul (f := fun v : Vec3 => 2 * C * W ^ 2 * g1 v) (g := fun w : Vec3 => ang w ^ (1 - p)),
              integral_prod_mul (f := fun v : Vec3 => 2 * C * W ^ 2 * ang v ^ (1 - p)) (g := g1),
              integral_prod_mul (f := fun v : Vec3 => 2 * δ_sw * W ^ 2 * ang v ^ (1 - p)) (g := fun w : Vec3 => ang w ^ (1 - p)),
              integral_const_mul, integral_const_mul, integral_const_mul]
            have hg1_eq : ∫ v, g1 v = ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
              integral_indicator (measurableSet_le measurable_const continuous_norm.measurable)
            rw [hg1_eq]
            dsimp only [I1]; ring
        _ ≤ r / 3 + r / 3 := by
            refine add_le_add htail_R ?_
            have h1 : 2 * δ_sw * (W ^ 2 * I1 ^ 2 + 1) = r / 3 := by
              dsimp only [δ_sw]; field_simp; ring
            nlinarith
        _ = 2 * r / 3 := by ring
    have htri : |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)| ≤
        |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Φ (v, w)| +
        2 * r / 3 := by
      have := abs_sub_abs_le_abs_sub
        (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w))
        (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Φ (v, w))
      linarith
    rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal htri
  calc (∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
            Ψ (v, w)| ∂txMeasure)
      ≤ (∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, ∫ w : Vec3,
            (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) *
              Φ (v, w)| ∂txMeasure) + ENNReal.ofReal (2 * r / 3) := by
          refine le_trans (lintegral_mono_ae hpoint) ?_
          rw [lintegral_add_right _ measurable_const, lintegral_const, txMeasure_univ, mul_one]
    _ ≤ ENNReal.ofReal (r / 3) + ENNReal.ofReal (2 * r / 3) := add_le_add (hN n hn) le_rfl
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Fast velocity-only measurability of `Qplus g h` (avoids `whnf` unfolding of `measurable_Qplus_planar`). -/
private lemma measurable_Qplus_vel {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable (Qplus g h) := by
  have hm_post : Measurable (fun p : (Vec3 × Vec3) × Sphere2 =>
      ‖p.1.1 - p.1.2‖ * (g (vPost p.1.1 p.1.2 p.2.1) * h (wPost p.1.1 p.1.2 p.2.1))) := by
    have h1 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => ‖p.1.1 - p.1.2‖) := by fun_prop
    have h2 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => vPost p.1.1 p.1.2 p.2.1) := by
      unfold vPost; fun_prop
    have h3 : Measurable (fun p : (Vec3 × Vec3) × Sphere2 => wPost p.1.1 p.1.2 p.2.1) := by
      unfold wPost; fun_prop
    exact h1.mul ((hg.comp h2).mul (hh.comp h3))
  exact (hm_post.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

/-- **Helper C4 (`Qplus_test_conv`):**
Testing `Q⁺(f_n, f_n) - Q⁺(G, G)` against any continuous compactly supported `φ : ℝ³ → ℝ` yields
convergence to `0` in `L¹((0, 1) × 𝕋)` via `collision_exchange_integral` + `vel_double_avg_conv`. -/
lemma Qplus_test_conv
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus1 × Vec3 → ℝ) (G : ℝ → Torus1 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN1D p (fn n t) ≤ ENNReal.ofReal W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (havg : ∀ (φ : Vec3 → ℝ) (C : ℝ), Continuous φ → 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (nhds 0))
    {φ : Vec3 → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n => ∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |∫ v : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v| ∂txMeasure)
      atTop (nhds 0) := by
  obtain ⟨M, hM_bd⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hφ_le : ∀ v, |φ v| ≤ M' := fun v => by
    by_cases hv : v ∈ tsupport φ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM_bd v hv) (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]; exact hM'_nn
  let Ψ : Vec3 × Vec3 → ℝ := fun vw =>
    ‖vw.1 - vw.2‖ * ∫ σ : Sphere2, φ (vPost vw.1 vw.2 σ.1) ∂sphereProb
  have hΨ_cont : Continuous Ψ := by
    have h1 : Continuous (fun vw : Vec3 × Vec3 => ‖vw.1 - vw.2‖) := by fun_prop
    have h2 : Continuous (fun vw : Vec3 × Vec3 => ∫ σ : Sphere2, φ (vPost vw.1 vw.2 σ.1) ∂sphereProb) := by
      refine continuous_of_dominated (bound := fun _ : Sphere2 => M') ?_ ?_ (integrable_const M') ?_
      · intro vw
        exact (hφ_cont.comp (by unfold vPost; fun_prop : Continuous fun σ : Sphere2 => vPost vw.1 vw.2 σ.1)).aestronglyMeasurable
      · intro vw
        filter_upwards with σ
        rw [Real.norm_eq_abs]; exact hφ_le _
      · filter_upwards with σ
        exact hφ_cont.comp (by unfold vPost; fun_prop : Continuous fun vw : Vec3 × Vec3 => vPost vw.1 vw.2 σ.1)
    exact h1.mul h2
  have hΨ_bd : ∀ v w : Vec3, |Ψ (v, w)| ≤ (2 * M') * ang v * ang w := by
    intro v w
    dsimp only [Ψ]
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hsph : |∫ σ : Sphere2, φ (vPost v w σ.1) ∂sphereProb| ≤ M' := by
      calc |∫ σ : Sphere2, φ (vPost v w σ.1) ∂sphereProb|
          ≤ ∫ σ : Sphere2, |φ (vPost v w σ.1)| ∂sphereProb := abs_integral_le_integral_abs
        _ ≤ ∫ _σ : Sphere2, M' ∂sphereProb :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const M') (Eventually.of_forall fun σ => hφ_le _)
        _ = M' := by rw [integral_const, smul_eq_mul, Measure.real, measure_univ]; norm_num
    calc ‖v - w‖ * |∫ σ : Sphere2, φ (vPost v w σ.1) ∂sphereProb|
        ≤ (2 * ang v * ang w) * M' :=
          mul_le_mul (norm_sub_le_two_ang_mul v w) hsph (abs_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (ang_pos v).le) (ang_pos w).le)
      _ = (2 * M') * ang v * ang w := by ring
  have hlim_Ψ := vel_double_avg_conv hp hW fn G hfn_meas hG_meas hfn_nn hfn_bd hG_bd havg
    hΨ_cont (by positivity) hΨ_bd
  -- Helper: for any `h ≥ 0` with `weightedSupENNVel p h ≤ ofReal W`, `∫ Qplus h h * φ = ∫∫ h v * h w * Ψ (v, w)`
  have hQ_eq_double : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      (∫ v : Vec3, Qplus h h v * φ v) = ∫ v : Vec3, ∫ w : Vec3, h v * h w * Ψ (v, w) := by
    intro h hh_m hh_nn hh_bd
    have h1_le_ang2 : ∀ v : Vec3, |(1 : ℝ)| ≤ 1 * ang v ^ 2 := fun v => by
      have ha := one_le_ang v
      rw [abs_one, one_mul]; nlinarith
    have hφ_le_ang2 : ∀ v : Vec3, |φ v| ≤ M' * ang v ^ 2 := fun v => by
      have ha2 : 1 ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
      calc |φ v| ≤ M' := hφ_le v
        _ ≤ M' * ang v ^ 2 := by nlinarith [hM'_nn, ha2]
    have hquad_fin : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
        ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2)) ∂collMeasure) < ⊤ := by
      have hIp : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
        lintegral_ang_rpow_neg_lt_top (by linarith)
      obtain ⟨hloss, _⟩ := collision_quad_lintegral_le hp hW hW zero_le_one
        hh_m hh_m measurable_const hh_nn hh_nn hh_bd hh_bd h1_le_ang2
      have hle' : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
            ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2)) ∂collMeasure) ≤
          ENNReal.ofReal (2 * 1 * W * W) *
            (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) *
            (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
        simpa only [abs_one, mul_one] using hloss
      exact lt_of_le_of_lt hle'
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp) hIp)
    have hint_pre : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1))) collMeasure := by
      have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1))) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
          unfold vPost; fun_prop
        exact h1.mul (((hh_m.comp measurable_fst.fst).mul (hh_m.comp measurable_fst.snd)).mul
          (hφ_cont.measurable.comp h2))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hle : (∫⁻ q : (Vec3 × Vec3) × Sphere2,
            ‖‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1))‖ₑ ∂collMeasure) ≤
          ENNReal.ofReal M' * ∫⁻ q : (Vec3 × Vec3) × Sphere2,
            ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2)) ∂collMeasure := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun q => ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs,
          ← ENNReal.ofReal_mul hM'_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul,
          abs_of_nonneg (mul_nonneg (hh_nn _) (hh_nn _))]
        have := mul_le_mul_of_nonneg_left (hφ_le (vPost q.1.1 q.1.2 q.2.1))
          (mul_nonneg (norm_nonneg (q.1.1 - q.1.2)) (mul_nonneg (hh_nn q.1.1) (hh_nn q.1.2)))
        linarith
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hquad_fin)
    have hint_post : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1) * φ q.1.1)) collMeasure := by
      have hm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1) * φ q.1.1)) := by
        have h1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
        have h2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
          unfold vPost; fun_prop
        have h3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by
          unfold wPost; fun_prop
        exact h1.mul (((hh_m.comp h2).mul (hh_m.comp h3)).mul (hφ_cont.measurable.comp measurable_fst.fst))
      obtain ⟨hdom, _, _, _⟩ := integrable_mul_Qplus_and_loss hp hW hW hM'_nn
        hh_m hh_m hφ_cont.measurable hh_nn hh_nn hh_bd hh_bd hφ_le_ang2
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_mul,
        abs_of_nonneg (mul_nonneg (hh_nn _) (hh_nn _))]
      linarith
    have hexch := collision_exchange_integral
      (H := fun v _ v' w' => h v' * h w' * φ v)
      (((hh_m.comp measurable_snd.fst).mul (hh_m.comp measurable_snd.snd)).mul
        (hφ_cont.measurable.comp measurable_fst.fst))
      hint_post
    have hL : (∫ v : Vec3, Qplus h h v * φ v) =
        ∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1) * φ q.1.1) ∂collMeasure := by
      rw [integral_prod _ hint_post, integral_prod _ hint_post.integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      unfold Qplus
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      calc (∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) ∂sphereProb) * φ v
          = ∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1)) * φ v ∂sphereProb :=
            (integral_mul_const (φ v) _).symm
        _ = ∫ σ : Sphere2, ‖v - w‖ * (h (vPost v w σ.1) * h (wPost v w σ.1) * φ v) ∂sphereProb :=
            integral_congr_ae (Eventually.of_forall fun σ => by ring)
    have hR : (∫ q : (Vec3 × Vec3) × Sphere2,
          ‖q.1.1 - q.1.2‖ * (h q.1.1 * h q.1.2 * φ (vPost q.1.1 q.1.2 q.2.1)) ∂collMeasure) =
        ∫ v : Vec3, ∫ w : Vec3, h v * h w * Ψ (v, w) := by
      rw [integral_prod _ hint_pre, integral_prod _ hint_pre.integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only [Ψ]
      have hrew : (fun σ : Sphere2 => ‖v - w‖ * (h v * h w * φ (vPost v w σ.1))) =
          (fun σ => (h v * h w * ‖v - w‖) * φ (vPost v w σ.1)) := by ext σ; ring
      rw [hrew, integral_const_mul]; ring
    rw [hL, hexch, hR]
  -- Match the `tx`-integrands a.e. using `hQ_eq_double`
  have hfn_ae_ws : ∀ n, ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      weightedSupENNVel p (fun u => fn n tx.1 (tx.2, u)) ≤ ENNReal.ofReal W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus1 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
        (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus1) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with tx htx
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [htx] with v hv
    rw [abs_of_nonneg (hfn_nn n tx.1 (tx.2, v))]
    exact ENNReal.ofReal_le_ofReal hv
  refine hlim_Ψ.congr fun n => ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hfn_ae_ws n] with tx htx
  have hfn_m : Measurable (fun u : Vec3 => fn n tx.1 (tx.2, u)) :=
    (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hG_m : Measurable (fun u : Vec3 => G tx.1 (tx.2, u)) :=
    hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hG_ws : weightedSupENNVel p (fun u => G tx.1 (tx.2, u)) ≤ ENNReal.ofReal W :=
    essSup_le_of_ae_le _ (Eventually.of_forall fun v => by
      dsimp only; rw [abs_of_nonneg (hG_bd tx.1 (tx.2, v)).1]
      exact ENNReal.ofReal_le_ofReal (hG_bd tx.1 (tx.2, v)).2)
  have hQ_fn := hQ_eq_double _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx
  have hQ_G := hQ_eq_double _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws
  have hφ_le_ang2 : ∀ v : Vec3, |φ v| ≤ M' * ang v ^ 2 := fun v => by
    have ha2 : 1 ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
    calc |φ v| ≤ M' := hφ_le v
      _ ≤ M' * ang v ^ 2 := by nlinarith [hM'_nn, ha2]
  have hIp_lt : (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
    lintegral_ang_rpow_neg_lt_top (by linarith)
  have hint_Qfn : Integrable (fun v : Vec3 => Qplus (fun u => fn n tx.1 (tx.2, u))
      (fun u => fn n tx.1 (tx.2, u)) v * φ v) volume := by
    obtain ⟨_, _, hlint_gain, _⟩ := integrable_mul_Qplus_and_loss hp hW hW hM'_nn
      hfn_m hfn_m hφ_cont.measurable (fun u => hfn_nn n tx.1 (tx.2, u))
      (fun u => hfn_nn n tx.1 (tx.2, u)) htx htx hφ_le_ang2
    have hQm : Measurable (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u))) :=
      measurable_Qplus_vel hfn_m hfn_m
    refine ⟨(hQm.mul hφ_cont.measurable).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hle : (∫⁻ v : Vec3, ‖Qplus (fun u => fn n tx.1 (tx.2, u))
          (fun u => fn n tx.1 (tx.2, u)) v * φ v‖ₑ) ≤
        ∫⁻ v : Vec3, ENNReal.ofReal (|φ v| * Qplus (fun u => fn n tx.1 (tx.2, u))
          (fun u => fn n tx.1 (tx.2, u)) v) := by
      refine lintegral_mono fun v => ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_mul]
      have hQnn : 0 ≤ Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v := by
        unfold Qplus; exact integral_nonneg fun _ => integral_nonneg fun _ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hfn_nn _ _ _) (hfn_nn _ _ _))
      rw [abs_of_nonneg hQnn, mul_comm]
    exact lt_of_le_of_lt (le_trans hle hlint_gain)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp_lt) hIp_lt)
  have hint_QG : Integrable (fun v : Vec3 => Qplus (fun u => G tx.1 (tx.2, u))
      (fun u => G tx.1 (tx.2, u)) v * φ v) volume := by
    obtain ⟨_, _, hlint_gain, _⟩ := integrable_mul_Qplus_and_loss hp hW hW hM'_nn
      hG_m hG_m hφ_cont.measurable (fun u => (hG_bd tx.1 (tx.2, u)).1)
      (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws hG_ws hφ_le_ang2
    have hQm : Measurable (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u))) :=
      measurable_Qplus_vel hG_m hG_m
    refine ⟨(hQm.mul hφ_cont.measurable).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hle : (∫⁻ v : Vec3, ‖Qplus (fun u => G tx.1 (tx.2, u))
          (fun u => G tx.1 (tx.2, u)) v * φ v‖ₑ) ≤
        ∫⁻ v : Vec3, ENNReal.ofReal (|φ v| * Qplus (fun u => G tx.1 (tx.2, u))
          (fun u => G tx.1 (tx.2, u)) v) := by
      refine lintegral_mono fun v => ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs, abs_mul]
      have hQnn : 0 ≤ Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v := by
        unfold Qplus; exact integral_nonneg fun _ => integral_nonneg fun _ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (hG_bd _ _).1 (hG_bd _ _).1)
      rw [abs_of_nonneg hQnn, mul_comm]
    exact lt_of_le_of_lt (le_trans hle hlint_gain)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIp_lt) hIp_lt)
  have hint_prod_fn : Integrable (fun vw : Vec3 × Vec3 =>
      fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) * Ψ vw) (volume.prod volume) := by
    have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
      have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by ext v; congr 1; ring
      rw [h1]; exact integrable_ang_rpow_neg (by linarith)
    refine ((hint_ang.const_mul (2 * M' * W ^ 2)).mul_prod hint_ang).mono' ?_ ?_
    · exact (((hfn_m.comp measurable_fst).mul (hfn_m.comp measurable_snd)).mul
        hΨ_cont.measurable).aestronglyMeasurable
    · have hfn_ae_v : ∀ᵐ v : Vec3 ∂volume, ang v ^ p * fn n tx.1 (tx.2, v) ≤ W := by
        filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
          (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |fn n tx.1 (tx.2, u)|))] with v hv
        have h2 := le_trans hv htx
        rw [abs_of_nonneg (hfn_nn n tx.1 (tx.2, v))] at h2
        exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
      have hprod_ae : ∀ᵐ vw : Vec3 × Vec3 ∂volume.prod volume,
          ang vw.1 ^ p * fn n tx.1 (tx.2, vw.1) ≤ W ∧ ang vw.2 ^ p * fn n tx.1 (tx.2, vw.2) ≤ W :=
        (Measure.quasiMeasurePreserving_fst.ae hfn_ae_v).and (Measure.quasiMeasurePreserving_snd.ae hfn_ae_v)
      filter_upwards [hprod_ae] with vw ⟨h1, h2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hfn_nn n tx.1 (tx.2, vw.1)) (hfn_nn n tx.1 (tx.2, vw.2)))]
      have hfn_v : fn n tx.1 (tx.2, vw.1) ≤ W * ang vw.1 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.1).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.1) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, vw.1)) (ang vw.1 ^ p)]
      have hfn_w : fn n tx.1 (tx.2, vw.2) ≤ W * ang vw.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.2).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.2) p)]
        linarith [mul_comm (fn n tx.1 (tx.2, vw.2)) (ang vw.2 ^ p)]
      have hpow : ∀ v : Vec3, ang v ^ (-p) * ang v = ang v ^ (1 - p) := fun v => by
        rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (ang_pos v)]; congr 1; ring
      have hnn1 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.1).le (-p))
      have hnn2 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.2).le (-p))
      calc fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) * |Ψ vw|
          ≤ (W * ang vw.1 ^ (-p)) * (W * ang vw.2 ^ (-p)) * ((2 * M') * ang vw.1 * ang vw.2) :=
            mul_le_mul (mul_le_mul hfn_v hfn_w (hfn_nn n tx.1 (tx.2, vw.2)) hnn1)
              (hΨ_bd vw.1 vw.2) (abs_nonneg _) (mul_nonneg hnn1 hnn2)
        _ = (2 * M' * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
        _ = (2 * M' * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow, hpow]
  have hint_prod_G : Integrable (fun vw : Vec3 × Vec3 =>
      G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2) * Ψ vw) (volume.prod volume) := by
    have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
      have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by ext v; congr 1; ring
      rw [h1]; exact integrable_ang_rpow_neg (by linarith)
    refine ((hint_ang.const_mul (2 * M' * W ^ 2)).mul_prod hint_ang).mono' ?_ ?_
    · exact (((hG_m.comp measurable_fst).mul (hG_m.comp measurable_snd)).mul
        hΨ_cont.measurable).aestronglyMeasurable
    · filter_upwards with vw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hG_bd tx.1 (tx.2, vw.1)).1 (hG_bd tx.1 (tx.2, vw.2)).1)]
      have hG_v : G tx.1 (tx.2, vw.1) ≤ W * ang vw.1 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.1).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.1) p)]
        linarith [mul_comm (G tx.1 (tx.2, vw.1)) (ang vw.1 ^ p), (hG_bd tx.1 (tx.2, vw.1)).2]
      have hG_w : G tx.1 (tx.2, vw.2) ≤ W * ang vw.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos vw.2).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos vw.2) p)]
        linarith [mul_comm (G tx.1 (tx.2, vw.2)) (ang vw.2 ^ p), (hG_bd tx.1 (tx.2, vw.2)).2]
      have hpow : ∀ v : Vec3, ang v ^ (-p) * ang v = ang v ^ (1 - p) := fun v => by
        rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (ang_pos v)]; congr 1; ring
      have hnn1 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.1).le (-p))
      have hnn2 := mul_nonneg hW (Real.rpow_nonneg (ang_pos vw.2).le (-p))
      calc G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2) * |Ψ vw|
          ≤ (W * ang vw.1 ^ (-p)) * (W * ang vw.2 ^ (-p)) * ((2 * M') * ang vw.1 * ang vw.2) :=
            mul_le_mul (mul_le_mul hG_v hG_w (hG_bd tx.1 (tx.2, vw.2)).1 hnn1)
              (hΨ_bd vw.1 vw.2) (abs_nonneg _) (mul_nonneg hnn1 hnn2)
        _ = (2 * M' * W ^ 2 * (ang vw.1 ^ (-p) * ang vw.1)) * (ang vw.2 ^ (-p) * ang vw.2) := by ring
        _ = (2 * M' * W ^ 2 * ang vw.1 ^ (1 - p)) * ang vw.2 ^ (1 - p) := by rw [hpow, hpow]
  have heq : (∫ v : Vec3, ∫ w : Vec3,
        (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)) =
      (∫ v : Vec3,
        (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
         Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v) := by
    have hL : (∫ v : Vec3, ∫ w : Vec3,
          (fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) - G tx.1 (tx.2, v) * G tx.1 (tx.2, w)) * Ψ (v, w)) =
        (∫ v : Vec3, ∫ w : Vec3, fn n tx.1 (tx.2, v) * fn n tx.1 (tx.2, w) * Ψ (v, w)) -
        (∫ v : Vec3, ∫ w : Vec3, G tx.1 (tx.2, v) * G tx.1 (tx.2, w) * Ψ (v, w)) := by
      have hsub_eq : (fun vw : Vec3 × Vec3 =>
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw) =
          (fun vw => fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) * Ψ vw -
            G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2) * Ψ vw) := by ext vw; ring
      have hint_diff : Integrable (fun vw : Vec3 × Vec3 =>
            (fn n tx.1 (tx.2, vw.1) * fn n tx.1 (tx.2, vw.2) -
              G tx.1 (tx.2, vw.1) * G tx.1 (tx.2, vw.2)) * Ψ vw) (volume.prod volume) := by
        rw [hsub_eq]; exact hint_prod_fn.sub hint_prod_G
      rw [← integral_prod _ hint_diff, ← integral_prod _ hint_prod_fn, ← integral_prod _ hint_prod_G,
        hsub_eq, integral_sub hint_prod_fn hint_prod_G]
    have hR : (∫ v : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v) =
        (∫ v : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v * φ v) -
        (∫ v : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v * φ v) := by
      rw [← integral_sub hint_Qfn hint_QG]; congr 1; ext v; ring
    rw [hL, hR, hQ_fn, hQ_G]
  rw [heq]

/-- **Helper D1 (`Qplus_tail_bound_of_Z4`):**
Pointwise decay `0 ≤ Qplus h h v ≤ C_Q ⟨v⟩^{1 - p}` from `ZhuGainLossZ4` whenever `h ≥ 0` has
`weightedSupENNVel p h ≤ ofReal W`. -/
lemma Qplus_tail_bound_of_Z4
    (hZ4 : ZhuGainLossZ4) {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) :
    ∃ CQ : ℝ, 0 ≤ CQ ∧
      ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
        weightedSupENNVel p h ≤ ENNReal.ofReal W →
        ∀ v : Vec3, 0 ≤ Qplus h h v ∧ Qplus h h v ≤ CQ * ang v ^ (1 - p) := by
  obtain ⟨η, Cp, hη0, hη1, hCp, hZ4_est⟩ := hZ4 p hp
  have hint_ang : Integrable (fun w : Vec3 => ang w ^ (1 - p)) volume := by
    have h1 : (fun w : Vec3 => ang w ^ (1 - p)) = (fun w : Vec3 => ang w ^ (-(p - 1))) := by
      ext w; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  let I1 : ℝ := ∫ w : Vec3, ang w ^ (1 - p)
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let CQ : ℝ := 2 * W ^ 2 * (1 + Cp) * I1
  refine ⟨CQ, by positivity, fun h hh_m hh_nn hh_bd v => ?_⟩
  have hQ_nn : 0 ≤ Qplus h h v := by
    unfold Qplus
    exact integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hh_nn _) (hh_nn _))
  refine ⟨hQ_nn, ?_⟩
  have hws_lt : weightedSupENNVel p h < ⊤ := lt_of_le_of_lt hh_bd ENNReal.ofReal_lt_top
  have hnorm_le : weightedNormVel p h ≤ W := by
    unfold weightedNormVel
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh_bd
    rwa [ENNReal.toReal_ofReal hW] at this
  have hnorm_nn : 0 ≤ weightedNormVel p h := ENNReal.toReal_nonneg
  have hZ4_v := hZ4_est h hh_m hh_nn hws_lt v
  have hh_ae : ∀ᵐ w : Vec3 ∂volume, h w ≤ W * ang w ^ (-p) := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |h u|))] with w hw
    have h2 := le_trans hw hh_bd
    rw [abs_of_nonneg (hh_nn w)] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos w) p)]
    linarith [mul_comm (h w) (ang w ^ p)]
  have hpow : ∀ w : Vec3, ang w ^ (-p) * ang w = ang w ^ (1 - p) := fun w => by
    rw [show ang w ^ (-p) * ang w = ang w ^ (-p) * ang w ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add (ang_pos w)]; congr 1; ring
  have hnu_bd : nu h v ≤ 2 * W * I1 * ang v := by
    unfold nu
    calc ∫ w : Vec3, ‖v - w‖ * h w
        ≤ ∫ w : Vec3, (2 * W * ang v) * ang w ^ (1 - p) := by
          refine integral_mono_ae ?_ (hint_ang.const_mul (2 * W * ang v)) ?_
          · refine (hint_ang.const_mul (2 * W * ang v)).mono'
              (((continuous_const.sub continuous_id).norm.measurable).mul hh_m).aestronglyMeasurable ?_
            filter_upwards [hh_ae] with w hw
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hh_nn w))]
            calc ‖v - w‖ * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
                  mul_le_mul (norm_sub_le_two_ang_mul v w) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
              _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
              _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
          · filter_upwards [hh_ae] with w hw
            calc ‖v - w‖ * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
                  mul_le_mul (norm_sub_le_two_ang_mul v w) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
              _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
              _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
      _ = 2 * W * I1 * ang v := by rw [integral_const_mul]; dsimp only [I1]; ring
  have hsec_bd : (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w) ≤ 2 * W * I1 * ang v := by
    have hint_full : Integrable (fun w : Vec3 => |w 0 - v 0| * h w) volume := by
      refine (hint_ang.const_mul (2 * W * ang v)).mono' ?_ ?_
      · exact ((continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub continuous_const)).measurable.mul hh_m).aestronglyMeasurable
      · filter_upwards [hh_ae] with w hw
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hh_nn w))]
        have h0 : |w 0 - v 0| ≤ ‖v - w‖ := by
          rw [abs_sub_comm]
          have hcomp : |v 0 - w 0| = ‖(v - w) 0‖ := by simp [Real.norm_eq_abs]
          rw [hcomp]; exact PiLp.norm_apply_le (v - w) 0
        calc |w 0 - v 0| * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
              mul_le_mul (le_trans h0 (norm_sub_le_two_ang_mul v w)) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
          _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
          _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
    calc ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w
        ≤ ∫ w : Vec3, |w 0 - v 0| * h w :=
          setIntegral_le_integral hint_full (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hh_nn w))
      _ ≤ ∫ w : Vec3, (2 * W * ang v) * ang w ^ (1 - p) := by
          refine integral_mono_ae hint_full (hint_ang.const_mul (2 * W * ang v)) ?_
          filter_upwards [hh_ae] with w hw
          have h0 : |w 0 - v 0| ≤ ‖v - w‖ := by
            rw [abs_sub_comm]
            have hcomp : |v 0 - w 0| = ‖(v - w) 0‖ := by simp [Real.norm_eq_abs]
            rw [hcomp]; exact PiLp.norm_apply_le (v - w) 0
          calc |w 0 - v 0| * h w ≤ (2 * ang v * ang w) * (W * ang w ^ (-p)) :=
                mul_le_mul (le_trans h0 (norm_sub_le_two_ang_mul v w)) hw (hh_nn w) (by positivity [ang_pos v, ang_pos w])
            _ = (2 * W * ang v) * (ang w ^ (-p) * ang w) := by ring
            _ = (2 * W * ang v) * ang w ^ (1 - p) := by rw [hpow]
      _ = 2 * W * I1 * ang v := by rw [integral_const_mul]; dsimp only [I1]; ring
  have h1 : ang v ^ p * Qplus h h v ≤ CQ * ang v := by
    have hnu_nn : 0 ≤ nu h v := by unfold nu; exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hh_nn w)
    have hsec_nn : 0 ≤ ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w :=
      integral_nonneg fun w => mul_nonneg (abs_nonneg _) (hh_nn w)
    have hbr : (1 - η) * nu h v + Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w ≤
        (1 + Cp) * (2 * W * I1 * ang v) := by
      have h1m : 1 - η ≤ 1 := by linarith
      have h1mp : 0 ≤ 1 - η := by linarith
      nlinarith
    calc ang v ^ p * Qplus h h v
        ≤ weightedNormVel p h * ((1 - η) * nu h v +
            Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * h w) := hZ4_v
      _ ≤ W * ((1 + Cp) * (2 * W * I1 * ang v)) :=
          mul_le_mul hnorm_le hbr (add_nonneg (mul_nonneg (by linarith) hnu_nn) (mul_nonneg hCp.le hsec_nn)) hW
      _ = CQ * ang v := by dsimp only [CQ]; ring
  have hang_pos : 0 < ang v := ang_pos v
  have hpow_div : ang v * ang v ^ (-p) = ang v ^ (1 - p) := by
    rw [show ang v * ang v ^ (-p) = ang v ^ (1 : ℝ) * ang v ^ (-p) by rw [Real.rpow_one],
      ← Real.rpow_add hang_pos, ← sub_eq_add_neg]
  have h2 : Qplus h h v ≤ CQ * ang v * ang v ^ (-p) := by
    rw [Real.rpow_neg hang_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hang_pos p)]
    linarith [mul_comm (Qplus h h v) (ang v ^ p)]
  calc Qplus h h v ≤ CQ * ang v * ang v ^ (-p) := h2
    _ = CQ * (ang v * ang v ^ (-p)) := by ring
    _ = CQ * ang v ^ (1 - p) := by rw [hpow_div]

/-- Standalone mollification error bound for `Q⁺(h, h)` on `B(0, R)` via `BDGainCompactness`
and `|a| ≤ δ/2 + a² / (2δ)` (extracted from `Qplus_L1_conv_of_BD` for fast elaboration). -/
private lemma Qplus_mollify_err_le
    {p W CQ CBD KW R δ : ℝ} (hp : 6 < p) (hCQ_nn : 0 ≤ CQ) (hCBD_pos : 0 < CBD)
    (hKW_nn : 0 ≤ KW) (_hR : 0 < R) (hδ : 0 < δ)
    (hBD_est : ∀ (g : Vec3 → ℝ), Measurable g → (∀ v, 0 ≤ g v) →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) < ⊤ →
      ∀ u : Vec3,
        (∫⁻ v : Vec3, ENNReal.ofReal ((Qplus g g (v + u) - Qplus g g v) ^ 2)) ≤
          ENNReal.ofReal (CBD * ‖u‖ ^ 2) *
            (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * g v ^ 2)) ^ 2)
    (hCQ_bd : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      ∀ v : Vec3, 0 ≤ Qplus h h v ∧ Qplus h h v ≤ CQ * ang v ^ (1 - p))
    (hL2_bd : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ≤ ENNReal.ofReal KW)
    (h : Vec3 → ℝ) (hh_m : Measurable h) (hh_nn : ∀ v, 0 ≤ h v)
    (hh_bd : weightedSupENNVel p h ≤ ENNReal.ofReal W) :
    let b : ContDiffBump (0 : Vec3) := ⟨δ / 2, δ, half_pos hδ, by linarith⟩
    let ρ : Vec3 → ℝ := b.normed volume
    (∫⁻ v in Metric.closedBall (0 : Vec3) R,
      ENNReal.ofReal |(∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v|) ≤
      ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
  intro b ρ
  have hρ_meas : Measurable ρ := b.continuous_normed.measurable
  have hρ_nn : ∀ u : Vec3, 0 ≤ ρ u := fun u =>
    div_nonneg b.nonneg (integral_nonneg fun _ => b.nonneg)
  have hρ_int1 : ∫ u : Vec3, ρ u = 1 := b.integral_normed
  have hρ_supp : ∀ u : Vec3, δ ≤ ‖u‖ → ρ u = 0 := fun u hu => by
    by_contra hne
    have hmem : u ∈ Function.support ρ := hne
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    linarith
  have hQ_meas : Measurable (Qplus h h) := measurable_Qplus_vel hh_m hh_m
  have hQ_le_CQ : ∀ v : Vec3, 0 ≤ Qplus h h v ∧ Qplus h h v ≤ CQ := fun v => by
    have ⟨h1, h2⟩ := hCQ_bd h hh_m hh_nn hh_bd v
    have hle1 : ang v ^ (1 - p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
    exact ⟨h1, le_trans h2 (by nlinarith)⟩
  have hρ_int : Integrable ρ volume :=
    b.continuous_normed.integrable_of_hasCompactSupport
      (by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) δ) ?_
        rw [b.support_normed_eq]; exact Metric.ball_subset_closedBall)
  have hshift_eq : ∀ v : Vec3,
      (∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v =
      ∫ u : Vec3, ρ u * (Qplus h h (v - u) - Qplus h h v) := by
    intro v
    have h1 : (∫ w : Vec3, Qplus h h w * ρ (v - w)) = ∫ u : Vec3, ρ u * Qplus h h (v - u) := by
      have hchg := integral_sub_left_eq_self (fun u : Vec3 => Qplus h h (v - u) * ρ u) volume v
      have hcomm : (∫ u : Vec3, Qplus h h (v - u) * ρ u) = ∫ u : Vec3, ρ u * Qplus h h (v - u) :=
        integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
      have hcancel : (∫ w : Vec3, Qplus h h (v - (v - w)) * ρ (v - w)) =
          ∫ w : Vec3, Qplus h h w * ρ (v - w) :=
        integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [sub_sub_cancel])
      exact hcancel.symm.trans (hchg.trans hcomm)
    have hint1 : Integrable (fun u : Vec3 => ρ u * Qplus h h (v - u)) volume :=
      (hρ_int.const_mul CQ).mono'
        (hρ_meas.mul (hQ_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn u) (hQ_le_CQ _).1)]
          nlinarith [hρ_nn u, (hQ_le_CQ (v - u)).2])
    have hint2 : Integrable (fun u : Vec3 => ρ u * Qplus h h v) volume := hρ_int.mul_const _
    rw [h1]
    have h2 : Qplus h h v = ∫ u : Vec3, ρ u * Qplus h h v := by
      rw [integral_mul_const, hρ_int1, one_mul]
    conv_lhs => rw [h2]
    rw [← integral_sub hint1 hint2]
    congr 1; ext u; ring
  have hstep1 : ∀ v : Vec3,
      ENNReal.ofReal |(∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v| ≤
      ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|) := by
    intro v
    rw [hshift_eq v]
    have hint_abs : Integrable (fun u : Vec3 => ρ u * |Qplus h h (v - u) - Qplus h h v|) volume :=
      (hρ_int.const_mul (2 * CQ)).mono'
        (hρ_meas.mul (continuous_abs.measurable.comp
          ((hQ_meas.comp (measurable_const.sub measurable_id)).sub measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn u) (abs_nonneg _))]
          have hdiff : |Qplus h h (v - u) - Qplus h h v| ≤ 2 * CQ := by
            rw [abs_le]
            exact ⟨by linarith [(hQ_le_CQ (v - u)).1, (hQ_le_CQ v).2],
                   by linarith [(hQ_le_CQ (v - u)).2, (hQ_le_CQ v).1]⟩
          nlinarith [hρ_nn u])
    calc ENNReal.ofReal |∫ u : Vec3, ρ u * (Qplus h h (v - u) - Qplus h h v)|
        ≤ ENNReal.ofReal (∫ u : Vec3, |ρ u * (Qplus h h (v - u) - Qplus h h v)|) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ENNReal.ofReal (∫ u : Vec3, ρ u * |Qplus h h (v - u) - Qplus h h v|) := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hρ_nn u)]
      _ = ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|) :=
          ofReal_integral_eq_lintegral_ofReal hint_abs
            (Eventually.of_forall fun u => mul_nonneg (hρ_nn u) (abs_nonneg _))
  have htonelli : (∫⁻ v in Metric.closedBall (0 : Vec3) R,
        ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|)) =
      ∫⁻ u : Vec3, ENNReal.ofReal (ρ u) *
        ∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v| := by
    have hm2 : Measurable (fun vu : Vec3 × Vec3 =>
        ENNReal.ofReal (ρ vu.2 * |Qplus h h (vu.1 - vu.2) - Qplus h h vu.1|)) :=
      ENNReal.measurable_ofReal.comp ((hρ_meas.comp measurable_snd).mul
        (continuous_abs.measurable.comp ((hQ_meas.comp (measurable_fst.sub measurable_snd)).sub
          (hQ_meas.comp measurable_fst))))
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v => ENNReal.ofReal_mul (hρ_nn u)
  have hslice_u : ∀ u : Vec3,
      ENNReal.ofReal (ρ u) *
        (∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v|) ≤
      ENNReal.ofReal (ρ u) *
        ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
    intro u
    by_cases hu : ‖u‖ < δ
    · refine mul_le_mul_right ?_ _
      have hpt : ∀ v : Vec3,
          ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v| ≤
          ENNReal.ofReal (δ / 2) +
            ENNReal.ofReal (1 / (2 * δ)) * ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2) := by
        intro v
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show v + (-u) = v - u by abel]
        have hsq : 0 ≤ (δ - |Qplus h h (v - u) - Qplus h h v|) ^ 2 := sq_nonneg _
        have h2 : |Qplus h h (v - u) - Qplus h h v| ^ 2 = (Qplus h h (v - u) - Qplus h h v) ^ 2 :=
          sq_abs _
        have h3 : 2 * δ * |Qplus h h (v - u) - Qplus h h v| ≤
            δ ^ 2 + (Qplus h h (v - u) - Qplus h h v) ^ 2 := by nlinarith
        have h4 : |Qplus h h (v - u) - Qplus h h v| ≤
            (δ ^ 2 + (Qplus h h (v - u) - Qplus h h v) ^ 2) / (2 * δ) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        have h5 : (δ ^ 2 + (Qplus h h (v - u) - Qplus h h v) ^ 2) / (2 * δ) =
            δ / 2 + 1 / (2 * δ) * (Qplus h h (v - u) - Qplus h h v) ^ 2 := by field_simp
        linarith
      have hBD_u := hBD_est h hh_m hh_nn
        (lt_of_le_of_lt (hL2_bd h hh_m hh_nn hh_bd) ENNReal.ofReal_lt_top) (-u)
      have hBD_le : (∫⁻ v : Vec3, ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2)) ≤
          ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
        refine le_trans hBD_u ?_
        have h1 : ENNReal.ofReal (CBD * ‖-u‖ ^ 2) ≤ ENNReal.ofReal (CBD * δ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) 2) hCBD_pos.le
        have h2 : (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ^ 2 ≤
            ENNReal.ofReal KW ^ 2 := by gcongr; exact hL2_bd h hh_m hh_nn hh_bd
        calc ENNReal.ofReal (CBD * ‖-u‖ ^ 2) * (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ^ 2
            ≤ ENNReal.ofReal (CBD * δ ^ 2) * ENNReal.ofReal KW ^ 2 := mul_le_mul' h1 h2
          _ = ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
              rw [sq (ENNReal.ofReal KW), ← ENNReal.ofReal_mul hKW_nn,
                ← ENNReal.ofReal_mul (by positivity), ← sq KW]
      calc (∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v|)
          ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) R,
              (ENNReal.ofReal (δ / 2) +
                ENNReal.ofReal (1 / (2 * δ)) *
                  ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2)) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (δ / 2) * volume (Metric.closedBall (0 : Vec3) R) +
            ENNReal.ofReal (1 / (2 * δ)) *
              ∫⁻ v in Metric.closedBall (0 : Vec3) R,
                ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2) := by
            rw [lintegral_add_left measurable_const, lintegral_const,
              Measure.restrict_apply_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (δ / 2) * ENNReal.ofReal (volume (Metric.closedBall (0 : Vec3) R)).toReal +
            ENNReal.ofReal (1 / (2 * δ)) * ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
            refine add_le_add ?_ ?_
            · rw [ENNReal.ofReal_toReal (measure_closedBall_lt_top.ne)]
            · have hBD_univ : (∫⁻ v in (Set.univ : Set Vec3),
                  ENNReal.ofReal ((Qplus h h (v + (-u)) - Qplus h h v) ^ 2)) ≤
                  ENNReal.ofReal (CBD * δ ^ 2 * KW ^ 2) := by
                rwa [setLIntegral_univ]
              exact mul_le_mul_right (le_trans (lintegral_mono_set (Set.subset_univ _)) hBD_univ) _
        _ = ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; field_simp
    · push Not at hu
      rw [hρ_supp u hu, ENNReal.ofReal_zero, zero_mul, zero_mul]
  calc (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |(∫ w : Vec3, Qplus h h w * ρ (v - w)) - Qplus h h v|)
      ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ∫⁻ u : Vec3, ENNReal.ofReal (ρ u * |Qplus h h (v - u) - Qplus h h v|) :=
        lintegral_mono hstep1
    _ = ∫⁻ u : Vec3, ENNReal.ofReal (ρ u) *
          ∫⁻ v in Metric.closedBall (0 : Vec3) R, ENNReal.ofReal |Qplus h h (v - u) - Qplus h h v| :=
        htonelli
    _ ≤ ∫⁻ u : Vec3, ENNReal.ofReal (ρ u) *
          ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) :=
        lintegral_mono hslice_u
    _ = (∫⁻ u : Vec3, ENNReal.ofReal (ρ u)) *
          ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp b.continuous_normed.measurable)
    _ = ENNReal.ofReal ((δ / 2) * ((volume (Metric.closedBall (0 : Vec3) R)).toReal + CBD * KW ^ 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn), hρ_int1,
          ENNReal.ofReal_one, one_mul]

/-- Measurability of the mollified difference of `Q⁺` as a function of `((t, x), v)`. -/
private lemma measurable_Qplus_diff_moll
    {f g : ℝ → Torus1 × Vec3 → ℝ} {ρ : Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hρ : Measurable ρ) :
    Measurable (fun q : (ℝ × Torus1) × Vec3 =>
      ENNReal.ofReal |∫ w : Vec3,
        (Qplus (fun u => f q.1.1 (q.1.2, u)) (fun u => f q.1.1 (q.1.2, u)) w -
         Qplus (fun u => g q.1.1 (q.1.2, u)) (fun u => g q.1.1 (q.1.2, u)) w) *
          ρ (q.2 - w)|) := by
  have hm_Q : ∀ {h : ℝ → Torus1 × Vec3 → ℝ}, Measurable (Function.uncurry h) →
      Measurable (fun q : ((ℝ × Torus1) × Vec3) × Vec3 =>
        Qplus (fun u => h q.1.1.1 (q.1.1.2, u)) (fun u => h q.1.1.1 (q.1.1.2, u)) q.2) := by
    intro h hh
    have hm_post : Measurable (fun p : ((((ℝ × Torus1) × Vec3) × Vec3) × Vec3) × Sphere2 =>
        ‖p.1.1.2 - p.1.2‖ *
          (h p.1.1.1.1.1 (p.1.1.1.1.2, vPost p.1.1.2 p.1.2 p.2.1) *
           h p.1.1.1.1.1 (p.1.1.1.1.2, wPost p.1.1.2 p.1.2 p.2.1))) := by
      have h1 : Measurable (fun p : ((((ℝ × Torus1) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          ‖p.1.1.2 - p.1.2‖) := by fun_prop
      have h2 : Measurable (fun p : ((((ℝ × Torus1) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          vPost p.1.1.2 p.1.2 p.2.1) := by unfold vPost; fun_prop
      have h3 : Measurable (fun p : ((((ℝ × Torus1) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          wPost p.1.1.2 p.1.2 p.2.1) := by unfold wPost; fun_prop
      have ht : Measurable (fun p : ((((ℝ × Torus1) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          p.1.1.1.1.1) := measurable_fst.fst.fst.fst.fst
      have hx : Measurable (fun p : ((((ℝ × Torus1) × Vec3) × Vec3) × Vec3) × Sphere2 =>
          p.1.1.1.1.2) := measurable_fst.fst.fst.fst.snd
      exact h1.mul ((hh.comp (ht.prodMk (hx.prodMk h2))).mul (hh.comp (ht.prodMk (hx.prodMk h3))))
    exact (hm_post.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hQm1 : Measurable (fun q : ((ℝ × Torus1) × Vec3) × Vec3 =>
      (Qplus (fun u => f q.1.1.1 (q.1.1.2, u)) (fun u => f q.1.1.1 (q.1.1.2, u)) q.2 -
       Qplus (fun u => g q.1.1.1 (q.1.1.2, u)) (fun u => g q.1.1.1 (q.1.1.2, u)) q.2) *
        ρ (q.1.2 - q.2)) :=
    ((hm_Q hf).sub (hm_Q hg)).mul (hρ.comp (measurable_fst.snd.sub measurable_snd))
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    hQm1.stronglyMeasurable.integral_prod_right'.measurable)

/-- **Helper D2 (`Qplus_L1_conv_of_BD`):**
Using `BDGainCompactness`, `ZhuGainLossZ4` (tail decay), and `Qplus_test_conv` (mollified
convergence), `Q⁺(f_n, f_n) → Q⁺(G, G)` strongly in `L¹((0, 1) × 𝕋 × ℝ³)`. -/
lemma Qplus_L1_conv_of_BD
    (hZ4 : ZhuGainLossZ4) (hBD : BDGainCompactness)
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus1 × Vec3 → ℝ) (G : ℝ → Torus1 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN1D p (fn n t) ≤ ENNReal.ofReal W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (hQ_test : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v) * φ v| ∂txMeasure)
        atTop (nhds 0)) :
    Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)
      atTop (nhds 0) := by
  obtain ⟨CQ, hCQ_nn, hCQ_bd⟩ := Qplus_tail_bound_of_Z4 hZ4 hp hW
  obtain ⟨CBD, hCBD_pos, hBD_est⟩ := hBD
  -- Uniform bound `KW` on `∫ (1 + ‖v‖)^4 h(v)^2 dv` whenever `weightedSupENNVel p h ≤ ofReal W`
  have hint_bd2 : Integrable (fun v : Vec3 => ang v ^ (4 - 2 * p)) volume := by
    have h1 : (fun v : Vec3 => ang v ^ (4 - 2 * p)) = (fun v : Vec3 => ang v ^ (-(2 * p - 4))) := by
      ext v; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  let KW : ℝ := 16 * W ^ 2 * ∫ v : Vec3, ang v ^ (4 - 2 * p)
  have hKW_nn : 0 ≤ KW := mul_nonneg (by positivity)
    (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  have hL2_bd : ∀ (h : Vec3 → ℝ), Measurable h → (∀ v, 0 ≤ h v) →
      weightedSupENNVel p h ≤ ENNReal.ofReal W →
      (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2)) ≤ ENNReal.ofReal KW := by
    intro h hh_m hh_nn hh_bd
    have hh_ae : ∀ᵐ v : Vec3 ∂volume, h v ≤ W * ang v ^ (-p) := by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
        (f := fun u : Vec3 => ENNReal.ofReal (ang u ^ p * |h u|))] with v hv
      have h2 := le_trans hv hh_bd
      rw [abs_of_nonneg (hh_nn v)] at h2
      have h3 := (ENNReal.ofReal_le_ofReal_iff hW).mp h2
      rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos v) p)]
      linarith [mul_comm (h v) (ang v ^ p)]
    have h1p_le : ∀ v : Vec3, (1 + ‖v‖) ^ 4 ≤ 16 * ang v ^ (4 : ℝ) := fun v => by
      have h1 : 1 + ‖v‖ ≤ 2 * ang v := by
        have ha1 : 1 ≤ ang v := one_le_ang v
        have ha2 : ‖v‖ ≤ ang v := by
          unfold ang angR
          have : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
          calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
            _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt this
        linarith
      have h4 : (1 + ‖v‖) ^ 4 ≤ (2 * ang v) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have hr : (2 * ang v) ^ 4 = 16 * ang v ^ (4 : ℝ) := by
        rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hr] at h4; exact h4
    calc (∫⁻ v : Vec3, ENNReal.ofReal ((1 + ‖v‖) ^ 4 * h v ^ 2))
        ≤ ∫⁻ v : Vec3, ENNReal.ofReal (16 * W ^ 2 * ang v ^ (4 - 2 * p)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hh_ae] with v hv
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : h v ^ 2 ≤ W ^ 2 * ang v ^ (-(2 * p)) := by
            have h1 : h v ^ 2 ≤ (W * ang v ^ (-p)) ^ 2 := pow_le_pow_left₀ (hh_nn v) hv 2
            have h2 : (ang v ^ (-p)) ^ 2 = ang v ^ (-(2 * p)) := by
              rw [← Real.rpow_natCast (ang v ^ (-p)) 2, ← Real.rpow_mul (ang_pos v).le]
              congr 1; ring
            rw [mul_pow, h2] at h1; exact h1
          have hpow : ang v ^ (4 : ℝ) * ang v ^ (-(2 * p)) = ang v ^ (4 - 2 * p) := by
            rw [← Real.rpow_add (ang_pos v), ← sub_eq_add_neg]
          calc (1 + ‖v‖) ^ 4 * h v ^ 2
              ≤ (16 * ang v ^ (4 : ℝ)) * (W ^ 2 * ang v ^ (-(2 * p))) :=
                mul_le_mul (h1p_le v) hsq (sq_nonneg _)
                  (mul_nonneg (by norm_num) (Real.rpow_nonneg (ang_pos v).le _))
            _ = 16 * W ^ 2 * (ang v ^ (4 : ℝ) * ang v ^ (-(2 * p))) := by ring
            _ = 16 * W ^ 2 * ang v ^ (4 - 2 * p) := by rw [hpow]
      _ = ENNReal.ofReal (∫ v : Vec3, 16 * W ^ 2 * ang v ^ (4 - 2 * p)) :=
          ofReal_integral_eq_lintegral_ofReal (hint_bd2.const_mul (16 * W ^ 2))
            (Eventually.of_forall fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos v).le _)) |>.symm
      _ = ENNReal.ofReal KW := by rw [integral_const_mul]
  -- Helper: a.e. weighted sup bound on `(t, x)` slices of `fn n`
  have hfn_ae_ws : ∀ n, ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      weightedSupENNVel p (fun u => fn n tx.1 (tx.2, u)) ≤ ENNReal.ofReal W := by
    intro n
    have h1 : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stMeasure, ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have hm : MeasurableSet {txv : ℝ × Torus1 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
        measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
          measurable_const
      unfold stMeasure
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hae := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
        (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
      filter_upwards [hae] with xv hxv
      have h2 := le_trans hxv (hfn_bd n t ht)
      rw [abs_of_nonneg (hfn_nn n t xv)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have h2 : ∀ᵐ q : (ℝ × Torus1) × Vec3 ∂txMeasure.prod volume,
        ang q.2 ^ p * fn n q.1.1 (q.1.2, q.2) ≤ W := by
      unfold txMeasure
      have h1' : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
          ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by rwa [← Measure.volume_eq_prod]
      exact hmp.quasiMeasurePreserving.ae h1'
    filter_upwards [Measure.ae_ae_of_ae_prod h2] with tx htx
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [htx] with v hv
    rw [abs_of_nonneg (hfn_nn n tx.1 (tx.2, v))]
    exact ENNReal.ofReal_le_ofReal hv
  -- Now prove `L¹(stMeasure)` convergence by splitting into velocity tail `‖v‖ > R`, mollification error, and `Qplus_test_conv` + DCT!
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  -- Pick `R ≥ 1` so velocity tail `{‖v‖ ≥ R}` contributes `≤ r / 3`
  have htail := vel_ang_tail_tendsto_zero hp
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp htail) (r / (6 * (CQ + 1))) (by positivity)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htail_R : 2 * CQ * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 3 := by
    have h1 := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)] at h1
    have h2 : 2 * (CQ + 1) * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 3 := by
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity : 0 ≤ 2 * (CQ + 1))
      have hsimp : 2 * (CQ + 1) * (r / (6 * (CQ + 1))) = r / 3 := by field_simp; ring
      linarith
    have hnn : 0 ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
      integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    nlinarith
  -- Pick `δ > 0` so twice the mollification error on `B(0, R)` is `≤ r / 3`
  let VR : ℝ := (volume (Metric.closedBall (0 : Vec3) R)).toReal
  have hVR_nn : 0 ≤ VR := ENNReal.toReal_nonneg
  let δ : ℝ := r / (3 * (VR + CBD * KW ^ 2 + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_err : δ * (VR + CBD * KW ^ 2) ≤ r / 3 := by
    have h1 : δ * (VR + CBD * KW ^ 2 + 1) = r / 3 := by dsimp only [δ]; field_simp
    nlinarith
  let b : ContDiffBump (0 : Vec3) := ⟨δ / 2, δ, half_pos hδ_pos, by linarith⟩
  let ρ : Vec3 → ℝ := b.normed volume
  have hρ_meas : Measurable ρ := b.continuous_normed.measurable
  have hρ_nn : ∀ u : Vec3, 0 ≤ ρ u := fun u =>
    div_nonneg b.nonneg (integral_nonneg fun _ => b.nonneg)
  have hρ_int1 : ∫ u : Vec3, ρ u = 1 := b.integral_normed
  -- For each `v ∈ B(0, R)`, `I_n(v) → 0` by `hQ_test` applied to `w ↦ ρ (v - w)`
  let In : ℕ → Vec3 → ℝ := fun n v =>
    (∫⁻ tx : ℝ × Torus1,
      ENNReal.ofReal |∫ w : Vec3,
        (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
         Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| ∂txMeasure).toReal
  have hIn_tend : ∀ v : Vec3, Tendsto (fun n => In n v) atTop (nhds 0) := by
    intro v
    let φv : Vec3 → ℝ := fun w => ρ (v - w)
    have hφv_cont : Continuous φv := b.continuous_normed.comp (continuous_const.sub continuous_id)
    have hφv_supp : HasCompactSupport φv := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v δ) ?_
      intro w hw
      have hmem : v - w ∈ Function.support ρ := hw
      rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      exact le_of_lt hmem
    have hlim := hQ_test φv hφv_cont hφv_supp
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa [Function.comp_def, In, φv] using h1
  have hIn_le : ∀ (n : ℕ) (v : Vec3),
      (∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |∫ w : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| ∂txMeasure) ≤
      ENNReal.ofReal (2 * CQ) := by
    intro n v
    have hρ_int : Integrable (fun w : Vec3 => ρ (v - w)) volume :=
      (b.continuous_normed.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v δ) fun w hw => by
          have hmem : v - w ∈ Function.support ρ := hw
          rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
          rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact le_of_lt hmem)
    have hρ_int_eq : ∫ w : Vec3, ρ (v - w) = 1 := by
      have := integral_sub_left_eq_self ρ volume v
      simpa [hρ_int1] using this
    calc (∫⁻ tx : ℝ × Torus1, ENNReal.ofReal |∫ w : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| ∂txMeasure)
        ≤ ∫⁻ _tx : ℝ × Torus1, ENNReal.ofReal (2 * CQ) ∂txMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [hfn_ae_ws n] with tx htx
          refine ENNReal.ofReal_le_ofReal ?_
          have hfn_m : Measurable (fun u : Vec3 => fn n tx.1 (tx.2, u)) :=
            (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          have hG_m : Measurable (fun u : Vec3 => G tx.1 (tx.2, u)) :=
            hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          have hG_ws : weightedSupENNVel p (fun u => G tx.1 (tx.2, u)) ≤ ENNReal.ofReal W :=
            essSup_le_of_ae_le _ (Eventually.of_forall fun w => by
              dsimp only; rw [abs_of_nonneg (hG_bd tx.1 (tx.2, w)).1]
              exact ENNReal.ofReal_le_ofReal (hG_bd tx.1 (tx.2, w)).2)
          calc |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|
              ≤ ∫ w : Vec3, |(Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ w : Vec3, (2 * CQ) * ρ (v - w) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (hρ_int.const_mul (2 * CQ)) (Eventually.of_forall fun w => ?_)
                dsimp only
                rw [abs_mul, abs_of_nonneg (hρ_nn _)]
                have h1 := hCQ_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx w
                have h2 := hCQ_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws w
                have hle1 : ang w ^ (1 - p) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang w) (by linarith)
                have hdiff : |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                    Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w| ≤ 2 * CQ := by
                  rw [abs_le]
                  exact ⟨by nlinarith [h1.1, h2.2], by nlinarith [h1.2, h2.1]⟩
                exact mul_le_mul_of_nonneg_right hdiff (hρ_nn _)
            _ = 2 * CQ := by rw [integral_const_mul, hρ_int_eq, mul_one]
      _ = ENNReal.ofReal (2 * CQ) := by rw [lintegral_const, txMeasure_univ, mul_one]
  -- By DCT on `B(0, R)`, `∫_{B(0, R)} In n v dv → 0`
  have hIn_meas : ∀ n : ℕ, Measurable (In n) := fun n =>
    ENNReal.measurable_toReal.comp
      (measurable_Qplus_diff_moll (hfn_meas n) hG_meas hρ_meas).lintegral_prod_left'
  have hmoll_diff_tend : Tendsto (fun n : ℕ => ∫ v in Metric.closedBall (0 : Vec3) R, In n v)
      atTop (nhds 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Metric.closedBall (0 : Vec3) R))
      (fun _ : Vec3 => 2 * CQ)
      (F := In)
      (f := fun _ => (0 : ℝ))
      (fun n => (hIn_meas n).aestronglyMeasurable)
      (integrableOn_const (μ := (volume : Measure Vec3)) (s := Metric.closedBall (0 : Vec3) R)
        measure_closedBall_lt_top.ne)
      (fun n => Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hIn_le n v)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1)
      (Eventually.of_forall hIn_tend)
    simpa using hdom
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmoll_diff_tend) (r / 3) (by positivity)
  refine ⟨N, fun n hn => le_trans ?_ hr_le⟩
  have hIn_small : ∫ v in Metric.closedBall (0 : Vec3) R, In n v ≤ r / 3 := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg)] at h1
    exact le_of_lt h1
  -- Combine tail + mollification error + mollified difference on `stMeasure = txMeasure × volume`
  have hsplit_st : (∫⁻ txv : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) =
      ∫⁻ tx : ℝ × Torus1, ∫⁻ v : Vec3,
        ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
          Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| ∂volume ∂txMeasure := by
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have hm_Q : Measurable (fun txv : ℝ × Torus1 × Vec3 =>
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((measurable_Qplus_planar (hfn_meas n) (hfn_meas n)).sub (measurable_Qplus_planar hG_meas hG_meas)))
    unfold stMeasure txMeasure
    rw [Measure.volume_eq_prod (α := Torus1) (β := Vec3)]
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.prodAssoc).measurableEmbedding]
    exact MeasureTheory.lintegral_prod _ (hm_Q.comp (MeasurableEquiv.prodAssoc).measurable).aemeasurable
  rw [hsplit_st]
  -- Split inner `v`-integral into `B(0, R)` and `{R ≤ ‖v‖}`
  have hsplit_v : ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      (∫⁻ v : Vec3, ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
          Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
      (∫⁻ v in Metric.closedBall (0 : Vec3) R,
        ENNReal.ofReal |∫ w : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
      ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) := by
    filter_upwards [hfn_ae_ws n] with tx htx
    have hfn_m : Measurable (fun u : Vec3 => fn n tx.1 (tx.2, u)) :=
      (hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hG_m : Measurable (fun u : Vec3 => G tx.1 (tx.2, u)) :=
      hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hG_ws : weightedSupENNVel p (fun u => G tx.1 (tx.2, u)) ≤ ENNReal.ofReal W :=
      essSup_le_of_ae_le _ (Eventually.of_forall fun w => by
        dsimp only; rw [abs_of_nonneg (hG_bd tx.1 (tx.2, w)).1]
        exact ENNReal.ofReal_le_ofReal (hG_bd tx.1 (tx.2, w)).2)
    have hBR_cover : (∫⁻ v : Vec3, ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
        (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) +
        (∫⁻ v in {v : Vec3 | R ≤ ‖v‖},
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) := by
      rw [← setLIntegral_univ]
      have hsub : (Set.univ : Set Vec3) ⊆ Metric.closedBall (0 : Vec3) R ∪ {v : Vec3 | R ≤ ‖v‖} := by
        intro v _
        rcases le_or_gt ‖v‖ R with h | h
        · exact Or.inl (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
        · exact Or.inr (le_of_lt h)
      exact le_trans (lintegral_mono_set hsub) (lintegral_union_le _ _ _)
    have htail_tx : (∫⁻ v in {v : Vec3 | R ≤ ‖v‖},
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
        ENNReal.ofReal (r / 3) := by
      have hint_ang : Integrable (fun v : Vec3 => ang v ^ (1 - p)) volume := by
        have h1 : (fun v : Vec3 => ang v ^ (1 - p)) = (fun v : Vec3 => ang v ^ (-(p - 1))) := by ext v; congr 1; ring
        rw [h1]; exact integrable_ang_rpow_neg (by linarith)
      calc (∫⁻ v in {v : Vec3 | R ≤ ‖v‖},
              ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
                Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|)
          ≤ ∫⁻ v in {v : Vec3 | R ≤ ‖v‖}, ENNReal.ofReal (2 * CQ * ang v ^ (1 - p)) := by
            refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
            have h1 := hCQ_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx v
            have h2 := hCQ_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws v
            rw [abs_le]
            exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        _ = ENNReal.ofReal (∫ v in {v : Vec3 | R ≤ ‖v‖}, 2 * CQ * ang v ^ (1 - p)) :=
            ofReal_integral_eq_lintegral_ofReal (hint_ang.const_mul (2 * CQ)).integrableOn
              (Eventually.of_forall fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos v).le _)) |>.symm
        _ = ENNReal.ofReal (2 * CQ * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p)) := by
            rw [integral_const_mul]
        _ ≤ ENNReal.ofReal (r / 3) := ENNReal.ofReal_le_ofReal htail_R
    have hball_tx : (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) ≤
        (∫⁻ v in Metric.closedBall (0 : Vec3) R,
          ENNReal.ofReal |∫ w : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
        ENNReal.ofReal (r / 3) := by
      have hm1 := Qplus_mollify_err_le hp hCQ_nn hCBD_pos hKW_nn hR_pos hδ_pos
        hBD_est hCQ_bd hL2_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx
      have hm2 := Qplus_mollify_err_le hp hCQ_nn hCBD_pos hKW_nn hR_pos hδ_pos
        hBD_est hCQ_bd hL2_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws
      have htri_v : ∀ v : Vec3,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| ≤
          ENNReal.ofReal |∫ w : Vec3,
            (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
             Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| +
          ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v| +
          ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| := by
        intro v
        have hρ_int : Integrable (fun w : Vec3 => ρ (v - w)) volume :=
          (b.continuous_normed.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v δ) fun w hw => by
              have hmem : v - w ∈ Function.support ρ := hw
              rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
              rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact le_of_lt hmem)
        have hQfn_m : Measurable (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u))) :=
          measurable_Qplus_vel hfn_m hfn_m
        have hQG_m : Measurable (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u))) :=
          measurable_Qplus_vel hG_m hG_m
        have hint_a : Integrable (fun w : Vec3 =>
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) volume :=
          (hρ_int.const_mul CQ).mono'
            (hQfn_m.mul (b.continuous_normed.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun w => by
              have h1 := hCQ_bd _ hfn_m (fun u => hfn_nn n tx.1 (tx.2, u)) htx w
              have hle1 : ang w ^ (1 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang w) (by linarith)
              rw [Real.norm_of_nonneg (mul_nonneg h1.1 (hρ_nn _))]
              have hQle : Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w ≤ CQ :=
                le_trans h1.2 (by nlinarith [hCQ_nn])
              nlinarith [hρ_nn (v - w), hQle])
        have hint_b : Integrable (fun w : Vec3 =>
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) volume :=
          (hρ_int.const_mul CQ).mono'
            (hQG_m.mul (b.continuous_normed.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
            (Eventually.of_forall fun w => by
              have h2 := hCQ_bd _ hG_m (fun u => (hG_bd tx.1 (tx.2, u)).1) hG_ws w
              have hle1 : ang w ^ (1 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang w) (by linarith)
              rw [Real.norm_of_nonneg (mul_nonneg h2.1 (hρ_nn _))]
              have hQle : Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w ≤ CQ :=
                le_trans h2.2 (by nlinarith [hCQ_nn])
              nlinarith [hρ_nn (v - w), hQle])
        have hsub_int : (∫ w : Vec3,
              (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
               Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)) =
            (∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            (∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) := by
          rw [← integral_sub hint_a hint_b]; congr 1; ext w; ring
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hsub_int]
        have h1 := abs_sub_le
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v)
          (∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w))
          (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v)
        have h2 := abs_sub_le
          (∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w))
          (∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w))
          (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v)
        have hcomm : |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            ∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)| =
          |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v| :=
          abs_sub_comm _ _
        linarith
      have hQfn_m : Measurable (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u))) :=
        measurable_Qplus_vel hfn_m hfn_m
      have hQG_m : Measurable (Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u))) :=
        measurable_Qplus_vel hG_m hG_m
      have hm_err1 : Measurable (fun v : Vec3 => ENNReal.ofReal
          |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((((hQfn_m.comp measurable_snd).mul
            (b.continuous_normed.measurable.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable).sub hQfn_m))
      have hm_err2 : Measurable (fun v : Vec3 => ENNReal.ofReal
          |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          ((((hQG_m.comp measurable_snd).mul
            (b.continuous_normed.measurable.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable).sub hQG_m))
      calc (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
                Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|)
          ≤ ∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ((ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)| +
               ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
                 Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v|) +
               ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) :=
            lintegral_mono htri_v
        _ = (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w * ρ (v - w)) -
                Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v|) +
            (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |(∫ w : Vec3, Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w * ρ (v - w)) -
                Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v|) := by
            rw [lintegral_add_right _ hm_err2, lintegral_add_right _ hm_err1]
        _ ≤ (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            ENNReal.ofReal ((δ / 2) * (VR + CBD * KW ^ 2)) +
            ENNReal.ofReal ((δ / 2) * (VR + CBD * KW ^ 2)) := by
            exact add_le_add (add_le_add le_rfl hm1) hm2
        _ ≤ (∫⁻ v in Metric.closedBall (0 : Vec3) R,
              ENNReal.ofReal |∫ w : Vec3,
                (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
                 Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            ENNReal.ofReal (r / 3) := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
            linarith
    exact le_trans hBR_cover (add_le_add hball_tx htail_tx)
  -- Integrate `hsplit_v` over `txMeasure` and swap `(tx, v)` on `B(0, R)` via Tonelli
  have hm_moll_txv : Measurable (fun q : (ℝ × Torus1) × Vec3 =>
      ENNReal.ofReal |∫ w : Vec3,
        (Qplus (fun u => fn n q.1.1 (q.1.2, u)) (fun u => fn n q.1.1 (q.1.2, u)) w -
         Qplus (fun u => G q.1.1 (q.1.2, u)) (fun u => G q.1.1 (q.1.2, u)) w) * ρ (q.2 - w)|) :=
    measurable_Qplus_diff_moll (hfn_meas n) hG_meas hρ_meas
  have hswap_In : (∫⁻ tx : ℝ × Torus1, (∫⁻ v in Metric.closedBall (0 : Vec3) R,
        ENNReal.ofReal |∫ w : Vec3,
          (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
           Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) ∂txMeasure) =
      ENNReal.ofReal (∫ v in Metric.closedBall (0 : Vec3) R, In n v) := by
    rw [lintegral_lintegral_swap hm_moll_txv.aemeasurable]
    have hIn_int : IntegrableOn (In n) (Metric.closedBall (0 : Vec3) R) volume :=
      (integrableOn_const measure_closedBall_lt_top.ne (C := 2 * CQ)).mono'
        (hIn_meas n).aestronglyMeasurable (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hIn_le n v)
          rwa [ENNReal.toReal_ofReal (by positivity)] at h1)
    rw [ofReal_integral_eq_lintegral_ofReal hIn_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    refine lintegral_congr fun v => ?_
    dsimp only [In]
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (hIn_le n v) ENNReal.ofReal_lt_top).ne]
  calc (∫⁻ tx : ℝ × Torus1, ∫⁻ v : Vec3,
          ENNReal.ofReal |Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) v -
            Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) v| ∂volume ∂txMeasure)
      ≤ ∫⁻ tx : ℝ × Torus1,
          ((∫⁻ v in Metric.closedBall (0 : Vec3) R,
            ENNReal.ofReal |∫ w : Vec3,
              (Qplus (fun u => fn n tx.1 (tx.2, u)) (fun u => fn n tx.1 (tx.2, u)) w -
               Qplus (fun u => G tx.1 (tx.2, u)) (fun u => G tx.1 (tx.2, u)) w) * ρ (v - w)|) +
            ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) ∂txMeasure :=
        lintegral_mono_ae hsplit_v
    _ = ENNReal.ofReal (∫ v in Metric.closedBall (0 : Vec3) R, In n v) +
        ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
          lintegral_const, txMeasure_univ, mul_one, hswap_In]
    _ ≤ ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) :=
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hIn_small) le_rfl) le_rfl
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### Helper E: Strong `L¹` convergence from `Q⁺(f_n) → Q⁺(G)` and `Q(f_n) → 0` -/

/-- Helper lemma: on any ball `B(0, R)`, if `fn → G` in `L¹` velocity averages for continuous
linearly-growing test functions, `Q⁺(fn) → Q⁺(G)` in `L¹(stMeasure)`, `Q(fn) → 0` in
`L¹(stMeasure)`, and `fn ⇀ G` weakly-`*` in `L^∞`, then `fn → G` strongly in `L¹(stMeasure)`. -/
lemma strong_L1_conv_of_Qplus_and_Q
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus1 × Vec3 → ℝ) (G : ℝ → Torus1 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hfn_bd : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, weightedSupENN1D p (fn n t) ≤ ENNReal.ofReal W)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (havg : ∀ (φ : Vec3 → ℝ) (C : ℝ), Continuous φ → 0 ≤ C → (∀ v, |φ v| ≤ C * ang v) →
      Tendsto
        (fun n => ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * φ v| ∂txMeasure)
        atTop (nhds 0))
    (hweak : ∀ ψ : ℝ × Torus1 × Vec3 → ℝ,
      IntegrableOn ψ (Ioo (0 : ℝ) 1 ×ˢ Set.univ) volume →
      Tendsto
        (fun n => ∫ txv in Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Torus1 × Vec3)),
          fn n txv.1 txv.2 * ψ txv)
        atTop
        (nhds (∫ txv in Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (Torus1 × Vec3)),
          G txv.1 txv.2 * ψ txv)))
    (hQplus_L1 : Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)
      atTop (nhds 0))
    (hQ_L1 : Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)
      atTop (nhds 0)) :
    Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure)
      atTop (nhds 0) := by
  have hint_1mp : Integrable (fun w : Vec3 => ang w ^ (1 - p)) volume := by
    have h1 : (fun w : Vec3 => ang w ^ (1 - p)) = (fun w : Vec3 => ang w ^ (-(p - 1))) := by
      ext w; congr 1; ring
    rw [h1]; exact integrable_ang_rpow_neg (by linarith)
  let I1p : ℝ := ∫ w : Vec3, ang w ^ (1 - p)
  have hI1p_nn : 0 ≤ I1p := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hfn_ae_st : ∀ n, ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stMeasure,
      ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
    intro n
    have hm : MeasurableSet {txv : ℝ × Torus1 × Vec3 | ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W} :=
      measurableSet_le (((measurable_ang.comp measurable_snd.snd).pow_const p).mul (hfn_meas n))
        measurable_const
    unfold stMeasure
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hae := ae_le_essSup (μ := (volume : Measure (Torus1 × Vec3)))
      (f := fun xv : Torus1 × Vec3 => ENNReal.ofReal (ang xv.2 ^ p * |fn n t xv|))
    filter_upwards [hae] with xv hxv
    have h2 := le_trans hxv (hfn_bd n t ht)
    rw [abs_of_nonneg (hfn_nn n t xv)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hW).mp h2
  have hfn_ae_slice : ∀ n, ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      ∀ᵐ v : Vec3 ∂volume, ang v ^ p * fn n tx.1 (tx.2, v) ≤ W := by
    intro n
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have h1' : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
        ang txv.2.2 ^ p * fn n txv.1 txv.2 ≤ W := by
      have := hfn_ae_st n; unfold stMeasure at this; rwa [← Measure.volume_eq_prod]
    exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae h1')
  -- Uniform bound on `nu g v` when `0 ≤ g` and `ang^p * g ≤ W` a.e.
  have hnu_bd : ∀ (g : Vec3 → ℝ), Measurable g → (∀ w, 0 ≤ g w) →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * g w ≤ W) →
      ∀ v : Vec3, 0 ≤ nu g v ∧ nu g v ≤ (‖v‖ + 1) * W * I1p ∧
        Integrable (fun w : Vec3 => ‖v - w‖ * g w) volume := by
    intro g hg_m hg_nn hg_bd v
    have hint : Integrable (fun w : Vec3 => ‖v - w‖ * g w) volume := by
      refine (hint_1mp.const_mul ((‖v‖ + 1) * W)).mono'
        ((continuous_const.sub continuous_id).norm.measurable.mul hg_m).aestronglyMeasurable ?_
      filter_upwards [hg_bd] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hg_nn w))]
      have hvw : ‖v - w‖ ≤ (‖v‖ + 1) * ang w := by
        calc ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
          _ ≤ ‖v‖ * ang w + 1 * ang w := by
              have h1 := one_le_ang w
              have h2 : ‖w‖ ≤ ang w := by
                have := ang_sq w
                nlinarith [norm_nonneg w, ang_pos w]
              nlinarith [norm_nonneg v]
          _ = (‖v‖ + 1) * ang w := by ring
      have hg_le : g w ≤ W * ang w ^ (-p) := by
        have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
        rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith
      have hpow : ang w * ang w ^ (-p) = ang w ^ (1 - p) := by
        rw [show ang w * ang w ^ (-p) = ang w ^ (1 : ℝ) * ang w ^ (-p) by rw [Real.rpow_one],
          ← Real.rpow_add (ang_pos w), ← sub_eq_add_neg]
      calc ‖v - w‖ * g w
          ≤ ((‖v‖ + 1) * ang w) * (W * ang w ^ (-p)) :=
            mul_le_mul hvw hg_le (hg_nn w) (mul_nonneg (by positivity) (ang_pos w).le)
        _ = ((‖v‖ + 1) * W) * (ang w * ang w ^ (-p)) := by ring
        _ = ((‖v‖ + 1) * W) * ang w ^ (1 - p) := by rw [hpow]
    refine ⟨integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hg_nn w), ?_, hint⟩
    calc nu g v = ∫ w : Vec3, ‖v - w‖ * g w := rfl
      _ ≤ ∫ w : Vec3, ((‖v‖ + 1) * W) * ang w ^ (1 - p) := by
          refine integral_mono_ae hint (hint_1mp.const_mul ((‖v‖ + 1) * W)) ?_
          filter_upwards [hg_bd] with w hw
          have hvw : ‖v - w‖ ≤ (‖v‖ + 1) * ang w := by
            calc ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
              _ ≤ ‖v‖ * ang w + 1 * ang w := by
                  have h1 := one_le_ang w
                  have h2 : ‖w‖ ≤ ang w := by
                    have := ang_sq w
                    nlinarith [norm_nonneg w, ang_pos w]
                  nlinarith [norm_nonneg v]
              _ = (‖v‖ + 1) * ang w := by ring
          have hg_le : g w ≤ W * ang w ^ (-p) := by
            have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
            rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos]
            linarith
          have hpow : ang w * ang w ^ (-p) = ang w ^ (1 - p) := by
            rw [show ang w * ang w ^ (-p) = ang w ^ (1 : ℝ) * ang w ^ (-p) by rw [Real.rpow_one],
              ← Real.rpow_add (ang_pos w), ← sub_eq_add_neg]
          calc ‖v - w‖ * g w
              ≤ ((‖v‖ + 1) * ang w) * (W * ang w ^ (-p)) :=
                mul_le_mul hvw hg_le (hg_nn w) (mul_nonneg (by positivity) (ang_pos w).le)
            _ = ((‖v‖ + 1) * W) * (ang w * ang w ^ (-p)) := by ring
            _ = ((‖v‖ + 1) * W) * ang w ^ (1 - p) := by rw [hpow]
      _ = (‖v‖ + 1) * W * I1p := by rw [integral_const_mul]
  -- Define `Z0 = {(t, x) | ∫ G = 0}`: we show `nu (G t (x, ·)) v = 0 ↔ (t, x) ∈ Z0`
  let Z0 : Set (ℝ × Torus1) := {tx : ℝ × Torus1 | ∫ w : Vec3, G tx.1 (tx.2, w) = 0}
  have hZ0_meas : MeasurableSet Z0 := by
    have hm : Measurable (fun tx : ℝ × Torus1 => ∫ w : Vec3, G tx.1 (tx.2, w)) :=
      (hG_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
    exact measurableSet_eq_fun hm measurable_const
  have hG_int_slice : ∀ tx : ℝ × Torus1, Integrable (fun w : Vec3 => G tx.1 (tx.2, w)) volume := by
    intro tx
    refine (hint_1mp.const_mul W).mono'
      (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hG_bd tx.1 (tx.2, w)).1]
    have hpos : 0 < ang w ^ p := Real.rpow_pos_of_pos (ang_pos w) p
    have hg_le : G tx.1 (tx.2, w) ≤ W * ang w ^ (-p) := by
      rw [Real.rpow_neg (ang_pos w).le, ← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith [(hG_bd tx.1 (tx.2, w)).2]
    have hle : ang w ^ (-p) ≤ ang w ^ (1 - p) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)
    nlinarith
  have hnuG_eq_zero_iff : ∀ (tx : ℝ × Torus1) (v : Vec3),
      nu (fun w => G tx.1 (tx.2, w)) v = 0 ↔ tx ∈ Z0 := by
    intro tx v
    have hGm : Measurable (fun w : Vec3 => G tx.1 (tx.2, w)) :=
      hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hbd := hnu_bd _ hGm (fun w => (hG_bd tx.1 (tx.2, w)).1)
      (Eventually.of_forall fun w => (hG_bd tx.1 (tx.2, w)).2) v
    constructor
    · intro hnu0
      have hae0 : (fun w : Vec3 => ‖v - w‖ * G tx.1 (tx.2, w)) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun w => mul_nonneg (norm_nonneg _) (hG_bd tx.1 (tx.2, w)).1)
          hbd.2.2).mp hnu0
      have hne : ∀ᵐ w : Vec3 ∂volume, w ≠ v := by
        rw [ae_iff]; simp
      have hG0 : (fun w : Vec3 => G tx.1 (tx.2, w)) =ᵐ[volume] 0 := by
        filter_upwards [hae0, hne] with w hw hne_w
        have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne_w))
        exact (mul_eq_zero.mp hw).resolve_left hpos.ne'
      change ∫ w : Vec3, G tx.1 (tx.2, w) = 0
      rw [integral_congr_ae hG0]; simp
    · intro htx
      have hG0 : (fun w : Vec3 => G tx.1 (tx.2, w)) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun w => (hG_bd tx.1 (tx.2, w)).1) (hG_int_slice tx)).mp htx
      unfold nu
      rw [integral_congr_ae (f := fun w : Vec3 => ‖v - w‖ * G tx.1 (tx.2, w)) (g := fun _ => (0 : ℝ))
        (hG0.mono fun w hw => by simp only [Pi.zero_apply] at hw; simp [hw])]
      simp
  -- Start ε-argument for `L¹(stMeasure)` convergence
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨r, hr_pos, hr_le⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  -- Pick `R ≥ 1` so velocity tail `{‖v‖ ≥ R}` contributes `≤ r / 4`
  have htail := vel_ang_tail_tendsto_zero hp
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp htail) (r / (8 * (W + 1))) (by positivity)
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
  have htail_R : 2 * W * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 4 := by
    have h1 := hR0 R (le_max_left R0 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)] at h1
    have h2 : 2 * (W + 1) * ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) ≤ r / 4 := by
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity : 0 ≤ 2 * (W + 1))
      have hsimp : 2 * (W + 1) * (r / (8 * (W + 1))) = r / 4 := by field_simp; ring
      linarith
    have hnn : 0 ≤ ∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ (1 - p) :=
      integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
    nlinarith
  -- Step E1: `nu fn → nu G` in `L¹` on `Ω_R = {txv | ‖txv.2.2‖ ≤ R}`
  let ΩR : Set (ℝ × Torus1 × Vec3) := {txv : ℝ × Torus1 × Vec3 | ‖txv.2.2‖ ≤ R}
  have hΩR_meas : MeasurableSet ΩR :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd.snd) measurable_const
  have hΩR_fin : stMeasure ΩR < ⊤ := by
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have hΩR_eq : ΩR = (MeasurableEquiv.prodAssoc.symm) ⁻¹' ((Set.univ : Set (ℝ × Torus1)) ×ˢ Metric.closedBall (0 : Vec3) R) := by
      ext ⟨t, x, v⟩; change ‖v‖ ≤ R ↔ (t, x) ∈ Set.univ ∧ v ∈ Metric.closedBall (0 : Vec3) R
      simp [Metric.mem_closedBall, dist_zero_right]
    have h1 : stMeasure ΩR = (txMeasure.prod volume) ((Set.univ : Set (ℝ × Torus1)) ×ˢ Metric.closedBall (0 : Vec3) R) := by
      rw [hΩR_eq]; unfold stMeasure txMeasure
      rw [Measure.volume_eq_prod (α := Torus1) (β := Vec3)]
      exact (hmp.symm.measure_preimage (MeasurableSet.univ.prod measurableSet_closedBall).nullMeasurableSet)
    rw [h1, Measure.prod_prod, txMeasure_univ, one_mul]
    exact measure_closedBall_lt_top
  have hnu_L1_ΩR : Tendsto
      (fun n => ∫⁻ txv in ΩR,
        ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)
      atTop (nhds 0) := by
    let Kn : ℕ → Vec3 → ℝ := fun n v =>
      (∫⁻ tx : ℝ × Torus1,
        ENNReal.ofReal |nu (fun u => fn n tx.1 (tx.2, u)) v -
          nu (fun u => G tx.1 (tx.2, u)) v| ∂txMeasure).toReal
    have hKn_meas : ∀ n, Measurable (Kn n) := fun n => by
      have hm_diff : Measurable (fun q : (ℝ × Torus1) × Vec3 =>
          ENNReal.ofReal |nu (fun u => fn n q.1.1 (q.1.2, u)) q.2 -
            nu (fun u => G q.1.1 (q.1.2, u)) q.2|) := by
        have h1 := (measurable_nu_planar (hfn_meas n)).comp MeasurableEquiv.prodAssoc.measurable
        have h2 := (measurable_nu_planar hG_meas).comp MeasurableEquiv.prodAssoc.measurable
        exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (h1.sub h2))
      exact ENNReal.measurable_toReal.comp hm_diff.lintegral_prod_left'
    have hKn_le : ∀ n v, v ∈ Metric.closedBall (0 : Vec3) R →
        (∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |nu (fun u => fn n tx.1 (tx.2, u)) v -
            nu (fun u => G tx.1 (tx.2, u)) v| ∂txMeasure) ≤
        ENNReal.ofReal (2 * (R + 1) * W * I1p) := by
      intro n v hv
      have hvR : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      calc (∫⁻ tx : ℝ × Torus1,
              ENNReal.ofReal |nu (fun u => fn n tx.1 (tx.2, u)) v -
                nu (fun u => G tx.1 (tx.2, u)) v| ∂txMeasure)
          ≤ ∫⁻ _tx : ℝ × Torus1, ENNReal.ofReal (2 * (R + 1) * W * I1p) ∂txMeasure := by
            refine lintegral_mono_ae ?_
            filter_upwards [hfn_ae_slice n] with tx htx
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hnu_bd (fun u => fn n tx.1 (tx.2, u))
              ((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              (fun w => hfn_nn n tx.1 (tx.2, w)) htx v
            have h2 := hnu_bd (fun u => G tx.1 (tx.2, u))
              (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
              (fun w => (hG_bd tx.1 (tx.2, w)).1) (Eventually.of_forall fun w => (hG_bd tx.1 (tx.2, w)).2) v
            have h3 : (‖v‖ + 1) * W * I1p ≤ (R + 1) * W * I1p := by
              have hWI : 0 ≤ W * I1p := mul_nonneg hW hI1p_nn
              nlinarith
            rw [abs_le]
            exact ⟨by linarith [h1.1, h2.2.1], by linarith [h1.2.1, h2.1]⟩
        _ = ENNReal.ofReal (2 * (R + 1) * W * I1p) := by rw [lintegral_const, txMeasure_univ, mul_one]
    have hKn_tend : ∀ v : Vec3, Tendsto (fun n => Kn n v) atTop (nhds 0) := by
      intro v
      let φv : Vec3 → ℝ := fun w => ‖v - w‖
      have hφv_cont : Continuous φv := (continuous_const.sub continuous_id).norm
      have hφv_bd : ∀ w : Vec3, |φv w| ≤ (‖v‖ + 1) * ang w := fun w => by
        rw [abs_of_nonneg (norm_nonneg _)]
        calc ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
          _ ≤ ‖v‖ * ang w + 1 * ang w := by
              have h1 := one_le_ang w
              have h2 : ‖w‖ ≤ ang w := by have := ang_sq w; nlinarith [norm_nonneg w, ang_pos w]
              nlinarith [norm_nonneg v]
          _ = (‖v‖ + 1) * ang w := by ring
      have hlim := havg φv (‖v‖ + 1) hφv_cont (by positivity) hφv_bd
      have hcongr : ∀ n,
          (∫⁻ tx : ℝ × Torus1,
            ENNReal.ofReal |nu (fun u => fn n tx.1 (tx.2, u)) v -
              nu (fun u => G tx.1 (tx.2, u)) v| ∂txMeasure) =
          (∫⁻ tx : ℝ × Torus1,
            ENNReal.ofReal |∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * φv w| ∂txMeasure) := by
        intro n
        refine lintegral_congr_ae ?_
        filter_upwards [hfn_ae_slice n] with tx htx
        have h1 := (hnu_bd (fun u => fn n tx.1 (tx.2, u))
          ((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (fun w => hfn_nn n tx.1 (tx.2, w)) htx v).2.2
        have h2 := (hnu_bd (fun u => G tx.1 (tx.2, u))
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (fun w => (hG_bd tx.1 (tx.2, w)).1) (Eventually.of_forall fun w => (hG_bd tx.1 (tx.2, w)).2) v).2.2
        have heq : nu (fun u => fn n tx.1 (tx.2, u)) v - nu (fun u => G tx.1 (tx.2, u)) v =
            ∫ w : Vec3, (fn n tx.1 (tx.2, w) - G tx.1 (tx.2, w)) * φv w := by
          unfold nu
          rw [← integral_sub h1 h2]
          congr 1; ext w; dsimp only [φv]; ring
        rw [heq]
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
      simpa [Function.comp_def, Kn, hcongr] using h1
    have hDCT := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Metric.closedBall (0 : Vec3) R))
      (fun _ : Vec3 => 2 * (R + 1) * W * I1p)
      (F := Kn)
      (f := fun _ => (0 : ℝ))
      (fun n => (hKn_meas n).aestronglyMeasurable)
      (integrableOn_const measure_closedBall_lt_top.ne)
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKn_le n v hv)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1)
      (Eventually.of_forall hKn_tend)
    have hswap : ∀ n,
        (∫⁻ txv in ΩR,
          ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
            nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) =
        ENNReal.ofReal (∫ v in Metric.closedBall (0 : Vec3) R, Kn n v) := by
      intro n
      have hm_diff : Measurable (fun q : (ℝ × Torus1) × Vec3 =>
          ENNReal.ofReal |nu (fun u => fn n q.1.1 (q.1.2, u)) q.2 -
            nu (fun u => G q.1.1 (q.1.2, u)) q.2|) := by
        have h1 := (measurable_nu_planar (hfn_meas n)).comp MeasurableEquiv.prodAssoc.measurable
        have h2 := (measurable_nu_planar hG_meas).comp MeasurableEquiv.prodAssoc.measurable
        exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (h1.sub h2))
      have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
        (volume : Measure Torus1) (volume : Measure Vec3)
      have h1 : (∫⁻ txv in ΩR,
            ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
              nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) =
          ∫⁻ q in (Set.univ : Set (ℝ × Torus1)) ×ˢ Metric.closedBall (0 : Vec3) R,
            ENNReal.ofReal |nu (fun u => fn n q.1.1 (q.1.2, u)) q.2 -
              nu (fun u => G q.1.1 (q.1.2, u)) q.2| ∂(txMeasure.prod volume) := by
        have hΩR_eq : ΩR = (MeasurableEquiv.prodAssoc.symm) ⁻¹' ((Set.univ : Set (ℝ × Torus1)) ×ˢ Metric.closedBall (0 : Vec3) R) := by
          ext ⟨t, x, v⟩; change ‖v‖ ≤ R ↔ (t, x) ∈ Set.univ ∧ v ∈ Metric.closedBall (0 : Vec3) R
          simp [Metric.mem_closedBall, dist_zero_right]
        rw [hΩR_eq]; unfold stMeasure txMeasure
        rw [Measure.volume_eq_prod (α := Torus1) (β := Vec3)]
        exact hmp.symm.setLIntegral_comp_preimage_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding
          (fun q : (ℝ × Torus1) × Vec3 => ENNReal.ofReal |nu (fun u => fn n q.1.1 (q.1.2, u)) q.2 -
            nu (fun u => G q.1.1 (q.1.2, u)) q.2|) _
      rw [h1, ← Measure.prod_restrict, Measure.restrict_univ,
        MeasureTheory.lintegral_prod_symm _ hm_diff.aemeasurable]
      have hKn_int : IntegrableOn (Kn n) (Metric.closedBall (0 : Vec3) R) volume :=
        (integrableOn_const measure_closedBall_lt_top.ne (C := 2 * (R + 1) * W * I1p)).mono'
          (hKn_meas n).aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
            rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
            have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKn_le n v hv)
            rwa [ENNReal.toReal_ofReal (by positivity)] at h2)
      rw [ofReal_integral_eq_lintegral_ofReal hKn_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
      refine setLIntegral_congr_fun measurableSet_closedBall fun v hv => ?_
      dsimp only [Kn]
      rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (hKn_le n v hv) ENNReal.ofReal_lt_top).ne]
    simp_rw [hswap]
    have h0 : Tendsto (fun n => ENNReal.ofReal (∫ v in Metric.closedBall (0 : Vec3) R, Kn n v))
        atTop (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hDCT)
    simpa using h0
  -- Step E2: `fn * nu G → Q⁺(G)` in `L¹` on `ΩR`
  have hfn_nuG_L1 : Tendsto
      (fun n => ∫⁻ txv in ΩR,
        ENNReal.ofReal |fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)
      atTop (nhds 0) := by
    have hdom_tend : Tendsto
        (fun n =>
          ENNReal.ofReal W * (∫⁻ txv in ΩR,
            ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
              nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) +
          (∫⁻ txv : ℝ × Torus1 × Vec3,
            ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
              Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) +
          (∫⁻ txv : ℝ × Torus1 × Vec3,
            ENNReal.ofReal |Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal W * (∫⁻ txv in ΩR,
            ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
              nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)) atTop (nhds 0) := by
        simpa using ENNReal.Tendsto.const_mul hnu_L1_ΩR (Or.inr ENNReal.ofReal_ne_top)
      simpa using (h1.add hQplus_L1).add hQ_L1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_tend
      (fun _ => bot_le) (fun n => ?_)
    have hm1 : Measurable (fun txv : ℝ × Torus1 × Vec3 =>
        ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((measurable_nu_planar (hfn_meas n)).sub (measurable_nu_planar hG_meas)))
    have hm2 : Measurable (fun txv : ℝ × Torus1 × Vec3 =>
        ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((measurable_Qplus_planar (hfn_meas n) (hfn_meas n)).sub (measurable_Qplus_planar hG_meas hG_meas)))
    have hm3 : Measurable (fun txv : ℝ × Torus1 × Vec3 =>
        ENNReal.ofReal |Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_Q_planar (hfn_meas n)))
    calc (∫⁻ txv in ΩR,
            ENNReal.ofReal |fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
              Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure)
        ≤ ∫⁻ txv in ΩR,
            (ENNReal.ofReal W * ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
                nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| +
             ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
                Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| +
             ENNReal.ofReal |Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2|) ∂stMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (hfn_ae_st n)] with txv htxv
          have hfn_leW : fn n txv.1 txv.2 ≤ W := by
            have h1 : 1 ≤ ang txv.2.2 ^ p := Real.one_le_rpow (one_le_ang txv.2.2) (by linarith)
            nlinarith [hfn_nn n txv.1 txv.2]
          rw [← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hQ_eq : fn n txv.1 txv.2 * nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 =
              Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
              Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 := by
            unfold Q; ring
          have hdecomp : fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
              Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 =
              fn n txv.1 txv.2 * (nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
                nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2) +
              (Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
                Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2) -
              Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 := by linarith [hQ_eq]
          rw [hdecomp]
          have h1 := abs_sub_le
            (fn n txv.1 txv.2 * (nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
                nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2) +
              (Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
                Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2))
            0 (Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2)
          have h2 := abs_add_le
            (fn n txv.1 txv.2 * (nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
                nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2))
            (Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
                Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2)
          have h3 : |fn n txv.1 txv.2 * (nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
                nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2)| ≤
              W * |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
                nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| := by
            rw [abs_mul, abs_of_nonneg (hfn_nn n txv.1 txv.2), abs_sub_comm]
            exact mul_le_mul_of_nonneg_right hfn_leW (abs_nonneg _)
          simp only [sub_zero, zero_sub, abs_neg] at h1
          linarith
      _ = ENNReal.ofReal W * (∫⁻ txv in ΩR,
            ENNReal.ofReal |nu (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
              nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) +
          (∫⁻ txv in ΩR,
            ENNReal.ofReal |Qplus (fun u => fn n txv.1 (txv.2.1, u)) (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2 -
              Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) +
          (∫⁻ txv in ΩR,
            ENNReal.ofReal |Q (fun u => fn n txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) := by
          rw [lintegral_add_right _ hm3, lintegral_add_right _ hm2, lintegral_const_mul _ hm1]
      _ ≤ _ := add_le_add (add_le_add le_rfl (setLIntegral_le_lintegral _ _))
          (setLIntegral_le_lintegral _ _)
  -- Step E3: Identify `Q⁺(G) = G * nu G` a.e. on `ΩR` using weak-* test function `ψ = 1_{ΩR} * s * nu G`
  have hQG_eq_Gnu : ∀ᵐ txv ∂stMeasure.restrict ΩR,
      Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 =
      G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 := by
    let s : ℝ × Torus1 × Vec3 → ℝ := fun txv =>
      if G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 ≤
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2
      then 1 else -1
    have hs_meas : Measurable s :=
      Measurable.ite (measurableSet_le (hG_meas.mul (measurable_nu_planar hG_meas))
        (measurable_Qplus_planar hG_meas hG_meas)) measurable_const measurable_const
    have hs_abs : ∀ txv, |s txv| = 1 := fun txv => by
      dsimp only [s]; split_ifs <;> norm_num
    let ψ : ℝ × Torus1 × Vec3 → ℝ :=
      Set.indicator ΩR (fun txv => s txv * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2)
    have hψ_meas : Measurable ψ :=
      (hs_meas.mul (measurable_nu_planar hG_meas)).indicator hΩR_meas
    have hψ_int_st : Integrable ψ stMeasure := by
      have hconst : IntegrableOn (fun _ : ℝ × Torus1 × Vec3 => (R + 1) * W * I1p) ΩR stMeasure :=
        integrableOn_const hΩR_fin.ne
      rw [← integrable_indicator_iff hΩR_meas] at hconst
      refine hconst.mono' hψ_meas.aestronglyMeasurable (Eventually.of_forall fun txv => ?_)
      by_cases hmem : txv ∈ ΩR
      · simp only [ψ, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, hs_abs, one_mul]
        have hbd := hnu_bd (fun u => G txv.1 (txv.2.1, u))
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (fun w => (hG_bd txv.1 (txv.2.1, w)).1) (Eventually.of_forall fun w => (hG_bd txv.1 (txv.2.1, w)).2) txv.2.2
        rw [abs_of_nonneg hbd.1]
        have hvR : ‖txv.2.2‖ ≤ R := hmem
        have hWI : 0 ≤ W * I1p := mul_nonneg hW hI1p_nn
        nlinarith [hbd.2.1]
      · simp [ψ, Set.indicator_of_notMem hmem]
    have hψ_int_on : IntegrableOn ψ (Ioo (0 : ℝ) 1 ×ˢ Set.univ) volume := by
      rwa [IntegrableOn, ← stMeasure_eq_restrict]
    have hlim_weak : Tendsto (fun n => ∫ txv, fn n txv.1 txv.2 * ψ txv ∂stMeasure)
        atTop (nhds (∫ txv, G txv.1 txv.2 * ψ txv ∂stMeasure)) := by
      simpa [stMeasure_eq_restrict] using hweak ψ hψ_int_on
    -- Also `∫ fn * ψ → ∫_{ΩR} Q⁺(G) * s` by `hfn_nuG_L1`
    have hQG_int_ΩR : IntegrableOn
        (fun txv => Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2)
        ΩR stMeasure := by
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hfn_nuG_L1) 1 one_pos
      have hdiff_lt : (∫⁻ txv in ΩR,
          ENNReal.ofReal |fn N txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
            Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) < ⊤ :=
        lt_of_le_of_lt (hN N le_rfl) ENNReal.one_lt_top
      have hfnN_int : IntegrableOn
          (fun txv => fn N txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2) ΩR stMeasure := by
        refine (integrableOn_const hΩR_fin.ne (C := W * ((R + 1) * W * I1p))).mono'
          ((hfn_meas N).mul (measurable_nu_planar hG_meas)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae (hfn_ae_st N), ae_restrict_mem hΩR_meas] with txv htxv hmem
        have hfn_leW : fn N txv.1 txv.2 ≤ W := by
          have h1 : 1 ≤ ang txv.2.2 ^ p := Real.one_le_rpow (one_le_ang txv.2.2) (by linarith)
          nlinarith [hfn_nn N txv.1 txv.2]
        have hbd := hnu_bd (fun u => G txv.1 (txv.2.1, u))
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (fun w => (hG_bd txv.1 (txv.2.1, w)).1) (Eventually.of_forall fun w => (hG_bd txv.1 (txv.2.1, w)).2) txv.2.2
        rw [Real.norm_of_nonneg (mul_nonneg (hfn_nn N txv.1 txv.2) hbd.1)]
        have hvR : ‖txv.2.2‖ ≤ R := hmem
        have hWI : 0 ≤ W * I1p := mul_nonneg hW hI1p_nn
        exact mul_le_mul hfn_leW (by nlinarith [hbd.2.1]) hbd.1 hW
      have hdiff_int : IntegrableOn
          (fun txv => fn N txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
            Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2) ΩR stMeasure := by
        refine ⟨(((hfn_meas N).mul (measurable_nu_planar hG_meas)).sub
          (measurable_Qplus_planar hG_meas hG_meas)).aestronglyMeasurable, ?_⟩
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hdiff_lt
      exact (hfnN_int.sub hdiff_int).congr (Eventually.of_forall fun txv => by dsimp only [Pi.sub_apply]; ring)
    have hlim_Qplus : Tendsto (fun n => ∫ txv, fn n txv.1 txv.2 * ψ txv ∂stMeasure)
        atTop (nhds (∫ txv in ΩR,
          Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv ∂stMeasure)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hfn_nuG_L1) (ENNReal.ofReal (δ / 2))
        (ENNReal.ofReal_pos.mpr (half_pos hδ))
      refine ⟨N, fun n hn => ?_⟩
      have hfn_int_ΩR : IntegrableOn
          (fun txv => fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv) ΩR stMeasure := by
        refine (integrableOn_const hΩR_fin.ne (C := W * ((R + 1) * W * I1p))).mono'
          (((hfn_meas n).mul (measurable_nu_planar hG_meas)).mul hs_meas).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae (hfn_ae_st n), ae_restrict_mem hΩR_meas] with txv htxv hmem
        have hfn_leW : fn n txv.1 txv.2 ≤ W := by
          have h1 : 1 ≤ ang txv.2.2 ^ p := Real.one_le_rpow (one_le_ang txv.2.2) (by linarith)
          nlinarith [hfn_nn n txv.1 txv.2]
        have hbd := hnu_bd (fun u => G txv.1 (txv.2.1, u))
          (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          (fun w => (hG_bd txv.1 (txv.2.1, w)).1) (Eventually.of_forall fun w => (hG_bd txv.1 (txv.2.1, w)).2) txv.2.2
        rw [Real.norm_eq_abs, abs_mul, hs_abs, mul_one, abs_of_nonneg (mul_nonneg (hfn_nn n txv.1 txv.2) hbd.1)]
        have hvR : ‖txv.2.2‖ ≤ R := hmem
        have hWI : 0 ≤ W * I1p := mul_nonneg hW hI1p_nn
        exact mul_le_mul hfn_leW (by nlinarith [hbd.2.1]) hbd.1 hW
      have hQGs_int : IntegrableOn
          (fun txv => Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv)
          ΩR stMeasure := by
        refine hQG_int_ΩR.norm.mono'
          ((measurable_Qplus_planar hG_meas hG_meas).mul hs_meas).aestronglyMeasurable
          (Eventually.of_forall fun txv => by simp [Real.norm_eq_abs, hs_abs])
      have hrew : (∫ txv, fn n txv.1 txv.2 * ψ txv ∂stMeasure) =
          ∫ txv in ΩR, fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv ∂stMeasure := by
        rw [← integral_indicator hΩR_meas]
        congr 1; ext txv
        by_cases hmem : txv ∈ ΩR <;> simp [ψ, hmem]; ring
      rw [Real.dist_eq, hrew, ← integral_sub hfn_int_ΩR hQGs_int]
      have habs_int : IntegrableOn
          (fun txv => |fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
            Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2|) ΩR stMeasure := by
        refine ⟨(continuous_abs.measurable.comp (((hfn_meas n).mul (measurable_nu_planar hG_meas)).sub
          (measurable_Qplus_planar hG_meas hG_meas))).aestronglyMeasurable, ?_⟩
        have hlt := lt_of_le_of_lt (hN n hn) ENNReal.ofReal_lt_top
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_abs] using hlt
      calc |∫ txv in ΩR,
              (fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv -
               Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv) ∂stMeasure|
          ≤ ∫ txv in ΩR,
              |fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv -
               Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv| ∂stMeasure :=
            abs_integral_le_integral_abs
        _ = ∫ txv in ΩR,
              |fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
               Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure := by
            congr 1; ext txv; rw [← sub_mul, abs_mul, hs_abs, mul_one]
        _ ≤ δ / 2 := by
            have hle := hN n hn
            rw [← ofReal_integral_eq_lintegral_ofReal habs_int (Eventually.of_forall fun _ => abs_nonneg _)] at hle
            exact (ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le).mp hle
        _ < δ := half_lt_self hδ
    have heq_int := tendsto_nhds_unique hlim_Qplus hlim_weak
    have hG_int_ΩR : IntegrableOn
        (fun txv => G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv) ΩR stMeasure := by
      refine (integrableOn_const hΩR_fin.ne (C := W * ((R + 1) * W * I1p))).mono'
        ((hG_meas.mul (measurable_nu_planar hG_meas)).mul hs_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hΩR_meas] with txv hmem
      have hG_leW : G txv.1 txv.2 ≤ W := by
        have h1 : 1 ≤ ang txv.2.2 ^ p := Real.one_le_rpow (one_le_ang txv.2.2) (by linarith)
        nlinarith [(hG_bd txv.1 txv.2).1, (hG_bd txv.1 txv.2).2]
      have hbd := hnu_bd (fun u => G txv.1 (txv.2.1, u))
        (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (fun w => (hG_bd txv.1 (txv.2.1, w)).1) (Eventually.of_forall fun w => (hG_bd txv.1 (txv.2.1, w)).2) txv.2.2
      rw [Real.norm_eq_abs, abs_mul, hs_abs, mul_one, abs_of_nonneg (mul_nonneg (hG_bd txv.1 txv.2).1 hbd.1)]
      have hvR : ‖txv.2.2‖ ≤ R := hmem
      have hWI : 0 ≤ W * I1p := mul_nonneg hW hI1p_nn
      exact mul_le_mul hG_leW (by nlinarith [hbd.2.1]) hbd.1 hW
    have hQGs_int : IntegrableOn
        (fun txv => Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv)
        ΩR stMeasure :=
      hQG_int_ΩR.norm.mono' ((measurable_Qplus_planar hG_meas hG_meas).mul hs_meas).aestronglyMeasurable
        (Eventually.of_forall fun txv => by simp [Real.norm_eq_abs, hs_abs])
    have hG_rew : (∫ txv, G txv.1 txv.2 * ψ txv ∂stMeasure) =
        ∫ txv in ΩR, G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv ∂stMeasure := by
      rw [← integral_indicator hΩR_meas]
      congr 1; ext txv; by_cases hmem : txv ∈ ΩR <;> simp [ψ, hmem]; ring
    have habs_zero : (∫ txv in ΩR,
        |Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
         G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) = 0 := by
      have h1 : (fun txv => |Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
          G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2|) =
        (fun txv => Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv -
          G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 * s txv) := by
        ext txv; dsimp only [s]; split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
        · push Not at h; rw [abs_of_neg (sub_neg.mpr h)]; ring
      rw [h1, integral_sub hQGs_int hG_int_ΩR, ← hG_rew, heq_int, sub_self]
    have hdiff_abs_int : IntegrableOn
        (fun txv => |Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
         G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2|) ΩR stMeasure := by
      have hGnu_int : IntegrableOn
          (fun txv => G txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2) ΩR stMeasure :=
        hG_int_ΩR.norm.mono' (hG_meas.mul (measurable_nu_planar hG_meas)).aestronglyMeasurable
          (Eventually.of_forall fun txv => by simp [Real.norm_eq_abs, hs_abs])
      exact (hQG_int_ΩR.sub hGnu_int).abs
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hdiff_abs_int).mp habs_zero
    filter_upwards [hae0] with txv htxv
    simp only [Pi.zero_apply] at htxv
    exact sub_eq_zero.mp (abs_eq_zero.mp htxv)
  -- Hence `∫⁻_{ΩR} |fn - G| * nu G → 0`
  have hdiff_nuG_L1 : Tendsto
      (fun n => ∫⁻ txv in ΩR,
        ENNReal.ofReal (|fn n txv.1 txv.2 - G txv.1 txv.2| *
          nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2) ∂stMeasure)
      atTop (nhds 0) := by
    have hcongr : ∀ n,
        (∫⁻ txv in ΩR,
          ENNReal.ofReal (|fn n txv.1 txv.2 - G txv.1 txv.2| *
            nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2) ∂stMeasure) =
        (∫⁻ txv in ΩR,
          ENNReal.ofReal |fn n txv.1 txv.2 * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 -
            Qplus (fun u => G txv.1 (txv.2.1, u)) (fun u => G txv.1 (txv.2.1, u)) txv.2.2| ∂stMeasure) := by
      intro n
      refine lintegral_congr_ae ?_
      filter_upwards [hQG_eq_Gnu] with txv htxv
      have hnu_nn : 0 ≤ nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 :=
        integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hG_bd txv.1 (txv.2.1, w)).1
      rw [htxv, ← sub_mul, abs_mul, abs_of_nonneg hnu_nn]
    simp_rw [hcongr]; exact hfn_nuG_L1
  -- Step E4: Pick `κ > 0` so `2 W * stMeasure {txv ∈ ΩR | 0 < nu G txv ∧ nu G txv < κ} ≤ r / 4`
  let Ssmall : ℕ → Set (ℝ × Torus1 × Vec3) := fun m =>
    ΩR ∩ {txv | 0 < nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 ∧
      nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 < 1 / ((m : ℝ) + 1)}
  have hSsmall_meas : ∀ m, MeasurableSet (Ssmall m) := fun m =>
    hΩR_meas.inter ((measurableSet_lt measurable_const (measurable_nu_planar hG_meas)).inter
      (measurableSet_lt (measurable_nu_planar hG_meas) measurable_const))
  have hSsmall_anti : Antitone Ssmall := fun m1 m2 hm txv htxv =>
    ⟨htxv.1, htxv.2.1, lt_of_lt_of_le htxv.2.2 (by gcongr)⟩
  have hSsmall_inter : (⋂ m : ℕ, Ssmall m) = ∅ := by
    ext txv; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    by_cases hmem : txv ∈ ΩR
    · by_cases hpos : 0 < nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2
      · obtain ⟨m, hm⟩ := exists_nat_gt (nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2)⁻¹
        refine ⟨m, fun h => ?_⟩
        have h1 : (nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2)⁻¹ < (m : ℝ) + 1 := by linarith
        have h2 : 1 / ((m : ℝ) + 1) < nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 := by
          rw [div_lt_iff₀ (by positivity)]
          have h3 := mul_lt_mul_of_pos_left h1 hpos
          rw [mul_inv_cancel₀ hpos.ne'] at h3
          linarith
        linarith [h.2.2]
      · exact ⟨0, fun h => hpos h.2.1⟩
    · exact ⟨0, fun h => hmem h.1⟩
  have hSsmall_tend : Tendsto (fun m => stMeasure (Ssmall m)) atTop (nhds 0) := by
    have h := tendsto_measure_iInter_atTop (fun m => (hSsmall_meas m).nullMeasurableSet)
      hSsmall_anti ⟨0, (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hΩR_fin).ne⟩
    rw [hSsmall_inter, measure_empty] at h
    exact h
  obtain ⟨m0, hm0⟩ := (ENNReal.tendsto_atTop_zero.mp hSsmall_tend)
    (ENNReal.ofReal (r / (8 * (W + 1)))) (ENNReal.ofReal_pos.mpr (by positivity))
  let κ : ℝ := 1 / ((m0 : ℝ) + 1)
  have hκ_pos : 0 < κ := by positivity
  have hsmall_bd : ENNReal.ofReal (2 * W) * stMeasure (Ssmall m0) ≤ ENNReal.ofReal (r / 4) := by
    calc ENNReal.ofReal (2 * W) * stMeasure (Ssmall m0)
        ≤ ENNReal.ofReal (2 * (W + 1)) * ENNReal.ofReal (r / (8 * (W + 1))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (hm0 m0 le_rfl)
      _ = ENNReal.ofReal (2 * (W + 1) * (r / (8 * (W + 1)))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (r / 4) := by congr 1; field_simp; ring
  -- Pick `N1` for `{κ ≤ nu G}` part (`≤ r / 4`) and `N2` for `Z0` part (`≤ r / 4`)
  obtain ⟨N1, hN1⟩ := (ENNReal.tendsto_atTop_zero.mp hdiff_nuG_L1)
    (ENNReal.ofReal (κ * (r / 4))) (ENNReal.ofReal_pos.mpr (by positivity))
  have havg1 := havg (fun _ => (1 : ℝ)) 1 continuous_const zero_le_one
    (fun v => by simpa using one_le_ang v)
  obtain ⟨N2, hN2⟩ := (ENNReal.tendsto_atTop_zero.mp havg1)
    (ENNReal.ofReal (r / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨max N1 N2, fun n hn => le_trans ?_ hr_le⟩
  -- Split `stMeasure` into 4 regions:
  -- 1. `{R ≤ ‖v‖}` (tail `≤ r / 4`)
  -- 2. `ΩR ∩ {nu G ≥ κ}` (`≤ κ⁻¹ * ∫⁻_{ΩR} |fn - G| * nu G ≤ r / 4`)
  -- 3. `Ssmall m0 = ΩR ∩ {0 < nu G < κ}` (`≤ 2 W * stMeasure (Ssmall m0) ≤ r / 4`)
  -- 4. `ΩR ∩ {nu G = 0} ⊆ {tx ∈ Z0}` (`≤ ∫⁻_{tx} |∫ (fn - G) * 1| ≤ r / 4`)
  let A_tail : Set (ℝ × Torus1 × Vec3) := {txv | R ≤ ‖txv.2.2‖}
  let A_big : Set (ℝ × Torus1 × Vec3) := ΩR ∩ {txv | κ ≤ nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2}
  let A_zero : Set (ℝ × Torus1 × Vec3) := ΩR ∩ {txv | nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 = 0}
  have hcover : (Set.univ : Set (ℝ × Torus1 × Vec3)) ⊆ A_tail ∪ A_big ∪ Ssmall m0 ∪ A_zero := by
    intro txv _
    rcases le_or_gt R ‖txv.2.2‖ with hR' | hR'
    · exact Or.inl (Or.inl (Or.inl hR'))
    · have hmem : txv ∈ ΩR := le_of_lt hR'
      have hnu_nn : 0 ≤ nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 :=
        integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hG_bd txv.1 (txv.2.1, w)).1
      rcases eq_or_lt_of_le hnu_nn with h0 | hpos
      · exact Or.inr ⟨hmem, h0.symm⟩
      · rcases le_or_gt κ (nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2) with hκ' | hκ'
        · exact Or.inl (Or.inl (Or.inr ⟨hmem, hκ'⟩))
        · exact Or.inl (Or.inr ⟨hmem, hpos, hκ'⟩)
  -- Bound 1: tail
  have hb_tail : (∫⁻ txv in A_tail, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
      ENNReal.ofReal (r / 4) := by
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have hA_eq : A_tail = (MeasurableEquiv.prodAssoc.symm) ⁻¹' ((Set.univ : Set (ℝ × Torus1)) ×ˢ {v : Vec3 | R ≤ ‖v‖}) := by
      ext ⟨t, x, v⟩; change R ≤ ‖v‖ ↔ (t, x) ∈ Set.univ ∧ R ≤ ‖v‖; simp
    have h1 : (∫⁻ txv in A_tail, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
        ∫⁻ txv in A_tail, ENNReal.ofReal (2 * W * ang txv.2.2 ^ (1 - p)) ∂stMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (hfn_ae_st n)] with txv htxv
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < ang txv.2.2 ^ p := Real.rpow_pos_of_pos (ang_pos txv.2.2) p
      have hfn_le : fn n txv.1 txv.2 ≤ W * ang txv.2.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
      have hG_le : G txv.1 txv.2 ≤ W * ang txv.2.2 ^ (-p) := by
        rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith [(hG_bd txv.1 txv.2).2]
      have hle : ang txv.2.2 ^ (-p) ≤ ang txv.2.2 ^ (1 - p) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_ang txv.2.2) (by linarith)
      rw [abs_le]
      exact ⟨by nlinarith [hfn_nn n txv.1 txv.2, (hG_bd txv.1 txv.2).1],
             by nlinarith [hfn_nn n txv.1 txv.2, (hG_bd txv.1 txv.2).1]⟩
    refine le_trans h1 ?_
    have h2 : (∫⁻ txv in A_tail, ENNReal.ofReal (2 * W * ang txv.2.2 ^ (1 - p)) ∂stMeasure) =
        ∫⁻ q in (Set.univ : Set (ℝ × Torus1)) ×ˢ {v : Vec3 | R ≤ ‖v‖},
          ENNReal.ofReal (2 * W * ang q.2 ^ (1 - p)) ∂(txMeasure.prod volume) := by
      rw [hA_eq]; unfold stMeasure txMeasure
      rw [Measure.volume_eq_prod (α := Torus1) (β := Vec3)]
      exact hmp.symm.setLIntegral_comp_preimage_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding
        (fun q : (ℝ × Torus1) × Vec3 => ENNReal.ofReal (2 * W * ang q.2 ^ (1 - p))) _
    rw [h2, ← Measure.prod_restrict, Measure.restrict_univ,
      MeasureTheory.lintegral_prod (f := fun q : (ℝ × Torus1) × Vec3 => ENNReal.ofReal (2 * W * ang q.2 ^ (1 - p)))
        (ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_ang.comp measurable_snd).pow_const (1 - p)))).aemeasurable]
    dsimp only
    rw [lintegral_const, txMeasure_univ, mul_one,
      ← ofReal_integral_eq_lintegral_ofReal (hint_1mp.const_mul (2 * W)).integrableOn
        (Eventually.of_forall fun v => mul_nonneg (by positivity) (Real.rpow_nonneg (ang_pos v).le _)),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal htail_R
  -- Bound 2: `A_big`
  have hb_big : (∫⁻ txv in A_big, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
      ENNReal.ofReal (r / 4) := by
    have h1 : (∫⁻ txv in A_big, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
        ENNReal.ofReal κ⁻¹ * (∫⁻ txv in ΩR,
          ENNReal.ofReal (|fn n txv.1 txv.2 - G txv.1 txv.2| *
            nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2) ∂stMeasure) := by
      have hm_prod : Measurable (fun txv : ℝ × Torus1 × Vec3 =>
          ENNReal.ofReal (|fn n txv.1 txv.2 - G txv.1 txv.2| *
            nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2)) :=
        ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp ((hfn_meas n).sub hG_meas)).mul
          (measurable_nu_planar hG_meas))
      rw [← lintegral_const_mul _ hm_prod]
      refine le_trans ?_ (lintegral_mono_set (s := A_big) (t := ΩR) Set.inter_subset_left)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hΩR_meas.inter (measurableSet_le measurable_const (measurable_nu_planar hG_meas)))] with txv htxv
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := htxv.2
      have h3 : |fn n txv.1 txv.2 - G txv.1 txv.2| * κ ≤
          |fn n txv.1 txv.2 - G txv.1 txv.2| * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2 :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      calc |fn n txv.1 txv.2 - G txv.1 txv.2|
          = κ⁻¹ * (|fn n txv.1 txv.2 - G txv.1 txv.2| * κ) := by field_simp
        _ ≤ κ⁻¹ * (|fn n txv.1 txv.2 - G txv.1 txv.2| * nu (fun u => G txv.1 (txv.2.1, u)) txv.2.2) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hκ_pos.le)
    calc (∫⁻ txv in A_big, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure)
        ≤ ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (κ * (r / 4)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (hN1 n (le_trans (le_max_left N1 N2) hn)) bot_le)
      _ = ENNReal.ofReal (κ⁻¹ * (κ * (r / 4))) := (ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)).symm
      _ = ENNReal.ofReal (r / 4) := by congr 1; field_simp
  -- Bound 3: `Ssmall m0`
  have hb_small : (∫⁻ txv in Ssmall m0, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
      ENNReal.ofReal (r / 4) := by
    calc (∫⁻ txv in Ssmall m0, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure)
        ≤ ∫⁻ _txv in Ssmall m0, ENNReal.ofReal (2 * W) ∂stMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (hfn_ae_st n)] with txv htxv
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ ang txv.2.2 ^ p := Real.one_le_rpow (one_le_ang txv.2.2) (by linarith)
          have hfn_leW : fn n txv.1 txv.2 ≤ W := by nlinarith [hfn_nn n txv.1 txv.2]
          have hG_leW : G txv.1 txv.2 ≤ W := by nlinarith [(hG_bd txv.1 txv.2).1, (hG_bd txv.1 txv.2).2]
          rw [abs_le]
          exact ⟨by linarith [hfn_nn n txv.1 txv.2], by linarith [(hG_bd txv.1 txv.2).1]⟩
      _ = ENNReal.ofReal (2 * W) * stMeasure (Ssmall m0) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (r / 4) := hsmall_bd
  -- Bound 4: `A_zero`
  have hb_zero : (∫⁻ txv in A_zero, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
      ENNReal.ofReal (r / 4) := by
    have hsub : A_zero ⊆ (MeasurableEquiv.prodAssoc.symm) ⁻¹' (Z0 ×ˢ (Set.univ : Set Vec3)) := by
      intro txv htxv
      exact ⟨(hnuG_eq_zero_iff (txv.1, txv.2.1) txv.2.2).mp htxv.2, Set.mem_univ _⟩
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have h1 : (∫⁻ txv in A_zero, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
        ∫⁻ q in Z0 ×ˢ (Set.univ : Set Vec3),
          ENNReal.ofReal |fn n q.1.1 (q.1.2, q.2) - G q.1.1 (q.1.2, q.2)| ∂(txMeasure.prod volume) := by
      refine le_trans (lintegral_mono_set hsub) ?_
      unfold stMeasure txMeasure
      rw [Measure.volume_eq_prod (α := Torus1) (β := Vec3)]
      exact le_of_eq (hmp.symm.setLIntegral_comp_preimage_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding
        (fun q : (ℝ × Torus1) × Vec3 => ENNReal.ofReal |fn n q.1.1 (q.1.2, q.2) - G q.1.1 (q.1.2, q.2)|) _)
    refine le_trans h1 ?_
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hm_abs : Measurable (fun q : (ℝ × Torus1) × Vec3 =>
        ENNReal.ofReal |fn n q.1.1 (q.1.2, q.2) - G q.1.1 (q.1.2, q.2)|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (((hfn_meas n).comp MeasurableEquiv.prodAssoc.measurable).sub
          (hG_meas.comp MeasurableEquiv.prodAssoc.measurable)))
    rw [MeasureTheory.lintegral_prod _ hm_abs.aemeasurable]
    have h2 : (∫⁻ tx in Z0, ∫⁻ v : Vec3,
          ENNReal.ofReal |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)| ∂volume ∂txMeasure) ≤
        ∫⁻ tx : ℝ × Torus1,
          ENNReal.ofReal |∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (1 : ℝ)| ∂txMeasure := by
      refine le_trans ?_ (setLIntegral_le_lintegral Z0 _)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hZ0_meas, ae_restrict_of_ae (hfn_ae_slice n)] with tx htx_Z0 htx_bd
      have hG0 : (fun v : Vec3 => G tx.1 (tx.2, v)) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun v => (hG_bd tx.1 (tx.2, v)).1) (hG_int_slice tx)).mp htx_Z0
      have hfn_int : Integrable (fun v : Vec3 => fn n tx.1 (tx.2, v)) volume := by
        refine (hint_1mp.const_mul W).mono'
          ((hfn_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
        filter_upwards [htx_bd] with v hv
        rw [Real.norm_of_nonneg (hfn_nn n tx.1 (tx.2, v))]
        have hpos : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
        have hle1 : fn n tx.1 (tx.2, v) ≤ W * ang v ^ (-p) := by
          rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
        have hle2 : ang v ^ (-p) ≤ ang v ^ (1 - p) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (by linarith)
        nlinarith
      have hcongr : (∫⁻ v : Vec3, ENNReal.ofReal |fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)|) =
          ∫⁻ v : Vec3, ENNReal.ofReal (fn n tx.1 (tx.2, v)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG0] with v hv
        simp [hv, abs_of_nonneg (hfn_nn n tx.1 (tx.2, v))]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hfn_int (Eventually.of_forall fun v => hfn_nn n tx.1 (tx.2, v))]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (∫ v : Vec3, (fn n tx.1 (tx.2, v) - G tx.1 (tx.2, v)) * (1 : ℝ)) =
          ∫ v : Vec3, fn n tx.1 (tx.2, v) := by
        refine integral_congr_ae ?_
        filter_upwards [hG0] with v hv; simp [hv]
      rw [heq, abs_of_nonneg (integral_nonneg fun v => hfn_nn n tx.1 (tx.2, v))]
    exact le_trans h2 (hN2 n (le_trans (le_max_right N1 N2) hn))
  -- Combine all 4 regions!
  rw [← setLIntegral_univ]
  calc (∫⁻ txv in Set.univ, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure)
      ≤ ∫⁻ txv in A_tail ∪ A_big ∪ Ssmall m0 ∪ A_zero,
          ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure :=
        lintegral_mono_set hcover
    _ ≤ (∫⁻ txv in A_tail, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) +
        (∫⁻ txv in A_big, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) +
        (∫⁻ txv in Ssmall m0, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) +
        (∫⁻ txv in A_zero, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) := by
        have h12 := lintegral_union_le (μ := stMeasure)
          (fun txv => ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2|) A_tail A_big
        have h123 := lintegral_union_le (μ := stMeasure)
          (fun txv => ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2|) (A_tail ∪ A_big) (Ssmall m0)
        have h1234 := lintegral_union_le (μ := stMeasure)
          (fun txv => ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2|) (A_tail ∪ A_big ∪ Ssmall m0) A_zero
        exact le_trans h1234 (add_le_add (le_trans h123 (add_le_add h12 le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) +
        ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) :=
        add_le_add (add_le_add (add_le_add hb_tail hb_big) hb_small) hb_zero
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### Helper F: Zero dissipation implies local Maxwellian a.e. -/

/-- Measurability of `dissipTerm : ℝ × ℝ → ℝ≥0∞`. -/
private lemma measurable_dissipTerm :
    Measurable (fun p : ℝ × ℝ => dissipTerm p.1 p.2) := by
  unfold dissipTerm
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  have h3 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) * Real.log (p.1 / p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const h3)

/-- Lower semicontinuity of `dissipTerm` on `[0, ∞)²` along arbitrary nonnegative sequences. -/
private lemma dissipTerm_lsc_nonneg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    {yn zn : ℕ → ℝ} (hyn : ∀ n, 0 ≤ yn n) (hzn : ∀ n, 0 ≤ zn n)
    (hy_lim : Tendsto yn atTop (nhds y)) (hz_lim : Tendsto zn atTop (nhds z)) :
    dissipTerm y z ≤ liminf (fun n => dissipTerm (yn n) (zn n)) atTop := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rcases eq_or_lt_of_le hz with rfl | hzpos
    · simp [dissipTerm]
    · -- `y = 0, z > 0`: `dissipTerm 0 z = ⊤`, and `dissipTerm (yn n) (zn n) → ⊤`
      have htop : dissipTerm 0 z = ⊤ := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.2]), ite_eq_left (Or.inl le_rfl)]
      rw [htop, top_le_iff]
      have hlim_top : Tendsto (fun n => dissipTerm (yn n) (zn n)) atTop (nhds ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro M
        have hpos_z : ∀ᶠ n in atTop, z / 2 < zn n :=
          hz_lim.eventually (Ioi_mem_nhds (half_lt_self hzpos))
        have hsmall_y : ∀ᶠ n in atTop, yn n < min (z / 4) ((z / 2) * Real.exp (-(4 * (M : ℝ) / z + 1))) :=
          hy_lim.eventually (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
        filter_upwards [hpos_z, hsmall_y] with n hzn_gt hyn_lt
        rcases eq_or_lt_of_le (hyn n) with hyn0 | hyn_pos
        · have hd : dissipTerm (yn n) (zn n) = ⊤ := by
            unfold dissipTerm
            rw [ite_eq_right (by intro h; linarith [h.2, hzn_gt]),
              ite_eq_left (Or.inl hyn0.symm.le)]
          rw [hd]; exact ENNReal.coe_lt_top
        · have hzn_pos : 0 < zn n := lt_trans (half_pos hzpos) hzn_gt
          have hd : dissipTerm (yn n) (zn n) =
              ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) := by
            unfold dissipTerm
            rw [ite_eq_right (by intro h; linarith [h.1]),
              ite_eq_right (by intro h; rcases h with h | h <;> linarith)]
          rw [hd]
          have h1 : yn n / zn n < Real.exp (-(4 * (M : ℝ) / z + 1)) := by
            rw [div_lt_iff₀ hzn_pos]
            calc yn n < (z / 2) * Real.exp (-(4 * (M : ℝ) / z + 1)) := lt_of_lt_of_le hyn_lt (min_le_right _ _)
              _ < zn n * Real.exp (-(4 * (M : ℝ) / z + 1)) :=
                mul_lt_mul_of_pos_right hzn_gt (Real.exp_pos _)
              _ = Real.exp (-(4 * (M : ℝ) / z + 1)) * zn n := mul_comm _ _
          have hlog : Real.log (yn n / zn n) < -(4 * (M : ℝ) / z + 1) := by
            calc Real.log (yn n / zn n) < Real.log (Real.exp (-(4 * (M : ℝ) / z + 1))) :=
                  Real.log_lt_log (div_pos hyn_pos hzn_pos) h1
              _ = -(4 * (M : ℝ) / z + 1) := Real.log_exp _
          have hsub : zn n - yn n > z / 4 := by
            have := lt_of_lt_of_le hyn_lt (min_le_left _ _)
            linarith
          have hval : (M : ℝ) < (yn n - zn n) * Real.log (yn n / zn n) := by
            have hprod : (z / 4) * (4 * (M : ℝ) / z + 1) < (zn n - yn n) * (-Real.log (yn n / zn n)) :=
              mul_lt_mul'' hsub (by linarith) (by positivity) (by positivity)
            have hsimp : (z / 4) * (4 * (M : ℝ) / z + 1) = (M : ℝ) + z / 4 := by field_simp
            nlinarith
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg])).mpr hval
      exact le_antisymm le_top (by simpa using hlim_top.liminf_eq.ge)
  · rcases eq_or_lt_of_le hz with rfl | hzpos
    · -- `y > 0, z = 0`: symmetric
      have hsymm : ∀ a b : ℝ, dissipTerm a b = dissipTerm b a := by
        intro a b; unfold dissipTerm
        by_cases h1 : a = 0 ∧ b = 0
        · simp [h1.1, h1.2]
        · have h1' : ¬ (b = 0 ∧ a = 0) := fun h => h1 ⟨h.2, h.1⟩
          rw [ite_eq_right h1, ite_eq_right h1']
          by_cases h2 : a ≤ 0 ∨ b ≤ 0
          · have h2' : b ≤ 0 ∨ a ≤ 0 := h2.symm
            rw [ite_eq_left h2, ite_eq_left h2']
          · have h2' : ¬ (b ≤ 0 ∨ a ≤ 0) := fun h => h2 h.symm
            rw [ite_eq_right h2, ite_eq_right h2']
            push_neg at h2
            congr 1
            rw [Real.log_div h2.1.ne' h2.2.ne', Real.log_div h2.2.ne' h2.1.ne']
            ring
      rw [hsymm]; simp_rw [hsymm (yn _) (zn _)]
      have htop : dissipTerm 0 y = ⊤ := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.2]), ite_eq_left (Or.inl le_rfl)]
      rw [htop, top_le_iff]
      have hlim_top : Tendsto (fun n => dissipTerm (zn n) (yn n)) atTop (nhds ⊤) := by
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro M
        have hpos_y : ∀ᶠ n in atTop, y / 2 < yn n :=
          hy_lim.eventually (Ioi_mem_nhds (half_lt_self hypos))
        have hsmall_z : ∀ᶠ n in atTop, zn n < min (y / 4) ((y / 2) * Real.exp (-(4 * (M : ℝ) / y + 1))) :=
          hz_lim.eventually (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
        filter_upwards [hpos_y, hsmall_z] with n hyn_gt hzn_lt
        rcases eq_or_lt_of_le (hzn n) with hzn0 | hzn_pos
        · have hd : dissipTerm (zn n) (yn n) = ⊤ := by
            unfold dissipTerm
            rw [ite_eq_right (by intro h; linarith [h.2, hyn_gt]),
              ite_eq_left (Or.inl hzn0.symm.le)]
          rw [hd]; exact ENNReal.coe_lt_top
        · have hyn_pos : 0 < yn n := lt_trans (half_pos hypos) hyn_gt
          have hd : dissipTerm (zn n) (yn n) =
              ENNReal.ofReal ((zn n - yn n) * Real.log (zn n / yn n)) := by
            unfold dissipTerm
            rw [ite_eq_right (by intro h; linarith [h.1]),
              ite_eq_right (by intro h; rcases h with h | h <;> linarith)]
          rw [hd]
          have h1 : zn n / yn n < Real.exp (-(4 * (M : ℝ) / y + 1)) := by
            rw [div_lt_iff₀ hyn_pos]
            calc zn n < (y / 2) * Real.exp (-(4 * (M : ℝ) / y + 1)) := lt_of_lt_of_le hzn_lt (min_le_right _ _)
              _ < yn n * Real.exp (-(4 * (M : ℝ) / y + 1)) :=
                mul_lt_mul_of_pos_right hyn_gt (Real.exp_pos _)
              _ = Real.exp (-(4 * (M : ℝ) / y + 1)) * yn n := mul_comm _ _
          have hlog : Real.log (zn n / yn n) < -(4 * (M : ℝ) / y + 1) := by
            calc Real.log (zn n / yn n) < Real.log (Real.exp (-(4 * (M : ℝ) / y + 1))) :=
                  Real.log_lt_log (div_pos hzn_pos hyn_pos) h1
              _ = -(4 * (M : ℝ) / y + 1) := Real.log_exp _
          have hsub : yn n - zn n > y / 4 := by
            have := lt_of_lt_of_le hzn_lt (min_le_left _ _)
            linarith
          have hval : (M : ℝ) < (zn n - yn n) * Real.log (zn n / yn n) := by
            have hprod : (y / 4) * (4 * (M : ℝ) / y + 1) < (yn n - zn n) * (-Real.log (zn n / yn n)) :=
              mul_lt_mul'' hsub (by linarith) (by positivity) (by positivity)
            have hsimp : (y / 4) * (4 * (M : ℝ) / y + 1) = (M : ℝ) + y / 4 := by field_simp
            nlinarith
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [M.coe_nonneg])).mpr hval
      exact le_antisymm le_top (by simpa using hlim_top.liminf_eq.ge)
    · -- `y > 0, z > 0`: eventually `yn n > 0` and `zn n > 0`, so `dissipTerm` converges
      have hev : ∀ᶠ n in atTop,
          dissipTerm (yn n) (zn n) = ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)) := by
        filter_upwards [hy_lim.eventually (Ioi_mem_nhds hypos), hz_lim.eventually (Ioi_mem_nhds hzpos)]
          with n h1 h2
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.1]),
          ite_eq_right (by intro h; rcases h with h | h <;> linarith)]
      have htend : Tendsto (fun n => ENNReal.ofReal ((yn n - zn n) * Real.log (yn n / zn n)))
          atTop (nhds (ENNReal.ofReal ((y - z) * Real.log (y / z)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((hy_lim.sub hz_lim).mul ((Real.continuousAt_log (div_pos hypos hzpos).ne').tendsto.comp
            (hy_lim.div hz_lim hzpos.ne')))
      have hd_yz : dissipTerm y z = ENNReal.ofReal ((y - z) * Real.log (y / z)) := by
        unfold dissipTerm
        rw [ite_eq_right (by intro h; linarith [h.1]),
          ite_eq_right (by intro h; rcases h with h | h <;> linarith)]
      rw [hd_yz, (htend.congr' (hev.mono fun _ h => h.symm)).liminf_eq]

/-- If `y, z ≥ 0` and `dissipTerm y z = 0`, then `y = z`. -/
private lemma eq_of_dissipTerm_eq_zero {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h0 : dissipTerm y z = 0) : y = z := by
  unfold dissipTerm at h0
  by_cases h1 : y = 0 ∧ z = 0
  · exact h1.1.trans h1.2.symm
  · rw [ite_eq_right h1] at h0
    by_cases h2 : y ≤ 0 ∨ z ≤ 0
    · rw [ite_eq_left h2] at h0; exact absurd h0 ENNReal.top_ne_zero
    · rw [ite_eq_right h2] at h0
      push_neg at h2
      have hle : (y - z) * Real.log (y / z) ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
      rcases lt_trichotomy y z with hlt | heq | hgt
      · have hlog : Real.log (y / z) < 0 := Real.log_neg (div_pos h2.1 h2.2) ((div_lt_one h2.2).mpr hlt)
        nlinarith
      · exact heq
      · have hlog : 0 < Real.log (y / z) := Real.log_pos ((one_lt_div h2.2).mpr hgt)
        nlinarith

/-- If a bounded measurable function `h : Vec3 → ℝ` satisfies `∫ h * φ = 0` for all continuous
compactly supported `φ : Vec3 → ℝ`, then `h =ᵐ 0`. -/
private lemma ae_eq_zero_of_forall_cc_integral_eq_zero
    {h : Vec3 → ℝ} (hh_meas : Measurable h)
    {B : ℝ} (hB : 0 ≤ B) (hh_bd : ∀ v : Vec3, |h v| ≤ B)
    (hzero : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ → ∫ v : Vec3, h v * φ v = 0) :
    h =ᵐ[volume] 0 := by
  suffices hball : ∀ n : ℕ, ∀ᵐ v ∂volume.restrict (Metric.closedBall (0 : Vec3) (n + 1 : ℝ)), h v = 0 by
    have hcov : (Set.univ : Set Vec3) = ⋃ n : ℕ, Metric.closedBall (0 : Vec3) (n + 1 : ℝ) := by
      ext v; simp only [mem_univ, mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖
      exact ⟨n, by linarith⟩
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {v : Vec3 | ¬ h v = 0} ⊆ ⋃ n : ℕ, Metric.closedBall (0 : Vec3) (n + 1 : ℝ) ∩ {v | ¬ h v = 0} := by
      intro v hv
      have : v ∈ ⋃ n : ℕ, Metric.closedBall (0 : Vec3) (n + 1 : ℝ) := hcov ▸ mem_univ v
      rcases mem_iUnion.mp this with ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n, hn, hv⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hn := hball n
    rw [ae_restrict_iff' measurableSet_closedBall] at hn
    rw [ae_iff] at hn
    have heq : Metric.closedBall (0 : Vec3) (n + 1 : ℝ) ∩ {v | ¬ h v = 0} =
        {v | ¬ (v ∈ Metric.closedBall (0 : Vec3) (n + 1 : ℝ) → h v = 0)} := by
      ext v; simp
    simpa [heq] using hn
  intro n
  classical
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) (R + 1)
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  let b : ContDiffBump (0 : Vec3) := ⟨R, R + 1 / 2, hR_pos, by linarith⟩
  let ν : Measure K := (volume : Measure Vec3).comap Subtype.val
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have h1 : ν Set.univ = volume K := by
      rw [Measure.comap_apply _ Subtype.val_injective (fun s hs => hK_meas.subtype_image hs) _ MeasurableSet.univ]
      simp
    rw [h1]; exact measure_closedBall_lt_top
  have h_dense := ContinuousMap.toLp_denseRange (α := K) ℝ ν (p := 2) ℝ (by norm_num)
  have hK_memLp : MemLp (fun x : K => h x.1) 2 ν :=
    MemLp.of_bound (hh_meas.comp continuous_subtypeVal.measurable).aestronglyMeasurable B
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hh_bd x.1)
  let hLp : Lp ℝ 2 ν := hK_memLp.toLp (fun x : K => h x.1)
  have hint_sq_zero : ∫ v in K, b v * (h v) ^ 2 = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg hK_meas fun v _ => mul_nonneg b.nonneg (sq_nonneg _))
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    obtain ⟨y_lp, hy_mem, hψ_dist⟩ := Metric.mem_closure_iff.mp (h_dense hLp) (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
    rcases hy_mem with ⟨ψ, rfl⟩
    let φ : Vec3 → ℝ := fun v => if hv : v ∈ K then b v * ψ ⟨v, hv⟩ else 0
    have hφ_cont : Continuous φ := by
      rw [continuous_iff_continuousAt]
      intro v
      by_cases hv : ‖v‖ < R + 1
      · have hopen : IsOpen (Metric.ball (0 : Vec3) (R + 1)) := Metric.isOpen_ball
        have hmem : v ∈ Metric.ball (0 : Vec3) (R + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hv
        have hsub : Metric.ball (0 : Vec3) (R + 1) ⊆ K := Metric.ball_subset_closedBall
        let inc : Vec3 → K := fun u => if hu : u ∈ K then ⟨u, hu⟩ else ⟨0, by simp [K]; linarith⟩
        have hinc_cont : ContinuousOn inc (Metric.ball (0 : Vec3) (R + 1)) := by
          rw [Metric.continuousOn_iff]
          intro w hw ε hε
          refine ⟨min ε ((R + 1) - ‖w‖), lt_min hε (by simpa [Metric.mem_ball, dist_zero_right] using hw),
            fun u hu hdu => ?_⟩
          have huK : u ∈ K := hsub hu
          have hwK : w ∈ K := hsub hw
          change dist (if hu' : u ∈ K then (⟨u, hu'⟩ : K) else _) (if hw' : w ∈ K then (⟨w, hw'⟩ : K) else _) < ε
          rw [dif_pos huK, dif_pos hwK]
          exact lt_of_lt_of_le hdu (min_le_left _ _)
        have hcont_on : ContinuousOn φ (Metric.ball (0 : Vec3) (R + 1)) := by
          have h1 : ContinuousOn (fun u : Vec3 => b u * ψ (inc u)) (Metric.ball (0 : Vec3) (R + 1)) :=
            b.continuous.continuousOn.mul (ψ.continuous.comp_continuousOn hinc_cont)
          exact h1.congr fun u hu => by simp [φ, inc, dif_pos (hsub hu)]
        exact hcont_on.continuousAt (hopen.mem_nhds hmem)
      · push_neg at hv
        have hopen : IsOpen (Metric.closedBall (0 : Vec3) (R + 1 / 2))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        have hmem : v ∈ (Metric.closedBall (0 : Vec3) (R + 1 / 2))ᶜ := by
          simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith
        have hzero_on : ∀ u ∈ (Metric.closedBall (0 : Vec3) (R + 1 / 2))ᶜ, φ u = 0 := by
          intro u hu
          have hb0 : b u = 0 := by
            apply b.zero_of_le_dist
            simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hu
            exact le_of_lt hu
          dsimp only [φ]; by_cases huK : u ∈ K
          · rw [dif_pos huK, hb0, zero_mul]
          · rw [dif_neg huK]
        exact (continuousOn_const.congr hzero_on).continuousAt (hopen.mem_nhds hmem)
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) (R + 1 / 2)) ?_
      intro v hv
      by_contra hnot
      have hb0 : b v = 0 := b.zero_of_le_dist (by
        simp only [Metric.mem_closedBall, not_le] at hnot; exact le_of_lt hnot)
      have : φ v = 0 := by
        dsimp only [φ]; by_cases hvK : v ∈ K
        · rw [dif_pos hvK, hb0, zero_mul]
        · rw [dif_neg hvK]
      exact hv this
    have hφ_zero : ∫ v : Vec3, h v * φ v = 0 := hzero φ hφ_cont hφ_supp
    have hφ_zero_ν : ∫ x : K, h x.1 * (b x.1 * ψ x) ∂ν = 0 := by
      have h1 : (∫ v : Vec3, h v * φ v) = ∫ v in K, h v * φ v := by
        rw [← integral_indicator hK_meas]
        congr 1; ext v
        by_cases hv : v ∈ K
        · simp [hv]
        · simp [hv, φ]
      have h2 : (∫ x : K, h x.1 * φ x.1 ∂ν) = ∫ v in K, h v * φ v :=
        MeasureTheory.integral_subtype_comap hK_meas (fun v : Vec3 => h v * φ v)
      have h3 : (fun x : K => h x.1 * φ x.1) = (fun x : K => h x.1 * (b x.1 * ψ x)) := by
        ext x; simp [φ, x.2]
      rw [← h3, h2, ← h1, hφ_zero]
    -- Use `b x * (h x)^2 ≤ 2 * b x * h x * ψ x + (h x - ψ x)^2` (since `0 ≤ b x ≤ 1`)!
    have hψ_memLp : MemLp (fun x : K => ψ x) 2 ν :=
      MemLp.of_bound ψ.continuous.aestronglyMeasurable ‖ψ‖
        (Eventually.of_forall fun x => by simpa using ContinuousMap.norm_coe_le_norm ψ x)
    have hint_bh2 : Integrable (fun x : K => b x.1 * (h x.1) ^ 2) ν :=
      (integrable_const (B ^ 2)).mono'
        ((b.continuous.measurable.comp continuous_subtypeVal.measurable).mul
          ((hh_meas.comp continuous_subtypeVal.measurable).pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (b.nonneg' x.1) (sq_nonneg _))]
          have hb1 : b x.1 ≤ 1 := b.le_one
          have hh2 : (h x.1) ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hh_bd x.1) 2; simpa [sq_abs] using this
          nlinarith [b.nonneg' x.1, sq_nonneg (h x.1)])
    have hint_bhψ : Integrable (fun x : K => 2 * (h x.1 * (b x.1 * ψ x))) ν :=
      (integrable_const (2 * B * ‖ψ‖)).mono'
        (measurable_const.mul ((hh_meas.comp continuous_subtypeVal.measurable).mul
          ((b.continuous.measurable.comp continuous_subtypeVal.measurable).mul
            ψ.continuous.measurable))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_mul, abs_mul, abs_of_nonneg (b.nonneg' x.1)]
          have hb1 : b x.1 ≤ 1 := b.le_one
          have hψle : |ψ x| ≤ ‖ψ‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ x
          have h1 : b x.1 * |ψ x| ≤ ‖ψ‖ := by nlinarith [b.nonneg' x.1, abs_nonneg (ψ x)]
          have h2 : |h x.1| * (b x.1 * |ψ x|) ≤ B * ‖ψ‖ :=
            mul_le_mul (hh_bd x.1) h1 (mul_nonneg (b.nonneg' x.1) (abs_nonneg _)) hB
          linarith)
    have hint_diff2 : Integrable (fun x : K => (h x.1 - ψ x) ^ 2) ν :=
      (integrable_const ((B + ‖ψ‖) ^ 2)).mono'
        (((hh_meas.comp continuous_subtypeVal.measurable).sub ψ.continuous.measurable).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hψle : |ψ x| ≤ ‖ψ‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ x
          have hsub : |h x.1 - ψ x| ≤ B + ‖ψ‖ := by
            have := abs_sub_le (h x.1) 0 (ψ x); simp only [sub_zero, zero_sub, abs_neg] at this
            linarith [hh_bd x.1]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
          simpa [sq_abs] using hsq)
    have hdist_sq : ∫ x : K, (h x.1 - ψ x) ^ 2 ∂ν ≤ δ := by
      have hnorm : ‖hLp - ContinuousMap.toLp (p := 2) (μ := ν) ℝ ψ‖ < Real.sqrt δ := by
        rwa [← dist_eq_norm]
      have hR : ∫ x : K, (h x.1 - ψ x) ^ 2 ∂ν = ‖hLp - ContinuousMap.toLp (p := 2) (μ := ν) ℝ ψ‖ ^ 2 := by
        have hinner := L2.inner_def (𝕜 := ℝ) (hLp - ContinuousMap.toLp (p := 2) (μ := ν) ℝ ψ)
          (hLp - ContinuousMap.toLp (p := 2) (μ := ν) ℝ ψ)
        rw [real_inner_self_eq_norm_sq] at hinner
        rw [hinner]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub hLp (ContinuousMap.toLp (p := 2) (μ := ν) ℝ ψ),
          hK_memLp.coeFn_toLp,
          ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) ψ] with x h1 h2 h3
        simp only [Pi.sub_apply] at h1
        rw [h1, h2, h3, RCLike.inner_apply, conj_trivial]; ring
      rw [hR]
      have hsq : ‖hLp - ContinuousMap.toLp (p := 2) (μ := ν) ℝ ψ‖ ^ 2 ≤ (Real.sqrt δ) ^ 2 :=
        le_of_lt (pow_lt_pow_left₀ hnorm (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0))
      rwa [Real.sq_sqrt hδ.le] at hsq
    have hrew_K : (∫ v in K, b v * (h v) ^ 2) = ∫ x : K, b x.1 * (h x.1) ^ 2 ∂ν :=
      (MeasureTheory.integral_subtype_comap hK_meas (fun v : Vec3 => b v * (h v) ^ 2)).symm
    rw [hrew_K]
    calc (∫ x : K, b x.1 * (h x.1) ^ 2 ∂ν)
        ≤ ∫ x : K, (2 * (h x.1 * (b x.1 * ψ x)) + (h x.1 - ψ x) ^ 2) ∂ν := by
          refine integral_mono hint_bh2 (hint_bhψ.add hint_diff2) fun x => ?_
          have hb0 : 0 ≤ b x.1 := b.nonneg
          have hb1 : b x.1 ≤ 1 := b.le_one
          have h1 : b x.1 * (h x.1) ^ 2 - 2 * (h x.1 * (b x.1 * ψ x)) ≤ b x.1 * (h x.1 - ψ x) ^ 2 := by
            have : b x.1 * (h x.1 - ψ x) ^ 2 - (b x.1 * (h x.1) ^ 2 - 2 * (h x.1 * (b x.1 * ψ x))) =
                b x.1 * (ψ x) ^ 2 := by ring
            nlinarith [sq_nonneg (ψ x)]
          have h2 : b x.1 * (h x.1 - ψ x) ^ 2 ≤ (h x.1 - ψ x) ^ 2 := by
            nlinarith [sq_nonneg (h x.1 - ψ x)]
          linarith
      _ = 2 * (∫ x : K, h x.1 * (b x.1 * ψ x) ∂ν) + ∫ x : K, (h x.1 - ψ x) ^ 2 ∂ν := by
          rw [integral_add hint_bhψ hint_diff2, integral_const_mul]
      _ = ∫ x : K, (h x.1 - ψ x) ^ 2 ∂ν := by rw [hφ_zero_ν, mul_zero, zero_add]
      _ ≤ δ := hdist_sq
  -- Deduce `h = 0` a.e. on `closedBall 0 R ⊆ K`!
  have hsub_R : Metric.closedBall (0 : Vec3) R ⊆ K :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hint_R_zero : ∫ v in Metric.closedBall (0 : Vec3) R, (h v) ^ 2 = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)
    have hint_K : IntegrableOn (fun v : Vec3 => b v * (h v) ^ 2) K volume :=
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : Vec3)) (r := R + 1)).ne (C := B ^ 2)).mono'
        (b.continuous.measurable.mul (hh_meas.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (mul_nonneg (b.nonneg' v) (sq_nonneg _))]
          have hh2 : (h v) ^ 2 ≤ B ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hh_bd v) 2; simpa [sq_abs] using this
          have hb1 : b v ≤ 1 := b.le_one
          nlinarith [b.nonneg' v, sq_nonneg (h v)])
    have h1 : (∫ v in Metric.closedBall (0 : Vec3) R, (h v) ^ 2) =
        ∫ v in Metric.closedBall (0 : Vec3) R, b v * (h v) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_closedBall fun v hv => ?_
      rw [b.one_of_mem_closedBall hv, one_mul]
    rw [h1, ← hint_sq_zero]
    exact setIntegral_mono_set hint_K (Eventually.of_forall fun v => mul_nonneg b.nonneg (sq_nonneg _))
      (Eventually.of_forall fun v hv => hsub_R hv)
  have hint_R : IntegrableOn (fun v : Vec3 => (h v) ^ 2) (Metric.closedBall (0 : Vec3) R) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne (C := B ^ 2)).mono'
      (hh_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have := pow_le_pow_left₀ (abs_nonneg _) (hh_bd v) 2; simpa [sq_abs] using this)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun v => sq_nonneg (h v)) hint_R).mp hint_R_zero
  filter_upwards [hae0] with v hv
  exact sq_eq_zero_iff.mp hv

/-- Gaussian convolution preserves the Boltzmann collision identity `g(v) g(w) = g(v') g(w')`
EVERYWHERE (using `collision_exchange_lintegral` + `sphere_dot_uniform`). -/
private lemma gaussian_conv_preserves_boltzmann_eq
    {g : Vec3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ v, 0 ≤ g v) (hg_int : Integrable g volume)
    (hboltz : ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
      g vwσ.1.1 * g vwσ.1.2 =
        g (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) * g (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1))
    {ε : ℝ} (hε : 0 < ε) (v w : Vec3) (σ : Sphere2) :
    let γ : Vec3 → ℝ := maxwellian 1 0 ε
    let gε : Vec3 → ℝ := fun a => ∫ y : Vec3, g y * γ (a - y)
    gε (vPost v w σ.1) * gε (wPost v w σ.1) = gε v * gε w := by
  intro γ gε
  have hγ_pos : ∀ z, 0 < γ z := fun z => maxwellian_pos zero_lt_one hε 0 z
  have hγ_nn : ∀ z, 0 ≤ γ z := fun z => (hγ_pos z).le
  have hγ_meas : Measurable γ := by unfold γ maxwellian; fun_prop
  have hgε_nn : ∀ a, 0 ≤ gε a := fun a => integral_nonneg fun y => mul_nonneg (hg_nn y) (hγ_nn _)
  have hgε_int : ∀ a, Integrable (fun y : Vec3 => g y * γ (a - y)) volume := by
    intro a
    refine (hg_int.const_mul ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2))).mono'
      (hg_meas.mul (hγ_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn y) (hγ_nn _))]
    have hγ_le : γ (a - y) ≤ (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) := by
      unfold γ maxwellian
      have hexp : Real.exp (-‖a - y - 0‖ ^ 2 / (2 * ε)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hpre : 0 ≤ 1 * (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) := by positivity
      nlinarith
    nlinarith [hg_nn y]
  -- Reduce to equality of `ENNReal.ofReal (gε a * gε b)` for `(a, b)` with same `a + b` and `‖a - b‖`
  suffices hpair : ∀ a b : Vec3,
      ENNReal.ofReal (gε a * gε b) =
        ∫⁻ y : Vec3, ∫⁻ z : Vec3,
          ENNReal.ofReal (g y * g z) *
            ∫⁻ τ : Sphere2,
              ENNReal.ofReal (γ (a - vPost y z τ.1) * γ (b - wPost y z τ.1)) ∂sphereProb by
    have h1 : ENNReal.ofReal (gε (vPost v w σ.1) * gε (wPost v w σ.1)) =
        ENNReal.ofReal (gε v * gε w) := by
      rw [hpair (vPost v w σ.1) (wPost v w σ.1), hpair v w]
      refine lintegral_congr fun y => lintegral_congr fun z => ?_
      congr 1
      -- Compare inner `τ`-integrals: depend ONLY on `a + b` and `‖a - b‖`!
      have hsum : vPost v w σ.1 + wPost v w σ.1 = v + w := by
        unfold vPost wPost; abel_nf; module
      have hdiff_norm : ‖vPost v w σ.1 - wPost v w σ.1‖ = ‖v - w‖ := by
        have hsub : vPost v w σ.1 - wPost v w σ.1 = ‖v - w‖ • σ.1 := by
          unfold vPost wPost; module
        rw [hsub, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
          show ‖σ.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using σ.2, mul_one]
      -- Expand `γ (a - y') * γ (b - z')` via parallelogram law!
      let Cε : ℝ := ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2)) ^ 2
      have hCε_nn : 0 ≤ Cε := sq_nonneg _
      have hexpand : ∀ (a b : Vec3) (τ : Sphere2),
          γ (a - vPost y z τ.1) * γ (b - wPost y z τ.1) =
            (Cε * Real.exp (-(2 * ‖(1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (y + z)‖ ^ 2 +
              (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * ‖y - z‖ ^ 2) / (2 * ε))) *
            Real.exp ((‖y - z‖ / (2 * ε)) * inner ℝ (a - b) τ.1) := by
        intro a b τ
        unfold γ maxwellian
        simp only [sub_zero, one_mul]
        have hnorm_id : ‖a - vPost y z τ.1‖ ^ 2 + ‖b - wPost y z τ.1‖ ^ 2 =
            2 * ‖(1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (y + z)‖ ^ 2 +
              (1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * ‖y - z‖ ^ 2 -
              ‖y - z‖ * inner ℝ (a - b) τ.1 := by
          have h1 : a - vPost y z τ.1 =
              ((1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (y + z)) +
              (1 / 2 : ℝ) • ((a - b) - ‖y - z‖ • τ.1) := by
            unfold vPost; module
          have h2 : b - wPost y z τ.1 =
              ((1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (y + z)) -
              (1 / 2 : ℝ) • ((a - b) - ‖y - z‖ • τ.1) := by
            unfold wPost; module
          have hpara := parallelogram_law_with_norm ℝ
            ((1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (y + z))
            ((1 / 2 : ℝ) • ((a - b) - ‖y - z‖ • τ.1))
          have hsq1 : ‖a - vPost y z τ.1‖ ^ 2 + ‖b - wPost y z τ.1‖ ^ 2 =
              2 * ‖(1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (y + z)‖ ^ 2 +
              2 * ‖(1 / 2 : ℝ) • ((a - b) - ‖y - z‖ • τ.1)‖ ^ 2 := by
            rw [h1, h2]; nlinarith [hpara]
          have hsq2 : 2 * ‖(1 / 2 : ℝ) • ((a - b) - ‖y - z‖ • τ.1)‖ ^ 2 =
              (1 / 2 : ℝ) * ‖(a - b) - ‖y - z‖ • τ.1‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]; ring
          have hsq3 : ‖(a - b) - ‖y - z‖ • τ.1‖ ^ 2 =
              ‖a - b‖ ^ 2 - 2 * (‖y - z‖ * inner ℝ (a - b) τ.1) + ‖y - z‖ ^ 2 := by
            rw [norm_sub_sq_real, inner_smul_right, norm_smul,
              Real.norm_of_nonneg (norm_nonneg _),
              show ‖τ.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using τ.2, mul_one]
          linarith
        have hcomb : (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-‖a - vPost y z τ.1‖ ^ 2 / (2 * ε)) *
            ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-‖b - wPost y z τ.1‖ ^ 2 / (2 * ε))) =
            Cε * Real.exp (-(‖a - vPost y z τ.1‖ ^ 2 + ‖b - wPost y z τ.1‖ ^ 2) / (2 * ε)) := by
          dsimp only [Cε]
          rw [show (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-‖a - vPost y z τ.1‖ ^ 2 / (2 * ε)) *
              ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-‖b - wPost y z τ.1‖ ^ 2 / (2 * ε))) =
              ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2)) ^ 2 *
              (Real.exp (-‖a - vPost y z τ.1‖ ^ 2 / (2 * ε)) *
               Real.exp (-‖b - wPost y z τ.1‖ ^ 2 / (2 * ε))) by ring,
            ← Real.exp_add]
          congr 2; ring
        rw [hcomb, hnorm_id, mul_assoc, ← Real.exp_add]
        congr 2; ring
      simp_rw [hexpand]
      rw [hsum, hdiff_norm]
      set pref : ℝ := Cε * Real.exp (-(2 * ‖(1 / 2 : ℝ) • (v + w) - (1 / 2 : ℝ) • (y + z)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖v - w‖ ^ 2 + (1 / 2 : ℝ) * ‖y - z‖ ^ 2) / (2 * ε))
      have hpref_nn : 0 ≤ pref := mul_nonneg hCε_nn (Real.exp_pos _).le
      simp_rw [ENNReal.ofReal_mul hpref_nn]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      -- Show `∫⁻ τ, exp(c * ⟨d1, τ⟩) ∂sphereProb = ∫⁻ τ, exp(c * ⟨d2, τ⟩) ∂sphereProb` when `‖d1‖ = ‖d2‖`
      by_cases hvw0 : v - w = 0
      · have hvw0' : vPost v w σ.1 - wPost v w σ.1 = 0 := by
          rw [← norm_eq_zero, hdiff_norm, norm_eq_zero]; exact hvw0
        rw [hvw0, hvw0']
      · have hvw0' : vPost v w σ.1 - wPost v w σ.1 ≠ 0 := by
          intro h; apply hvw0; rw [← norm_eq_zero, ← hdiff_norm, h, norm_zero]
        unfold sphereProb
        rw [lintegral_smul_measure, lintegral_smul_measure]
        congr 1
        have hF_meas : Measurable (fun β : ℝ => ENNReal.ofReal (Real.exp ((‖y - z‖ / (2 * ε)) * β))) :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
        rw [sphere_dot_uniform (vPost v w σ.1 - wPost v w σ.1) hvw0' _ hF_meas,
          sphere_dot_uniform (v - w) hvw0 _ hF_meas, hdiff_norm]
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (hgε_nn _) (hgε_nn _))
      (mul_nonneg (hgε_nn _) (hgε_nn _))).mp h1
  -- Prove `hpair` via `collision_exchange_lintegral`!
  intro a b
  have h1 : ENNReal.ofReal (gε a * gε b) =
      ∫⁻ y : Vec3, ∫⁻ z : Vec3, ENNReal.ofReal (g y * g z * (γ (a - y) * γ (b - z))) := by
    rw [ENNReal.ofReal_mul (hgε_nn a),
      ofReal_integral_eq_lintegral_ofReal (hgε_int a) (Eventually.of_forall fun y => mul_nonneg (hg_nn y) (hγ_nn _)),
      ofReal_integral_eq_lintegral_ofReal (hgε_int b) (Eventually.of_forall fun z => mul_nonneg (hg_nn z) (hγ_nn _)),
      ← lintegral_mul_const' _ _ (lt_of_le_of_lt (le_of_eq (ofReal_integral_eq_lintegral_ofReal (hgε_int b)
        (Eventually.of_forall fun z => mul_nonneg (hg_nn z) (hγ_nn _))).symm) ENNReal.ofReal_lt_top).ne]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (hg_nn y) (hγ_nn _))]
    congr 1; ring
  have hsphere_one : sphereProb Set.univ = 1 := by
    unfold sphereProb
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
    · rw [sphereArea_univ_eq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · rw [sphereArea_univ_eq]; exact ENNReal.ofReal_ne_top
  rw [h1]
  -- Introduce `∫⁻ τ, 1 ∂sphereProb = 1` and factor `‖y - z‖ * ‖y - z‖⁻¹` for `y ≠ z`
  have h2 : (∫⁻ y : Vec3, ∫⁻ z : Vec3, ENNReal.ofReal (g y * g z * (γ (a - y) * γ (b - z)))) =
      ∫⁻ y : Vec3, ∫⁻ z : Vec3, ∫⁻ τ : Sphere2,
        ENNReal.ofReal ‖y - z‖ *
          (ENNReal.ofReal (‖y - z‖⁻¹ * (γ (a - y) * γ (b - z))) *
            ENNReal.ofReal (g (vPost y z τ.1) * g (wPost y z τ.1))) ∂sphereProb := by
    have hboltz_ae : ∀ᵐ y : Vec3 ∂volume, ∀ᵐ z : Vec3 ∂volume, ∀ᵐ τ : Sphere2 ∂sphereProb,
        g y * g z = g (vPost y z τ.1) * g (wPost y z τ.1) :=
      Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hboltz)
    refine lintegral_congr_ae ?_
    filter_upwards [hboltz_ae] with y hy
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ z : Vec3 ∂volume, z ≠ y := by rw [ae_iff]; simp
    filter_upwards [hy, hne] with z hz hzy
    have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzy))
    have hcongr : (∫⁻ τ : Sphere2,
        ENNReal.ofReal ‖y - z‖ *
          (ENNReal.ofReal (‖y - z‖⁻¹ * (γ (a - y) * γ (b - z))) *
            ENNReal.ofReal (g (vPost y z τ.1) * g (wPost y z τ.1))) ∂sphereProb) =
        ∫⁻ _τ : Sphere2, ENNReal.ofReal (g y * g z * (γ (a - y) * γ (b - z))) ∂sphereProb := by
      refine lintegral_congr_ae ?_
      filter_upwards [hz] with τ hτ
      have hnn1 : 0 ≤ ‖y - z‖⁻¹ * (γ (a - y) * γ (b - z)) :=
        mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (hγ_nn _) (hγ_nn _))
      rw [← hτ, ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1; field_simp [hpos.ne']
    rw [hcongr, lintegral_const, hsphere_one, mul_one]
  rw [h2]
  -- Apply `collision_exchange_lintegral`!
  let F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun y z y' z' =>
    ENNReal.ofReal (‖y - z‖⁻¹ * (γ (a - y) * γ (b - z))) * ENNReal.ofReal (g y' * g z')
  have hF_meas : Measurable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => F q.1.1 q.1.2 q.2.1 q.2.2) := by
    dsimp only [F]
    exact (ENNReal.measurable_ofReal.comp
      (((continuous_norm.measurable.comp (measurable_fst.fst.sub measurable_fst.snd)).inv).mul
        ((hγ_meas.comp (measurable_const.sub measurable_fst.fst)).mul
         (hγ_meas.comp (measurable_const.sub measurable_fst.snd))))).mul
      (ENNReal.measurable_ofReal.comp ((hg_meas.comp measurable_snd.fst).mul (hg_meas.comp measurable_snd.snd)))
  have hexch := collision_exchange_lintegral F hF_meas
  change (∫⁻ y : Vec3, ∫⁻ z : Vec3, ∫⁻ τ : Sphere2,
      ENNReal.ofReal ‖y - z‖ * F y z (vPost y z τ.1) (wPost y z τ.1) ∂sphereProb) = _
  rw [hexch]
  refine lintegral_congr fun y => ?_
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ z : Vec3 ∂volume, z ≠ y := by rw [ae_iff]; simp
  filter_upwards [hne] with z hzy
  have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzy))
  have hcongr : (∫⁻ τ : Sphere2,
      ENNReal.ofReal ‖y - z‖ * F (vPost y z τ.1) (wPost y z τ.1) y z ∂sphereProb) =
      ∫⁻ τ : Sphere2,
        ENNReal.ofReal (g y * g z) *
          ENNReal.ofReal (γ (a - vPost y z τ.1) * γ (b - wPost y z τ.1)) ∂sphereProb := by
    refine lintegral_congr fun τ => ?_
    dsimp only [F]
    have hnorm' : ‖vPost y z τ.1 - wPost y z τ.1‖ = ‖y - z‖ := by
      have hsub : vPost y z τ.1 - wPost y z τ.1 = ‖y - z‖ • τ.1 := by unfold vPost wPost; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        show ‖τ.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using τ.2, mul_one]
    rw [hnorm', ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _),
      show ‖y - z‖ * (‖y - z‖⁻¹ * (γ (a - vPost y z τ.1) * γ (b - wPost y z τ.1))) =
        γ (a - vPost y z τ.1) * γ (b - wPost y z τ.1) by field_simp [hpos.ne'], mul_comm]
  rw [hcongr]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Measure-preserving shear `(y, z) ↦ (y + z, y)` on `Vec3 × Vec3`. -/
private def vec3ShearEquiv : (Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3) where
  toFun := fun q => (q.1 + q.2, q.1)
  invFun := fun q => (q.2, q.1 - q.2)
  left_inv := fun ⟨y, z⟩ => by simp
  right_inv := fun ⟨v, y⟩ => by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd)

private lemma vec3ShearEquiv_mp :
    MeasurePreserving vec3ShearEquiv (volume.prod volume) (volume.prod volume) := by
  refine ⟨vec3ShearEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply vec3ShearEquiv.measurable hs, Measure.prod_apply hs,
    Measure.prod_apply (vec3ShearEquiv.measurable hs)]
  have hlhs : (∫⁻ y : Vec3, volume (Prod.mk y ⁻¹' (vec3ShearEquiv ⁻¹' s))) =
      ∫⁻ y : Vec3, ∫⁻ z : Vec3, s.indicator (fun _ => (1 : ℝ≥0∞)) (y + z, y) := by
    refine lintegral_congr fun y => ?_
    have hset : Prod.mk y ⁻¹' (vec3ShearEquiv ⁻¹' s) = (fun z : Vec3 => (y + z, y)) ⁻¹' s := rfl
    have hm_set : MeasurableSet ((fun z : Vec3 => (y + z, y)) ⁻¹' s) :=
      hs.preimage ((measurable_const.add measurable_id).prodMk measurable_const)
    rw [hset]
    calc volume ((fun z : Vec3 => (y + z, y)) ⁻¹' s)
        = ∫⁻ z : Vec3, ((fun z : Vec3 => (y + z, y)) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) z := by
          rw [lintegral_indicator hm_set, setLIntegral_one]
      _ = ∫⁻ z : Vec3, s.indicator (fun _ => (1 : ℝ≥0∞)) (y + z, y) := by
          refine lintegral_congr fun z => ?_
          by_cases hz : (y + z, y) ∈ s <;> simp [hz]
  have hrhs : (∫⁻ v : Vec3, volume (Prod.mk v ⁻¹' s)) =
      ∫⁻ y : Vec3, ∫⁻ v : Vec3, s.indicator (fun _ => (1 : ℝ≥0∞)) (v, y) := by
    have h1 : (∫⁻ v : Vec3, volume (Prod.mk v ⁻¹' s)) =
        ∫⁻ v : Vec3, ∫⁻ y : Vec3, s.indicator (fun _ => (1 : ℝ≥0∞)) (v, y) := by
      refine lintegral_congr fun v => ?_
      have hm_set : MeasurableSet (Prod.mk v ⁻¹' s) :=
        hs.preimage (measurable_const.prodMk measurable_id)
      calc volume (Prod.mk v ⁻¹' s)
          = ∫⁻ y : Vec3, (Prod.mk v ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) y := by
            rw [lintegral_indicator hm_set, setLIntegral_one]
        _ = ∫⁻ y : Vec3, s.indicator (fun _ => (1 : ℝ≥0∞)) (v, y) := by
            refine lintegral_congr fun y => ?_
            by_cases hy : (v, y) ∈ s <;> simp [hy]
    rw [h1]
    exact MeasureTheory.lintegral_lintegral_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
      (measurable_const.indicator hs).aemeasurable
  rw [hlhs, hrhs]
  refine lintegral_congr fun y => ?_
  simpa [add_comm] using
    lintegral_add_left_eq_self (fun v : Vec3 => s.indicator (fun _ => (1 : ℝ≥0∞)) (v, y)) y

/-- Scalar dilation change of variables on `Vec3` via `vec3EquivProd_mp`. -/
private lemma integral_comp_smul_vec3 {c : ℝ} (hc : 0 < c) (F : Vec3 → ℝ) :
    (∫ x : Vec3, F (c • x)) = (c ^ 3)⁻¹ * ∫ x : Vec3, F x := by
  let G : ℝ × (ℝ × ℝ) → ℝ := F ∘ vec3EquivProd.symm
  have h1 : (∫ x : Vec3, F (c • x)) = ∫ q : ℝ × (ℝ × ℝ), G (c * q.1, (c * q.2.1, c * q.2.2)) := by
    have hcomp := vec3EquivProd_mp.symm.integral_comp vec3EquivProd.symm.measurableEmbedding
      (fun x : Vec3 => F (c • x))
    rw [← hcomp]
    congr 1; ext ⟨a, b, d⟩
    dsimp only [G, Function.comp_def]
    congr 1; ext i; fin_cases i <;> simp [vec3EquivProd_symm_apply]
  have h2 : (∫ x : Vec3, F x) = ∫ q : ℝ × (ℝ × ℝ), G q :=
    (vec3EquivProd_mp.symm.integral_comp vec3EquivProd.symm.measurableEmbedding F).symm
  rw [h1, h2]
  have hmp1 : MeasurePreserving (fun a : ℝ => c * a) volume ((ENNReal.ofReal c⁻¹) • volume) := by
    have hm1 : Measurable (fun a : ℝ => c * a) := measurable_const.mul measurable_id
    refine ⟨hm1, ?_⟩
    ext s hs
    rw [Measure.map_apply hm1 hs, Measure.smul_apply, smul_eq_mul]
    have hpre := Real.volume_preimage_mul_left (a := c) hc.ne' s
    rw [hpre, abs_of_pos (inv_pos.mpr hc)]
  let e3 : (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    { toFun := fun q => (c * q.1, (c * q.2.1, c * q.2.2))
      invFun := fun q => (c⁻¹ * q.1, (c⁻¹ * q.2.1, c⁻¹ * q.2.2))
      left_inv := fun ⟨a, b, d⟩ => by simp [← mul_assoc, inv_mul_cancel₀ hc.ne']
      right_inv := fun ⟨a, b, d⟩ => by simp [← mul_assoc, mul_inv_cancel₀ hc.ne']
      measurable_toFun := (measurable_const.mul measurable_fst).prodMk
        ((measurable_const.mul measurable_snd.fst).prodMk (measurable_const.mul measurable_snd.snd))
      measurable_invFun := (measurable_const.mul measurable_fst).prodMk
        ((measurable_const.mul measurable_snd.fst).prodMk (measurable_const.mul measurable_snd.snd)) }
  have hmp3 : MeasurePreserving e3 volume ((ENNReal.ofReal (c ^ 3)⁻¹) • volume) := by
    have h := hmp1.prod (hmp1.prod hmp1)
    have hsmul : ((ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)).prod
        ((ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)).prod (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)))) =
        ENNReal.ofReal (c ^ 3)⁻¹ • (volume : Measure (ℝ × (ℝ × ℝ))) := by
      have h23 : ((ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)).prod
          (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ))) =
          (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c⁻¹) • (volume : Measure (ℝ × ℝ)) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← Measure.volume_eq_prod]
      rw [h23, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← Measure.volume_eq_prod,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      congr 2; field_simp
    rw [hsmul, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h
    exact h
  have hcomp := hmp3.integral_comp e3.measurableEmbedding G
  rw [integral_smul_measure] at hcomp
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hc.le 3)), smul_eq_mul] at hcomp
  exact hcomp

/-- Single-slice Maxwellian characterization for a nonnegative bounded `g` with `g v * g w = g v' * g w'`
a.e., using Gaussian convolution + `hCIP.maxwellian_of_boltzmann_eq`. -/
private lemma maxwellian_of_zero_boltzmann_nonneg
    (hCIP : CIPChapter3)
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    {g : Vec3 → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    (hg_bd : ∀ v, ang v ^ p * g v ≤ W)
    (hboltz : ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
      g vwσ.1.1 * g vwσ.1.2 =
        g (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) * g (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1)) :
    (∀ᵐ v : Vec3 ∂volume, g v = 0) ∨
    ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
      ∀ᵐ v : Vec3 ∂volume, g v = maxwellian ρ u temp v := by
  by_cases h0 : ∀ᵐ v : Vec3 ∂volume, g v = 0
  · exact Or.inl h0
  right
  -- Moment integrability of `g`
  have hg_le_ang : ∀ v, g v ≤ W * ang v ^ (-p) := fun v => by
    have hpos : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
    rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith [hg_bd v]
  have hg_int : Integrable g volume :=
    ((integrable_ang_rpow_neg (by linarith : 3 < p)).const_mul W).mono'
      hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hg_nn v)]; exact hg_le_ang v)
  have hg_int1 : Integrable (fun v : Vec3 => g v • v) volume := by
    have hdom : Integrable (fun v : Vec3 => W * ang v ^ (-(p - 1))) volume :=
      (integrable_ang_rpow_neg (by linarith : 3 < p - 1)).const_mul W
    refine hdom.mono' (hg_meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hg_nn v)]
    have hv_le : ‖v‖ ≤ ang v := by have := ang_sq v; nlinarith [norm_nonneg v, ang_pos v]
    have hpow : ang v ^ (-p) * ang v = ang v ^ (-(p - 1)) := by
      rw [show ang v ^ (-p) * ang v = ang v ^ (-p) * ang v ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (ang_pos v)]; congr 1; ring
    calc g v * ‖v‖ ≤ (W * ang v ^ (-p)) * ang v :=
          mul_le_mul (hg_le_ang v) hv_le (norm_nonneg _) (mul_nonneg hW (Real.rpow_nonneg (ang_pos v).le _))
      _ = W * (ang v ^ (-p) * ang v) := by ring
      _ = W * ang v ^ (-(p - 1)) := by rw [hpow]
  have hg_int2 : Integrable (fun v : Vec3 => ‖v‖ ^ 2 * g v) volume := by
    have hdom : Integrable (fun v : Vec3 => W * ang v ^ (-(p - 2))) volume :=
      (integrable_ang_rpow_neg (by linarith : 3 < p - 2)).const_mul W
    refine hdom.mono' ((continuous_norm.measurable.pow_const 2).mul hg_meas).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn v))]
    have hv2 : ‖v‖ ^ 2 ≤ ang v ^ (2 : ℝ) := by
      rw [Real.rpow_two, ang_sq v]; linarith
    have hpow : ang v ^ (2 : ℝ) * ang v ^ (-p) = ang v ^ (-(p - 2)) := by
      rw [← Real.rpow_add (ang_pos v)]; congr 1; ring
    calc ‖v‖ ^ 2 * g v ≤ ang v ^ (2 : ℝ) * (W * ang v ^ (-p)) :=
          mul_le_mul hv2 (hg_le_ang v) (hg_nn v) (Real.rpow_nonneg (ang_pos v).le _)
      _ = W * (ang v ^ (2 : ℝ) * ang v ^ (-p)) := by ring
      _ = W * ang v ^ (-(p - 2)) := by rw [hpow]
  -- Mass `m > 0`, mean velocity `u`, temperature `temp > 0`
  let m : ℝ := ∫ v : Vec3, g v
  have hm_pos : 0 < m := by
    have hm_nn : 0 ≤ m := integral_nonneg hg_nn
    rcases lt_or_eq_of_le hm_nn with hlt | heq
    · exact hlt
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun v => hg_nn v) hg_int).mp heq.symm
      exact h0 (hae0.mono fun v hv => by simpa [Pi.zero_apply] using hv)
  let u : Vec3 := m⁻¹ • ∫ v : Vec3, g v • v
  have hg_int_sub2 : Integrable (fun v : Vec3 => ‖v - u‖ ^ 2 * g v) volume := by
    have hdom : Integrable (fun v : Vec3 => (2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2) * g v) volume := by
      have h1 := hg_int2.const_mul 2
      have h2 := hg_int.const_mul (2 * ‖u‖ ^ 2)
      exact (h1.add h2).congr (Eventually.of_forall fun v => by dsimp only [Pi.add_apply]; ring)
    refine hdom.mono' (((continuous_id.sub continuous_const).norm.measurable.pow_const 2).mul hg_meas).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nn v))]
    have hle : ‖v - u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      have h1 := norm_sub_le v u
      nlinarith [sq_nonneg (‖v‖ - ‖u‖), norm_nonneg (v - u), norm_nonneg v, norm_nonneg u]
    exact mul_le_mul_of_nonneg_right hle (hg_nn v)
  let temp : ℝ := (3 * m)⁻¹ * ∫ v : Vec3, ‖v - u‖ ^ 2 * g v
  have htemp_pos : 0 < temp := by
    have hint_pos : 0 < ∫ v : Vec3, ‖v - u‖ ^ 2 * g v := by
      rcases lt_or_eq_of_le (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg_nn v)) with hlt | heq
      · exact hlt
      · exfalso
        have hae0 := (integral_eq_zero_iff_of_nonneg
          (show (0 : Vec3 → ℝ) ≤ fun v => ‖v - u‖ ^ 2 * g v from fun v => mul_nonneg (sq_nonneg _) (hg_nn v))
          hg_int_sub2).mp heq.symm
        have hne : ∀ᵐ v : Vec3 ∂volume, v ≠ u := by rw [ae_iff]; simp
        apply h0
        filter_upwards [hae0, hne] with v hv hvu
        simp only [Pi.zero_apply] at hv
        have hpos : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvu))
        exact (mul_eq_zero.mp hv).resolve_left hpos.ne'
    dsimp only [temp]; positivity
  -- For every `ε > 0`, Gaussian convolution `g_ε =ᵐ maxwellian m u (temp + ε)`!
  have hgε_eq_maxw : ∀ ε : ℝ, 0 < ε →
      (fun v : Vec3 => ∫ y : Vec3, g y * maxwellian 1 0 ε (v - y)) =ᵐ[volume]
        maxwellian m u (temp + ε) := by
    intro ε hε
    let γ : Vec3 → ℝ := maxwellian 1 0 ε
    let gε : Vec3 → ℝ := fun v => ∫ y : Vec3, g y * γ (v - y)
    have hγ_pos : ∀ z, 0 < γ z := fun z => maxwellian_pos zero_lt_one hε 0 z
    have hγ_meas : Measurable γ := by unfold γ maxwellian; fun_prop
    have hγ_int : Integrable γ volume := by
      have h1 := (integrable_exp_neg_mul_sq_vec3 (show 0 < (2 * ε)⁻¹ by positivity)).const_mul
        (1 * (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2))
      refine h1.congr (Eventually.of_forall fun z => ?_)
      unfold γ maxwellian; simp only [sub_zero, one_mul]; congr 2; ring
    have hγ_int1 : Integrable (fun z : Vec3 => γ z • z) volume := by
      have hdom : Integrable (fun z : Vec3 =>
          ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.sqrt (2 * ε)) *
            Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2)) volume :=
        (integrable_exp_neg_mul_sq_vec3 (by positivity : 0 < 1 / (4 * ε))).const_mul _
      refine hdom.mono' (hγ_meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hγ_pos z).le]
      unfold γ maxwellian; simp only [sub_zero, one_mul]
      have hexp : ‖z‖ * Real.exp (-‖z‖ ^ 2 / (2 * ε)) ≤
          Real.sqrt (2 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) := by
        have h1 : ‖z‖ / Real.sqrt (2 * ε) ≤ Real.exp (‖z‖ ^ 2 / (4 * ε)) := by
          have hsq : ‖z‖ / Real.sqrt (2 * ε) ≤ 1 + ‖z‖ ^ 2 / (4 * ε) := by
            have h2 : 0 ≤ (‖z‖ / Real.sqrt (2 * ε) - 1) ^ 2 := sq_nonneg _
            have h3 : (‖z‖ / Real.sqrt (2 * ε)) ^ 2 = ‖z‖ ^ 2 / (2 * ε) := by
              rw [div_pow, Real.sq_sqrt (by positivity)]
            have h4 : ‖z‖ ^ 2 / (2 * ε) = 2 * (‖z‖ ^ 2 / (4 * ε)) := by ring
            nlinarith
          exact le_trans hsq (by linarith [Real.add_one_le_exp (‖z‖ ^ 2 / (4 * ε))])
        have h2 : ‖z‖ ≤ Real.sqrt (2 * ε) * Real.exp (‖z‖ ^ 2 / (4 * ε)) := by
          have := (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * ε))).mp h1
          linarith
        calc ‖z‖ * Real.exp (-‖z‖ ^ 2 / (2 * ε))
            ≤ (Real.sqrt (2 * ε) * Real.exp (‖z‖ ^ 2 / (4 * ε))) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.sqrt (2 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hpre : 0 ≤ (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) := by positivity
      calc (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) * ‖z‖
          = (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * (‖z‖ * Real.exp (-‖z‖ ^ 2 / (2 * ε))) := by ring
        _ ≤ (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * (Real.sqrt (2 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp hpre
        _ = (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.sqrt (2 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) := by ring
    have hγ_int2 : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * γ z) volume := by
      have hdom : Integrable (fun z : Vec3 =>
          ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * (4 * ε)) *
            Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2)) volume :=
        (integrable_exp_neg_mul_sq_vec3 (by positivity : 0 < 1 / (4 * ε))).const_mul _
      refine hdom.mono' ((continuous_norm.measurable.pow_const 2).mul hγ_meas).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hγ_pos z).le)]
      unfold γ maxwellian; simp only [sub_zero, one_mul]
      have hexp : ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (2 * ε)) ≤
          (4 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) := by
        have h1 : ‖z‖ ^ 2 / (4 * ε) ≤ Real.exp (‖z‖ ^ 2 / (4 * ε)) := by
          linarith [Real.add_one_le_exp (‖z‖ ^ 2 / (4 * ε))]
        have h2 : ‖z‖ ^ 2 ≤ (4 * ε) * Real.exp (‖z‖ ^ 2 / (4 * ε)) := by
          have := (div_le_iff₀ (by positivity : 0 < 4 * ε)).mp h1; linarith
        calc ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (2 * ε))
            ≤ ((4 * ε) * Real.exp (‖z‖ ^ 2 / (4 * ε))) * Real.exp (-‖z‖ ^ 2 / (2 * ε)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (4 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hpre : 0 ≤ (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) := by positivity
      calc ‖z‖ ^ 2 * ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * ε)))
          = (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * (‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / (2 * ε))) := by ring
        _ ≤ (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * ((4 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp hpre
        _ = (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) * (4 * ε) * Real.exp (-(1 / (4 * ε)) * ‖z‖ ^ 2) := by ring
    have hgε_meas : Measurable gε :=
      ((hg_meas.comp measurable_snd).mul
        (hγ_meas.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
    have hgε_pos : ∀ v, 0 < gε v := by
      intro v
      have hint_v : Integrable (fun y : Vec3 => g y * γ (v - y)) volume := by
        refine (hg_int.const_mul ((2 * Real.pi * ε) ^ (-(3 : ℝ) / 2))).mono'
          (hg_meas.mul (hγ_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hg_nn y) (hγ_pos _).le)]
        have hle : γ (v - y) ≤ (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) := by
          unfold γ maxwellian
          have hexp : Real.exp (-‖v - y - 0‖ ^ 2 / (2 * ε)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          have hpre : 0 ≤ 1 * (2 * Real.pi * ε) ^ (-(3 : ℝ) / 2) := by positivity
          nlinarith
        nlinarith [hg_nn y]
      rcases lt_or_eq_of_le (integral_nonneg fun y => mul_nonneg (hg_nn y) (hγ_pos _).le) with hlt | heq
      · exact hlt
      · exfalso
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun y => mul_nonneg (hg_nn y) (hγ_pos _).le) hint_v).mp heq.symm
        apply h0
        filter_upwards [hae0] with y hy
        simp only [Pi.zero_apply] at hy
        exact (mul_eq_zero.mp hy).resolve_right (hγ_pos _).ne'
    -- Integrability of `(v, y) ↦ g y * γ (v - y)` and `‖v‖² * g y * γ (v - y)` via `vec3ShearEquiv_mp`!
    have hprod_int : Integrable (fun q : Vec3 × Vec3 => g q.2 * γ (q.1 - q.2)) (volume.prod volume) := by
      have hcomp := (vec3ShearEquiv_mp.symm.integrable_comp_emb vec3ShearEquiv.symm.measurableEmbedding).mpr
        (hg_int.mul_prod hγ_int)
      simpa [Function.comp_def, vec3ShearEquiv] using hcomp
    have hprod2 : Integrable (fun q : Vec3 × Vec3 => ‖q.1‖ ^ 2 * (g q.2 * γ (q.1 - q.2))) (volume.prod volume) := by
      have hdom : Integrable (fun q : Vec3 × Vec3 =>
          2 * (‖q.1‖ ^ 2 * g q.1) * γ q.2 + 2 * g q.1 * (‖q.2‖ ^ 2 * γ q.2)) (volume.prod volume) :=
        ((hg_int2.const_mul 2).mul_prod hγ_int).add ((hg_int.const_mul 2).mul_prod hγ_int2)
      have h1 : Integrable (fun q : Vec3 × Vec3 => ‖q.1 + q.2‖ ^ 2 * (g q.1 * γ q.2)) (volume.prod volume) := by
        refine hdom.mono' (((continuous_fst.add continuous_snd).norm.measurable.pow_const 2).mul
          ((hg_meas.comp measurable_fst).mul (hγ_meas.comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun ⟨y, z⟩ => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hg_nn y) (hγ_pos z).le))]
        have hle : ‖y + z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
          have := norm_add_le y z
          nlinarith [sq_nonneg (‖y‖ - ‖z‖), norm_nonneg (y + z), norm_nonneg y, norm_nonneg z]
        have hnn : 0 ≤ g y * γ z := mul_nonneg (hg_nn y) (hγ_pos z).le
        have hmul := mul_le_mul_of_nonneg_right hle hnn
        have hring : (2 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2) * (g y * γ z) =
            2 * (‖y‖ ^ 2 * g y) * γ z + 2 * g y * (‖z‖ ^ 2 * γ z) := by ring
        linarith
      simpa [Function.comp_def, vec3ShearEquiv] using
        (vec3ShearEquiv_mp.symm.integrable_comp_emb vec3ShearEquiv.symm.measurableEmbedding).mpr h1
    have hgε_int : Integrable gε volume := hprod_int.integral_prod_left
    have hgε_int2 : Integrable (fun v : Vec3 => ‖v‖ ^ 2 * gε v) volume :=
      hprod2.integral_prod_left.congr (Eventually.of_forall fun v => by simp only [gε, ← integral_const_mul])
    -- Apply `hCIP.maxwellian_of_boltzmann_eq` to `gε`!
    obtain ⟨mε, uε, Tε, hmε_pos, hTε_pos, hmaxwε⟩ :=
      hCIP.maxwellian_of_boltzmann_eq gε hgε_meas hgε_pos hgε_int hgε_int2
        (Eventually.of_forall fun vwσ =>
          (gaussian_conv_preserves_boltzmann_eq hg_meas hg_nn hg_int hboltz hε vwσ.1.1 vwσ.1.2 vwσ.2).symm)
    -- Compute the 3 moments of `gε` and match with `maxwellian mε uε Tε`!
    have hmass_eq : mε = m := by
      have h1 : ∫ v : Vec3, gε v = mε := by
        rw [integral_congr_ae hmaxwε, integral_maxwellian hTε_pos uε]
      have h2 : ∫ v : Vec3, gε v = m := by
        dsimp only [gε]
        rw [integral_integral_swap hprod_int]
        have h3 : ∀ y : Vec3, (∫ v : Vec3, g y * γ (v - y)) = g y := fun y => by
          rw [integral_const_mul, integral_sub_right_eq_self γ y, integral_maxwellian hε 0, mul_one]
        simp_rw [h3]; rfl
      exact h1.symm.trans h2
    have hmom_eq : uε = u := by
      have hprod1 : Integrable (fun q : Vec3 × Vec3 => (g q.2 * γ (q.1 - q.2)) • q.1) (volume.prod volume) := by
        refine (hprod2.add hprod_int).mono' (((hg_meas.comp measurable_snd).mul
          (hγ_meas.comp (measurable_fst.sub measurable_snd))).smul measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun ⟨v, y⟩ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hg_nn y) (hγ_pos _).le)]
        have hle : ‖v‖ ≤ ‖v‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]
        have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (hg_nn y) (hγ_pos (v - y)).le)
        have hring : g y * γ (v - y) * (‖v‖ ^ 2 + 1) =
            ‖v‖ ^ 2 * (g y * γ (v - y)) + g y * γ (v - y) := by ring
        dsimp only [Pi.add_apply]
        linarith
      have h1 : ∫ v : Vec3, gε v • v = mε • uε := by
        rw [integral_congr_ae (f := fun v => gε v • v) (g := fun v => maxwellian mε uε Tε v • v)
          (hmaxwε.mono fun v hv => by simp [hv]), integral_maxwellian_smul hTε_pos uε]
      have h2 : ∫ v : Vec3, gε v • v = m • u := by
        have hrew : (∫ v : Vec3, gε v • v) = ∫ v : Vec3, ∫ y : Vec3, (g y * γ (v - y)) • v := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only [gε]
          rw [← integral_smul_const]
        rw [hrew, integral_integral_swap hprod1]
        have h3 : ∀ y : Vec3, (∫ v : Vec3, (g y * γ (v - y)) • v) = g y • y := by
          intro y
          have hsub := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
            (fun z : Vec3 => (g y * γ z) • (z + y)) y
          have hrew' : (fun v : Vec3 => (g y * γ (v - y)) • v) =
              (fun v : Vec3 => (g y * γ (v - y)) • ((v - y) + y)) := by ext v; simp
          rw [hrew', hsub]
          have ha : Integrable (fun z : Vec3 => (g y * γ z) • z) volume :=
            (hγ_int1.smul (g y)).congr (Eventually.of_forall fun z => by dsimp only [Pi.smul_apply]; rw [smul_smul])
          have hb : Integrable (fun z : Vec3 => (g y * γ z) • y) volume :=
            (hγ_int.const_mul (g y)).smul_const y
          have hsplit : (fun z : Vec3 => (g y * γ z) • (z + y)) =
              (fun z : Vec3 => (g y * γ z) • z + (g y * γ z) • y) := by ext z; rw [smul_add]
          rw [hsplit, integral_add ha hb]
          have hza : (∫ z : Vec3, (g y * γ z) • z) = 0 := by
            have : (fun z : Vec3 => (g y * γ z) • z) = (fun z : Vec3 => g y • (γ z • z)) := by
              ext z; rw [mul_smul]
            rw [this, integral_smul, integral_maxwellian_smul hε 0, smul_zero, smul_zero]
          have hzb : (∫ z : Vec3, (g y * γ z) • y) = g y • y := by
            rw [integral_smul_const, integral_const_mul, integral_maxwellian hε 0, mul_one]
          rw [hza, zero_add, hzb]
        simp_rw [h3]
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
      have h3 : m • uε = m • u := by rw [← hmass_eq, ← h1, h2, hmass_eq]
      exact smul_right_injective Vec3 hm_pos.ne' h3
    have htemp_eq : Tε = temp + ε := by
      have hprod_sub : Integrable (fun q : Vec3 × Vec3 => ‖q.1 - u‖ ^ 2 * (g q.2 * γ (q.1 - q.2)))
          (volume.prod volume) := by
        have hdom' : Integrable (fun q : Vec3 × Vec3 =>
            2 * (‖q.1 - u‖ ^ 2 * g q.1) * γ q.2 + 2 * g q.1 * (‖q.2‖ ^ 2 * γ q.2)) (volume.prod volume) :=
          ((hg_int_sub2.const_mul 2).mul_prod hγ_int).add ((hg_int.const_mul 2).mul_prod hγ_int2)
        have h1' : Integrable (fun q : Vec3 × Vec3 => ‖q.1 + q.2 - u‖ ^ 2 * (g q.1 * γ q.2)) (volume.prod volume) := by
          refine hdom'.mono' ((((continuous_fst.add continuous_snd).sub continuous_const).norm.measurable.pow_const 2).mul
            ((hg_meas.comp measurable_fst).mul (hγ_meas.comp measurable_snd))).aestronglyMeasurable
            (Eventually.of_forall fun ⟨y, z⟩ => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hg_nn y) (hγ_pos z).le))]
          have hle : ‖y + z - u‖ ^ 2 ≤ 2 * ‖y - u‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
            have heq : y + z - u = (y - u) + z := by abel
            rw [heq]; have := norm_add_le (y - u) z
            nlinarith [sq_nonneg (‖y - u‖ - ‖z‖), norm_nonneg ((y - u) + z), norm_nonneg (y - u), norm_nonneg z]
          have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (hg_nn y) (hγ_pos z).le)
          have hring : (2 * ‖y - u‖ ^ 2 + 2 * ‖z‖ ^ 2) * (g y * γ z) =
              2 * (‖y - u‖ ^ 2 * g y) * γ z + 2 * g y * (‖z‖ ^ 2 * γ z) := by ring
          linarith
        simpa [Function.comp_def, vec3ShearEquiv] using
          (vec3ShearEquiv_mp.symm.integrable_comp_emb vec3ShearEquiv.symm.measurableEmbedding).mpr h1'
      have h1 : ∫ v : Vec3, ‖v - u‖ ^ 2 * gε v = 3 * m * Tε := by
        rw [integral_congr_ae (hmaxwε.mono fun v hv => by rw [hv, hmass_eq, hmom_eq]),
          integral_maxwellian_norm_sub_sq hTε_pos u]
      have h2 : ∫ v : Vec3, ‖v - u‖ ^ 2 * gε v = 3 * m * (temp + ε) := by
        have hrew : (∫ v : Vec3, ‖v - u‖ ^ 2 * gε v) =
            ∫ v : Vec3, ∫ y : Vec3, ‖v - u‖ ^ 2 * (g y * γ (v - y)) := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only [gε]; rw [← integral_const_mul]
        rw [hrew, integral_integral_swap hprod_sub]
        have h3 : ∀ y : Vec3, (∫ v : Vec3, ‖v - u‖ ^ 2 * (g y * γ (v - y))) =
            ‖y - u‖ ^ 2 * g y + 3 * ε * g y := by
          intro y
          have hsub := integral_sub_right_eq_self (μ := (volume : Measure Vec3))
            (fun z : Vec3 => ‖z + (y - u)‖ ^ 2 * (g y * γ z)) y
          have hrew' : (fun v : Vec3 => ‖v - u‖ ^ 2 * (g y * γ (v - y))) =
              (fun v : Vec3 => ‖(v - y) + (y - u)‖ ^ 2 * (g y * γ (v - y))) := by
            ext v; congr 2; abel
          rw [hrew', hsub]
          have hexp : (fun z : Vec3 => ‖z + (y - u)‖ ^ 2 * (g y * γ z)) =
              (fun z : Vec3 => (‖z‖ ^ 2 * (g y * γ z) + 2 * inner ℝ (y - u) ((g y * γ z) • z)) +
                ‖y - u‖ ^ 2 * (g y * γ z)) := by
            ext z; rw [norm_add_sq_real, inner_smul_right, real_inner_comm]; ring
          have ha : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * (g y * γ z)) volume := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hγ_int2.const_mul (g y)
          have hb : Integrable (fun z : Vec3 => 2 * inner ℝ (y - u) ((g y * γ z) • z)) volume :=
            (((innerSL ℝ (y - u)).integrable_comp hγ_int1).const_mul (2 * g y)).congr
              (Eventually.of_forall fun z => by
                dsimp only [Function.comp_def, innerSL_apply_apply]
                rw [inner_smul_right, inner_smul_right]; ring)
          have hc : Integrable (fun z : Vec3 => ‖y - u‖ ^ 2 * (g y * γ z)) volume := by
            simpa [mul_assoc] using (hγ_int.const_mul (g y)).const_mul (‖y - u‖ ^ 2)
          have hab : Integrable (fun z : Vec3 => ‖z‖ ^ 2 * (g y * γ z) + 2 * inner ℝ (y - u) ((g y * γ z) • z)) volume :=
            ha.add hb
          rw [hexp, integral_add hab hc, integral_add ha hb]
          have hia : (∫ z : Vec3, ‖z‖ ^ 2 * (g y * γ z)) = 3 * ε * g y := by
            have : (fun z : Vec3 => ‖z‖ ^ 2 * (g y * γ z)) = (fun z : Vec3 => g y * (‖z - 0‖ ^ 2 * γ z)) := by
              ext z; simp; ring
            rw [this, integral_const_mul, integral_maxwellian_norm_sub_sq hε 0]; ring
          have hib : (∫ z : Vec3, 2 * inner ℝ (y - u) ((g y * γ z) • z)) = 0 := by
            have hrew_ib : (fun z : Vec3 => 2 * inner ℝ (y - u) ((g y * γ z) • z)) =
                (fun z : Vec3 => (2 * g y) * (innerSL ℝ (y - u)) (γ z • z)) := by
              ext z; dsimp only [innerSL_apply_apply]; rw [mul_smul, inner_smul_right]; ring
            rw [hrew_ib, integral_const_mul, ContinuousLinearMap.integral_comp_comm _ hγ_int1,
              integral_maxwellian_smul hε 0, smul_zero, map_zero, mul_zero]
          have hic : (∫ z : Vec3, ‖y - u‖ ^ 2 * (g y * γ z)) = ‖y - u‖ ^ 2 * g y := by
            have : (fun z : Vec3 => ‖y - u‖ ^ 2 * (g y * γ z)) = (fun z : Vec3 => (‖y - u‖ ^ 2 * g y) * γ z) := by
              ext z; ring
            rw [this, integral_const_mul, integral_maxwellian hε 0, mul_one]
          rw [hia, hib, hic]; ring
        simp_rw [h3]
        rw [integral_add hg_int_sub2 (hg_int.const_mul (3 * ε)), integral_const_mul]
        have htemp_mul : ∫ y : Vec3, ‖y - u‖ ^ 2 * g y = 3 * m * temp := by
          dsimp only [temp]; field_simp [hm_pos.ne']
        rw [htemp_mul]; ring
      have h3 : 3 * m * Tε = 3 * m * (temp + ε) := h1.symm.trans h2
      have h3m : (3 * m : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ h3m h3
    rw [hmass_eq, hmom_eq, htemp_eq] at hmaxwε
    exact hmaxwε
  -- Take `ε_k = 1 / (k + 1) → 0⁺` against any continuous compactly supported test `φ`!
  refine ⟨m, temp, u, hm_pos, htemp_pos, ?_⟩
  have hdiff_zero : ∀ φ : Vec3 → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ v : Vec3, (g v - maxwellian m u temp v) * φ v = 0 := by
    intro φ hφ_cont hφ_supp
    obtain ⟨Mφ, hMφ_bd⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
    let Mφ' : ℝ := max Mφ 0
    have hMφ'_nn : 0 ≤ Mφ' := le_max_right Mφ 0
    have hφ_le : ∀ v, |φ v| ≤ Mφ' := fun v => by
      by_cases hv : v ∈ tsupport φ
      · exact le_trans (by simpa [Real.norm_eq_abs] using hMφ_bd v hv) (le_max_left Mφ 0)
      · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]; exact hMφ'_nn
    have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    let εk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hεk_pos : ∀ k, 0 < εk k := fun k => by positivity
    have hεk_tend : Tendsto εk atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    -- Limit 1: `∫ v, maxwellian m u (temp + εk k) v * φ v → ∫ v, maxwellian m u temp v * φ v`
    have hlim_M : Tendsto (fun k => ∫ v : Vec3, maxwellian m u (temp + εk k) v * φ v)
        atTop (nhds (∫ v : Vec3, maxwellian m u temp v * φ v)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun v : Vec3 => (m * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2)) * |φ v|)
        (fun k => ((by unfold maxwellian; fun_prop : Measurable (maxwellian m u (temp + εk k))).mul
          hφ_cont.measurable).aestronglyMeasurable)
        (hφ_int.abs.const_mul _)
        (fun k => Eventually.of_forall fun v => ?_)
        (Eventually.of_forall fun v => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwellian_pos hm_pos (by linarith [hεk_pos k]) u v).le]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        unfold maxwellian
        have hexp : Real.exp (-‖v - u‖ ^ 2 / (2 * (temp + εk k))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by linarith [hεk_pos k]))
        have hpow : (2 * Real.pi * (temp + εk k)) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, hεk_pos k]) (by norm_num)
        have hpre : 0 ≤ m * (2 * Real.pi * (temp + εk k)) ^ (-(3 : ℝ) / 2) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpow hm_pos.le]
      · refine Tendsto.mul ?_ tendsto_const_nhds
        unfold maxwellian
        have hT_lim : Tendsto (fun k => temp + εk k) atTop (nhds temp) := by
          simpa using tendsto_const_nhds.add hεk_tend
        have h1 : Tendsto (fun k => (2 * Real.pi * (temp + εk k)) ^ (-(3 : ℝ) / 2))
            atTop (nhds ((2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))) :=
          (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity : 2 * Real.pi * temp ≠ 0))).tendsto.comp
            (tendsto_const_nhds.mul hT_lim)
        have h2 : Tendsto (fun k => Real.exp (-‖v - u‖ ^ 2 / (2 * (temp + εk k))))
            atTop (nhds (Real.exp (-‖v - u‖ ^ 2 / (2 * temp)))) :=
          (Real.continuous_exp.tendsto _).comp
            (tendsto_const_nhds.div (tendsto_const_nhds.mul hT_lim) (by positivity))
        exact (tendsto_const_nhds.mul h1).mul h2
    -- Limit 2: `∫ v, g_{εk k} v * φ v → ∫ y, g y * φ y`
    have hlim_g : Tendsto (fun k => ∫ v : Vec3, (∫ y : Vec3, g y * maxwellian 1 0 (εk k) (v - y)) * φ v)
        atTop (nhds (∫ y : Vec3, g y * φ y)) := by
      have hγ1_int : Integrable (maxwellian 1 0 1) volume := by
        have h1 := (integrable_exp_neg_mul_sq_vec3 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (1 * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2))
        refine h1.congr (Eventually.of_forall fun z => ?_)
        unfold maxwellian; simp only [sub_zero, one_mul]; congr 2; ring
      have hrew : ∀ k, (∫ v : Vec3, (∫ y : Vec3, g y * maxwellian 1 0 (εk k) (v - y)) * φ v) =
          ∫ y : Vec3, g y * (∫ ξ : Vec3, maxwellian 1 0 1 ξ * φ (y + Real.sqrt (εk k) • ξ)) := by
        intro k
        have hγk_int : Integrable (maxwellian 1 0 (εk k)) volume := by
          have h1 := (integrable_exp_neg_mul_sq_vec3 (show 0 < (2 * εk k)⁻¹ by positivity)).const_mul
            (1 * (2 * Real.pi * εk k) ^ (-(3 : ℝ) / 2))
          refine h1.congr (Eventually.of_forall fun z => ?_)
          unfold maxwellian; simp only [sub_zero, one_mul]; congr 2; ring
        have hprod_k : Integrable (fun q : Vec3 × Vec3 => g q.2 * maxwellian 1 0 (εk k) (q.1 - q.2) * φ q.1)
            (volume.prod volume) := by
          have hdom : Integrable (fun q : Vec3 × Vec3 => (Mφ' * g q.1) * maxwellian 1 0 (εk k) q.2)
              (volume.prod volume) := (hg_int.const_mul Mφ').mul_prod hγk_int
          have h1 : Integrable (fun q : Vec3 × Vec3 => g q.1 * maxwellian 1 0 (εk k) q.2 * φ (q.1 + q.2))
              (volume.prod volume) := by
            refine hdom.mono' (((hg_meas.comp measurable_fst).mul
              ((by unfold maxwellian; fun_prop : Measurable (maxwellian 1 0 (εk k))).comp measurable_snd)).mul
              (hφ_cont.measurable.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
              (Eventually.of_forall fun ⟨y, z⟩ => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hg_nn y) (maxwellian_pos zero_lt_one (hεk_pos k) 0 z).le)]
            have hle := hφ_le (y + z)
            have hnn := mul_nonneg (hg_nn y) (maxwellian_pos zero_lt_one (hεk_pos k) 0 z).le
            nlinarith
          simpa [Function.comp_def, vec3ShearEquiv] using
            (vec3ShearEquiv_mp.symm.integrable_comp_emb vec3ShearEquiv.symm.measurableEmbedding).mpr h1
        have hstep1 : (∫ v : Vec3, (∫ y : Vec3, g y * maxwellian 1 0 (εk k) (v - y)) * φ v) =
            ∫ v : Vec3, ∫ y : Vec3, g y * maxwellian 1 0 (εk k) (v - y) * φ v := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only; rw [← integral_mul_const]
        rw [hstep1, integral_integral_swap hprod_k]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        have hstep2 : (∫ v : Vec3, g y * maxwellian 1 0 (εk k) (v - y) * φ v) =
            g y * ∫ z : Vec3, maxwellian 1 0 (εk k) z * φ (z + y) := by
          have h1 : (fun v : Vec3 => g y * maxwellian 1 0 (εk k) (v - y) * φ v) =
              (fun v : Vec3 => g y * (maxwellian 1 0 (εk k) (v - y) * φ ((v - y) + y))) := by
            ext v; simp [mul_assoc]
          rw [h1, integral_const_mul, integral_sub_right_eq_self (fun z => maxwellian 1 0 (εk k) z * φ (z + y)) y]
        rw [hstep2]; congr 1
        have hc_pos : 0 < Real.sqrt (εk k) := Real.sqrt_pos.mpr (hεk_pos k)
        have hscale := integral_comp_smul_vec3 hc_pos (fun z : Vec3 => maxwellian 1 0 (εk k) z * φ (z + y))
        have hsc_inv : (∫ z : Vec3, maxwellian 1 0 (εk k) z * φ (z + y)) =
            (Real.sqrt (εk k)) ^ 3 * ∫ ξ : Vec3, maxwellian 1 0 (εk k) (Real.sqrt (εk k) • ξ) * φ (Real.sqrt (εk k) • ξ + y) := by
          rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_pos hc_pos 3).ne', one_mul]
        rw [hsc_inv, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [add_comm (Real.sqrt (εk k) • ξ) y]
        have hγ_scale : (Real.sqrt (εk k)) ^ 3 * maxwellian 1 0 (εk k) (Real.sqrt (εk k) • ξ) =
            maxwellian 1 0 1 ξ := by
          unfold maxwellian
          simp only [sub_zero, one_mul, mul_one]
          have hnorm_sc : ‖Real.sqrt (εk k) • ξ‖ ^ 2 / (2 * εk k) = ‖ξ‖ ^ 2 / 2 := by
            rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, Real.sq_sqrt (hεk_pos k).le]
            field_simp [(hεk_pos k).ne']
          have hpow_sc : (Real.sqrt (εk k)) ^ 3 * (2 * Real.pi * εk k) ^ (-(3 : ℝ) / 2) =
              (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (hεk_pos k).le]
            have h1 : (Real.sqrt (εk k)) ^ 3 = (εk k) ^ ((3 : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hεk_pos k).le]; norm_num
            rw [h1, ← mul_assoc, mul_comm ((εk k) ^ ((3 : ℝ) / 2)), mul_assoc,
              ← Real.rpow_add (hεk_pos k), show (3 : ℝ) / 2 + (-(3 : ℝ) / 2) = 0 by ring,
              Real.rpow_zero, mul_one]
          have hneg : -‖Real.sqrt (εk k) • ξ‖ ^ 2 / (2 * εk k) = -‖ξ‖ ^ 2 / 2 := by
            rw [neg_div, hnorm_sc, neg_div]
          rw [← mul_assoc, hpow_sc, hneg]
        rw [← mul_assoc, hγ_scale]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence
        (fun y : Vec3 => Mφ' * g y)
        (fun k => (hg_meas.mul (((by unfold maxwellian; fun_prop : Measurable (maxwellian 1 0 1)).comp measurable_snd).mul
          (hφ_cont.measurable.comp (measurable_fst.add (measurable_snd.const_smul (Real.sqrt (εk k)))))).stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable)
        (hg_int.const_mul Mφ')
        (fun k => Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn y)]
        have hbd : |∫ ξ : Vec3, maxwellian 1 0 1 ξ * φ (y + Real.sqrt (εk k) • ξ)| ≤ Mφ' := by
          calc |∫ ξ : Vec3, maxwellian 1 0 1 ξ * φ (y + Real.sqrt (εk k) • ξ)|
              ≤ ∫ ξ : Vec3, |maxwellian 1 0 1 ξ * φ (y + Real.sqrt (εk k) • ξ)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ ξ : Vec3, Mφ' * maxwellian 1 0 1 ξ := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (hγ1_int.const_mul Mφ') (Eventually.of_forall fun ξ => ?_)
                dsimp only
                rw [abs_mul, abs_of_nonneg (maxwellian_pos zero_lt_one zero_lt_one 0 ξ).le, mul_comm]
                exact mul_le_mul_of_nonneg_right (hφ_le _) (maxwellian_pos zero_lt_one zero_lt_one 0 ξ).le
            _ = Mφ' := by rw [integral_const_mul, integral_maxwellian zero_lt_one 0, mul_one]
        nlinarith [hg_nn y]
      · refine Tendsto.mul tendsto_const_nhds ?_
        have hinner : Tendsto (fun k => ∫ ξ : Vec3, maxwellian 1 0 1 ξ * φ (y + Real.sqrt (εk k) • ξ))
            atTop (nhds (∫ ξ : Vec3, maxwellian 1 0 1 ξ * φ y)) := by
          refine tendsto_integral_of_dominated_convergence
            (fun ξ : Vec3 => Mφ' * maxwellian 1 0 1 ξ)
            (fun k => ((by unfold maxwellian; fun_prop : Measurable (maxwellian 1 0 1)).mul
              (hφ_cont.measurable.comp (measurable_const.add (measurable_id.const_smul (Real.sqrt (εk k)))))).aestronglyMeasurable)
            (hγ1_int.const_mul Mφ')
            (fun k => Eventually.of_forall fun ξ => ?_)
            (Eventually.of_forall fun ξ => ?_)
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwellian_pos zero_lt_one zero_lt_one 0 ξ).le, mul_comm]
            exact mul_le_mul_of_nonneg_right (hφ_le _) (maxwellian_pos zero_lt_one zero_lt_one 0 ξ).le
          · refine Tendsto.mul tendsto_const_nhds ?_
            have hsqrt : Tendsto (fun k => Real.sqrt (εk k)) atTop (nhds 0) := by
              have h := (Real.continuous_sqrt.tendsto 0).comp hεk_tend
              simpa [Function.comp_def, Real.sqrt_zero] using h
            have harg : Tendsto (fun k => y + Real.sqrt (εk k) • ξ) atTop (nhds y) := by
              have h := tendsto_const_nhds (x := y) |>.add (hsqrt.smul (tendsto_const_nhds (x := ξ)))
              simpa using h
            exact (hφ_cont.tendsto y).comp harg
        simpa [integral_mul_const, integral_maxwellian zero_lt_one 0] using hinner
    have heq_k : ∀ k, (∫ v : Vec3, (∫ y : Vec3, g y * maxwellian 1 0 (εk k) (v - y)) * φ v) =
        ∫ v : Vec3, maxwellian m u (temp + εk k) v * φ v := fun k =>
      integral_congr_ae ((hgε_eq_maxw (εk k) (hεk_pos k)).mono fun v hv => by simp [hv])
    have heq_lim := tendsto_nhds_unique hlim_g (by simpa [heq_k] using hlim_M)
    have hM_int : Integrable (fun v : Vec3 => maxwellian m u temp v * φ v) volume := by
      refine (hφ_int.abs.const_mul (m * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2))).mono'
        ((by unfold maxwellian; fun_prop : Measurable (maxwellian m u temp)).mul hφ_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwellian_pos hm_pos htemp_pos u v).le]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      unfold maxwellian
      have hexp : Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hpre : 0 ≤ m * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) := by positivity
      nlinarith
    have hgφ_int : Integrable (fun v : Vec3 => g v * φ v) volume :=
      (hg_int.const_mul Mφ').mono' (hg_meas.mul hφ_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn v), mul_comm]
          exact mul_le_mul_of_nonneg_right (hφ_le v) (hg_nn v))
    have hsub : (fun v : Vec3 => (g v - maxwellian m u temp v) * φ v) =
        (fun v : Vec3 => g v * φ v - maxwellian m u temp v * φ v) := by ext v; ring
    rw [hsub, integral_sub hgφ_int hM_int, heq_lim, sub_self]
  -- Apply `ae_eq_zero_of_forall_cc_integral_eq_zero` to `g - maxwellian m u temp`
  have hB_bd : ∀ v : Vec3, |g v - maxwellian m u temp v| ≤ W + m * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) := by
    intro v
    have h1 : 1 ≤ ang v ^ p := Real.one_le_rpow (one_le_ang v) (by linarith)
    have hgW : g v ≤ W := by nlinarith [hg_nn v, hg_bd v]
    have hM_le : maxwellian m u temp v ≤ m * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) := by
      unfold maxwellian
      have hexp : Real.exp (-‖v - u‖ ^ 2 / (2 * temp)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hpre : 0 ≤ m * (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) := by positivity
      nlinarith
    rw [abs_le]
    exact ⟨by linarith [hg_nn v, maxwellian_pos hm_pos htemp_pos u v],
           by linarith [hg_nn v, maxwellian_pos hm_pos htemp_pos u v]⟩
  have hae0 := ae_eq_zero_of_forall_cc_integral_eq_zero
    (hg_meas.sub (by unfold maxwellian; fun_prop))
    (by positivity) hB_bd hdiff_zero
  filter_upwards [hae0] with v hv
  exact sub_eq_zero.mp hv

/-- **Helper F:** If `fn → G` in `L¹(stMeasure)` and `∫_0^1 dissipation1D (fn t) dt → 0`, then for
a.e. `(t, x) ∈ (0, 1) × 𝕋`, the velocity slice `G t (x, ·)` is either `0` a.e. or a local
Maxwellian a.e. -/
lemma local_maxwellian_of_zero_dissipation
    (hCIP : CIPChapter3)
    {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W)
    (fn : ℕ → ℝ → Torus1 × Vec3 → ℝ) (G : ℝ → Torus1 × Vec3 → ℝ)
    (hfn_meas : ∀ n, Measurable (Function.uncurry (fn n)))
    (hG_meas : Measurable (Function.uncurry G))
    (hfn_nn : ∀ n t xv, 0 ≤ fn n t xv)
    (hG_bd : ∀ t xv, 0 ≤ G t xv ∧ ang xv.2 ^ p * G t xv ≤ W)
    (hL1 : Tendsto
      (fun n => ∫⁻ txv : ℝ × Torus1 × Vec3,
        ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure)
      atTop (nhds 0))
    (hdiss : Tendsto
      (fun n => ∫⁻ t in Ioo (0 : ℝ) 1, dissipation1D (fn n t))
      atTop (nhds 0)) :
    ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      (∀ᵐ v : Vec3 ∂volume, G tx.1 (tx.2, v) = 0) ∨
      ∃ (ρ temp : ℝ) (u : Vec3), 0 < ρ ∧ 0 < temp ∧
        ∀ᵐ v : Vec3 ∂volume, G tx.1 (tx.2, v) = maxwellian ρ u temp v := by
  -- Extract Borel-Cantelli subsequence `φ` with `∫⁻ |fn (φ k) - G| ≤ (1/2)^k`
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∫⁻ txv : ℝ × Torus1 × Vec3, ENNReal.ofReal |fn n txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
      ((1 / 2 : ℝ≥0∞) ^ k) := fun k => by
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ k :=
      ENNReal.pow_pos (ENNReal.div_pos one_ne_zero (by norm_num)) k
    exact (ENNReal.tendsto_atTop_zero.mp hL1) _ hpos
  choose N_of hN_of using hex
  let φ : ℕ → ℕ := Nat.rec (N_of 0) (fun k prev => max (prev + 1) (N_of (k + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_bd : ∀ k : ℕ,
      (∫⁻ txv : ℝ × Torus1 × Vec3, ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) ≤
      (1 / 2 : ℝ≥0∞) ^ k := by
    intro k; cases k with
    | zero => exact hN_of 0 _ le_rfl
    | succ k => exact hN_of (k + 1) _ (le_max_right _ _)
  -- Hence `fn (φ k) → G` a.e. on `stMeasure`
  have hsum_lt : (∫⁻ txv : ℝ × Torus1 × Vec3,
      ∑' k : ℕ, ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure) < ⊤ := by
    rw [lintegral_tsum (f := fun k (txv : ℝ × Torus1 × Vec3) => ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2|)
      (fun k => (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((hfn_meas (φ k)).sub hG_meas))).aemeasurable)]
    calc (∑' k : ℕ, ∫⁻ txv : ℝ × Torus1 × Vec3,
            ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2| ∂stMeasure)
        ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := ENNReal.tsum_le_tsum hφ_bd
      _ = (1 - (1 / 2 : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric (1 / 2 : ℝ≥0∞)
      _ < ⊤ := by
          rw [ENNReal.inv_lt_top]
          have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
            rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
          exact tsub_pos_of_lt hlt
  have hae_conv_st : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂stMeasure,
      Tendsto (fun k => fn (φ k) txv.1 txv.2) atTop (nhds (G txv.1 txv.2)) := by
    have hm_tsum : Measurable (fun txv : ℝ × Torus1 × Vec3 =>
        ∑' k : ℕ, ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2|) := by
      have heq : (fun txv : ℝ × Torus1 × Vec3 => ∑' k : ℕ, ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2|) =
          fun txv => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2| := by
        ext txv; exact ENNReal.tsum_eq_iSup_nat
      rw [heq]
      exact Measurable.iSup fun N => Finset.measurable_sum _ fun k _ =>
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hfn_meas (φ k)).sub hG_meas))
    filter_upwards [ae_lt_top hm_tsum hsum_lt.ne] with txv htxv
    have h0 : Tendsto (fun k => ENNReal.ofReal |fn (φ k) txv.1 txv.2 - G txv.1 txv.2|) atTop (nhds 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top htxv.ne
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.mp h0) (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ))
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hle := (ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le).mp (hK k hk)
    linarith
  have hae_conv_slice : ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      ∀ᵐ v : Vec3 ∂volume, Tendsto (fun k => fn (φ k) tx.1 (tx.2, v)) atTop (nhds (G tx.1 (tx.2, v))) := by
    have hmp := measurePreserving_prodAssoc (volume.restrict (Ioo (0 : ℝ) 1))
      (volume : Measure Torus1) (volume : Measure Vec3)
    have h1' : ∀ᵐ txv : ℝ × Torus1 × Vec3 ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.prod volume),
        Tendsto (fun k => fn (φ k) txv.1 txv.2) atTop (nhds (G txv.1 txv.2)) := by
      unfold stMeasure at hae_conv_st; rwa [← Measure.volume_eq_prod]
    exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae h1')
  -- For a.e. `(tx, (v, w), σ)` under `μ_all := txMeasure × ((volume × volume) × sphereProb)`,
  -- both `g_k(v) g_k(w) → G(v) G(w)` AND `g_k(v') g_k(w') → G(v') G(w')`!
  let μColl : Measure ((Vec3 × Vec3) × Sphere2) := (volume.prod volume).prod sphereProb
  let μAll : Measure ((ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2)) := txMeasure.prod μColl
  have hae_conv_post : ∀ᵐ q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) ∂μAll,
      Tendsto (fun k => fn (φ k) q.1.1 (q.1.2, q.2.1.1) * fn (φ k) q.1.1 (q.1.2, q.2.1.2))
        atTop (nhds (G q.1.1 (q.1.2, q.2.1.1) * G q.1.1 (q.1.2, q.2.1.2))) ∧
      Tendsto (fun k => fn (φ k) q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
          fn (φ k) q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1))
        atTop (nhds (G q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
          G q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1))) := by
    have hmeas_good : MeasurableSet {q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) |
        Tendsto (fun k => fn (φ k) q.1.1 (q.1.2, q.2.1.1) * fn (φ k) q.1.1 (q.1.2, q.2.1.2))
          atTop (nhds (G q.1.1 (q.1.2, q.2.1.1) * G q.1.1 (q.1.2, q.2.1.2))) ∧
        Tendsto (fun k => fn (φ k) q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
            fn (φ k) q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1))
          atTop (nhds (G q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
            G q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1)))} := by
      have hm_lim : ∀ (u : ℕ → ((ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2)) → ℝ)
          (L : ((ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2)) → ℝ),
          (∀ k, Measurable (u k)) → Measurable L →
          MeasurableSet {q | Tendsto (fun k => u k q) atTop (nhds (L q))} := by
        intro u L hu hL
        have heq : {q | Tendsto (fun k => u k q) atTop (nhds (L q))} =
            ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k ≥ N, {q | |u k q - L q| < 1 / ((m : ℝ) + 1)} := by
          ext q; simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
          rw [Metric.tendsto_atTop]
          constructor
          · intro h m
            obtain ⟨N, hN⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
            exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
          · intro h δ hδ
            obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
            obtain ⟨N, hN⟩ := h m
            refine ⟨N, fun k hk => ?_⟩
            rw [Real.dist_eq]
            have h1 : 1 / ((m : ℝ) + 1) < δ := by
              rw [div_lt_iff₀ (by positivity)]
              have h2 := mul_lt_mul_of_pos_left (by linarith : δ⁻¹ < (m : ℝ) + 1) hδ
              rw [mul_inv_cancel₀ hδ.ne'] at h2; linarith
            exact lt_trans (hN k hk) h1
        rw [heq]
        exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
          MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
            measurableSet_lt (continuous_abs.measurable.comp ((hu k).sub hL)) measurable_const
      have hqt : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.1.1) := measurable_fst.fst
      have hqx : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.1.2) := measurable_fst.snd
      have hqv : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.2.1.1) := measurable_snd.fst.fst
      have hqw : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.2.1.2) := measurable_snd.fst.snd
      have hqσ : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.2.2.1) :=
        continuous_subtypeVal.measurable.comp measurable_snd.snd
      have hqv' : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) =>
          vPost q.2.1.1 q.2.1.2 q.2.2.1) := by
        unfold vPost
        exact ((hqv.add hqw).const_smul (1 / 2 : ℝ)).add
          (continuous_smul.measurable.comp
            (((continuous_norm.measurable.comp (hqv.sub hqw)).div_const 2).prodMk hqσ))
      have hqw' : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) =>
          wPost q.2.1.1 q.2.1.2 q.2.2.1) := by
        unfold wPost
        exact ((hqv.add hqw).const_smul (1 / 2 : ℝ)).sub
          (continuous_smul.measurable.comp
            (((continuous_norm.measurable.comp (hqv.sub hqw)).div_const 2).prodMk hqσ))
      exact (hm_lim _ _
        (fun k => ((hfn_meas (φ k)).comp (hqt.prodMk (hqx.prodMk hqv))).mul
          ((hfn_meas (φ k)).comp (hqt.prodMk (hqx.prodMk hqw))))
        ((hG_meas.comp (hqt.prodMk (hqx.prodMk hqv))).mul
          (hG_meas.comp (hqt.prodMk (hqx.prodMk hqw))))).inter
        (hm_lim _ _
          (fun k => ((hfn_meas (φ k)).comp (hqt.prodMk (hqx.prodMk hqv'))).mul
            ((hfn_meas (φ k)).comp (hqt.prodMk (hqx.prodMk hqw'))))
          ((hG_meas.comp (hqt.prodMk (hqx.prodMk hqv'))).mul
            (hG_meas.comp (hqt.prodMk (hqx.prodMk hqw')))))
    rw [Measure.ae_prod_iff_ae_ae hmeas_good]
    filter_upwards [hae_conv_slice] with tx htx
    -- For fixed `tx`, let `B = {v | ¬ fn(φ k) tx v → G tx v}` (`volume B = 0`)
    let B : Set Vec3 := {v : Vec3 | ¬ Tendsto (fun k => fn (φ k) tx.1 (tx.2, v)) atTop (nhds (G tx.1 (tx.2, v)))}
    have hB_null : volume B = 0 := by simpa [B, ae_iff] using htx
    have hB_meas : MeasurableSet B := by
      have heq : Bᶜ = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k ≥ N,
          {v : Vec3 | |fn (φ k) tx.1 (tx.2, v) - G tx.1 (tx.2, v)| < 1 / ((m : ℝ) + 1)} := by
        ext v; simp only [B, mem_compl_iff, mem_setOf_eq, not_not, mem_iInter, mem_iUnion]
        rw [Metric.tendsto_atTop]
        constructor
        · intro h m; obtain ⟨N, hN⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
          exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
        · intro h δ hδ
          obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹; obtain ⟨N, hN⟩ := h m
          refine ⟨N, fun k hk => ?_⟩; rw [Real.dist_eq]
          have h1 : 1 / ((m : ℝ) + 1) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := mul_lt_mul_of_pos_left (by linarith : δ⁻¹ < (m : ℝ) + 1) hδ
            rw [mul_inv_cancel₀ hδ.ne'] at h2; linarith
          exact lt_trans (hN k hk) h1
      rw [← compl_compl B, heq]
      exact (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
        MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          measurableSet_lt (continuous_abs.measurable.comp
            (((hfn_meas (φ k)).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
              (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))))
            measurable_const).compl
    -- Use `collision_exchange_lintegral` to show `v' ∉ B ∧ w' ∉ B` a.e.!
    let indB : Vec3 → ℝ≥0∞ := B.indicator (fun _ => 1)
    have hindB_meas : Measurable indB := measurable_const.indicator hB_meas
    let F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ≥0∞ := fun _ _ v' w' => indB v' + indB w'
    have hF_meas : Measurable (fun q : (Vec3 × Vec3) × (Vec3 × Vec3) => F q.1.1 q.1.2 q.2.1 q.2.2) :=
      (hindB_meas.comp measurable_snd.fst).add (hindB_meas.comp measurable_snd.snd)
    have hpost_zero : (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * (indB (vPost v w σ.1) + indB (wPost v w σ.1)) ∂sphereProb) = 0 := by
      have hexch := collision_exchange_lintegral F hF_meas
      change (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal ‖v - w‖ * F v w (vPost v w σ.1) (wPost v w σ.1) ∂sphereProb) = 0
      rw [hexch]
      dsimp only [F]
      have hvw0 : ∀ᵐ v : Vec3 ∂volume, ∀ᵐ w : Vec3 ∂volume, indB v + indB w = 0 := by
        filter_upwards [htx] with v hv
        filter_upwards [htx] with w hw
        have hv' : v ∉ B := fun h => h hv
        have hw' : w ∉ B := fun h => h hw
        simp [indB, hv', hw']
      rw [lintegral_eq_zero_iff (by
        have hm1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
            ENNReal.ofReal ‖q.1.1 - q.1.2‖ * (indB q.1.1 + indB q.1.2)) :=
          (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
            (measurable_fst.fst.sub measurable_fst.snd))).mul
            ((hindB_meas.comp measurable_fst.fst).add (hindB_meas.comp measurable_fst.snd))
        exact hm1.lintegral_prod_right'.lintegral_prod_right')]
      filter_upwards [hvw0] with v hv
      simp only [Pi.zero_apply]
      rw [lintegral_eq_zero_iff (by
        have hm2 : Measurable (fun q : Vec3 × Sphere2 =>
            ENNReal.ofReal ‖v - q.1‖ * (indB v + indB q.1)) :=
          (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
            (measurable_const.sub measurable_fst))).mul
            (measurable_const.add (hindB_meas.comp measurable_fst))
        exact hm2.lintegral_prod_right')]
      filter_upwards [hv] with w hw
      simp [hw]
    have hpost_ae : ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂μColl,
        ENNReal.ofReal ‖vwσ.1.1 - vwσ.1.2‖ *
          (indB (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) + indB (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1)) = 0 := by
      have hm_post : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
            (indB (vPost q.1.1 q.1.2 q.2.1) + indB (wPost q.1.1 q.1.2 q.2.1))) := by
        have hv' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by
          unfold vPost
          exact ((measurable_fst.fst.add measurable_fst.snd).const_smul (1 / 2 : ℝ)).add
            (continuous_smul.measurable.comp
              (((continuous_norm.measurable.comp (measurable_fst.fst.sub measurable_fst.snd)).div_const 2).prodMk
                (continuous_subtypeVal.measurable.comp measurable_snd)))
        have hw' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by
          unfold wPost
          exact ((measurable_fst.fst.add measurable_fst.snd).const_smul (1 / 2 : ℝ)).sub
            (continuous_smul.measurable.comp
              (((continuous_norm.measurable.comp (measurable_fst.fst.sub measurable_fst.snd)).div_const 2).prodMk
                (continuous_subtypeVal.measurable.comp measurable_snd)))
        exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
          (measurable_fst.fst.sub measurable_fst.snd))).mul
          ((hindB_meas.comp hv').add (hindB_meas.comp hw'))
      change (fun vwσ : (Vec3 × Vec3) × Sphere2 =>
          ENNReal.ofReal ‖vwσ.1.1 - vwσ.1.2‖ *
            (indB (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) + indB (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1))) =ᵐ[μColl] 0
      rw [← lintegral_eq_zero_iff hm_post]
      dsimp only [μColl]
      rw [MeasureTheory.lintegral_prod _ hm_post.aemeasurable,
        MeasureTheory.lintegral_prod _ hm_post.lintegral_prod_right'.aemeasurable]
      exact hpost_zero
    have hpre_v : ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂μColl,
        Tendsto (fun k => fn (φ k) tx.1 (tx.2, vwσ.1.1)) atTop (nhds (G tx.1 (tx.2, vwσ.1.1))) :=
      Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst) htx
    have hpre_w : ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂μColl,
        Tendsto (fun k => fn (φ k) tx.1 (tx.2, vwσ.1.2)) atTop (nhds (G tx.1 (tx.2, vwσ.1.2))) :=
      Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst) htx
    have hne_vw : ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂μColl, vwσ.1.1 ≠ vwσ.1.2 := by
      have h1 : ∀ᵐ vw : Vec3 × Vec3 ∂(volume.prod volume), vw.1 ≠ vw.2 := by
        have hms : MeasurableSet {p : Vec3 × Vec3 | p.1 ≠ p.2} :=
          (measurableSet_eq_fun measurable_fst measurable_snd).compl
        rw [Measure.ae_prod_iff_ae_ae hms]
        exact Eventually.of_forall fun v => by rw [ae_iff]; simp [eq_comm]
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    filter_upwards [hpre_v, hpre_w, hpost_ae, hne_vw] with vwσ hv hw hpost hne
    have hnorm_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ‖vwσ.1.1 - vwσ.1.2‖ :=
      ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hsum0 : indB (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) + indB (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1) = 0 :=
      (mul_eq_zero.mp hpost).resolve_left hnorm_pos.ne'
    have hv'0 : indB (vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) = 0 := (add_eq_zero.mp hsum0).1
    have hw'0 : indB (wPost vwσ.1.1 vwσ.1.2 vwσ.2.1) = 0 := (add_eq_zero.mp hsum0).2
    have hv'_conv : Tendsto (fun k => fn (φ k) tx.1 (tx.2, vPost vwσ.1.1 vwσ.1.2 vwσ.2.1))
        atTop (nhds (G tx.1 (tx.2, vPost vwσ.1.1 vwσ.1.2 vwσ.2.1))) := by
      by_contra hnot
      have hmem : vPost vwσ.1.1 vwσ.1.2 vwσ.2.1 ∈ B := hnot
      simp [indB, hmem] at hv'0
    have hw'_conv : Tendsto (fun k => fn (φ k) tx.1 (tx.2, wPost vwσ.1.1 vwσ.1.2 vwσ.2.1))
        atTop (nhds (G tx.1 (tx.2, wPost vwσ.1.1 vwσ.1.2 vwσ.2.1))) := by
      by_contra hnot
      have hmem : wPost vwσ.1.1 vwσ.1.2 vwσ.2.1 ∈ B := hnot
      simp [indB, hmem] at hw'0
    exact ⟨hv.mul hw, hv'_conv.mul hw'_conv⟩
  -- Apply `dissipTerm_lsc_nonneg` + Fatou (`lintegral_liminf_le`) on `μAll`!
  let Dof : (ℝ → Torus1 × Vec3 → ℝ) → ((ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2)) → ℝ≥0∞ :=
    fun h q => ENNReal.ofReal ‖q.2.1.1 - q.2.1.2‖ *
      dissipTerm (h q.1.1 (q.1.2, q.2.1.1) * h q.1.1 (q.1.2, q.2.1.2))
        (h q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
         h q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1))
  have hDof_meas : ∀ (h : ℝ → Torus1 × Vec3 → ℝ), Measurable (Function.uncurry h) → Measurable (Dof h) := by
    intro h hh
    have hqt : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.1.1) := measurable_fst.fst
    have hqx : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.1.2) := measurable_fst.snd
    have hqv : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.2.1.1) := measurable_snd.fst.fst
    have hqw : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.2.1.2) := measurable_snd.fst.snd
    have hqσ : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) => q.2.2.1) :=
      continuous_subtypeVal.measurable.comp measurable_snd.snd
    have hqv' : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) =>
        vPost q.2.1.1 q.2.1.2 q.2.2.1) := by
      unfold vPost
      exact ((hqv.add hqw).const_smul (1 / 2 : ℝ)).add
        (continuous_smul.measurable.comp
          (((continuous_norm.measurable.comp (hqv.sub hqw)).div_const 2).prodMk hqσ))
    have hqw' : Measurable (fun q : (ℝ × Torus1) × ((Vec3 × Vec3) × Sphere2) =>
        wPost q.2.1.1 q.2.1.2 q.2.2.1) := by
      unfold wPost
      exact ((hqv.add hqw).const_smul (1 / 2 : ℝ)).sub
        (continuous_smul.measurable.comp
          (((continuous_norm.measurable.comp (hqv.sub hqw)).div_const 2).prodMk hqσ))
    exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hqv.sub hqw))).mul
      (measurable_dissipTerm.comp
        (((hh.comp (hqt.prodMk (hqx.prodMk hqv))).mul (hh.comp (hqt.prodMk (hqx.prodMk hqw)))).prodMk
         ((hh.comp (hqt.prodMk (hqx.prodMk hqv'))).mul (hh.comp (hqt.prodMk (hqx.prodMk hqw'))))))
  have hDof_eq_diss : ∀ (h : ℝ → Torus1 × Vec3 → ℝ), Measurable (Function.uncurry h) →
      (1 / 4 : ℝ≥0∞) * (∫⁻ q, Dof h q ∂μAll) = ∫⁻ t in Ioo (0 : ℝ) 1, dissipation1D (h t) := by
    intro h hh
    have hm := hDof_meas h hh
    dsimp only [μAll, μColl]
    rw [MeasureTheory.lintegral_prod _ hm.aemeasurable]
    unfold txMeasure
    rw [MeasureTheory.lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
    rw [← lintegral_const_mul _ hm.lintegral_prod_right'.lintegral_prod_right']
    refine lintegral_congr fun t => ?_
    unfold dissipation1D
    congr 1
    refine lintegral_congr fun x => ?_
    have hm_tx : Measurable (fun vwσ : (Vec3 × Vec3) × Sphere2 => Dof h ((t, x), vwσ)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [MeasureTheory.lintegral_prod _ hm_tx.aemeasurable,
      MeasureTheory.lintegral_prod _ hm_tx.lintegral_prod_right'.aemeasurable]
  have hDG_zero : ∫⁻ q, Dof G q ∂μAll = 0 := by
    have hlsc : ∀ᵐ q ∂μAll, Dof G q ≤ liminf (fun k => Dof (fn (φ k)) q) atTop := by
      filter_upwards [hae_conv_post] with q hq
      dsimp only [Dof]
      have h1 := dissipTerm_lsc_nonneg
        (mul_nonneg (hG_bd q.1.1 (q.1.2, q.2.1.1)).1 (hG_bd q.1.1 (q.1.2, q.2.1.2)).1)
        (mul_nonneg (hG_bd q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1)).1
          (hG_bd q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1)).1)
        (fun k => mul_nonneg (hfn_nn (φ k) q.1.1 (q.1.2, q.2.1.1)) (hfn_nn (φ k) q.1.1 (q.1.2, q.2.1.2)))
        (fun k => mul_nonneg (hfn_nn (φ k) q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1))
          (hfn_nn (φ k) q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1)))
        hq.1 hq.2
      have h2 : ENNReal.ofReal ‖q.2.1.1 - q.2.1.2‖ *
          liminf (fun k => dissipTerm
            (fn (φ k) q.1.1 (q.1.2, q.2.1.1) * fn (φ k) q.1.1 (q.1.2, q.2.1.2))
            (fn (φ k) q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
             fn (φ k) q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1))) atTop ≤
          liminf (fun k => ENNReal.ofReal ‖q.2.1.1 - q.2.1.2‖ *
            dissipTerm
              (fn (φ k) q.1.1 (q.1.2, q.2.1.1) * fn (φ k) q.1.1 (q.1.2, q.2.1.2))
              (fn (φ k) q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
               fn (φ k) q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1))) atTop := by
        set c : ℝ≥0∞ := ENNReal.ofReal ‖q.2.1.1 - q.2.1.2‖
        set u : ℕ → ℝ≥0∞ := fun k => dissipTerm
          (fn (φ k) q.1.1 (q.1.2, q.2.1.1) * fn (φ k) q.1.1 (q.1.2, q.2.1.2))
          (fn (φ k) q.1.1 (q.1.2, vPost q.2.1.1 q.2.1.2 q.2.2.1) *
           fn (φ k) q.1.1 (q.1.2, wPost q.2.1.1 q.2.1.2 q.2.2.1))
        rcases eq_or_ne c 0 with hc0 | hc0
        · simp [hc0]
        · by_contra hnot
          push Not at hnot
          obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hnot
          have hlt : c⁻¹ * b < liminf u atTop := by
            calc c⁻¹ * b = b * c⁻¹ := mul_comm _ _
              _ < (c * liminf u atTop) * c⁻¹ :=
                  ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
                    (ENNReal.inv_ne_top.mpr hc0) hb_lt
              _ = liminf u atTop := by
                  rw [mul_comm c, mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, mul_one]
          have hev : ∀ᶠ k in atTop, c⁻¹ * b < u k := Filter.eventually_lt_of_lt_liminf hlt
          have hev' : ∀ᶠ k in atTop, b ≤ c * u k := hev.mono fun k hk => by
            calc b = c * (c⁻¹ * b) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
              _ ≤ c * u k := mul_le_mul_of_nonneg_left hk.le bot_le
          exact not_le_of_gt hb_gt (Filter.le_liminf_of_le (by isBoundedDefault) hev')
      exact le_trans (mul_le_mul_of_nonneg_left h1 bot_le) h2
    have hfatou : (∫⁻ q, Dof G q ∂μAll) ≤ liminf (fun k => ∫⁻ q, Dof (fn (φ k)) q ∂μAll) atTop :=
      le_trans (lintegral_mono_ae hlsc) (lintegral_liminf_le fun k => hDof_meas (fn (φ k)) (hfn_meas (φ k)))
    have hlim_zero : Tendsto (fun k => ∫⁻ q, Dof (fn (φ k)) q ∂μAll) atTop (nhds 0) := by
      have hsub := hdiss.comp hφ_strict.tendsto_atTop
      have hmul := ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) hsub (Or.inr (by norm_num))
      have heq : ∀ k, (4 : ℝ≥0∞) * (∫⁻ t in Ioo (0 : ℝ) 1, dissipation1D (fn (φ k) t)) =
          ∫⁻ q, Dof (fn (φ k)) q ∂μAll := fun k => by
        rw [← hDof_eq_diss (fn (φ k)) (hfn_meas (φ k)), ← mul_assoc]
        have h4 : (4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 1 := by
          rw [mul_one_div, ENNReal.div_self (by norm_num) (by norm_num)]
        rw [h4, one_mul]
      simpa [Function.comp_def, heq] using hmul
    rw [hlim_zero.liminf_eq] at hfatou
    exact le_antisymm hfatou bot_le
  -- Hence for a.e. `tx ∂txMeasure`, `G tx v * G tx w = G tx v' * G tx w'` for a.e. `vwσ ∂μColl`!
  have hDG_ae0 : ∀ᵐ q ∂μAll, Dof G q = 0 :=
    (lintegral_eq_zero_iff (hDof_meas G hG_meas)).mp hDG_zero
  have hboltz_tx : ∀ᵐ tx : ℝ × Torus1 ∂txMeasure,
      ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂μColl,
        G tx.1 (tx.2, vwσ.1.1) * G tx.1 (tx.2, vwσ.1.2) =
          G tx.1 (tx.2, vPost vwσ.1.1 vwσ.1.2 vwσ.2.1) *
          G tx.1 (tx.2, wPost vwσ.1.1 vwσ.1.2 vwσ.2.1) := by
    have h1 := Measure.ae_ae_of_ae_prod hDG_ae0
    have hne_vw : ∀ᵐ vwσ : (Vec3 × Vec3) × Sphere2 ∂μColl, vwσ.1.1 ≠ vwσ.1.2 := by
      have h' : ∀ᵐ vw : Vec3 × Vec3 ∂(volume.prod volume), vw.1 ≠ vw.2 := by
        have hms : MeasurableSet {p : Vec3 × Vec3 | p.1 ≠ p.2} :=
          (measurableSet_eq_fun measurable_fst measurable_snd).compl
        rw [Measure.ae_prod_iff_ae_ae hms]
        exact Eventually.of_forall fun v => by rw [ae_iff]; simp [eq_comm]
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h'
    filter_upwards [h1] with tx htx
    filter_upwards [htx, hne_vw] with vwσ hq hne
    have hnorm_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ‖vwσ.1.1 - vwσ.1.2‖ :=
      ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hd0 := (mul_eq_zero.mp hq).resolve_left hnorm_pos.ne'
    exact eq_of_dissipTerm_eq_zero
      (mul_nonneg (hG_bd tx.1 (tx.2, vwσ.1.1)).1 (hG_bd tx.1 (tx.2, vwσ.1.2)).1)
      (mul_nonneg (hG_bd tx.1 (tx.2, vPost vwσ.1.1 vwσ.1.2 vwσ.2.1)).1
        (hG_bd tx.1 (tx.2, wPost vwσ.1.1 vwσ.1.2 vwσ.2.1)).1)
      hd0
  filter_upwards [hboltz_tx] with tx htx
  exact maxwellian_of_zero_boltzmann_nonneg hCIP hp hW
    (hG_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun v => (hG_bd tx.1 (tx.2, v)).1)
    (fun v => (hG_bd tx.1 (tx.2, v)).2)
    htx

end BoltzmannRelaxation

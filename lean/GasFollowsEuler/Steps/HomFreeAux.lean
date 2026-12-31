-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows
public import GasFollowsEuler.Steps.HomogeneousAuxScale
public import GasFollowsEuler.Steps.HomogeneousAuxLin
public import GasFollowsEuler.Steps.HomogeneousAuxRelax
public import GasFollowsEuler.Steps.HomogeneousAuxEx
import GasFollowsEuler.Steps.ErrMomentsAux

public import GasFollowsEuler.Steps.ErrMomentsAux

public import GasFollowsEuler.Steps.ProfileAux

public import GasFollowsEuler.Steps.GoodTimesAuxLib

public import BoltzmannRelaxation.Proofs.PartA_Main

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-!
# The uniform bound for homogeneous solutions, a direct proof

At each time the solution has mass one, energy three and an entropy of at most `H₀`. This gives a lower bound of the collision
frequency, and it makes the part of the gas with a large density small. For large velocities the gain is less than the loss
(`ZhuGainLossZ4`). For bounded velocities Carleman's representation and the inequality of Cauchy and Schwarz bound the gain by
`∫ ⟨w - v⟩² g² dw`, which is at most a constant plus a small multiple of the norm. So the norm cannot grow above a constant.
-/

namespace GasFollowsEuler.HomFreeAux

open MeasureTheory Set Filter BoltzmannRelaxation GoodTimesAux

open scoped ENNReal Topology

/-- What is known of the solution at one time. -/
structure Slice (p H₀ : ℝ) (g : Vec3 → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ v, 0 ≤ g v
  fin : weightedSupENNVel p g < ⊤
  mass : ∫ v, g v = 1
  energy : ∫ v, ‖v‖ ^ 2 * g v = 3
  ent : ∫ v, relDensity (g v) (stdGas v) ≤ H₀

/-! ### The gain term for bounded velocities -/

lemma mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · exact (mul_le_mul_left h b).trans (by rw [← sq]; exact le_add_self)
  · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_self_add)

lemma ray_sq_le {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w) (v : Vec3) (ω : Sphere2) :
    core_ray v g ω.1 ^ 2 ≤
      ENNReal.ofReal Real.pi * core_ray v (fun w => ‖v - w‖ * (ang (w - v) ^ 2 * g w ^ 2)) ω.1 := by
  have hω : ‖ω.1‖ = 1 := by simp
  let F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (angR s * s * g (v + s • ω.1))
  let k : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (angR s)⁻¹
  have hangR : Measurable angR := by unfold angR; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  have hk : Measurable k := by unfold k; fun_prop
  have h0 : core_ray v g ω.1 = ∫⁻ s in Ioi (0 : ℝ), (F * k) s := by
    unfold core_ray
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    have ha := angR_pos s
    change _ = ENNReal.ofReal (angR s * s * g (v + s • ω.1)) * ENNReal.ofReal (angR s)⁻¹
    rw [← ENNReal.ofReal_mul hs'.le, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ha.le hs'.le) (hn _))]
    congr 1
    field_simp
  have hF2 : (∫⁻ s in Ioi (0 : ℝ), F s ^ (2 : ℝ)) =
      core_ray v (fun w => ‖v - w‖ * (ang (w - v) ^ 2 * g w ^ 2)) ω.1 := by
    unfold core_ray
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    have ha := angR_pos s
    have hns : ‖s • ω.1‖ = s := by rw [norm_smul, hω, Real.norm_eq_abs, abs_of_pos hs', mul_one]
    have hd : ‖v - (v + s • ω.1)‖ = s := by rw [sub_add_cancel_left, norm_neg, hns]
    have hd' : ang (v + s • ω.1 - v) = angR s := by unfold ang; rw [add_sub_cancel_left, hns]
    change ENNReal.ofReal (angR s * s * g (v + s • ω.1)) ^ (2 : ℝ) = _
    beta_reduce
    rw [hd, hd', ENNReal.rpow_two, ← ENNReal.ofReal_pow (mul_nonneg (mul_nonneg ha.le hs'.le) (hn _)),
      ← ENNReal.ofReal_mul hs'.le]
    congr 1
    ring
  have hk2 : (∫⁻ s in Ioi (0 : ℝ), k s ^ (2 : ℝ)) ≤ ENNReal.ofReal Real.pi := by
    rw [← integral_univ_inv_one_add_sq,
      ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq (Eventually.of_forall fun s => by positivity)]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => le_of_eq ?_)
    change ENNReal.ofReal (angR s)⁻¹ ^ (2 : ℝ) = _
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (inv_nonneg.mpr (angR_pos s).le), inv_pow, angR_sq]
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi (0 : ℝ))) Real.HolderConjugate.two_two
    hF.aemeasurable hk.aemeasurable
  rw [← h0, hF2] at hhol
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc core_ray v g ω.1 ^ 2 ≤ _ := pow_le_pow_left hhol 2
    _ = core_ray v (fun w => ‖v - w‖ * (ang (w - v) ^ 2 * g w ^ 2)) ω.1 * ∫⁻ s in Ioi (0 : ℝ), k s ^ (2 : ℝ) := by
      rw [mul_pow, hsq, hsq]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_left hk2 _

lemma gain_sq (hZ5 : ZhuCarlemanZ5) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w) (v : Vec3) :
    QplusENN g g v ≤ ENNReal.ofReal (4 * Real.pi) * ∫⁻ w : Vec3, ENNReal.ofReal (ang (w - v) ^ 2 * g w ^ 2) := by
  have hr := core_ray_meas v hg
  have hang := core_ang_meas
  have hvol : (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hG : Measurable (fun w => ang (w - v) ^ 2 * g w ^ 2) := by fun_prop
  have hA : (∫⁻ ω : Sphere2, (∫⁻ _θ in Ioc (0 : ℝ) (2 * Real.pi), core_ray v g ω.1 ^ 2) ∂sphereArea) ≤
      ENNReal.ofReal (2 * Real.pi * Real.pi) * ∫⁻ w : Vec3, ENNReal.ofReal (ang (w - v) ^ 2 * g w ^ 2) := by
    have hm1 : Measurable (fun ω : Sphere2 => core_ray v (fun w => ‖v - w‖ * (ang (w - v) ^ 2 * g w ^ 2)) ω.1) :=
      (core_ray_meas v (by fun_prop : Measurable fun w => ‖v - w‖ * (ang (w - v) ^ 2 * g w ^ 2))).comp
        measurable_subtypeVal
    rw [← core_ray_dist v hG, ← lintegral_const_mul _ hm1]
    refine lintegral_mono fun ω => ?_
    have h1 := mul_le_mul_right (ray_sq_le hg hn v ω) (ENNReal.ofReal (2 * Real.pi))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)] at h1
    rw [lintegral_const, hvol, mul_comm]
    exact h1
  have htwo : ∀ x : ℝ≥0∞, 2 * x = x + x := fun x => two_mul x
  have hswap := sphere_ortho_swap (fun a _ => core_ray v g a ^ 2) (by unfold Function.uncurry; fun_prop)
  rw [core_z5_rays hZ5 hg hg hn hn v]
  calc _ ≤ ENNReal.ofReal (1 / Real.pi) * ∫⁻ ω : Sphere2, ((∫⁻ _θ in Ioc (0 : ℝ) (2 * Real.pi), core_ray v g ω.1 ^ 2) +
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), core_ray v g (orthoDir ω θ) ^ 2) ∂sphereArea := by
        refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
        rw [← lintegral_add_left measurable_const]
        exact lintegral_mono fun θ => mul_le_sq_add_sq _ _
    _ = ENNReal.ofReal (1 / Real.pi) *
        (2 * ∫⁻ ω : Sphere2, (∫⁻ _θ in Ioc (0 : ℝ) (2 * Real.pi), core_ray v g ω.1 ^ 2) ∂sphereArea) := by
        rw [lintegral_add_left, ← hswap, htwo]
        simp only [lintegral_const]
        exact ((hr.comp measurable_subtypeVal).pow_const 2).mul_const _
    _ ≤ ENNReal.ofReal (1 / Real.pi) * (2 * (ENNReal.ofReal (2 * Real.pi * Real.pi) *
        ∫⁻ w : Vec3, ENNReal.ofReal (ang (w - v) ^ 2 * g w ^ 2))) :=
        mul_le_mul_right (mul_le_mul_right hA _) _
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have := Real.pi_pos.ne'
        field_simp
        norm_num

/-! ### Consequences of mass, energy and entropy -/

lemma stdGas_gasBd : ∃ K ≥ (1 : ℝ), ErrAux.GasBd K stdGas := by
  have hc : (⟨1, 1, 1, 1, 2, fun _ => 0⟩ : RefConst).Good :=
    ⟨by norm_num, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, fun _ => le_rfl⟩
  obtain ⟨K, hK, hbd⟩ := ErrAux.gas_two_sided hc
  refine ⟨K, hK, ?_⟩
  have hstd := hbd 1 0 1 le_rfl le_rfl (by simp) le_rfl le_rfl
  simpa [stdGas] using hstd

lemma stdGas_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

lemma stdGas_le_one (v : Vec3) : stdGas v ≤ 1 := by
  unfold stdGas maxwellian
  have h1 : (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by norm_num)
  have h2 : Real.exp (-‖v - 0‖ ^ 2 / (2 * 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := sq_nonneg ‖v - 0‖; linarith)
  rw [one_mul]
  exact (mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma Slice.ae_le {p H₀ S : ℝ} (hS : 0 ≤ S) {g : Vec3 → ℝ} (_h : Slice p H₀ g)
    (hb : weightedSupENNVel p g ≤ ENNReal.ofReal S) : ∀ᵐ v ∂volume, ang v ^ p * |g v| ≤ S :=
  Profile.ae_of_norm_le hS hb

lemma Slice.exists_bd {p H₀ : ℝ} {g : Vec3 → ℝ} (h : Slice p H₀ g) :
    ∃ S ≥ (1 : ℝ), weightedSupENNVel p g ≤ ENNReal.ofReal S :=
  ⟨max 1 (weightedSupENNVel p g).toReal, le_max_left _ _, by
    conv_lhs => rw [← ENNReal.ofReal_toReal h.fin.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)⟩

lemma Slice.int {p H₀ : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (h : Slice p H₀ g) :
    Integrable g ∧ Integrable (fun v => ‖v‖ ^ 2 * g v) ∧ Integrable (fun v => ang v ^ 2 * g v) ∧
      (∫ v, ang v ^ 2 * g v) = 4 ∧ Integrable (fun v => relDensity (g v) (stdGas v)) := by
  obtain ⟨S, hS, hb⟩ := h.exists_bd
  have hae := h.ae_le (by linarith) hb
  have i1 : Integrable g := Profile.integrable_of_ae_bound (by linarith) h.meas hae
  have i2 : Integrable (fun v => ang v ^ 2 * g v) := by
    have := (Profile.integrable_sq_mul (by linarith) h.meas hae).1
    simpa only [abs_of_nonneg (h.nonneg _)] using this
  have i3 : Integrable (fun v => ‖v‖ ^ 2 * g v) := by
    refine (i2.sub i1).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply, ang_sq]; ring
  obtain ⟨K, hK, hgb⟩ := stdGas_gasBd
  obtain ⟨C, -, hC⟩ := ErrAux.velEnt_bounds hp hK hS
  refine ⟨i1, i3, i2, ?_, (hC g stdGas ⟨h.meas, h.nonneg, hb⟩ hgb).1⟩
  have : (fun v => ang v ^ 2 * g v) = fun v => g v + ‖v‖ ^ 2 * g v := by
    funext v; rw [ang_sq]; ring
  rw [this, integral_add i1 i3, h.mass, h.energy]; norm_num

/-- The part of the gas with a large density is small. -/
lemma Slice.tail {p H₀ K : ℝ} (hp : 6 < p) (hK : Real.exp 2 ≤ K) {g : Vec3 → ℝ} (h : Slice p H₀ g) :
    Integrable ({v | K < g v}.indicator g) ∧ (∫ v, {v | K < g v}.indicator g v) ≤ 2 * H₀ / Real.log K := by
  obtain ⟨i1, -, -, -, i5⟩ := h.int hp
  have hms : MeasurableSet {v | K < g v} := measurableSet_lt measurable_const h.meas
  have hK0 : 0 < K := (Real.exp_pos 2).trans_le hK
  have hlog : 2 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).mpr hK
  have hi := i1.indicator hms
  refine ⟨hi, ?_⟩
  have hpt : ∀ v, {v | K < g v}.indicator g v ≤ 2 / Real.log K * relDensity (g v) (stdGas v) := by
    intro v
    have hrel : 0 ≤ relDensity (g v) (stdGas v) := ErrAux.relDensity_nonneg (h.nonneg v) (stdGas_pos v)
    by_cases hv : v ∈ {v | K < g v}
    · rw [indicator_of_mem hv]
      have hv' : K < g v := hv
      have hg0 : 0 < g v := hK0.trans hv'
      have hle : g v ≤ g v / stdGas v := by
        rw [le_div_iff₀ (stdGas_pos v)]
        exact mul_le_of_le_one_right hg0.le (stdGas_le_one v)
      have hl : Real.log K ≤ Real.log (g v / stdGas v) := Real.log_le_log hK0 (hv'.le.trans hle)
      have h1 : g v * Real.log K / 2 ≤ relDensity (g v) (stdGas v) := by
        unfold relDensity
        have := stdGas_pos v
        nlinarith [mul_le_mul_of_nonneg_left hl hg0.le, mul_le_mul_of_nonneg_left hlog hg0.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    · rw [indicator_of_notMem hv]
      positivity
  calc _ ≤ ∫ v, 2 / Real.log K * relDensity (g v) (stdGas v) := integral_mono hi (i5.const_mul _) hpt
    _ = 2 / Real.log K * ∫ v, relDensity (g v) (stdGas v) := integral_const_mul _ _
    _ ≤ 2 / Real.log K * H₀ := mul_le_mul_of_nonneg_left h.ent (by positivity)
    _ = _ := by ring

lemma Slice.nu_int {p H₀ : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (h : Slice p H₀ g) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) ∧ |‖v‖ - nu g v| ≤ 2 := by
  obtain ⟨i1, -, i3, e3, -⟩ := h.int hp
  have hgm := h.meas
  have hw : ∀ w : Vec3, ‖w‖ ≤ ang w ^ 2 / 2 := fun w => by rw [ang_sq]; nlinarith [sq_nonneg (‖w‖ - 1)]
  have iv : Integrable (fun w => ‖v - w‖ * g w) := by
    refine ((i1.const_mul ‖v‖).add (i3.const_mul (1 / 2))).mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (h.nonneg w))]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right ((norm_sub_le v w).trans (add_le_add_right (hw w) _)) (h.nonneg w)]
  refine ⟨iv, ?_⟩
  have e1 : ‖v‖ - nu g v = ∫ w, (‖v‖ * g w - ‖v - w‖ * g w) := by
    rw [integral_sub (i1.const_mul _) iv, integral_const_mul, h.mass, mul_one]; rfl
  rw [e1, ← Real.norm_eq_abs]
  calc ‖∫ w, (‖v‖ * g w - ‖v - w‖ * g w)‖ ≤ ∫ w, 1 / 2 * (ang w ^ 2 * g w) := by
        refine norm_integral_le_of_norm_le (i3.const_mul _) (Eventually.of_forall fun w => ?_)
        rw [← sub_mul, norm_mul, Real.norm_of_nonneg (h.nonneg w), Real.norm_eq_abs]
        have h1 : |‖v‖ - ‖v - w‖| ≤ ‖w‖ := by
          simpa using abs_norm_sub_norm_le v (v - w)
        nlinarith [mul_le_mul_of_nonneg_right (h1.trans (hw w)) (h.nonneg w)]
    _ = 2 := by rw [integral_const_mul, e3]; norm_num

/-- The collision frequency is at least `c ⟨v⟩`. -/
lemma nu_lower {p H₀ : ℝ} (hp : 6 < p) (hH₀ : 0 ≤ H₀) :
    ∃ c > (0 : ℝ), ∀ g : Vec3 → ℝ, Slice p H₀ g → ∀ v, c * ang v ≤ nu g v := by
  let K : ℝ := Real.exp (8 * H₀ + 2)
  have hK : Real.exp 2 ≤ K := Real.exp_le_exp.mpr (by linarith)
  have hK1 : 1 ≤ K := Real.one_le_exp (by linarith)
  have hlog : Real.log K = 8 * H₀ + 2 := Real.log_exp _
  let δ : ℝ := 1 / (40 * K)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hδK : 40 * K * δ = 1 := mul_one_div_cancel (by positivity)
  refine ⟨min (1 / 4) (δ / 10), lt_min (by norm_num) (by positivity), fun g h v => ?_⟩
  obtain ⟨i1, -, -, -, -⟩ := h.int hp
  obtain ⟨iv, hv2⟩ := h.nu_int hp v
  obtain ⟨it, htail⟩ := h.tail hp hK
  have hsmall : 2 * H₀ / Real.log K ≤ 1 / 4 := by
    rw [hlog, div_le_iff₀ (by linarith)]; linarith
  have hball : (volume : Measure Vec3).real (Metric.ball v δ) = δ ^ 3 * (Real.pi * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_ofReal (by positivity)]
  have hfin : (volume : Measure Vec3) (Metric.ball v δ) ≠ ⊤ := measure_ball_lt_top.ne
  have ib : Integrable ((Metric.ball v δ).indicator fun _ : Vec3 => K) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const hfin)
  have iab : Integrable (fun w => (Metric.ball v δ).indicator (fun _ : Vec3 => K) w + {v | K < g v}.indicator g w) :=
    ib.add it
  have hpt : ∀ w, δ * g w - δ * ((Metric.ball v δ).indicator (fun _ : Vec3 => K) w + {v | K < g v}.indicator g w) ≤
      ‖v - w‖ * g w := by
    intro w
    have hgw := h.nonneg w
    have h1 : 0 ≤ {v | K < g v}.indicator g w := indicator_nonneg (fun x _ => h.nonneg x) w
    by_cases hw : w ∈ Metric.ball v δ
    · rw [indicator_of_mem hw]
      have h2 : g w ≤ K + {v | K < g v}.indicator g w := by
        by_cases hx : w ∈ {v | K < g v}
        · rw [indicator_of_mem hx]; linarith
        · rw [indicator_of_notMem hx, add_zero]; exact not_lt.mp hx
      have := mul_le_mul_of_nonneg_left h2 hδ.le
      linarith [mul_nonneg (norm_nonneg (v - w)) hgw]
    · rw [indicator_of_notMem hw, zero_add]
      have h3 : δ ≤ ‖v - w‖ := by
        rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hw; exact hw
      have := mul_le_mul_of_nonneg_right h3 hgw
      linarith [mul_nonneg hδ.le h1]
  have hlow : δ / 2 ≤ nu g v := by
    have h1 := integral_mono ((i1.const_mul δ).sub (iab.const_mul δ)) iv hpt
    have h2 : (∫ w, (δ * g w - δ * ((Metric.ball v δ).indicator (fun _ : Vec3 => K) w +
        {v | K < g v}.indicator g w))) =
        δ - δ * (δ ^ 3 * (Real.pi * 4 / 3) * K + ∫ w, {v | K < g v}.indicator g w) := by
      rw [integral_sub (i1.const_mul δ) (iab.const_mul δ), integral_const_mul, integral_const_mul,
        h.mass, mul_one, integral_add ib it, integral_indicator measurableSet_ball, setIntegral_const, hball,
        smul_eq_mul]
    have h3 : δ ^ 3 * (Real.pi * 4 / 3) * K ≤ 1 / 4 := by
      have e1 : δ ^ 3 ≤ δ := by
        have : δ ^ 3 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
        simpa using this
      have e2 : Real.pi * 4 / 3 ≤ 16 / 3 := by linarith [Real.pi_le_four]
      have e3 : δ ^ 3 * (Real.pi * 4 / 3) ≤ δ * (16 / 3) :=
        mul_le_mul e1 e2 (by positivity) hδ.le
      have e4 := mul_le_mul_of_nonneg_right e3 (by linarith : (0 : ℝ) ≤ K)
      nlinarith
    have h4 : δ * (δ ^ 3 * (Real.pi * 4 / 3) * K + ∫ w, {v | K < g v}.indicator g w) ≤ δ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h5 : (∫ w, (δ * g w - δ * ((Metric.ball v δ).indicator (fun _ : Vec3 => K) w +
        {v | K < g v}.indicator g w))) ≤ nu g v := h1
    rw [h2] at h5
    linarith
  have ha0 := ang_pos v
  have ha1 := core_ang_le v
  rcases le_total 4 ‖v‖ with hvl | hvl
  · calc min (1 / 4) (δ / 10) * ang v ≤ 1 / 4 * ang v := mul_le_mul_of_nonneg_right (min_le_left _ _) ha0.le
      _ ≤ ‖v‖ - 2 := by linarith
      _ ≤ nu g v := by linarith [(abs_le.mp hv2).2]
  · calc min (1 / 4) (δ / 10) * ang v ≤ δ / 10 * ang v := mul_le_mul_of_nonneg_right (min_le_right _ _) ha0.le
      _ ≤ δ / 10 * 5 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ nu g v := by linarith

lemma gain_low (hZ5 : ZhuCarlemanZ5) {p H₀ K S : ℝ} (hp : 6 < p) (hH₀ : 0 ≤ H₀) (hK : Real.exp 2 ≤ K) (hS : 0 ≤ S)
    {g : Vec3 → ℝ} (h : Slice p H₀ g) (hb : weightedSupENNVel p g ≤ ENNReal.ofReal S) (v : Vec3) :
    Qplus g g v ≤ 4 * Real.pi * (2 * ang v ^ 2 * (4 * K + S * (2 * H₀ / Real.log K))) := by
  obtain ⟨-, -, i3, e3, -⟩ := h.int hp
  obtain ⟨it, htail⟩ := h.tail hp hK
  have hK0 : 0 < K := (Real.exp_pos 2).trans_le hK
  have hlog : 2 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).mpr hK
  have hX : 0 ≤ 2 * ang v ^ 2 * (4 * K + S * (2 * H₀ / Real.log K)) := by positivity
  have hpt : ∀ᵐ w : Vec3 ∂volume, ang (w - v) ^ 2 * g w ^ 2 ≤
      2 * ang v ^ 2 * (K * (ang w ^ 2 * g w) + S * {v | K < g v}.indicator g w) := by
    filter_upwards [h.ae_le hS hb] with w hw
    have hgw := h.nonneg w
    rw [abs_of_nonneg hgw] at hw
    have h1 : ang (w - v) ^ 2 ≤ 2 * ang v ^ 2 * ang w ^ 2 := by
      rw [ang_sq, ang_sq, ang_sq]
      have := norm_sub_le w v
      nlinarith [norm_nonneg v, norm_nonneg w, norm_nonneg (w - v), sq_nonneg (‖w‖ - ‖v‖),
        mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
    have h2 : ang w ^ 2 * g w ^ 2 ≤ K * (ang w ^ 2 * g w) + S * {v | K < g v}.indicator g w := by
      have hb0 : 0 ≤ ang w ^ 2 * g w := by positivity
      by_cases hx : w ∈ {v | K < g v}
      · rw [indicator_of_mem hx]
        have h3 : ang w ^ 2 ≤ ang w ^ p := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by push_cast; linarith)
        have h4 : ang w ^ 2 * g w ≤ S := (mul_le_mul_of_nonneg_right h3 hgw).trans hw
        nlinarith [mul_le_mul_of_nonneg_right h4 hgw, mul_nonneg hK0.le hb0]
      · rw [indicator_of_notMem hx, mul_zero, add_zero]
        have h3 : g w ≤ K := not_lt.mp hx
        nlinarith [mul_le_mul_of_nonneg_right h3 hb0]
    calc ang (w - v) ^ 2 * g w ^ 2 ≤ 2 * ang v ^ 2 * ang w ^ 2 * g w ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * ang v ^ 2 * (ang w ^ 2 * g w ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hint : Integrable (fun w => 2 * ang v ^ 2 * (K * (ang w ^ 2 * g w) + S * {v | K < g v}.indicator g w)) :=
    ((i3.const_mul K).add (it.const_mul S)).const_mul _
  have hle : (∫⁻ w : Vec3, ENNReal.ofReal (ang (w - v) ^ 2 * g w ^ 2)) ≤
      ENNReal.ofReal (2 * ang v ^ 2 * (4 * K + S * (2 * H₀ / Real.log K))) := by
    calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal
          (2 * ang v ^ 2 * (K * (ang w ^ 2 * g w) + S * {v | K < g v}.indicator g w)) :=
          lintegral_mono_ae (hpt.mono fun w hw => ENNReal.ofReal_le_ofReal hw)
      _ = ENNReal.ofReal (∫ w : Vec3,
          2 * ang v ^ 2 * (K * (ang w ^ 2 * g w) + S * {v | K < g v}.indicator g w)) := by
          refine (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => ?_)).symm
          have h1 : 0 ≤ {v | K < g v}.indicator g w := indicator_nonneg (fun x _ => h.nonneg x) w
          have h2 := h.nonneg w
          exact mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hS h1))
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_add (i3.const_mul K) (it.const_mul S), integral_const_mul,
            integral_const_mul, e3]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_left htail hS]
  have hfinal : ENNReal.ofReal (Qplus g g v) ≤
      ENNReal.ofReal (4 * Real.pi * (2 * ang v ^ 2 * (4 * K + S * (2 * H₀ / Real.log K)))) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
    exact (core_Qplus_le_ENN h.nonneg h.nonneg v).trans
      ((gain_sq hZ5 h.meas h.nonneg v).trans (mul_le_mul_right hle _))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hX)).mp hfinal

lemma gain_high (hZ4 : ZhuGainLossZ4) {p H₀ : ℝ} (hp : 6 < p) (hH₀ : 0 ≤ H₀) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ R ≥ (1 : ℝ), ∀ (g : Vec3 → ℝ) (S : ℝ), 0 ≤ S → Slice p H₀ g →
      weightedSupENNVel p g ≤ ENNReal.ofReal S → ∀ v, R ≤ ang v →
        ang v ^ p * Qplus g g v ≤ (1 - η) * S * nu g v := by
  obtain ⟨η, Cp, hη, hη1, hCp, hZ⟩ := hZ4 p hp
  obtain ⟨c, hc, hnu⟩ := nu_lower hp hH₀
  refine ⟨η / 2, ⟨by linarith, by linarith⟩, max 1 (16 * Cp / (η ^ 3 * c)), le_max_left _ _,
    fun g S hS h hb v hv => ?_⟩
  obtain ⟨-, -, i3, e3, -⟩ := h.int hp
  have ha := ang_pos v
  have ha1 := one_le_ang v
  have hν := hnu g h v
  have hν0 : 0 ≤ nu g v := (by positivity : 0 ≤ c * ang v).trans hν
  have hmS : MeasurableSet {w : Vec3 | η * ang v ≤ ang w} := measurableSet_le measurable_const core_ang_meas
  have hcoord : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := fun w => by
    calc |w 0 - v 0| = ‖(w - v) 0‖ := rfl
      _ ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
      _ = ‖v - w‖ := norm_sub_rev _ _
  have hgm := h.meas
  have hD : Integrable (fun w : Vec3 => |w 0 - v 0| * g w) := by
    refine (h.nu_int hp v).1.mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (h.nonneg w))]
    exact mul_le_mul_of_nonneg_right (hcoord w) (h.nonneg w)
  have hT : (∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * g w) ≤ 8 / (η ^ 2 * ang v) := by
    calc _ ≤ ∫ w in {w : Vec3 | η * ang v ≤ ang w}, 2 / (η ^ 2 * ang v) * (ang w ^ 2 * g w) := by
          refine setIntegral_mono_on hD.integrableOn (i3.const_mul _).integrableOn hmS fun w hw => ?_
          have hw' : η * ang v ≤ ang w := hw
          have haw := ang_pos w
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (h.nonneg w)
          have h1 : |w 0 - v 0| ≤ ang v + ang w :=
            (hcoord w).trans ((norm_sub_le v w).trans (add_le_add (norm_le_ang v) (norm_le_ang w)))
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h2 : η * (ang v + ang w) ≤ 2 * ang w := by nlinarith
          calc |w 0 - v 0| * (η ^ 2 * ang v) ≤ (ang v + ang w) * (η ^ 2 * ang v) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (η * (ang v + ang w)) * (η * ang v) := by ring
            _ ≤ (2 * ang w) * ang w := mul_le_mul h2 hw' (by positivity) (by positivity)
            _ = _ := by ring
      _ ≤ ∫ w, 2 / (η ^ 2 * ang v) * (ang w ^ 2 * g w) :=
          setIntegral_le_integral (i3.const_mul _) (Eventually.of_forall fun w =>
            mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (h.nonneg w)))
      _ = _ := by rw [integral_const_mul, e3]; ring
  have hR : 16 * Cp / (η ^ 3 * c) ≤ ang v := (le_max_right _ _).trans hv
  have hbig : Cp * (8 / (η ^ 2 * ang v)) ≤ η / 2 * nu g v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hν (by positivity))
    rw [div_le_iff₀ (by positivity)] at hR
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : ang v * (η ^ 3 * c) ≤ ang v * ang v * (η ^ 3 * c) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha.le ha1) (by positivity)
    nlinarith
  have hN : weightedNormVel p g ≤ S := by
    unfold weightedNormVel
    calc _ ≤ (ENNReal.ofReal S).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      _ = S := ENNReal.toReal_ofReal hS
  calc ang v ^ p * Qplus g g v ≤ weightedNormVel p g * ((1 - η) * nu g v +
        Cp * ∫ w in {w : Vec3 | η * ang v ≤ ang w}, |w 0 - v 0| * g w) := hZ g h.meas h.nonneg h.fin v
    _ ≤ weightedNormVel p g * ((1 - η / 2) * nu g v) := by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        linarith [mul_le_mul_of_nonneg_left hT hCp.le]
    _ ≤ S * ((1 - η / 2) * nu g v) := mul_le_mul_of_nonneg_right hN (mul_nonneg (by linarith) hν0)
    _ = _ := by ring

/-- The gain is less than the loss when the norm is large. -/
lemma gain_le (H : CitedInputs) {p H₀ : ℝ} (hp : 6 < p) (hH₀ : 0 ≤ H₀) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ B ≥ (0 : ℝ), ∀ (g : Vec3 → ℝ) (S : ℝ), 0 ≤ S → Slice p H₀ g →
      weightedSupENNVel p g ≤ ENNReal.ofReal S → ∀ v, ang v ^ p * Qplus g g v ≤ ((1 - η) * S + B) * nu g v := by
  obtain ⟨η, hη, R, hR, hhigh⟩ := gain_high H.gainLoss hp hH₀
  obtain ⟨c, hc, hnu⟩ := nu_lower hp hH₀
  have hR0 : 0 < R := by linarith
  let A : ℝ := R ^ p * (4 * Real.pi * (2 * R ^ 2))
  have hA : 0 < A := by have := Real.rpow_pos_of_pos hR0 p; positivity
  let L : ℝ := max 2 (4 * A * H₀ / c)
  have hL : 2 ≤ L := le_max_left _ _
  let K : ℝ := Real.exp L
  have hK : Real.exp 2 ≤ K := Real.exp_le_exp.mpr hL
  have hK0 : 0 < K := Real.exp_pos _
  have hlog : Real.log K = L := Real.log_exp _
  have hAL : A * (2 * H₀ / L) ≤ c / 2 := by
    have h1 : 4 * A * H₀ / c ≤ L := le_max_right _ _
    rw [div_le_iff₀ hc] at h1
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  refine ⟨min η (1 / 2), ⟨lt_min hη.1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    4 * A * K / c, by positivity, fun g S hS h hb v => ?_⟩
  have ha := ang_pos v
  have ha1 := one_le_ang v
  have hν : c * ang v ≤ nu g v := hnu g h v
  have hνc : c ≤ nu g v := (le_mul_of_one_le_right hc.le ha1).trans hν
  have hν0 : 0 ≤ nu g v := hc.le.trans hνc
  have hB : 0 ≤ 4 * A * K / c := by positivity
  rcases le_total R (ang v) with hv | hv
  · refine (hhigh g S hS h hb v hv).trans (mul_le_mul_of_nonneg_right ?_ hν0)
    have := mul_le_mul_of_nonneg_right (min_le_left η (1 / 2)) hS
    linarith
  · have h1 := gain_low H.carleman hp hH₀ hK hS h hb v
    rw [hlog] at h1
    have hY : 0 ≤ 4 * K + S * (2 * H₀ / L) := by positivity
    have h2 : ang v ^ p * Qplus g g v ≤ A * (4 * K + S * (2 * H₀ / L)) := by
      calc ang v ^ p * Qplus g g v
          ≤ ang v ^ p * (4 * Real.pi * (2 * ang v ^ 2 * (4 * K + S * (2 * H₀ / L)))) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha.le _)
        _ ≤ R ^ p * (4 * Real.pi * (2 * R ^ 2 * (4 * K + S * (2 * H₀ / L)))) := by
            have e1 : ang v ^ p ≤ R ^ p := Real.rpow_le_rpow ha.le hv (by linarith)
            have e2 : ang v ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ha.le hv 2
            gcongr
        _ = _ := by unfold A; ring
    have h3 : A * (4 * K + S * (2 * H₀ / L)) ≤ 4 * A * K + S * (c / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hAL hS]
    have h4 : 4 * A * K + S * (c / 2) = (1 / 2 * S + 4 * A * K / c) * c := by
      rw [add_mul, div_mul_cancel₀ _ hc.ne']; ring
    have h5 : 1 / 2 * S + 4 * A * K / c ≤ (1 - min η (1 / 2)) * S + 4 * A * K / c := by
      have := mul_le_mul_of_nonneg_right (min_le_right η (1 / 2)) hS
      linarith
    calc _ ≤ _ := h2.trans h3
      _ = _ := h4
      _ ≤ (1 / 2 * S + 4 * A * K / c) * nu g v := mul_le_mul_of_nonneg_left hνc (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hν0

/-! ### The solution at each time -/

lemma circle_ae {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3 ∂volume, P v) : ∀ᵐ z : Torus1 × Vec3 ∂volume, P z.2 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae h

lemma circle_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Vec3 → E) :
    (∫ z : Torus1 × Vec3, g z.2) = ∫ v : Vec3, g v := by
  change (∫ z : Torus1 × Vec3, g z.2 ∂((volume : Measure Torus1).prod (volume : Measure Vec3))) = ∫ v : Vec3, g v
  simpa [Measure.real, volume_torus1_univ] using
    (MeasureTheory.integral_prod_smul (μ := (volume : Measure Torus1)) (ν := (volume : Measure Vec3))
      (fun _ : Torus1 => (1 : ℝ)) g)

lemma circle_sup (p : ℝ) (g : Vec3 → ℝ) : weightedSupENN1D p (fun z => g z.2) ≤ weightedSupENNVel p g :=
  essSup_le_of_ae_le _ (circle_ae (P := fun v => ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g)
    (ae_le_essSup (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|)) (μ := volume)))

lemma circle_solution {p : ℝ} {g₀ : Vec3 → ℝ} {φ : ℝ → Vec3 → ℝ} (h : Profile.VelSol p φ g₀) :
    IsMildPlanarSol p (fun t z => φ t z.2) where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
    Measurable fun q : ℝ × Torus1 × Vec3 => (q.1, q.2.2))
  nonneg := fun t ht z => h.nonneg t ht z.2
  bounded_on_Icc := fun T hT => by
    obtain ⟨W, hW, hb⟩ := h.bounded T hT
    exact ⟨W, hW, fun t ht => (circle_sup p (φ t)).trans (hb t ht)⟩
  mild_eq := circle_ae h.mild

lemma slice_of_solution (H : CitedInputs) {p H₀ P : ℝ} (hp : 6 < p) {g₀ : Vec3 → ℝ} {φ : ℝ → Vec3 → ℝ}
    (_hg₀ : VelAdm p P g₀) (hd : dens g₀ = 1) (hu : meanV g₀ = 0) (hθ : tempV g₀ = 1) (hE : velEnt g₀ stdGas ≤ H₀)
    (hφ : IsHomSolution p φ g₀) {t : ℝ} (ht : 0 ≤ t) : Slice p H₀ (φ t) := by
  have hv := Profile.velSol_of_isHomSolution hφ
  have hsol := circle_solution hv
  have hi := hv.init
  have hfin : ∀ s ≥ 0, weightedSupENNVel p (φ s) < ⊤ := fun s hs => by
    obtain ⟨W, -, hb⟩ := hv.bounded s hs
    exact (hb s ⟨hs, le_rfl⟩).trans_lt ENNReal.ofReal_lt_top
  have hmom : (∫ v : Vec3, g₀ v • v) = 0 := by
    unfold meanV at hu
    simpa [hd] using hu
  have hen : (∫ v : Vec3, ‖v‖ ^ 2 * g₀ v) = 3 := by
    simp only [tempV, hd, hu, sub_zero, mul_one] at hθ
    linarith
  have hdat : PlanarDatum p (fun z => φ 0 z.2) 1 0 1 := by
    refine ⟨hp, hsol.meas.comp (measurable_const.prodMk measurable_id), hsol.nonneg 0 le_rfl, zero_lt_one, zero_lt_one,
      (circle_sup p (φ 0)).trans_lt (hfin 0 le_rfl), ?_, ?_, ?_⟩
    · unfold mass1D
      rw [circle_integral (φ 0), integral_congr_ae hi]; exact hd
    · unfold momentum1D
      rw [circle_integral (fun v => φ 0 v • v), smul_zero, ← hmom]
      exact integral_congr_ae (hi.mono fun v hv => by simp only [hv])
    · unfold energy1D
      rw [circle_integral (fun v => ‖v‖ ^ 2 * φ 0 v), integral_congr_ae (g := fun v => ‖v‖ ^ 2 * g₀ v)
        (hi.mono fun v hv => by simp only [hv]), hen]
      norm_num
  obtain ⟨hcons, hent⟩ := lem_H H.gainLoss hsol hdat
  obtain ⟨hm, -, he, hrel⟩ := hcons t ht
  have hrel_eq : ∀ s, relEntropy1D (fun z => φ s z.2) (maxwellian 1 0 1) = ∫ v, relDensity (φ s v) (stdGas v) :=
    fun s => circle_integral (fun v => relDensity (φ s v) (stdGas v))
  refine ⟨Profile.measurable_slice hv.meas t, hv.nonneg t ht, hfin t ht, ?_, ?_, ?_⟩
  · unfold mass1D at hm
    rwa [circle_integral (φ t)] at hm
  · unfold energy1D at he
    rw [circle_integral (fun v => ‖v‖ ^ 2 * φ t v)] at he
    rw [he]; norm_num
  · have h0 : relEntropy1D (fun z => φ 0 z.2) (maxwellian 1 0 1) ≤ H₀ := by
      rw [hrel_eq]
      refine le_trans (le_of_eq ?_) hE
      exact integral_congr_ae (hi.mono fun v hv => by simp only [hv])
    have h00 := (hcons 0 le_rfl).2.2.2
    have h1 := (le_self_add).trans (hent 0 t le_rfl ht)
    rw [← hrel_eq]
    exact ((ENNReal.ofReal_le_ofReal_iff h00).mp h1).trans h0

/-! ### Comparison in time -/

lemma scalar_le (z D : ℝ → ℝ) {a t K : ℝ} (hat : a ≤ t) (hK : 0 < K) (ha : z a ≤ 0)
    (he : ∀ b ∈ Icc a t, IntervalIntegrable D volume b t ∧ z t - z b = ∫ s in b..t, D s)
    (hd : ∀ s ∈ Ioc a t, (0 < z s → D s ≤ 0) ∧ D s ≤ K) : z t ≤ 0 := by
  by_contra! ht
  let S := {s : ℝ | s ∈ Icc a t ∧ z s ≤ 0}
  have haS : a ∈ S := ⟨⟨le_rfl, hat⟩, ha⟩
  have hne : S.Nonempty := ⟨a, haS⟩
  have hbd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
  let r := sSup S
  have har : a ≤ r := le_csSup hbd haS
  have hrt : r ≤ t := csSup_le hne (fun _ hs => hs.1.2)
  have hpos : ∀ s ∈ Ioc r t, 0 < z s := by
    intro s hs
    by_contra! hz
    have hsS : s ∈ S := ⟨⟨har.trans hs.1.le, hs.2⟩, hz⟩
    exact (not_lt_of_ge (le_csSup hbd hsS)) hs.1
  have hr : r - z t / K < sSup S := sub_lt_self _ (div_pos ht hK)
  obtain ⟨b, hb, hbr'⟩ := exists_lt_of_lt_csSup hne hr
  have hbr : b ≤ r := le_csSup hbd hb
  have hsmall : (r - b) * K < z t := by
    apply (lt_div_iff₀ hK).mp
    linarith
  have hi := (he b hb.1).1
  have hir := (he r ⟨har, hrt⟩).1
  have hib := hi.trans hir.symm
  have hright : (∫ s in r..t, D s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hrt]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
    exact (hd s ⟨har.trans_lt hs.1, hs.2⟩).1 (hpos s hs)
  have hleft : (∫ s in b..r, D s) ≤ (r - b) * K := by
    have hconst : (∫ _s in b..r, K) = (r - b) * K := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hbr hib (continuous_const.intervalIntegrable b r) fun s hs => ?_
    exact (hd s ⟨hb.1.1.trans_lt hs.1, hs.2.le.trans hrt⟩).2
  have hsum := intervalIntegral.integral_add_adjacent_intervals hib hir
  linarith only [hsmall, hb.2, hright, hleft, hsum, (he b hb.1).2]

lemma improve {p H₀ P S T η B : ℝ} (hp : 6 < p) (hS : 0 ≤ S) (hB : 0 ≤ (1 - η) * S + B) (hP : 0 ≤ P)
    {g₀ : Vec3 → ℝ} {φ : ℝ → Vec3 → ℝ} (hg₀ : VelAdm p P g₀) (hφ : Profile.VelSol p φ g₀)
    (hsl : ∀ t ≥ 0, Slice p H₀ (φ t))
    (hgain : ∀ (g : Vec3 → ℝ) (S : ℝ), 0 ≤ S → Slice p H₀ g →
      weightedSupENNVel p g ≤ ENNReal.ofReal S → ∀ v, ang v ^ p * Qplus g g v ≤ ((1 - η) * S + B) * nu g v)
    (hb : ∀ t ∈ Icc 0 T, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal S) :
    ∀ t ∈ Icc 0 T, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal (max P ((1 - η) * S + B)) := by
  intro t ht
  refine Profile.norm_le_of_ae ?_
  filter_upwards [hφ.mild, Profile.ae_of_norm_le hP hg₀.bound, hφ.init] with v hm hP0 hi
  set X := (1 - η) * S + B with hX
  have hpw : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) p
  rw [abs_of_nonneg (hφ.nonneg t ht.1 v), ← sub_nonpos]
  have hK : 0 < X * (‖v‖ + 2) + 1 := by have := norm_nonneg v; positivity
  refine scalar_le (fun s => ang v ^ p * φ s v - max P X) (fun s => ang v ^ p * Q (φ s) v) ht.1 hK ?_ ?_ ?_
  · rw [abs_of_nonneg (hg₀.nonneg v)] at hP0
    change ang v ^ p * φ 0 v - max P X ≤ 0
    rw [hi]
    linarith [le_max_left P X]
  · intro b hb
    obtain ⟨i1, e1⟩ := hm t ht.1
    obtain ⟨i2, e2⟩ := hm b hb.1
    refine ⟨(i2.symm.trans i1).const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_interval_sub_left i1 i2]
    change ang v ^ p * φ t v - max P X - (ang v ^ p * φ b v - max P X) = _
    rw [e1, e2]; ring
  · intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsT : s ∈ Icc 0 T := ⟨hs0, hs.2.trans ht.2⟩
    have hsls := hsl s hs0
    have hg := hgain (φ s) S hS hsls (hb s hsT) v
    have hν := (abs_le.mp (hsls.nu_int hp v).2).1
    have hν0 : 0 ≤ nu (φ s) v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hsls.nonneg w)
    have hu0 : 0 ≤ ang v ^ p * φ s v := mul_nonneg hpw.le (hsls.nonneg v)
    have hD : ang v ^ p * Q (φ s) v ≤ (X - ang v ^ p * φ s v) * nu (φ s) v := by
      unfold Q
      calc _ = ang v ^ p * Qplus (φ s) (φ s) v - ang v ^ p * φ s v * nu (φ s) v := by ring
        _ ≤ X * nu (φ s) v - ang v ^ p * φ s v * nu (φ s) v := by linarith
        _ = _ := by ring
    constructor
    · intro hz
      have hz' : max P X < ang v ^ p * φ s v := sub_pos.mp hz
      exact hD.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith [le_max_right P X]) hν0)
    · refine hD.trans ?_
      have h1 : (X - ang v ^ p * φ s v) * nu (φ s) v ≤ X * nu (φ s) v :=
        mul_le_mul_of_nonneg_right (by linarith) hν0
      have h2 : X * nu (φ s) v ≤ X * (‖v‖ + 2) := mul_le_mul_of_nonneg_left (by linarith) hB
      linarith

theorem bound (H : CitedInputs) {p H₀ : ℝ} (hp : 6 < p) (hH₀ : 0 ≤ H₀) :
    ∃ C ≥ (1 : ℝ), ∀ (P : ℝ) (g₀ : Vec3 → ℝ) (φ : ℝ → Vec3 → ℝ), 0 ≤ P → VelAdm p P g₀ →
      dens g₀ = 1 → meanV g₀ = 0 → tempV g₀ = 1 → velEnt g₀ stdGas ≤ H₀ → IsHomSolution p φ g₀ →
        ∀ t ≥ 0, weightedSupENNVel p (φ t) ≤ ENNReal.ofReal (C * (1 + P)) := by
  obtain ⟨η, hη, B, hB, hgain⟩ := gain_le H hp hH₀
  have hη0 := hη.1
  have hη1 := hη.2
  refine ⟨1 + B / η, by have := div_nonneg hB hη0.le; linarith, fun P g₀ φ hP hg₀ hd hu hθ hE hφ t ht => ?_⟩
  have hsl : ∀ t ≥ 0, Slice p H₀ (φ t) := fun t ht => slice_of_solution H hp hg₀ hd hu hθ hE hφ ht
  have hv := Profile.velSol_of_isHomSolution hφ
  obtain ⟨W, hW, hb⟩ := hv.bounded t ht
  have hBη : 0 ≤ B / η := div_nonneg hB hη0.le
  have key : ∀ n : ℕ, ∀ s ∈ Icc 0 t, weightedSupENNVel p (φ s) ≤
      ENNReal.ofReal (P + B / η + (1 - η) ^ n * W) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      refine (hb s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [pow_zero, one_mul]; linarith
    | succ n ih =>
      have hpw : 0 ≤ (1 - η) ^ n * W := mul_nonneg (pow_nonneg (by linarith) n) hW
      have hS : 0 ≤ P + B / η + (1 - η) ^ n * W := by positivity
      intro s hs
      refine (improve hp hS (add_nonneg (mul_nonneg (by linarith) hS) hB) hP hg₀ hv hsl hgain ih s hs).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hpw' : 0 ≤ (1 - η) ^ (n + 1) * W := mul_nonneg (pow_nonneg (by linarith) _) hW
      have hBe : B / η * η = B := div_mul_cancel₀ B hη0.ne'
      refine max_le (by linarith) ?_
      rw [pow_succ]
      nlinarith [mul_nonneg hP hη0.le]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (P + B / η + (1 - η) ^ n * W)) atTop
      (𝓝 (ENNReal.ofReal (P + B / η + 0 * W))) := by
    refine ENNReal.tendsto_ofReal (Tendsto.const_add _ (Tendsto.mul_const _ ?_))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  refine (ge_of_tendsto' hlim fun n => key n t ⟨ht, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith [mul_nonneg hBη hP]

end GasFollowsEuler.HomFreeAux

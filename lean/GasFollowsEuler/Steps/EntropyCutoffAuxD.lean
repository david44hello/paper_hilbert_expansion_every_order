-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCutoffAuxB

public import GasFollowsEuler.Steps.EntropyCutoffAuxC

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part D: the logarithm, collision invariants, Fatou

Bounds for `a log a` and for `log (f + ε M_*)` with the fixed Gaussian `M_* = stdGas`, the estimate of
`∫ (log (g + ε M_*) + 1) Q(g, g) dv`, and the lower semicontinuity and measurability of the entropy production.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The logarithm -/

theorem ec_ent_bound {p K : ℝ} (hp : 6 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Vec3) (a : ℝ), 0 ≤ a → a ≤ K * ang v ^ (-p) →
      |a * Real.log a| ≤ C * ang v ^ (-5 : ℝ) := by
  set K' := max K 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  have hlK : 0 ≤ Real.log K' := Real.log_nonneg hK1
  refine ⟨K' * (6 + Real.log K'), by positivity, fun v a ha0 ha => ?_⟩
  have h5 : 0 ≤ ang v ^ (-5 : ℝ) := ec_rpow_nonneg _ _
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · simp only [zero_mul, abs_zero]; positivity
  set b := a / K' with hb
  have hbpos : 0 < b := by positivity
  have hab : a = K' * b := by rw [hb]; field_simp
  have hble : b ≤ ang v ^ (-p) := by
    rw [hb, div_le_iff₀ (by positivity)]
    calc a ≤ K * ang v ^ (-p) := ha
      _ ≤ ang v ^ (-p) * K' := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (ec_rpow_nonneg _ _)
  have hang1 : ang v ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
  have hb1 : b ≤ 1 := hble.trans hang1
  have h56 : b ^ (5 / 6 : ℝ) ≤ ang v ^ (-5 : ℝ) := by
    calc b ^ (5 / 6 : ℝ) ≤ (ang v ^ (-p)) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow hbpos.le hble (by norm_num)
      _ = ang v ^ (-p * (5 / 6)) := (Real.rpow_mul (ang_pos v).le _ _).symm
      _ ≤ ang v ^ (-5 : ℝ) := ec_rpow_mono (by linarith) v
  have hbl : |b * Real.log b| ≤ 6 * ang v ^ (-5 : ℝ) := by
    have h1 := Real.abs_log_mul_self_rpow_lt b (1 / 6) hbpos hb1 (by norm_num)
    have h2 : b * Real.log b = b ^ (5 / 6 : ℝ) * (Real.log b * b ^ (1 / 6 : ℝ)) := by
      have h3 : b ^ (5 / 6 : ℝ) * b ^ (1 / 6 : ℝ) = b := by
        rw [← Real.rpow_add hbpos]; norm_num
      calc b * Real.log b = (b ^ (5 / 6 : ℝ) * b ^ (1 / 6 : ℝ)) * Real.log b := by rw [h3]
        _ = _ := by ring
    rw [h2, abs_mul, abs_of_nonneg (Real.rpow_nonneg hbpos.le _)]
    calc b ^ (5 / 6 : ℝ) * |Real.log b * b ^ (1 / 6 : ℝ)| ≤ ang v ^ (-5 : ℝ) * 6 :=
          mul_le_mul h56 (by norm_num at h1 ⊢; exact h1.le) (abs_nonneg _) h5
      _ = 6 * ang v ^ (-5 : ℝ) := by ring
  have hb5 : b ≤ ang v ^ (-5 : ℝ) := hble.trans (ec_rpow_mono (by linarith) v)
  have hlog : a * Real.log a = K' * (b * Real.log b + b * Real.log K') := by
    rw [hab, Real.log_mul (by positivity) (by positivity)]; ring
  rw [hlog, abs_mul, abs_of_nonneg (by positivity : 0 ≤ K')]
  calc K' * |b * Real.log b + b * Real.log K'|
      ≤ K' * (|b * Real.log b| + |b * Real.log K'|) := by gcongr; exact abs_add_le _ _
    _ ≤ K' * (6 * ang v ^ (-5 : ℝ) + ang v ^ (-5 : ℝ) * Real.log K') := by
        rw [abs_of_nonneg (by positivity : 0 ≤ b * Real.log K')]
        gcongr
    _ = K' * (6 + Real.log K') * ang v ^ (-5 : ℝ) := by ring

theorem ec_std_meas : Measurable stdGas := by unfold stdGas maxwellian; fun_prop

theorem ec_std_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

/-- `log M_* = c - |v|² / 2`. -/
theorem ec_std_log : ∃ c₀ : ℝ, ∀ v : Vec3, Real.log (stdGas v) = c₀ - ‖v‖ ^ 2 / 2 := by
  refine ⟨Real.log ((2 * Real.pi) ^ (-(3 : ℝ) / 2)), fun v => ?_⟩
  unfold stdGas maxwellian
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  simp only [one_mul, mul_one, sub_zero]; ring

/-- The bound for `M_*` with the weight `⟨v⟩^p`. -/
theorem ec_std_bound {p : ℝ} (hp : 0 ≤ p) : ∃ KM : ℝ, 0 < KM ∧ (∀ v, ang v ^ p * stdGas v ≤ KM) ∧
    ∀ v, stdGas v ≤ KM * ang v ^ (-p) := by
  obtain ⟨KM, h1, h2⟩ := maxwellian_weighted_bound p 1 1 0 hp one_pos one_pos
  refine ⟨KM, h1, h2, fun v => ?_⟩
  rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _)]
  rw [mul_comm]; exact h2 v

theorem ec_log_bound {W : ℝ} (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (v : Vec3) (a : ℝ), 0 ≤ a → a ≤ W →
      |Real.log (a + ε * stdGas v)| ≤ (|Real.log ε| + C) * ang v ^ 2 ∧
      |Real.log ((a + ε * stdGas v) / stdGas v)| ≤ (|Real.log ε| + C) * ang v ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := ec_std_log
  obtain ⟨KM, hKM, hKM1, _⟩ := ec_std_bound (p := 0) le_rfl
  have hstd : ∀ v, stdGas v ≤ KM := fun v => by simpa using hKM1 v
  have hlW : 0 ≤ Real.log (W + KM + 1) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (W + KM + 1) + 2 * |c₀| + 1, by positivity, fun ε hε0 hε1 v a ha0 haW => ?_⟩
  have hs := ec_std_pos v
  have hpos : 0 < a + ε * stdGas v := by positivity
  have h1 : 1 ≤ ang v ^ 2 := by rw [ang_sq]; linarith [sq_nonneg ‖v‖]
  have h2 : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [ang_sq]; linarith
  have hup : Real.log (a + ε * stdGas v) ≤ Real.log (W + KM + 1) := by
    refine Real.log_le_log hpos ?_
    have : ε * stdGas v ≤ KM := (mul_le_of_le_one_left hs.le hε1).trans (hstd v)
    linarith
  have hlo : Real.log ε + (c₀ - ‖v‖ ^ 2 / 2) ≤ Real.log (a + ε * stdGas v) := by
    rw [← hc₀ v, ← Real.log_mul hε0.ne' hs.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hle := neg_abs_le (Real.log ε)
  have hlc := neg_abs_le c₀
  have hlc' := le_abs_self c₀
  have hN : 0 ≤ |Real.log ε| := abs_nonneg _
  have hc0 : 0 ≤ |c₀| := abs_nonneg _
  have e1 : |Real.log ε| ≤ |Real.log ε| * ang v ^ 2 := le_mul_of_one_le_right hN h1
  have e2 : |c₀| ≤ |c₀| * ang v ^ 2 := le_mul_of_one_le_right hc0 h1
  have e3 : Real.log (W + KM + 1) ≤ Real.log (W + KM + 1) * ang v ^ 2 := le_mul_of_one_le_right hlW h1
  have h3 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  constructor
  · rw [abs_le]; constructor <;> nlinarith
  · rw [Real.log_div hpos.ne' hs.ne', hc₀ v, abs_le]; constructor <;> nlinarith

/-! ### Collision invariants -/

theorem ec_post_coord (v w : Vec3) (σ : Sphere2) (i : Fin 3) :
    vPost v w σ.1 i + wPost v w σ.1 i = v i + w i := by
  have h := congrArg (fun u : Vec3 => u i) (vPost_add_wPost v w σ.1)
  simpa using h

/-- `∫ φ Q(g, g) dv = 0` for `φ = a + b v₁ + d |v|²`. -/
theorem ec_invariant {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) (a b d : ℝ) :
    Integrable (fun v : Vec3 => (a + b * v 0 + d * ‖v‖ ^ 2) * Q g v) volume ∧
      ∫ v : Vec3, (a + b * v 0 + d * ‖v‖ ^ 2) * Q g v = 0 := by
  have hbd : ∀ v : Vec3, |a + b * v 0 + d * ‖v‖ ^ 2| ≤ (|a| + |b| + |d|) * ang v ^ 2 := by
    intro v
    have h1 := one_le_ang v
    have h2 : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [ang_sq]; linarith
    have h3 : |v 0| ≤ ang v ^ 2 := (ec_coord_le v 0).trans (by nlinarith)
    have h4 : 1 ≤ ang v ^ 2 := by nlinarith
    calc |a + b * v 0 + d * ‖v‖ ^ 2| ≤ |a| + |b| * |v 0| + |d| * ‖v‖ ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_mul]
          · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      _ ≤ |a| * ang v ^ 2 + |b| * ang v ^ 2 + |d| * ang v ^ 2 := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) h4
      _ = (|a| + |b| + |d|) * ang v ^ 2 := by ring
  obtain ⟨h1, _, h3⟩ := integral_mul_Q_eq_quarter hp hW (by positivity : 0 ≤ |a| + |b| + |d|) hg.meas
    (ψ := fun v => a + b * v 0 + d * ‖v‖ ^ 2) (by fun_prop) hg.nonneg hg.bound hbd
  refine ⟨h1, ?_⟩
  rw [h3]
  have h0 : ∀ q : (Vec3 × Vec3) × Sphere2,
      (a + b * q.1.1 0 + d * ‖q.1.1‖ ^ 2) + (a + b * q.1.2 0 + d * ‖q.1.2‖ ^ 2) -
        (a + b * vPost q.1.1 q.1.2 q.2.1 0 + d * ‖vPost q.1.1 q.1.2 q.2.1‖ ^ 2) -
        (a + b * wPost q.1.1 q.1.2 q.2.1 0 + d * ‖wPost q.1.1 q.1.2 q.2.1‖ ^ 2) = 0 := by
    intro q
    have e1 := ec_post_coord q.1.1 q.1.2 q.2 0
    have e2 := norm_sq_vPost_add_wPost q.1.1 q.1.2 q.2
    linear_combination (-b) * e1 - d * e2
  simp [h0]

/-! ### Integrals against `Q(g, g)` -/

theorem ec_Q_meas {X : Type*} [MeasurableSpace X] {g : X → Vec3 → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable fun q : X × Vec3 => Q (g q.1) q.2 := by
  have hm_Qplus : Measurable (fun q : X × Vec3 => Qplus (g q.1) (g q.1) q.2) := by
    have h1 : Measurable (fun q : ((X × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2 - q.1.2‖ *
          (g q.1.1.1 (vPost q.1.1.2 q.1.2 q.2.1) * g q.1.1.1 (wPost q.1.1.2 q.1.2 q.2.1))) :=
      (by fun_prop : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2 - q.1.2‖).mul
        ((hg.comp (by unfold vPost; fun_prop : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 =>
            (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1))).mul
         (hg.comp (by unfold wPost; fun_prop : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 =>
            (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1))))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun q : X × Vec3 => nu (g q.1) q.2) := by
    have h1 : Measurable (fun q : (X × Vec3) × Vec3 => ‖q.1.2 - q.2‖ * g q.1.1 q.2) :=
      (by fun_prop : Measurable fun q : (X × Vec3) × Vec3 => ‖q.1.2 - q.2‖).mul
        (hg.comp (by fun_prop : Measurable fun q : (X × Vec3) × Vec3 => (q.1.1, q.2)))
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hg.mul hm_nu)

theorem ec_Q_meas_vel {g : Vec3 → ℝ} (hg : Measurable g) : Measurable fun v => Q g v := by
  have h1 : Measurable (Function.uncurry fun (_ : ℝ) => g) := hg.comp measurable_snd
  have h2 := ec_Q_meas (X := ℝ) (g := fun _ => g) h1
  have h3 : Measurable fun v : Vec3 => ((0 : ℝ), v) := measurable_prodMk_left
  have h4 := h2.comp h3
  simp only [Function.comp_def] at h4
  exact h4

/-- `∫ |ψ Q(g, g)| dv` is bounded if `ψ` grows at most like `⟨v⟩²`. -/
theorem ec_psiQ_le {p W C : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hC : 0 ≤ C) {g : Vec3 → ℝ} (hg : VelAdm p W g)
    {ψ : Vec3 → ℝ} (hψ : ∀ᵐ v ∂volume, |ψ v| ≤ C * ang v ^ 2) :
    (∫⁻ v, ENNReal.ofReal ‖ψ v * Q g v‖) ≤ ENNReal.ofReal (4 * C * W * W) *
      (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) := by
  have hang : Measurable fun v : Vec3 => C * ang v ^ 2 := (ec_ang_meas.pow_const 2).const_mul C
  have hnn : ∀ v : Vec3, 0 ≤ C * ang v ^ 2 := fun v => mul_nonneg hC (sq_nonneg _)
  have h1 := integrable_mul_Qplus_and_loss hp hW hW hC hg.meas hg.meas hang hg.nonneg hg.nonneg
    hg.bound hg.bound (fun v => by rw [abs_of_nonneg (hnn v)])
  have hpt : ∀ᵐ v : Vec3 ∂volume, ENNReal.ofReal ‖ψ v * Q g v‖ ≤
      ENNReal.ofReal (|C * ang v ^ 2| * Qplus g g v) + ENNReal.ofReal (|C * ang v ^ 2| * (g v * nu g v)) := by
    filter_upwards [hψ] with v hv
    have hQp_nn : 0 ≤ Qplus g g v := integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hg.nonneg _) (hg.nonneg _))
    have hnu_nn : 0 ≤ g v * nu g v := mul_nonneg (hg.nonneg _) (integral_nonneg fun w =>
      mul_nonneg (norm_nonneg _) (hg.nonneg _))
    rw [abs_of_nonneg (hnn v), ← ENNReal.ofReal_add (mul_nonneg (hnn v) hQp_nn) (mul_nonneg (hnn v) hnu_nn)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_mul]
    have hQle : |Q g v| ≤ Qplus g g v + g v * nu g v := by
      unfold Q; rw [abs_le]; constructor <;> linarith
    calc |ψ v| * |Q g v| ≤ (C * ang v ^ 2) * (Qplus g g v + g v * nu g v) :=
          mul_le_mul hv hQle (abs_nonneg _) (hnn v)
      _ = _ := by ring
  refine (lintegral_mono_ae hpt).trans ?_
  have hmQp : Measurable fun v : Vec3 => Qplus g g v := by
    have h1' : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) :=
      (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖).mul
        ((hg.meas.comp (by unfold vPost; fun_prop)).mul (hg.meas.comp (by unfold wPost; fun_prop)))
    exact (h1'.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hmA : Measurable fun v : Vec3 => ENNReal.ofReal (|C * ang v ^ 2| * Qplus g g v) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hang).mul hmQp)
  rw [lintegral_add_left hmA]
  refine (add_le_add h1.2.2.1 h1.2.2.2).trans_eq ?_
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 3; ring

theorem ec_Ip_lt {p : ℝ} (hp : 6 < p) (a : ℝ) : ENNReal.ofReal a *
    (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) * (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))) < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_ang_rpow_neg_lt_top (by linarith)))
    (lintegral_ang_rpow_neg_lt_top (by linarith))

theorem ec_psiQ_int {p W C : ℝ} (hp : 6 < p) (hW : 0 ≤ W) (hC : 0 ≤ C) {g : Vec3 → ℝ} (hg : VelAdm p W g)
    {ψ : Vec3 → ℝ} (hψm : Measurable ψ) (hψ : ∀ᵐ v ∂volume, |ψ v| ≤ C * ang v ^ 2) :
    Integrable (fun v => ψ v * Q g v) volume :=
  ⟨(hψm.mul (ec_Q_meas_vel hg.meas)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr ((ec_psiQ_le hp hW hC hg hψ).trans_lt (ec_Ip_lt hp _))⟩

/-! ### The slice estimate -/

theorem ec_slice_log {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) :
    ∃ C C₁ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧ ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun v : Vec3 => (Real.log (g v + ε * stdGas v) + 1) * Q g v) volume ∧
      entProd (fun v => g v + ε * stdGas v) < ⊤ ∧
      ∫ v : Vec3, (Real.log (g v + ε * stdGas v) + 1) * Q g v ≤
        -(entProd (fun v => g v + ε * stdGas v)).toReal + ε * (|Real.log ε| + C) * C₁ := by
  obtain ⟨c₀, hc₀⟩ := ec_std_log
  obtain ⟨KM, hKM, hKM1, _⟩ := ec_std_bound (p := p) (by linarith)
  obtain ⟨C, hC, hCb⟩ := ec_log_bound hW
  set Ip := (∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))).toReal with hIp
  have hIp0 : 0 ≤ Ip := ENNReal.toReal_nonneg
  refine ⟨C, 8 * W * KM * Ip * Ip, hC, by positivity, fun g hg ε hε0 hε1 => ?_⟩
  have hCn : 0 ≤ |Real.log ε| + C := by positivity
  have hgW : ∀ᵐ v ∂volume, g v ≤ W := by
    filter_upwards [ec_ae_vel hW hg.bound] with v hv
    rw [abs_of_nonneg (hg.nonneg v)] at hv
    exact hv.trans (mul_le_of_le_one_right hW
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)))
  have hlog1 : ∀ᵐ v ∂volume, |Real.log ((g v + ε * stdGas v) / stdGas v)| ≤ (|Real.log ε| + C) * ang v ^ 2 := by
    filter_upwards [hgW] with v hv using (hCb ε hε0 hε1 v (g v) (hg.nonneg v) hv).2
  have hmε : Measurable fun v => g v + ε * stdGas v := hg.meas.add (ec_std_meas.const_mul ε)
  obtain ⟨h1, h2⟩ := ec_vel_slice (m0 := 1) (temp := 1) (u := 0) hp hW hKM hCn one_pos one_pos hε0 hε1 hKM1
    hg.meas hg.nonneg hg.bound hlog1
  have hE : entProd (fun v => g v + ε * stdGas v) = (1 / 4 : ℝ≥0∞) *
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
        dissipTerm ((g v + ε * maxwellian 1 0 1 v) * (g w + ε * maxwellian 1 0 1 w))
          ((g (vPost v w σ.1) + ε * maxwellian 1 0 1 (vPost v w σ.1)) *
            (g (wPost v w σ.1) + ε * maxwellian 1 0 1 (wPost v w σ.1))) ∂sphereProb := rfl
  have hEtop : entProd (fun v => g v + ε * stdGas v) < ⊤ := by
    rw [hE]; exact ENNReal.mul_lt_top (by norm_num) h1
  have hEreal : (entProd (fun v => g v + ε * stdGas v)).toReal = (1 / 4 : ℝ) *
      (∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ‖v - w‖ *
        dissipTerm ((g v + ε * maxwellian 1 0 1 v) * (g w + ε * maxwellian 1 0 1 w))
          ((g (vPost v w σ.1) + ε * maxwellian 1 0 1 (vPost v w σ.1)) *
            (g (wPost v w σ.1) + ε * maxwellian 1 0 1 (wPost v w σ.1))) ∂sphereProb).toReal := by
    rw [hE, ENNReal.toReal_mul]; norm_num
  have hintL : Integrable (fun v => Real.log ((g v + ε * stdGas v) / stdGas v) * Q g v) volume :=
    ec_psiQ_int hp hW hCn hg (Real.measurable_log.comp (hmε.div ec_std_meas)) hlog1
  obtain ⟨hinv1, hinv2⟩ := ec_invariant hp hW hg (c₀ + 1) 0 (-(1 / 2))
  have hsplit : (fun v : Vec3 => (Real.log (g v + ε * stdGas v) + 1) * Q g v) =
      fun v => Real.log ((g v + ε * stdGas v) / stdGas v) * Q g v +
        (c₀ + 1 + 0 * v 0 + -(1 / 2) * ‖v‖ ^ 2) * Q g v := by
    funext v
    have hpos : 0 < g v + ε * stdGas v := add_pos_of_nonneg_of_pos (hg.nonneg v) (mul_pos hε0 (ec_std_pos v))
    rw [Real.log_div hpos.ne' (ec_std_pos v).ne', hc₀ v]; ring
  refine ⟨?_, hEtop, ?_⟩
  · rw [hsplit]; exact hintL.add hinv1
  · rw [hsplit, integral_add hintL hinv1, hinv2, add_zero, hEreal]
    exact h2

/-! ### Measurability of the entropy production and Fatou's lemma -/

theorem ec_dissip_meas : Measurable (Function.uncurry dissipTerm) := by
  unfold Function.uncurry dissipTerm
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  refine Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const ?_)
  exact ENNReal.measurable_ofReal.comp
    ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))

/-- The integrand of the entropy production is jointly measurable. -/
theorem ec_entProd_integrand_meas {X : Type*} [MeasurableSpace X] {g : X → Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1.2 - q.1.2‖ *
      dissipTerm (g q.1.1.1 q.1.1.2 * g q.1.1.1 q.1.2)
        (g q.1.1.1 (vPost q.1.1.2 q.1.2 q.2.1) * g q.1.1.1 (wPost q.1.1.2 q.1.2 q.2.1)) := by
  have h1 : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1.2 - q.1.2‖ := by fun_prop
  have h2 : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 => g q.1.1.1 q.1.1.2 * g q.1.1.1 q.1.2 :=
    (hg.comp (by fun_prop : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 => (q.1.1.1, q.1.1.2))).mul
      (hg.comp (by fun_prop : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 => (q.1.1.1, q.1.2)))
  have h3 : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 =>
      g q.1.1.1 (vPost q.1.1.2 q.1.2 q.2.1) * g q.1.1.1 (wPost q.1.1.2 q.1.2 q.2.1) :=
    (hg.comp (by unfold vPost; fun_prop : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 =>
        (q.1.1.1, vPost q.1.1.2 q.1.2 q.2.1))).mul
      (hg.comp (by unfold wPost; fun_prop : Measurable fun q : ((X × Vec3) × Vec3) × Sphere2 =>
        (q.1.1.1, wPost q.1.1.2 q.1.2 q.2.1)))
  exact h1.mul (ec_dissip_meas.comp (h2.prodMk h3))

theorem ec_entProd_meas {X : Type*} [MeasurableSpace X] {g : X → Vec3 → ℝ}
    (hg : Measurable (Function.uncurry g)) : Measurable fun x => entProd (g x) := by
  unfold entProd
  exact measurable_const.mul
    (ec_entProd_integrand_meas hg).lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

theorem ec_liminf_mul (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    c * liminf u atTop ≤ liminf (fun n => c * u n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  refine le_iInf fun m => le_iInf fun hm => ?_
  gcongr
  exact iInf₂_le m hm

/-- Fatou's lemma for the entropy production. -/
theorem ec_entProd_fatou {g : Vec3 → ℝ} (hg : Measurable g) (hg0 : ∀ v, 0 ≤ g v) {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (hlim : Tendsto e atTop (𝓝 0)) :
    entProd g ≤ liminf (fun n => entProd (fun v => g v + e n * stdGas v)) atTop := by
  have hE : ∀ h : Vec3 → ℝ, Measurable h → entProd h = (1 / 4 : ℝ≥0∞) * ∫⁻ q : (Vec3 × Vec3) × Sphere2,
      ENNReal.ofReal ‖q.1.1 - q.1.2‖ * dissipTerm (h q.1.1 * h q.1.2)
        (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure ∧
      Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖q.1.1 - q.1.2‖ * dissipTerm (h q.1.1 * h q.1.2)
          (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)) := by
    intro h hh
    have hm := (ec_entProd_integrand_meas (X := Unit) (g := fun _ v => h v) (hh.comp measurable_snd)).comp
      (by fun_prop : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ((((), q.1.1), q.1.2), q.2))
    have hm' : Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
        ENNReal.ofReal ‖q.1.1 - q.1.2‖ * dissipTerm (h q.1.1 * h q.1.2)
          (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)) := hm
    refine ⟨?_, hm'⟩
    unfold entProd collMeasure
    rw [lintegral_prod _ hm'.aemeasurable, lintegral_prod _ hm'.lintegral_prod_right'.aemeasurable]
  have hmn : ∀ n, Measurable fun v => g v + e n * stdGas v := fun n => hg.add (ec_std_meas.const_mul _)
  rw [(hE g hg).1]
  simp_rw [fun n => (hE _ (hmn n)).1]
  refine le_trans ?_ (ec_liminf_mul _ _)
  gcongr
  refine le_trans (lintegral_mono fun q => ?_) (lintegral_liminf_le fun n => (hE _ (hmn n)).2)
  refine le_trans ?_ (ec_liminf_mul _ _)
  gcongr
  have hp : ∀ v n, 0 < g v + e n * stdGas v := fun v n =>
    add_pos_of_nonneg_of_pos (hg0 v) (mul_pos (he n) (ec_std_pos v))
  have hl : ∀ v, Tendsto (fun n => g v + e n * stdGas v) atTop (𝓝 (g v)) := fun v => by
    simpa using tendsto_const_nhds.add (hlim.mul_const (stdGas v))
  exact dissipTerm_lsc (mul_nonneg (hg0 _) (hg0 _)) (mul_nonneg (hg0 _) (hg0 _))
    (fun n => mul_pos (hp _ n) (hp _ n)) (fun n => mul_pos (hp _ n) (hp _ n))
    ((hl _).mul (hl _)) ((hl _).mul (hl _))

end GasFollowsEuler

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Defs

public import HilbertExpansion.Steps.IdentityAuxC

public import HilbertExpansion.Steps.PointOut

public import GasFollowsEuler.Steps.TwoMixedIdentity

public import GasFollowsEuler.Steps.TestBalance

import Mathlib.Tactic

@[expose] public section

/-!
# The balance of the entropy (Lemma 4.1)

The balance with a cut-off in space is `id_cutoff_key`. Here the cut-off tends to one, as for Lemma 8.2 of our earlier paper (TwoMixedIdentity.lean).
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The weighted production `∫_s^t ∫ θ̄ 𝔇 dx dr`. -/
noncomputable def idProd (F : Approx) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (F.θ r (y r x)) * entProd (fun v => f r (x, v))

/-! ### The flux of the entropy -/

private lemma id_rel_upper {m B L p W : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hL : 0 ≤ L) (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ P : Loc, P.Bdd m B L → ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ᵐ v, relDensity (g v) (P.gas v) ≤ K * ang v ^ (-(p - 2)) := by
  obtain ⟨K₁, hK₁, h₁⟩ := EntAux.rel_upper hm hB hp hW
  obtain ⟨A, hA, hAb⟩ := SFlow.box_gas_le (B := B) hm hB p (by linarith)
  have hW0 : 0 ≤ W := by linarith
  refine ⟨K₁ + W * L + Real.exp L * A, by
    have : 0 ≤ W * L := by positivity
    have : 0 < Real.exp L * A := by positivity
    linarith, fun P hP g hg => ?_⟩
  filter_upwards [h₁ P.S hP.box g hg, ec_ae_vel hW0 hg.bound] with v h1 h2
  have hG := gas_nonneg hm hP.box v
  have hb := hP.bound v
  have hg0 := hg.nonneg v
  rw [abs_of_nonneg hg0] at h2
  have hpp : ang v ^ (-p) ≤ ang v ^ (-(p - 2)) := ec_rpow_mono (by linarith) v
  have hp0 := ec_rpow_nonneg (-p) v
  have h3 : P.S.gas v ≤ A * ang v ^ (-p) := by
    have h4 := Real.rpow_pos_of_pos (ang_pos v) p
    rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ h4, mul_comm]; exact hAb _ hP.box v
  have h5 : relDensity (g v) (P.gas v) = relDensity (g v) (P.S.gas v) - g v * P.ψ v + P.S.gas v * (Real.exp (P.ψ v) - 1) := by
    rw [ec_relDensity hg0 (hP.gas_pos hm v), ec_relDensity hg0 hG]
    unfold Loc.gas
    rw [Real.log_mul hG.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have h6 : -(g v * P.ψ v) ≤ W * L * ang v ^ (-(p - 2)) := by
    have h7 : -(g v * P.ψ v) ≤ g v * L := by
      have := (abs_le.mp hb).1
      nlinarith
    calc _ ≤ g v * L := h7
      _ ≤ W * ang v ^ (-p) * L := mul_le_mul_of_nonneg_right h2 hL
      _ ≤ W * ang v ^ (-(p - 2)) * L := by gcongr
      _ = _ := by ring
  have h8 : P.S.gas v * (Real.exp (P.ψ v) - 1) ≤ Real.exp L * A * ang v ^ (-(p - 2)) := by
    have h9 : Real.exp (P.ψ v) - 1 ≤ Real.exp L := by linarith [Real.exp_le_exp.mpr ((le_abs_self _).trans hb)]
    calc _ ≤ P.S.gas v * Real.exp L := mul_le_mul_of_nonneg_left h9 hG.le
      _ ≤ A * ang v ^ (-p) * Real.exp L := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ ≤ A * ang v ^ (-(p - 2)) * Real.exp L := by gcongr
      _ = _ := by ring
  rw [h5]
  calc _ ≤ K₁ * ang v ^ (-(p - 2)) + W * L * ang v ^ (-(p - 2)) + Real.exp L * A * ang v ^ (-(p - 2)) := by linarith
    _ = _ := by ring

/-- The flux of the entropy: small velocities and large velocities. -/
private lemma id_flux_vel {m B L p W : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hL : 0 ≤ L) (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ P : Loc, P.Bdd m B L → ∀ g : Vec3 → ℝ, VelAdm p W g →
      (∀ V ≥ (1 : ℝ), (∫⁻ v, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (P.gas v))) ≤
        ENNReal.ofReal V * EntAux.ent0 g P.gas + ENNReal.ofReal (K * V ^ (-((p - 6) / 2)))) ∧
      (∫⁻ v, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (P.gas v))) ≤ ENNReal.ofReal K := by
  obtain ⟨K₁, hK₁, h₁⟩ := id_rel_upper hm hB hL hp hW
  have hJ := EntAux.angInt_nonneg (p / 2)
  have hJ' := EntAux.angInt_nonneg (p - 3)
  have hK0 : 0 < K₁ := by linarith
  have hr0 : ∀ P : Loc, P.Bdd m B L → ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ v, 0 ≤ relDensity (g v) (P.gas v) := fun P hP g hg v =>
    relEntropy_integrand_nonneg (hg.nonneg v) (hP.gas_pos hm v)
  refine ⟨1 + K₁ * EntAux.angInt (p / 2) + K₁ * EntAux.angInt (p - 3), by
    have : 0 ≤ K₁ * EntAux.angInt (p / 2) := by positivity
    have : 0 ≤ K₁ * EntAux.angInt (p - 3) := by positivity
    linarith, fun P hP g hg => ⟨fun V hV => ?_, ?_⟩⟩
  · have hV0 : 0 < V := by linarith
    have hVp : 0 < V ^ (-((p - 6) / 2)) := Real.rpow_pos_of_pos hV0 _
    have hpt : ∀ᵐ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (P.gas v)) ≤
        ENNReal.ofReal V * ENNReal.ofReal (relDensity (g v) (P.gas v)) +
          ENNReal.ofReal (K₁ * V ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2))) := by
      filter_upwards [h₁ P hP g hg] with v hv
      rcases le_or_gt |v 0| V with h0 | h0
      · refine le_add_right ?_
        gcongr
      · refine le_add_left ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hang : V ≤ ang v := h0.le.trans (ec_coord_le v 0)
        calc |v 0| * relDensity (g v) (P.gas v) ≤ ang v * (K₁ * ang v ^ (-(p - 2))) :=
              mul_le_mul (ec_coord_le v 0) hv (hr0 P hP g hg v) (ang_pos v).le
          _ = K₁ * ang v ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2)) := by
              rw [mul_assoc, ← Real.rpow_add (ang_pos v), mul_left_comm, EntAux.ang_mul_rpow]; congr 2; ring
          _ ≤ _ := by
              have h3 : ang v ^ (-((p - 6) / 2)) ≤ V ^ (-((p - 6) / 2)) :=
                Real.rpow_le_rpow_of_nonpos hV0 hang (by linarith)
              have := ec_rpow_nonneg (-(p / 2)) v
              gcongr
    refine (lintegral_mono_ae hpt).trans ?_
    have hm1 : Measurable fun v : Vec3 => ENNReal.ofReal (K₁ * V ^ (-((p - 6) / 2)) * ang v ^ (-(p / 2))) :=
      ENNReal.measurable_ofReal.comp ((ec_ang_rpow_meas _).const_mul _)
    rw [lintegral_add_right _ hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      EntAux.lint_ang (by linarith) (by positivity)]
    unfold EntAux.ent0
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h4 : 0 ≤ (1 + K₁ * EntAux.angInt (p - 3)) * V ^ (-((p - 6) / 2)) := by positivity
    nlinarith
  · have hpt : ∀ᵐ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (g v) (P.gas v)) ≤
        ENNReal.ofReal (K₁ * ang v ^ (-(p - 3))) := by
      filter_upwards [h₁ P hP g hg] with v hv
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc |v 0| * relDensity (g v) (P.gas v) ≤ ang v * (K₁ * ang v ^ (-(p - 2))) :=
            mul_le_mul (ec_coord_le v 0) hv (hr0 P hP g hg v) (ang_pos v).le
        _ = K₁ * ang v ^ (-(p - 3)) := by rw [mul_left_comm, EntAux.ang_mul_rpow]; congr 2; ring
    refine (lintegral_mono_ae hpt).trans ?_
    rw [EntAux.lint_ang (by linarith) hK0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ K₁ * EntAux.angInt (p / 2) := by positivity
    linarith

section

variable {k : Consts} {T ε p T' : ℝ} {U : ℝ → ℝ → State} {F : Approx} {e : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

private theorem id_nonneg (hS : Setting k T ε p T' U F e Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) {r : ℝ} (hr : r ∈ Icc 0 T') (z : Phase) :
    0 ≤ idE F Y y f r z := by
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr (by linarith [hS.approx.good.one_le_K])
  have hr' := setting_time hS hr
  exact mul_nonneg (hKi.trans_le (hS.approx.box_θ r hr' _).1).le
    (relEntropy_integrand_nonneg (hS.sol.nonneg r hr z) ((hat_bdd hS.approx hbq hr' z.1 _).gas_pos hKi z.2))

/-- Outside of the set `S` the right side of the identity is zero, for every gas. -/
private theorem id_rate_zero (hS : Setting k T ε p T' U F e Y f f₀ y) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) {x y' : ℝ}
    (hn : ¬ MixNear (k.C₁ T) ε x y') (g : Vec3 → ℝ) : idRate F Y t x y' g = 0 := by
  obtain ⟨h1, -⟩ := point_out hS.approx hS.map ht hn g
  unfold Approx.iRate at h1
  unfold idRate
  rw [mul_add] at h1
  linarith

/-- If the entropy is finite at the time zero, the region where the flow varies stays in a bounded interval of `x` for the gas. -/
private theorem id_far (hS : Setting k T ε p T' U F e Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) (hE : F.ent Y y f 0 < ⊤) :
    ∃ R₀ ≥ (1 : ℝ), ∀ r ∈ Icc 0 T', ∀ x, R₀ ≤ |x| → ¬ MixNear (k.C₁ T) ε x (y r x) := by
  have hF := hS.approx
  have hf := hS.sol
  have hp := hS.hp
  have hy := hS.coord
  have hT0 : (0 : ℝ) ≤ T' := hS.hT'.1
  have h0 : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0⟩
  have h0T := setting_time hS h0
  obtain ⟨W, hW, hb⟩ := ec_sol_bound hT0 hf
  have hB := hF.good.one_le_K
  have hB0 : 0 < k.K := by linarith
  have hm : 0 < k.K⁻¹ := inv_pos.mpr hB0
  obtain ⟨A, hA, hdist⟩ := hat_dist_le k hF.good
  have hA0 : 0 < A := by linarith
  have hyc : Continuous (y 0) := setting_cy hS h0
  -- the entropy at the time zero
  obtain ⟨E, hE0, hent⟩ : ∃ E : ℝ, 0 < E ∧ relEnt (f 0) (fun z => (F.hat Y 0 z.1 (y 0 z.1)).gas z.2) ≤ ENNReal.ofReal E := by
    refine ⟨k.K * (F.ent Y y f 0).toReal + 1, by positivity, ?_⟩
    calc _ ≤ ENNReal.ofReal k.K * F.ent Y y f 0 := (ent_weight hS hbq h0).1
      _ = ENNReal.ofReal (k.K * (F.ent Y y f 0).toReal) := by rw [ENNReal.ofReal_mul hB0.le, ENNReal.ofReal_toReal hE.ne]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  -- the mass in an interval
  obtain ⟨c₇, hc₇⟩ : ∃ c₇, c₇ = A * E + A ^ 2 * E * k.K / 2 := ⟨_, rfl⟩
  have hρc : Continuous fun x => F.ρ 0 (y 0 x) :=
    (continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (f := fun z : ℝ => ((0 : ℝ), z)) (g := Function.uncurry F.ρ) (approx_contAt hF h0T z).1
      (by fun_prop) : Continuous (F.ρ 0)).comp hyc
  have hmass : ∀ a b : ℝ, a ≤ b → k.K⁻¹ / 2 * (b - a) - c₇ ≤ y 0 b - y 0 a := by
    intro a b hab
    have h1 := hdist ε T p T' U F e Y f f₀ y hbq hS 0 h0 y hyc E hE0.le hent a b hab
    have i1 : IntervalIntegrable (fun x => dens (fun v => f 0 (x, v))) volume a b :=
      SFlow.dens_intervalIntegrable hp hW (ec_meas_slice hf.meas 0) (hb 0 h0) _ _
    have i2 : IntervalIntegrable (fun x => F.ρ 0 (y 0 x)) volume a b := hρc.intervalIntegrable _ _
    have hX : 0 ≤ b - a := by linarith
    have h3 : |∫ x in a..b, (dens (fun v => f 0 (x, v)) - F.ρ 0 (y 0 x))| ≤ A * (E + Real.sqrt (E * (b - a))) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_trans ?_ h1)
      have h4 := SFlow.ofReal_abs_integral_le (fun x => dens (fun v => f 0 (x, v)) - F.ρ 0 (y 0 x)) a b
      rw [min_eq_left hab, max_eq_right hab] at h4
      refine h4.trans (lintegral_mono fun x => ?_)
      unfold DispCore.gasDist
      exact le_self_add
    have h5 : k.K⁻¹ * (b - a) ≤ ∫ x in a..b, F.ρ 0 (y 0 x) := by
      have h6 : ∫ _ in a..b, k.K⁻¹ = k.K⁻¹ * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← h6]
      exact intervalIntegral.integral_mono_on hab intervalIntegrable_const i2 fun x _ => (approx_ρ_box hF h0T _).1
    rw [intervalIntegral.integral_sub i1 i2] at h3
    have h7 := (abs_le.mp h3).1
    have h8 := hy.space 0 h0 a b
    -- Young's inequality for the square root
    have h9 : A * Real.sqrt (E * (b - a)) ≤ k.K⁻¹ / 2 * (b - a) + A ^ 2 * E * k.K / 2 := by
      have h10 := Real.sq_sqrt (by positivity : 0 ≤ E * (b - a))
      set q := Real.sqrt (E * (b - a)) with hq
      have h11 : b - a = q ^ 2 / E := by rw [h10]; field_simp
      rw [h11]
      have h12 : 0 ≤ (q / (k.K * E) - A) ^ 2 * (k.K * E) / 2 := by positivity
      have h13 : (q / (k.K * E) - A) ^ 2 * (k.K * E) / 2 = k.K⁻¹ / 2 * (q ^ 2 / E) + A ^ 2 * E * k.K / 2 - A * q := by
        field_simp; ring
      linarith
    rw [h8, hc₇]; nlinarith
  -- the mass coordinate at later times
  obtain ⟨K, hK⟩ := massCoord_lipschitz hp W hW
  have hKl := hK 0 T' 0 f f₀ y hT0 hf hb hy
  have htime : ∀ r ∈ Icc 0 T', ∀ x, |y r x - y 0 x| ≤ K * T' := by
    intro r hr x
    have h1 := hKl.dist_le_mul (r, x) ⟨hr, mem_univ _⟩ (0, x) ⟨h0, mem_univ _⟩
    have h2 : dist ((r, x) : ℝ × ℝ) (0, x) = r := by
      rw [Prod.dist_eq]; simp [Real.dist_eq, abs_of_nonneg hr.1, hr.1]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hr.2 K.2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = k.C₁ T := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by
    have h1 := hF.good.C₀_pos
    rw [hC₁]; unfold Consts.C₁; positivity
  rw [← hC₁]
  have hc0 : 0 < C₁ / ε := div_pos hC₁0 hF.ε_pos
  have hc7 : 0 ≤ c₇ := by rw [hc₇]; positivity
  have hKT : 0 ≤ (K : ℝ) * T' := mul_nonneg K.2 hT0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = C₁ / ε + 1 + |y 0 0| + c₇ + K * T' := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  refine ⟨2 * k.K * Λ + C₁ / ε + 1, by nlinarith [mul_nonneg hB0.le hΛ0], fun r hr x hx => ?_⟩
  have hxΛ : Λ ≤ k.K⁻¹ / 2 * |x| := by
    have h1 : 2 * k.K * Λ ≤ |x| := by linarith
    calc Λ = k.K⁻¹ / 2 * (2 * k.K * Λ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hxC : C₁ / ε < |x| := by nlinarith [mul_nonneg hB0.le hΛ0]
  obtain ⟨t1, t2⟩ := abs_le.mp (htime r hr x)
  obtain ⟨z1, z2⟩ := abs_le.mp (le_refl |y 0 0|)
  rcases le_total 0 x with h1 | h1
  · rw [abs_of_nonneg h1] at hxΛ hxC
    have h2 := hmass 0 x h1
    rw [sub_zero] at h2
    have h3 : C₁ / ε + 1 ≤ y r x := by linarith
    rintro (h4 | ⟨_, h4⟩ | ⟨h4, _⟩)
    · rw [abs_of_nonneg h1] at h4; linarith
    · linarith
    · linarith
  · rw [abs_of_nonpos h1] at hxΛ hxC
    have h2 := hmass x 0 h1
    rw [zero_sub] at h2
    have h3 : y r x ≤ -(C₁ / ε + 1) := by linarith
    rintro (h4 | ⟨h4, _⟩ | ⟨_, h4⟩)
    · rw [abs_of_nonpos h1] at h4; linarith
    · linarith
    · linarith

/-! ### The limit of large cut-offs -/

/-- The flux through a cut-off, if the energy flux at almost every point is at most `a 𝖾 + b`. -/
private theorem id_flux_le (hS : Setting k T ε p T' U F e Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) {r : ℝ} (hr : r ∈ Icc 0 T')
    {χ : ℝ → ℝ} {Cχ L : ℝ} (hL : 1 ≤ L) (hCχ : 1 ≤ Cχ) (hχ : EntAux.IsCut Cχ L χ) {a : ℝ≥0∞} (ha : a ≠ ⊤) {b : ℝ} (hb : 0 ≤ b)
    (hab : ∀ᵐ x : ℝ, (∫⁻ v : Vec3, ENNReal.ofReal |v 0| *
      ENNReal.ofReal (relDensity (f r (x, v)) ((F.hat Y r x (y r x)).gas v))) ≤
        a * EntAux.ent0 (fun v => f r (x, v)) (F.hat Y r x (y r x)).gas + ENNReal.ofReal b) :
    ENNReal.ofReal |∫ z : Phase, z.2 0 * deriv χ z.1 * idE F Y y f r z| ≤
      ENNReal.ofReal (Cχ / L) * a * F.ent Y y f r + ENNReal.ofReal (4 * Cχ * (k.K) * b) := by
  have hL0 : 0 < L := by linarith
  have hf := hS.sol
  have hrT := setting_time hS hr
  have hB0 : 0 < k.K := by linarith [hS.approx.good.one_le_K]
  have hyc := setting_cy hS hr
  have hθp : ∀ z, 0 < F.θ r z := fun z => (inv_pos.mpr hB0).trans_le (hS.approx.box_θ r hrT z).1
  have hθcont : Continuous fun x => F.θ r (y r x) := by
    have h0 : Continuous (F.θ r) := continuous_iff_continuousAt.2 fun z => (mix_sections ((hS.approx.smooth_θ r hrT z).differentiableAt two_ne_zero)).2.continuousAt
    exact h0.comp hyc
  have hgas : Measurable fun z : Phase => (F.hat Y r z.1 (y r z.1)).gas z.2 := hat_meas hS.approx hrT (setting_cY hS hr) hyc
  have hfm : Measurable (f r) := ec_meas_slice hf.meas r
  have hrel : Measurable fun z : Phase => relDensity (f r z) ((F.hat Y r z.1 (y r z.1)).gas z.2) := SFlow.relDensity_meas hfm hgas
  have hθm : Measurable fun x : ℝ => ENNReal.ofReal (F.θ r (y r x)) := ENNReal.measurable_ofReal.comp hθcont.measurable
  have hχm : Measurable fun x : ℝ => ENNReal.ofReal |deriv χ x| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hχ.smooth.continuous_deriv le_rfl).measurable)
  have hv : Measurable fun z : Phase => ENNReal.ofReal |z.2 0| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (by fun_prop))
  set J : Set ℝ := Icc (-(2 * L)) (2 * L) with hJ
  -- the integral as an iterated lower integral
  have h1 : ENNReal.ofReal |∫ z : Phase, z.2 0 * deriv χ z.1 * idE F Y y f r z| ≤
      ∫⁻ x : ℝ, ENNReal.ofReal |deriv χ x| * (ENNReal.ofReal (F.θ r (y r x)) *
        ∫⁻ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (f r (x, v)) ((F.hat Y r x (y r x)).gas v))) := by
    have h2 : ENNReal.ofReal |∫ z : Phase, z.2 0 * deriv χ z.1 * idE F Y y f r z| ≤
        ∫⁻ z : Phase, ENNReal.ofReal |deriv χ z.1| * (ENNReal.ofReal (F.θ r (y r z.1)) *
          (ENNReal.ofReal |z.2 0| * ENNReal.ofReal (relDensity (f r z) ((F.hat Y r z.1 (y r z.1)).gas z.2)))) := by
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
      have h3 := id_nonneg hS hbq hr z
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg h3]
      unfold idE
      rw [mul_comm |z.2 0|, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_mul (hθp _).le]
      exact le_of_eq (by change _ * _ * (_ * ENNReal.ofReal (relDensity (f r z) ((F.hat Y r z.1 (y r z.1)).gas z.2))) = _; ring)
    refine h2.trans (le_of_eq ?_)
    have hm : Measurable fun z : Phase => ENNReal.ofReal |deriv χ z.1| * (ENNReal.ofReal (F.θ r (y r z.1)) *
          (ENNReal.ofReal |z.2 0| * ENNReal.ofReal (relDensity (f r z) ((F.hat Y r z.1 (y r z.1)).gas z.2)))) :=
      (hχm.comp measurable_fst).mul ((hθm.comp measurable_fst).mul (hv.mul (ENNReal.measurable_ofReal.comp hrel)))
    rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hEx : F.ent Y y f r = ∫⁻ x : ℝ, ENNReal.ofReal (F.θ r (y r x)) *
      EntAux.ent0 (fun v => f r (x, v)) (F.hat Y r x (y r x)).gas := by
    have hdef : F.ent Y y f r = ∫⁻ z : Phase, ENNReal.ofReal (idE F Y y f r z) := rfl
    have hm : Measurable fun z : Phase => ENNReal.ofReal (F.θ r (y r z.1)) *
        ENNReal.ofReal (relDensity (f r z) ((F.hat Y r z.1 (y r z.1)).gas z.2)) :=
      (hθm.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp hrel)
    have h4 : (fun z : Phase => ENNReal.ofReal (idE F Y y f r z)) = fun z : Phase => ENNReal.ofReal (F.θ r (y r z.1)) *
        ENNReal.ofReal (relDensity (f r z) ((F.hat Y r z.1 (y r z.1)).gas z.2)) := funext fun z =>
      ENNReal.ofReal_mul (hθp _).le
    rw [hdef, h4, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    dsimp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  refine h1.trans ?_
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal |deriv χ x| * (ENNReal.ofReal (F.θ r (y r x)) *
      ∫⁻ v : Vec3, ENNReal.ofReal |v 0| * ENNReal.ofReal (relDensity (f r (x, v)) ((F.hat Y r x (y r x)).gas v))) ≤
      ENNReal.ofReal (Cχ / L) * a * (ENNReal.ofReal (F.θ r (y r x)) *
        EntAux.ent0 (fun v => f r (x, v)) (F.hat Y r x (y r x)).gas) +
        J.indicator (fun _ => ENNReal.ofReal (Cχ / L * (k.K) * b)) x := by
    filter_upwards [hab] with x hx
    by_cases hxJ : x ∈ J
    · rw [indicator_of_mem hxJ]
      have hθ : F.θ r (y r x) ≤ k.K := (hS.approx.box_θ r hrT _).2
      calc _ ≤ ENNReal.ofReal (Cχ / L) * (ENNReal.ofReal (F.θ r (y r x)) *
            (a * EntAux.ent0 (fun v => f r (x, v)) (F.hat Y r x (y r x)).gas + ENNReal.ofReal b)) := by
            gcongr
            exact hχ.deriv_le x
        _ = ENNReal.ofReal (Cχ / L) * a * (ENNReal.ofReal (F.θ r (y r x)) *
              EntAux.ent0 (fun v => f r (x, v)) (F.hat Y r x (y r x)).gas) +
              ENNReal.ofReal (Cχ / L) * (ENNReal.ofReal (F.θ r (y r x)) * ENNReal.ofReal b) := by ring
        _ ≤ _ := by
            gcongr
            rw [mul_assoc, ENNReal.ofReal_mul (p := Cχ / L) (by positivity), ENNReal.ofReal_mul (p := k.K) hB0.le]
            gcongr
    · rw [hχ.deriv_zero x hxJ]; simp
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha), ← hEx, lintegral_indicator_const measurableSet_Icc]
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp; ring

/-- The balance on the whole line, if the flux through the cut-offs tends to a finite limit `R` from above. In the first use `R` contains a bound
for the flux, in the second one the flux tends to zero. -/
private theorem id_whole (hS : Setting k T ε p T' U F e Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) {Cχ : ℝ} {χ : ℕ → ℝ → ℝ} {L : ℕ → ℝ} (hL : ∀ n : ℕ, (n : ℝ) + 1 ≤ L n)
    (hχ : ∀ n, EntAux.IsCut Cχ (L n) (χ n)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T') {R : ℝ≥0∞} {err : ℕ → ℝ≥0∞}
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ n, ENNReal.ofReal (∫ z : Phase, χ n z.1 * idE F Y y f t z) +
      (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ n x * F.θ r (y r x)) * entProd (fun v => f r (x, v))) ≤ R + err n) :
    F.ent Y y f t + idProd F y f s t ≤ R := by
  have hf := hS.sol
  have hy := hS.coord
  have hT' := hS.hT'
  have hI : Icc 0 T' ⊆ Icc 0 (T / ε) := Icc_subset_Icc_right hT'.2
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have htT : t ∈ Icc 0 T' := ⟨hs.trans hst, ht⟩
  -- a measurable version of the weighted production
  have hθc := (ec_kappa_cont (fun r (hr : r ∈ Icc 0 T') z => (hS.approx.smooth_θ r (hI hr) z).of_le (by norm_num)) hy.cont).1
  set Θ : ℝ × ℝ → ℝ := fun q => F.θ (projIcc 0 T' hT0 q.1) (y (projIcc 0 T' hT0 q.1) q.2) with hΘ
  have hΘc : Continuous Θ := by
    have h1 : Continuous fun q : ℝ × ℝ => (((projIcc 0 T' hT0 q.1 : Icc 0 T') : ℝ), q.2) :=
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
    exact hθc.comp_continuous h1 fun q => ⟨(projIcc 0 T' hT0 q.1).2, mem_univ _⟩
  have hΘe : ∀ r ∈ Icc 0 T', ∀ x, Θ (r, x) = F.θ r (y r x) := fun r hr x => by
    simp only [hΘ, projIcc_of_mem hT0 hr]
  have hEm : Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v)) :=
    ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v))
      (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
  set D : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (Θ q) * entProd (fun v => f q.1 (q.2, v)) with hD
  have hDm : Measurable D := (ENNReal.measurable_ofReal.comp hΘc.measurable).mul hEm
  have hsub : ∀ r ∈ Icc s t, r ∈ Icc 0 T' := fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hprod : idProd F y f s t = 1 * ∫⁻ q in Icc s t, ∫⁻ x, D (q, x) := by
    rw [one_mul]
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr => lintegral_congr fun x => ?_
    simp only [hD, hΘe r (hsub r hr) x]
  rw [hprod]
  refine EntAux.cut_limit hDm ENNReal.one_ne_top herr fun n => le_trans ?_ (h n)
  have hLn := hL n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ∀ x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), χ n x = 1 := fun x hx =>
    (hχ n).eq_one x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine add_le_add ?_ ?_
  · -- the entropy in the box
    obtain ⟨-, -, -, hint⟩ := id_cutoff_key hS hbq (hχ n).smooth (hχ n).comp (hχ n).nonneg hs hst ht
    have hpos : ∀ z : Phase, 0 ≤ χ n z.1 * idE F Y y f t z := fun z =>
      mul_nonneg ((hχ n).nonneg _) (id_nonneg hS hbq htT z)
    rw [ofReal_integral_eq_lintegral_ofReal (hint t htT) (Eventually.of_forall hpos)]
    calc (∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (idE F Y y f t z)) =
          ∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (χ n z.1 * idE F Y y f t z) := by
            refine setLIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun z hz => ?_
            simp only [h1 z.1 hz.1, one_mul]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · rw [one_mul]
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    calc (∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), D (r, x)) =
          ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ENNReal.ofReal (χ n x * F.θ r (y r x)) * entProd (fun v => f r (x, v)) := by
            refine setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_
            simp only [hD, hΘe r (hsub r hr) x, h1 x hx, one_mul]
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Everything that Lemma 8.2 claims, in one statement. -/
private theorem id_all (hS : Setting k T ε p T' U F e Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) (hE : F.ent Y y f 0 < ⊤) :
    (∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T', F.ent Y y f t ≤ ENNReal.ofReal A) ∧
      Integrable (fun q : ℝ × ℝ => idRate F Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)))
        ((volume.restrict (Ioc 0 T')).prod volume) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T' →
        0 ≤ (F.ent Y y f s).toReal + ∫ r in s..t, ∫ x : ℝ, idRate F Y r x (y r x) (fun v => f r (x, v)) ∧
        F.ent Y y f t + idProd F y f s t ≤
          ENNReal.ofReal ((F.ent Y y f s).toReal + ∫ r in s..t, ∫ x : ℝ, idRate F Y r x (y r x) (fun v => f r (x, v))) := by
  have hf := hS.sol
  have hp := hS.hp
  have hT' := hS.hT'
  have hT0 : (0 : ℝ) ≤ T' := hT'.1
  have h0 : (0 : ℝ) ∈ Icc 0 T' := ⟨le_rfl, hT0⟩
  have hI : Icc 0 T' ⊆ Icc 0 (T / ε) := Icc_subset_Icc_right hT'.2
  have hB : 1 ≤ k.K := hS.approx.good.one_le_K
  have hB0 : 0 < k.K := by linarith
  have hm : 0 < (k.K)⁻¹ := inv_pos.mpr hB0
  obtain ⟨W₀, hW₀, hb₀⟩ := ec_sol_bound hT0 hf
  have hb : ∀ r ∈ Icc 0 T', phaseNorm p (f r) ≤ ENNReal.ofReal (max 1 W₀) := fun r hr =>
    (hb₀ r hr).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨R₀, hR₀, hfar⟩ := id_far hS hbq hE
  obtain ⟨Cχ, hCχ, hcut⟩ := EntAux.exists_cut
  obtain ⟨K₂, hK₂, hfl⟩ := id_flux_vel hm hB (Consts.L_pos hB).le hp (le_max_left 1 W₀)
  set G : ℝ × ℝ → ℝ := fun q => idRate F Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)) with hG
  have hG0 : ∀ r ∈ Icc 0 T', ∀ x, R₀ ≤ |x| → G (r, x) = 0 := fun r hr x hx =>
    id_rate_zero hS (hI hr) (hfar r hr x hx) _
  -- the cut-offs, which are one where the right side is not zero
  set L : ℕ → ℝ := fun n => (n : ℝ) + 1 + R₀ with hLd
  have hL1 : ∀ n, 1 ≤ L n := fun n => by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; simp only [hLd]; linarith
  have hLn : ∀ n : ℕ, (n : ℝ) + 1 ≤ L n := fun n => by simp only [hLd]; linarith
  choose χ hχ using fun n => hcut (L n) (hL1 n)
  have hχG : ∀ n, ∀ r ∈ Icc 0 T', ∀ x, χ n x * G (r, x) = G (r, x) := by
    intro n r hr x
    rcases le_total R₀ |x| with hx | hx
    · rw [hG0 r hr x hx, mul_zero]
    · obtain ⟨x1, x2⟩ := abs_le.mp hx
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [(hχ n).eq_one x ⟨by simp only [hLd]; linarith, by simp only [hLd]; linarith⟩, one_mul]
  have hGi : Integrable G ((volume.restrict (Ioc 0 T')).prod volume) := by
    obtain ⟨-, -, h1, -⟩ := id_cutoff_key hS hbq (hχ 0).smooth (hχ 0).comp (hχ 0).nonneg le_rfl hT0 le_rfl
    refine h1.congr ?_
    have hmem : ∀ᵐ q ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)), q.1 ∈ Ioc 0 T' :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with q hq
    exact hχG 0 q.1 (Ioc_subset_Icc_self hq) q.2
  -- the flux through a cut-off
  set Fl : ℕ → ℝ → ℝ := fun n r => ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * idE F Y y f r z with hFl
  set I : ℝ → ℝ → ℝ := fun s t => ∫ r in s..t, ∫ x : ℝ, G (r, x) with hId
  have hadm : ∀ r ∈ Icc 0 T', ∀ᵐ x : ℝ, VelAdm p (max 1 W₀) (fun v => f r (x, v)) := fun r hr =>
    ec_ae_velAdm (ec_meas_slice hf.meas r) (hf.nonneg r hr) (hb r hr)
  -- the balance for one cut-off
  have hone : ∀ n s t, 0 ≤ s → s ≤ t → t ≤ T' → F.ent Y y f s < ⊤ → ∀ b : ℝ, 0 ≤ b → (∀ r ∈ Icc s t, |Fl n r| ≤ b) →
      0 ≤ (F.ent Y y f s).toReal + I s t + b * (t - s) ∧
      ENNReal.ofReal (∫ z : Phase, χ n z.1 * idE F Y y f t z) +
        (∫⁻ r in Icc s t, ∫⁻ x : ℝ, ENNReal.ofReal (χ n x * F.θ r (y r x)) * entProd (fun v => f r (x, v))) ≤
        ENNReal.ofReal ((F.ent Y y f s).toReal + I s t + b * (t - s)) := by
    intro n s t hs hst ht hEs b hb0 hFb
    have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
    have htT : t ∈ Icc 0 T' := ⟨hs.trans hst, ht⟩
    obtain ⟨k1, k2, -, k4⟩ := id_cutoff_key hS hbq (hχ n).smooth (hχ n).comp (hχ n).nonneg hs hst ht
    have e1 : (∫ r in s..t, ∫ x : ℝ, χ n x * idRate F Y r x (y r x) (fun v => f r (x, v))) = I s t := by
      simp only [hId]
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      exact integral_congr_ae (Eventually.of_forall fun x => hχG n r ⟨hs.trans hr.1.le, hr.2.trans ht⟩ x)
    rw [e1] at k1 k2
    -- the entropy at the beginning
    have hnn : ∀ r ∈ Icc 0 T', ∀ z : Phase, 0 ≤ χ n z.1 * idE F Y y f r z := fun r hr z =>
      mul_nonneg ((hχ n).nonneg _) (id_nonneg hS hbq hr z)
    have e2 : (∫ z : Phase, χ n z.1 * idE F Y y f s z) ≤ (F.ent Y y f s).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn s hsT)) (k4 s hsT).aestronglyMeasurable]
      refine ENNReal.toReal_mono hEs.ne (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_of_le_one_left (id_nonneg hS hbq hsT z) ((hχ n).le_one _)
    have e3 : (∫ r in s..t, ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * idE F Y y f r z) ≤ b * (t - s) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := Fl n) (C := b)
        (fun r hr => by rw [uIoc_of_le hst] at hr; exact hFb r (Ioc_subset_Icc_self hr))
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - s)] at h1
      exact (le_abs_self _).trans h1
    have e4 : 0 ≤ ∫ z : Phase, χ n z.1 * idE F Y y f t z := integral_nonneg (hnn t htT)
    refine ⟨by linarith, ?_⟩
    calc _ ≤ ENNReal.ofReal (∫ z : Phase, χ n z.1 * idE F Y y f t z) + ENNReal.ofReal
          ((∫ z : Phase, χ n z.1 * idE F Y y f s z) - (∫ z : Phase, χ n z.1 * idE F Y y f t z) + I s t +
            ∫ r in s..t, ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * idE F Y y f r z) := by gcongr
      _ = ENNReal.ofReal ((∫ z : Phase, χ n z.1 * idE F Y y f t z) +
          ((∫ z : Phase, χ n z.1 * idE F Y y f s z) - (∫ z : Phase, χ n z.1 * idE F Y y f t z) + I s t +
            ∫ r in s..t, ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * idE F Y y f r z)) := (ENNReal.ofReal_add e4 k1).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  -- first a rough bound for the flux, and so for the entropy
  set b₀ := 4 * Cχ * (k.K) * K₂ with hb₀d
  have hb₀0 : 0 ≤ b₀ := by positivity
  have hF1 : ∀ n, ∀ r ∈ Icc 0 T', |Fl n r| ≤ b₀ := by
    intro n r hr
    have h1 := id_flux_le hS hbq hr (hL1 n) hCχ (hχ n) (a := 0) ENNReal.zero_ne_top (b := K₂) (by linarith) (by
      filter_upwards [hadm r hr] with x hx
      rw [zero_mul, zero_add]
      exact (hfl _ (hat_bdd hS.approx hbq (hI hr) x _) _ hx).2)
    rw [mul_zero, zero_mul, zero_add] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hb₀0).mp h1
  have hstep1 : ∀ t ∈ Icc 0 T', F.ent Y y f t ≤ ENNReal.ofReal ((F.ent Y y f 0).toReal + I 0 t + b₀ * (t - 0)) := by
    intro t ht
    have h1 := id_whole hS hbq (Cχ := Cχ) hLn hχ (s := 0) (t := t) le_rfl ht.1 ht.2
      (R := ENNReal.ofReal ((F.ent Y y f 0).toReal + I 0 t + b₀ * (t - 0))) (err := fun _ => 0) tendsto_const_nhds
      (fun n => by
        rw [add_zero]
        exact (hone n 0 t le_rfl ht.1 ht.2 hE b₀ hb₀0 fun r hr => hF1 n r ⟨hr.1, hr.2.trans ht.2⟩).2)
    exact le_self_add.trans h1
  obtain ⟨A, hA, hAb⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T', F.ent Y y f t ≤ ENNReal.ofReal A := by
    have hGn : 0 ≤ ∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)) := integral_nonneg fun _ => norm_nonneg _
    refine ⟨(F.ent Y y f 0).toReal + (∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ))) + b₀ * T',
      by positivity, fun t ht => (hstep1 t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h1 : I 0 t ≤ ∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ)) := by
      have hsub : (volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ) ≤ (volume.restrict (Ioc 0 T')).prod volume :=
        Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl
      have hGt : Integrable G ((volume.restrict (Ioc 0 t)).prod volume) := hGi.mono_measure hsub
      simp only [hId]
      rw [intervalIntegral.integral_of_le ht.1, ← integral_prod _ hGt]
      calc _ ≤ ∫ q, ‖G q‖ ∂((volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ)) :=
            (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
        _ ≤ _ := integral_mono_measure hsub (Eventually.of_forall fun _ => norm_nonneg _) hGi.norm
    have h2 : b₀ * (t - 0) ≤ b₀ * T' := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 hb₀0
    linarith
  -- now the flux tends to zero
  set δ := (p - 6) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set b₁ : ℕ → ℝ := fun n => Cχ * A * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) +
    4 * Cχ * (k.K) * K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-δ) with hb₁
  have hb₁0 : ∀ n, 0 ≤ b₁ n := fun n => by simp only [hb₁]; positivity
  have hF2 : ∀ n, ∀ r ∈ Icc 0 T', |Fl n r| ≤ b₁ n := by
    intro n r hr
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    set V := ((n : ℝ) + 1) ^ (1 / 2 : ℝ) with hV
    have hV1 : 1 ≤ V := Real.one_le_rpow hn1 (by norm_num)
    have hV0 : 0 < V := by linarith
    have h1 := id_flux_le hS hbq hr (hL1 n) hCχ (hχ n) (a := ENNReal.ofReal V) ENNReal.ofReal_ne_top
      (b := K₂ * V ^ (-δ)) (by positivity) (by
        filter_upwards [hadm r hr] with x hx
        exact (hfl _ (hat_bdd hS.approx hbq (hI hr) x _) _ hx).1 V hV1)
    refine (ENNReal.ofReal_le_ofReal_iff (hb₁0 n)).mp (h1.trans ?_)
    have hL0 : 0 < L n := by linarith [hL1 n]
    calc _ ≤ ENNReal.ofReal (Cχ / L n) * ENNReal.ofReal V * ENNReal.ofReal A +
          ENNReal.ofReal (4 * Cχ * (k.K) * (K₂ * V ^ (-δ))) := by gcongr; exact hAb r hr
      _ = ENNReal.ofReal (Cχ / L n * V * A + 4 * Cχ * (k.K) * (K₂ * V ^ (-δ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hb₁]
          have h2 : V / L n ≤ ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
            calc V / L n ≤ V / ((n : ℝ) + 1) := div_le_div_of_nonneg_left hV0.le hn0 (hLn n)
              _ = _ := by
                rw [hV, div_eq_mul_inv, ← Real.rpow_neg_one ((n : ℝ) + 1), ← Real.rpow_add hn0]; norm_num
          have h3 : Cχ / L n * V * A = Cχ * A * (V / L n) := by ring
          rw [h3]
          have h4 : Cχ * A * (V / L n) ≤ Cχ * A * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith [h4]
  refine ⟨⟨A, hA, hAb⟩, hGi, fun s t hs hst ht => ?_⟩
  have hsT : s ∈ Icc 0 T' := ⟨hs, hst.trans ht⟩
  have hEs : F.ent Y y f s < ⊤ := (hAb s hsT).trans_lt ENNReal.ofReal_lt_top
  have hst0 : 0 ≤ t - s := by linarith
  have hlim : Tendsto (fun n => ENNReal.ofReal (b₁ n * (t - s))) atTop (𝓝 0) := by
    have h1 := EntAux.err_tendsto hδ0 (Cχ * A * (t - s)) (4 * Cχ * (k.K) * K₂ * (t - s))
    refine h1.congr fun n => ?_
    congr 1; simp only [hb₁]; ring
  have hlimR : Tendsto (fun n => b₁ n * (t - s)) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (mul_nonneg (hb₁0 n) hst0)]
  have hb1 := fun n => hone n s t hs hst ht hEs (b₁ n) (hb₁0 n) fun r hr => hF2 n r ⟨hs.trans hr.1, hr.2.trans ht⟩
  have hnonneg : 0 ≤ (F.ent Y y f s).toReal + I s t := by
    have h1 : Tendsto (fun n => (F.ent Y y f s).toReal + I s t + b₁ n * (t - s)) atTop (𝓝 ((F.ent Y y f s).toReal + I s t + 0)) :=
      tendsto_const_nhds.add hlimR
    rw [add_zero] at h1
    exact ge_of_tendsto' h1 fun n => (hb1 n).1
  refine ⟨hnonneg, id_whole hS hbq (Cχ := Cχ) hLn hχ hs hst ht hlim fun n => ((hb1 n).2).trans ?_⟩
  exact ENNReal.ofReal_add_le

/-- The production without the weight is bounded by the weighted one. -/
private theorem id_totalProd (hS : Setting k T ε p T' U F e Y f f₀ y) : totalProd f 0 T' ≤ ENNReal.ofReal k.K * idProd F y f 0 T' := by
  have hK : 0 < k.K := by linarith [hS.approx.good.one_le_K]
  unfold totalProd idProd
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h1 := (hS.approx.box_θ r (setting_time hS hr) (y r x)).1
  rw [← mul_assoc, ← ENNReal.ofReal_mul hK.le]
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = k.K * k.K⁻¹ := (mul_inv_cancel₀ hK.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK.le

/-- The weighted production as an integral of real numbers. -/
private theorem id_prod_int (hS : Setting k T ε p T' U F e Y f f₀ y) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T') (hfin : idProd F y f s t ≠ ⊤) :
    Integrable (fun q : ℝ × ℝ => F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal) ((volume.restrict (Ioc s t)).prod volume) ∧
      ∫ q, F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) ≤
        (idProd F y f s t).toReal := by
  have hKi : 0 < k.K⁻¹ := inv_pos.mpr (by linarith [hS.approx.good.one_le_K])
  have hsubI : Icc s t ⊆ Icc 0 T' := Icc_subset_Icc hs ht
  have hθc := (ec_kappa_cont (fun r (hr : r ∈ Icc 0 T') z => (hS.approx.smooth_θ r (setting_time hS hr) z).of_le (by norm_num)) hS.coord.cont).1
  have hθm := ec_aesm_line (hθc.mono (prod_mono_left hsubI))
  have hEm : Measurable fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v)) :=
    ec_entProd_meas (X := ℝ × ℝ) (g := fun q v => f q.1 (q.2, v))
      (hS.sol.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2))))
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal)
      ((volume.restrict (Ioc s t)).prod volume) := hθm.mul hEm.ennreal_toReal.aestronglyMeasurable
  have hae : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), 0 ≤ F.θ q.1 (y q.1 q.2) := by
    have h1 : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)), q.1 ∈ Ioc s t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with q hq
    exact (hKi.trans_le (hS.approx.box_θ q.1 (setting_time hS (hsubI (Ioc_subset_Icc_self hq))) _).1).le
  have hle : ∫⁻ q, ENNReal.ofReal (F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal)
      ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) ≤ idProd F y f s t := by
    have hprod : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (F.θ q.1 (y q.1 q.2)) *
        entProd (fun v => f q.1 (q.2, v))) ((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) :=
      (ENNReal.measurable_ofReal.comp_aemeasurable hθm.aemeasurable).mul hEm.aemeasurable
    have h2 : idProd F y f s t = ∫⁻ q, ENNReal.ofReal (F.θ q.1 (y q.1 q.2)) * entProd (fun v => f q.1 (q.2, v))
        ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
      unfold idProd
      rw [lintegral_prod _ hprod, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [h2]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with q hq
    rw [ENNReal.ofReal_mul hq]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _
  have hnn : ∀ᵐ q ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)),
      0 ≤ F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal := by
    filter_upwards [hae] with q hq using mul_nonneg hq ENNReal.toReal_nonneg
  constructor
  · refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hle.trans_lt hfin.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
    exact ENNReal.toReal_mono hfin hle

/-- **Lemma 4.1.** If the entropy is finite at the time zero, it is finite at all times, the entropy production is finite, the right side is
integrable, and `𝓔(t) - 𝓔(t') ≤ ∫∫ 𝖨 dx ds`. The hypothesis `b q ≤ 1/2` says that `ψ` is bounded by a constant that does not depend on `ε`. -/
theorem lemma_4_1 (hS : Setting k T ε p T' U F e Y f f₀ y) (hbq : k.b * k.q ≤ 1 / 2) (hE : F.ent Y y f 0 < ⊤) :
    (∀ t ∈ Icc 0 T', F.ent Y y f t < ⊤) ∧ totalProd f 0 T' < ⊤ ∧
      IntegrableOn (fun q : ℝ × ℝ => F.iRate Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))) (Icc 0 T' ×ˢ univ) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T' →
        (F.ent Y y f t).toReal ≤ (F.ent Y y f s).toReal +
          ∫ w in s..t, ∫ x : ℝ, F.iRate Y w x (y w x) (fun v => f w (x, v)) := by
  obtain ⟨⟨A, hA, hAb⟩, hG, hall⟩ := id_all hS hbq hE
  have hT0 : (0 : ℝ) ≤ T' := hS.hT'.1
  have hfin : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T' → idProd F y f s t ≠ ⊤ := fun s t hs hst ht =>
    ((le_add_self.trans (hall s t hs hst ht).2).trans_lt ENNReal.ofReal_lt_top).ne
  have hsplit : ∀ q : ℝ × ℝ, F.iRate Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)) =
      idRate F Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v)) - F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal := fun q => by
    unfold Approx.iRate idRate; ring
  refine ⟨fun t ht => (hAb t ht).trans_lt ENNReal.ofReal_lt_top,
    (id_totalProd hS).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin 0 T' le_rfl hT0 le_rfl).lt_top), ?_, fun s t hs hst ht => ?_⟩
  · have h3 : volume.restrict (Icc 0 T' ×ˢ (univ : Set ℝ)) = (volume.restrict (Ioc 0 T')).prod (volume : Measure ℝ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    unfold IntegrableOn
    rw [h3]
    simp only [hsplit]
    exact hG.sub (id_prod_int hS le_rfl le_rfl (hfin 0 T' le_rfl hT0 le_rfl)).1
  · obtain ⟨h1, h2⟩ := hall s t hs hst ht
    obtain ⟨i1, i2⟩ := id_prod_int hS hs ht (hfin s t hs hst ht)
    have hsub : (volume.restrict (Ioc s t)).prod (volume : Measure ℝ) ≤ (volume.restrict (Ioc 0 T')).prod volume :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl) le_rfl
    have hGt := hG.mono_measure hsub
    have h3 : F.ent Y y f t + idProd F y f s t ≠ ⊤ := (h2.trans_lt ENNReal.ofReal_lt_top).ne
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_add (ne_top_of_le_ne_top h3 le_self_add) (ne_top_of_le_ne_top h3 le_add_self)] at h4
    have h5 : ∫ w in s..t, ∫ x : ℝ, F.iRate Y w x (y w x) (fun v => f w (x, v)) =
        (∫ w in s..t, ∫ x : ℝ, idRate F Y w x (y w x) (fun v => f w (x, v))) -
          ∫ q, F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal ∂((volume.restrict (Ioc s t)).prod (volume : Measure ℝ)) := by
      rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst, ← integral_prod _ hGt, ← integral_sub hGt i1]
      simp only [← hsplit]
      have h6 : Integrable (fun q : ℝ × ℝ => F.iRate Y q.1 q.2 (y q.1 q.2) (fun v => f q.1 (q.2, v))) ((volume.restrict (Ioc s t)).prod volume) :=
        (hGt.sub i1).congr (Eventually.of_forall fun q => (hsplit q).symm)
      exact (integral_prod _ h6).symm
    rw [h5]; linarith

end

end HilbertExpansion

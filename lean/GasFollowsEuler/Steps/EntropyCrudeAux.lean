-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Pressure

public import BoltzmannRelaxation.Proofs.PartA_H_K

public import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: functions of the velocity
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma ang_meas : Measurable ang := by
  unfold ang angR; fun_prop

lemma abs_v0_le (v : Vec3) : |v 0| ≤ ang v := by
  have h : |v 0| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  exact h.trans (norm_le_ang v)

lemma v0_meas : Measurable fun v : Vec3 => v 0 := by fun_prop

lemma ang_rpow_le {a b : ℝ} (h : a ≤ b) (v : Vec3) : ang v ^ a ≤ ang v ^ b :=
  Real.rpow_le_rpow_of_exponent_le (one_le_ang v) h

lemma ang_rpow_pos (a : ℝ) (v : Vec3) : 0 < ang v ^ a := Real.rpow_pos_of_pos (ang_pos v) a

lemma ang_mul_rpow (a : ℝ) (v : Vec3) : ang v * ang v ^ a = ang v ^ (a + 1) := by
  rw [Real.rpow_add (ang_pos v), Real.rpow_one, mul_comm]

lemma ang_sq_mul_rpow (a : ℝ) (v : Vec3) : ang v ^ 2 * ang v ^ a = ang v ^ (a + 2) := by
  rw [Real.rpow_add (ang_pos v), Real.rpow_two, mul_comm]

/-- The bound for the norm at almost every velocity. -/
lemma adm_ae {p W : ℝ} {g : Vec3 → ℝ} (hW : 0 ≤ W) (hg : VelAdm p W g) :
    ∀ᵐ v : Vec3, g v ≤ W * ang v ^ (-p) := by
  have hess : ∀ᵐ v : Vec3 ∂volume,
      ENNReal.ofReal (ang v ^ p * |g v|) ≤ weightedSupENNVel p g := by
    unfold weightedSupENNVel
    exact ae_le_essSup ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  filter_upwards [hess] with v hv
  have h : ang v ^ p * |g v| ≤ W := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)
  rw [abs_of_nonneg (hg.nonneg v)] at h
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (ang_rpow_pos p v)]
  linarith

/-- The integral of `⟨v⟩^{-q}`. -/
noncomputable def angInt (q : ℝ) : ℝ := ∫ v : Vec3, ang v ^ (-q)

lemma angInt_nonneg (q : ℝ) : 0 ≤ angInt q := integral_nonneg fun v => (ang_rpow_pos _ v).le

lemma bnd_int {h : Vec3 → ℝ} {C q : ℝ} (hq : 3 < q) (hm : Measurable h)
    (hb : ∀ᵐ v, |h v| ≤ C * ang v ^ (-q)) : Integrable h ∧ |∫ v, h v| ≤ C * angInt q := by
  have hi : Integrable (fun v : Vec3 => C * ang v ^ (-q)) := (integrable_ang_rpow_neg hq).const_mul C
  refine ⟨hi.mono' hm.aestronglyMeasurable hb, ?_⟩
  have := norm_integral_le_of_norm_le (f := h) hi hb
  rwa [integral_const_mul, Real.norm_eq_abs] at this

/-- Moments of an admissible function. -/
lemma adm_moment {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g k : Vec3 → ℝ} (hg : VelAdm p W g) {K : ℝ}
    (hK : 0 ≤ K) (hk : Measurable k) (hb : ∀ v, |k v| ≤ K * ang v ^ 2) :
    Integrable (fun v => k v * g v) ∧ |∫ v, k v * g v| ≤ K * W * angInt (p - 2) := by
  refine bnd_int (by linarith) (hk.mul hg.meas) ?_
  filter_upwards [adm_ae hW hg] with v hv
  rw [abs_mul, abs_of_nonneg (hg.nonneg v)]
  calc |k v| * g v ≤ (K * ang v ^ 2) * (W * ang v ^ (-p)) :=
        mul_le_mul (hb v) hv (hg.nonneg v) (by positivity)
    _ = K * W * (ang v ^ 2 * ang v ^ (-p)) := by ring
    _ = K * W * ang v ^ (-(p - 2)) := by rw [ang_sq_mul_rpow]; congr 2; ring

lemma one_le_ang_sq (v : Vec3) : 1 ≤ ang v ^ 2 := by
  have := one_le_ang v; nlinarith

lemma ang_le_ang_sq (v : Vec3) : ang v ≤ ang v ^ 2 := by
  have := one_le_ang v; nlinarith

lemma adm_int {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable g ∧ 0 ≤ dens g ∧ dens g ≤ W * angInt (p - 2) := by
  have h := adm_moment hp hW hg (k := fun _ => 1) (K := 1) zero_le_one measurable_const
    (fun v => by simpa using one_le_ang_sq v)
  simp only [one_mul] at h
  exact ⟨h.1, integral_nonneg hg.nonneg, (le_abs_self _).trans h.2⟩

lemma adm_flux {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (fun v => v 0 * g v) ∧ |massFlux g| ≤ W * angInt (p - 2) := by
  have h := adm_moment hp hW hg (k := fun v => v 0) (K := 1) zero_le_one v0_meas
    (fun v => by simpa using (abs_v0_le v).trans (ang_le_ang_sq v))
  simp only [one_mul] at h
  exact h

lemma adm_energy {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (fun v => ‖v‖ ^ 2 * g v) ∧ 0 ≤ (∫ v, ‖v‖ ^ 2 * g v) ∧
      (∫ v, ‖v‖ ^ 2 * g v) ≤ W * angInt (p - 2) := by
  have h := adm_moment hp hW hg (k := fun v => ‖v‖ ^ 2) (K := 1) zero_le_one (by fun_prop)
    (fun v => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_ang v) 2)
  simp only [one_mul] at h
  exact ⟨h.1, integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v), (le_abs_self _).trans h.2⟩

/-! ### Maxwellians with parameters in a box -/

lemma inBox_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) : 0 < S.ρ ∧ 0 < S.θ :=
  ⟨hm.trans_le hS.1, hm.trans_le hS.2.2.2.1⟩

lemma gas_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (inBox_pos hm hS).1 (inBox_pos hm hS).2 _ v

lemma gas_meas (S : State) : Measurable S.gas := by
  unfold State.gas maxwellian; fun_prop

lemma e1_norm : ‖e1‖ = 1 := stdBasis_norm 0

lemma gas_upper {m B k : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hk : 0 ≤ k) :
    ∃ K > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, S.gas v ≤ K * ang v ^ (-k) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨K, hK, hKb⟩ := maxwellian_weighted_bound k 1 (2 * B) 0 hk one_pos (by linarith)
  set a : ℝ := (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) with ha
  have ha0 : 0 < a := by positivity
  set K' : ℝ := B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2) * a⁻¹ * K with hK'
  refine ⟨K', by positivity, fun S hS v => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hθ : 0 < S.θ := hm.trans_le h4
  have hρ : 0 < S.ρ := hm.trans_le h1
  have hpow : (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have hnorm : ‖v‖ ^ 2 ≤ 2 * ‖v - S.u • e1‖ ^ 2 + 2 * B ^ 2 := by
    have h6 : ‖v‖ ≤ ‖v - S.u • e1‖ + B := by
      calc ‖v‖ = ‖(v - S.u • e1) + S.u • e1‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - S.u • e1‖ + ‖S.u • e1‖ := norm_add_le _ _
        _ ≤ ‖v - S.u • e1‖ + B := by
            rw [norm_smul, e1_norm, mul_one, Real.norm_eq_abs]; gcongr
    nlinarith [norm_nonneg v, norm_nonneg (v - S.u • e1), sq_nonneg (‖v - S.u • e1‖ - B)]
  have hexp : Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) ≤
      Real.exp (B / 2) * Real.exp (-‖v - 0‖ ^ 2 / (2 * (2 * B))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h7 : ‖v - S.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by gcongr
    have h8 : ‖v‖ ^ 2 / (4 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B) + B / 2 := by
      rw [div_add_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [sub_zero, neg_div, neg_div, show 2 * (2 * B) = 4 * B by ring]
    linarith
  have hM : a * Real.exp (-‖v - 0‖ ^ 2 / (2 * (2 * B))) ≤ K * ang v ^ (-k) := by
    have := hKb v
    unfold maxwellian at this
    rw [one_mul, ← ha] at this
    rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ (ang_rpow_pos k v)]
    linarith
  unfold State.gas maxwellian
  calc S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ))
      ≤ B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) *
          (Real.exp (B / 2) * Real.exp (-‖v - 0‖ ^ 2 / (2 * (2 * B)))) := by gcongr
    _ = B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2) * a⁻¹ *
          (a * Real.exp (-‖v - 0‖ ^ 2 / (2 * (2 * B)))) := by field_simp
    _ ≤ B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2) * a⁻¹ * (K * ang v ^ (-k)) := by gcongr
    _ = K' * ang v ^ (-k) := by rw [hK']; ring

lemma abs_log_le_of_mem {m B x : ℝ} (hm : 0 < m) (h1 : m ≤ x) (h2 : x ≤ B) :
    |Real.log x| ≤ |Real.log m| + |Real.log B| := by
  have hx : 0 < x := hm.trans_le h1
  have h3 := Real.log_le_log hm h1
  have h4 := Real.log_le_log hx h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log B)]
  · linarith [le_abs_self (Real.log B), abs_nonneg (Real.log m)]

lemma log_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    Real.log (S.gas v) = Real.log S.ρ - 3 / 2 * Real.log (2 * Real.pi * S.θ) - ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by
  unfold State.gas maxwellian
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hρ.ne' (by positivity),
    Real.log_rpow (by positivity), Real.log_exp]
  ring

lemma gas_log_bound {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ K > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, |Real.log (S.gas v)| ≤ K * ang v ^ 2 := by
  set L : ℝ := |Real.log m| + |Real.log B| with hL
  set L' : ℝ := |Real.log (2 * Real.pi * m)| + |Real.log (2 * Real.pi * B)| with hL'
  refine ⟨L + 3 / 2 * L' + (2 + 2 * B ^ 2) / (2 * m), by positivity, fun S hS v => ?_⟩
  obtain ⟨hρ, hθ⟩ := inBox_pos hm hS
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  rw [log_gas hρ hθ]
  have ha : |Real.log S.ρ| ≤ L := abs_log_le_of_mem hm h1 h2
  have hb : |Real.log (2 * Real.pi * S.θ)| ≤ L' :=
    abs_log_le_of_mem (by positivity) (by gcongr) (by gcongr)
  have hn : ‖v - S.u • e1‖ ^ 2 ≤ (2 + 2 * B ^ 2) * ang v ^ 2 := by
    have h6 : ‖v - S.u • e1‖ ≤ ‖v‖ + B := by
      calc ‖v - S.u • e1‖ ≤ ‖v‖ + ‖S.u • e1‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + B := by rw [norm_smul, e1_norm, mul_one, Real.norm_eq_abs]; gcongr
    rw [ang_sq]
    nlinarith [norm_nonneg v, norm_nonneg (v - S.u • e1), sq_nonneg (‖v‖ - B), sq_nonneg (B * ‖v‖)]
  have hc : ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ (2 + 2 * B ^ 2) / (2 * m) * ang v ^ 2 := by
    calc ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ ((2 + 2 * B ^ 2) * ang v ^ 2) / (2 * m) := by gcongr
      _ = _ := by ring
  have hc0 : 0 ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by positivity
  have h1a := one_le_ang_sq v
  have hL0 : 0 ≤ L := by positivity
  have hL'0 : 0 ≤ L' := by positivity
  have hA : L + 3 / 2 * L' ≤ (L + 3 / 2 * L') * ang v ^ 2 := by nlinarith
  rw [abs_le] at ha hb ⊢
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-! ### The density of the relative entropy -/

lemma relDensity_nonneg' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ relDensity a b :=
  relEntropy_integrand_nonneg ha hb

lemma relDensity_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : b / 2 - a ≤ relDensity a b := by
  have h := relEntropy_integrand_nonneg ha (half_pos hb)
  unfold relDensity
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp; linarith
  · have h2 : Real.log (a / (b / 2)) = Real.log (a / b) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; field_simp
    rw [h2] at h
    have h3 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
    nlinarith

lemma relDensity_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    relDensity a b = a * Real.log a - a * Real.log b - a + b := by
  unfold relDensity
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · rw [Real.log_div hpos.ne' hb.ne']; ring

lemma rel_upper {m B p W : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelAdm p W g →
      ∀ᵐ v, relDensity (g v) (S.gas v) ≤ K * ang v ^ (-(p - 2)) := by
  obtain ⟨K₁, hK₁, h₁⟩ := gas_upper (k := p - 2) hm hB (by linarith)
  obtain ⟨K₂, hK₂, h₂⟩ := gas_log_bound hm hB
  have hlW : 0 ≤ Real.log W := Real.log_nonneg hW
  refine ⟨W * (Real.log W + K₂) + K₁ + 1, ?_, fun S hS g hg => ?_⟩
  · have : 0 ≤ W * (Real.log W + K₂) := by positivity
    linarith
  filter_upwards [adm_ae (by linarith) hg] with v hv
  have hS0 := gas_pos hm hS v
  have hg0 := hg.nonneg v
  have hang1 : ang v ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
  have hgW : g v ≤ W := hv.trans (by nlinarith)
  have hq := ang_rpow_pos (-(p - 2)) v
  have hmain : g v * Real.log (g v) - g v * Real.log (S.gas v) ≤
      W * (Real.log W + K₂) * ang v ^ (-(p - 2)) := by
    have h3 : g v * Real.log (g v) ≤ g v * Real.log W := by
      rcases eq_or_lt_of_le hg0 with h0 | hpos
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hgW) hg0
    have h4 : -(g v * Real.log (S.gas v)) ≤ g v * (K₂ * ang v ^ 2) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (h₂ S hS v)) hg0
    calc g v * Real.log (g v) - g v * Real.log (S.gas v) ≤ g v * (Real.log W + K₂ * ang v ^ 2) := by
          linarith
      _ ≤ g v * ((Real.log W + K₂) * ang v ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hg0
          nlinarith [one_le_ang_sq v]
      _ ≤ (W * ang v ^ (-p)) * ((Real.log W + K₂) * ang v ^ 2) := by gcongr
      _ = W * (Real.log W + K₂) * (ang v ^ 2 * ang v ^ (-p)) := by ring
      _ = W * (Real.log W + K₂) * ang v ^ (-(p - 2)) := by
          rw [ang_sq_mul_rpow]; congr 2; ring
  rw [relDensity_eq hg0 hS0]
  have h5 := h₁ S hS v
  nlinarith

lemma gas_integral {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) : (∫ v, S.gas v) = S.ρ :=
  integral_maxwellian (inBox_pos hm hS).2 _

lemma gas_integrable {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) : Integrable S.gas := by
  by_contra h
  have h1 := gas_integral hm hS
  rw [integral_undef h] at h1
  exact (inBox_pos hm hS).1.ne h1

/-- `𝖾` as an extended number. -/
noncomputable def ent0 (g M : Vec3 → ℝ) : ℝ≥0∞ := ∫⁻ v, ENNReal.ofReal (relDensity (g v) (M v))

lemma relDensity_meas {α : Type*} [MeasurableSpace α] {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => relDensity (a x) (b x) := by
  unfold relDensity
  exact ((ha.mul (Real.measurable_log.comp (ha.div hb))).sub ha).add hb

lemma rel_integrable {m B p W : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hp : 6 < p) (hW : 1 ≤ W) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelAdm p W g →
      Integrable (fun v => relDensity (g v) (S.gas v)) ∧ 0 ≤ velEnt g S.gas ∧ velEnt g S.gas ≤ K ∧
        ent0 g S.gas = ENNReal.ofReal (velEnt g S.gas) := by
  obtain ⟨K, hK, h⟩ := rel_upper hm hB hp hW
  refine ⟨K * angInt (p - 2) + 1, by nlinarith [angInt_nonneg (p - 2)], fun S hS g hg => ?_⟩
  have hnn : ∀ v, 0 ≤ relDensity (g v) (S.gas v) := fun v => relDensity_nonneg' (hg.nonneg v) (gas_pos hm hS v)
  have hb := bnd_int (h := fun v => relDensity (g v) (S.gas v)) (C := K) (q := p - 2) (by linarith)
    (relDensity_meas hg.meas (gas_meas S))
    (by filter_upwards [h S hS g hg] with v hv; rwa [abs_of_nonneg (hnn v)])
  refine ⟨hb.1, integral_nonneg hnn, ?_, ?_⟩
  · have := (le_abs_self _).trans hb.2
    unfold velEnt; linarith
  · exact (ofReal_integral_eq_lintegral_ofReal hb.1 (Eventually.of_forall hnn)).symm

/-- Where the density is small, `𝖾` is at least a constant. -/
lemma thin_ent {m B p W : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hp : 6 < p) (hW : 1 ≤ W) {S : State}
    (hS : S.InBox m B) {g : Vec3 → ℝ} (hg : VelAdm p W g) (hd : dens g ≤ m / 4) :
    1 ≤ ENNReal.ofReal (4 / m) * ent0 g S.gas := by
  obtain ⟨K, hK, h⟩ := rel_integrable hm hB hp hW
  obtain ⟨h1, h2, h3, h4⟩ := h S hS g hg
  have hgi := (adm_int hp (by linarith) hg).1
  have h5 : S.ρ / 2 - dens g ≤ velEnt g S.gas := by
    have h6 : (∫ v, (S.gas v / 2 - g v)) = S.ρ / 2 - dens g := by
      rw [integral_sub ((gas_integrable hm hS).div_const 2) hgi, integral_div, gas_integral hm hS]; rfl
    rw [← h6]
    exact integral_mono (((gas_integrable hm hS).div_const 2).sub hgi) h1
      fun v => relDensity_lower (hg.nonneg v) (gas_pos hm hS v)
  have h7 : m / 4 ≤ velEnt g S.gas := by linarith [hS.1]
  rw [h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc (1 : ℝ) = 4 / m * (m / 4) := by field_simp
    _ ≤ _ := by gcongr

end EntAux

end GasFollowsEuler

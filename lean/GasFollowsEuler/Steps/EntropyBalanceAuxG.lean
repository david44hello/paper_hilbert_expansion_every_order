-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalanceAuxF

public import GasFollowsEuler.Steps.EntropyCrude

public import GasFollowsEuler.Steps.ErrMoments

public import GasFollowsEuler.Steps.ErrSmall

public import GasFollowsEuler.Steps.Square

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy: the parts of the final estimate
-/

namespace GasFollowsEuler

namespace EntAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-! ### Smaller weights -/

lemma phaseNorm_mono {p' : ℝ} (hp : p' ≤ p) (g : Phase → ℝ) : phaseNorm p' g ≤ phaseNorm p g := by
  unfold phaseNorm
  refine essSup_mono_ae (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (ang_rpow_le hp z.2) (abs_nonneg _)

lemma sol_mono {p' : ℝ} (hp : p' ≤ p) {I : Set ℝ} (hf : IsSolution 1 p t₀ I f f₀) : IsSolution 1 p' t₀ I f f₀ where
  meas := hf.meas
  nonneg := hf.nonneg
  bounded := fun T hT => by
    obtain ⟨W, hW⟩ := hf.bounded T hT
    exact ⟨W, fun t ht => (phaseNorm_mono hp _).trans (hW t ht)⟩
  init := hf.init
  mild := hf.mild

lemma ae_slice {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, P (x, v) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

/-- The hypotheses of the pointwise estimates hold at almost every point. -/
lemma err_setting (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {p₁ : ℝ} (hp₁ : p ≤ p₁) {β γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 20)
    (hβγ : 8 * β ≤ γ) (hγ : γ ≤ 1) (hs : TailSplit p₁ 13 W γ t₀ T f) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ∀ᵐ x : ℝ, ErrorSetting c p W β γ t₀ T t F A r fun v => f t (x, v) := by
  obtain ⟨f₁, f₂, hm₁, hm₂, hnn, hspl⟩ := hs
  obtain ⟨h1, h2, h3⟩ := hspl t ht
  filter_upwards [slice_adm h ht, ae_slice h1,
    phase_ae (t₀ := t) (f := f₁) (p := p) ((phaseNorm_mono hp₁ _).trans h2),
    phase_ae (t₀ := t) (f := f₂) (p := 13) h3] with x hx hx1 hx2 hx3
  exact ⟨hβ, hβ1, hβγ, hγ, h.ht₀, ht, h.ref, hx, fun v => f₁ t (x, v), fun v => f₂ t (x, v),
    ⟨slice_meas hm₁ t x, fun v => (hnn t _).1, hx2⟩, ⟨slice_meas hm₂ t x, fun v => (hnn t _).2, hx3⟩, hx1⟩

/-! ### The production is finite -/

lemma prod_finite (h : Ctx c p W t₀ T x₀ F A r f f₀ y) (hE : weightedEnt F y f t₀ < ⊤) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤ ENNReal.ofReal M) ∧ totalProd f t₀ T < ⊤ := by
  obtain ⟨C, hC, hcr⟩ := entropy_crude h.good h.hp h.hW
  obtain ⟨⟨M, hM⟩, hstep⟩ := hcr t₀ T x₀ F A r f f₀ y h.ht₀ h.hT h.ref h.sol h.norm h.coord hE
  refine ⟨⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩, ?_⟩
  have hC0 : 0 < C := by linarith
  have h1 : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ s + 1 → t ≤ T → totalProd f s t < ⊤ := by
    intro s t hs hst hts ht
    have h2 := hstep s t hs hst hts ht
    have h3 : weightedEnt F y f s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM s ⟨hs, hst.trans ht⟩)
    have h4 : ENNReal.ofReal C⁻¹ * totalProd f s t < ⊤ := by
      refine (le_add_self.trans h2).trans_lt ?_
      exact ENNReal.add_lt_top.mpr ⟨h3.lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, h3.lt_top⟩)⟩
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top (by simpa using inv_pos.mpr hC0)] at h4
    exact lt_irrefl _ h4
  have h5 : ∀ n : ℕ, ∀ t ∈ Icc t₀ T, t ≤ t₀ + n → totalProd f t₀ t < ⊤ := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      exact h1 t₀ t le_rfl ht.1 (by simp at htn; linarith) ht.2
    | succ n ih =>
      intro t ht htn
      push_cast at htn
      set s := max t₀ (t - 1) with hs
      have hsI : s ∈ Icc t₀ T := ⟨le_max_left _ _, max_le h.hT (by linarith [ht.2])⟩
      have hst : s ≤ t := max_le ht.1 (by linarith)
      have h6 := ih s hsI (max_le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by linarith))
      have h7 := h1 s t hsI.1 hst (by linarith [le_max_right t₀ (t - 1)]) ht.2
      have h8 : totalProd f t₀ t ≤ totalProd f t₀ s + totalProd f s t := by
        unfold totalProd
        rw [← Icc_union_Icc_eq_Icc hsI.1 hst]
        exact lintegral_union_le _ _ _
      exact h8.trans_lt (ENNReal.add_lt_top.mpr ⟨h6, h7⟩)
  obtain ⟨n, hn⟩ := exists_nat_ge (T - t₀)
  exact h5 n T ⟨h.hT, le_rfl⟩ (by linarith)

/-! ### The integral of `f φ` -/

lemma corrInt_bound (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) {t : ℝ} (ht : t ∈ Icc t₀ T) {C₂ α α' : ℝ} (hC₂ : 0 ≤ C₂) (hα : 0 < α)
    (hα1 : α < 1) (hα' : α' ≤ α * β)
    (hb : ∀ᵐ x : ℝ, |∫ v, f t (x, v) * corr F χ₁ χ₄ β t₀ t (y t x) v| ≤
      C₂ * A t (y t x) * (velEnt (fun v => f t (x, v)) (F.gas t (y t x)) ^ α + cutRadius β t₀ t ^ (-α))) :
    ENNReal.ofReal |corrInt F χ₁ χ₄ β t₀ y f χ t| ≤
      ENNReal.ofReal (C₂ * (kc c ^ 2 * (c.Cl (1 / (1 - α)) ^ (1 - α) + c.C) + kc c * (c.Cl 1 + c.C)) * t₀ ^ (-α')) *
        (1 + weightedEnt F y f t) := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hK := hcb.nonneg
  have ht₀0 : 0 < t₀ := by linarith [h.ht₀]
  have ht0 : 0 < t := by linarith [ht.1]
  have hcC := h.good.one_le_C
  have hkc := (kc_bounds h.good).1
  have hCl1 := h.good.Cl_nonneg 1
  have hCl2 : 0 ≤ c.Cl (1 / (1 - α)) ^ (1 - α) := Real.rpow_nonneg (h.good.Cl_nonneg _) _
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  have hpjq := pj_eq ht
  -- Fubini
  have hHm : Measurable fun z : ℝ × Vec3 => χ z.1 * (f t z * corr F χ₁ χ₄ β t₀ t (y t z.1) z.2) := by
    have h1 : Measurable fun z : ℝ × Vec3 => corr F χ₁ χ₄ β t₀ (pj t₀ T t) (y (pj t₀ T t) z.1) z.2 := by
      have hpr : Measurable fun z : ℝ × Vec3 => ((t, z.1), z.2) := by fun_prop
      exact (corr_joint h hcb.c₁ hcb.c₄ β).comp hpr
    rw [hpjq] at h1
    exact (hχ.smooth.continuous.measurable.comp measurable_fst).mul ((f_meas h.sol.meas t).mul h1)
  have hfub := phase_fub hHm (J := 2 * L) (K := K * (W * angInt (p - 2))) (by positivity) (by
    filter_upwards [slice_adm h ht] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ]
      calc _ ≤ ∫⁻ v, ENNReal.ofReal K * ENNReal.ofReal (ang v * f t (x, v)) := by
            refine lintegral_mono fun v => ?_
            rw [← ENNReal.ofReal_mul hK]
            apply ENNReal.ofReal_le_ofReal
            rw [abs_mul, abs_mul, abs_of_nonneg (hχ.nonneg x), abs_of_nonneg (hx.nonneg v)]
            have e1 := hcb.b t ht (y t x) v
            have e2 := hx.nonneg v
            have e3 := one_le_ang v
            have e4 : f t (x, v) * |corr F χ₁ χ₄ β t₀ t (y t x) v| ≤ f t (x, v) * K := mul_le_mul_of_nonneg_left e1 e2
            have e5 : 0 ≤ f t (x, v) * |corr F χ₁ χ₄ β t₀ t (y t x) v| := by positivity
            calc _ ≤ 1 * (f t (x, v) * K) := mul_le_mul (hχ.le_one x) e4 e5 zero_le_one
              _ ≤ ang v * (f t (x, v) * K) := mul_le_mul_of_nonneg_right e3 (by positivity)
              _ = _ := by ring
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK]
            exact mul_le_mul' le_rfl (ang_vel h.hp hW0 hx)
    · simp [hχ.eq_zero x hxJ])
  have hR : 0 ≤ cutRadius β t₀ t ^ (-α) :=
    Real.rpow_nonneg (mul_pos (Real.rpow_pos_of_pos ht₀0 _) (Real.exp_pos _)).le _
  have hR1 : cutRadius β t₀ t ^ (-α) ≤ t₀ ^ (-α') := by
    rw [cutRadius_rpow ht₀0]
    have e1 : Real.exp (-(α * β * (t - t₀))) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ α * β * (t - t₀) := mul_nonneg (by positivity) (by linarith [ht.1])
      linarith
    have e2 : t₀ ^ (-(α * β)) ≤ t₀ ^ (-α') := Real.rpow_le_rpow_of_exponent_le h.ht₀ (by linarith)
    have e3 : 0 ≤ t₀ ^ (-(α * β)) := Real.rpow_nonneg ht₀0.le _
    nlinarith [Real.exp_pos (-(α * β * (t - t₀)))]
  have ht2 : t ^ (-α) ≤ t₀ ^ (-α') := by
    calc t ^ (-α) ≤ t₀ ^ (-α) := Real.rpow_le_rpow_of_nonpos ht₀0 ht.1 (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.ht₀ (by nlinarith)
  have hP : 0 ≤ t₀ ^ (-α') := Real.rpow_nonneg ht₀0.le _
  unfold corrInt
  rw [hfub.2]
  refine (ofReal_abs_integral_le _).trans ?_
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal |∫ v, χ x * (f t (x, v) * corr F χ₁ χ₄ β t₀ t (y t x) v)| ≤
      ENNReal.ofReal C₂ * (ENNReal.ofReal (A t (y t x)) * ex F y f t x ^ α +
        ENNReal.ofReal (t₀ ^ (-α')) * ENNReal.ofReal (A t (y t x))) := by
    filter_upwards [hb, ex_eq h ht] with x hx hex
    have hA0 := h.ref.A_nonneg t ht (y t x)
    have he := Real.rpow_nonneg hex.1 α
    rw [integral_const_mul, hex.2, ENNReal.ofReal_rpow_of_nonneg hex.1 hα.le, ← ENNReal.ofReal_mul hA0,
      ← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₂]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
    calc _ ≤ 1 * (C₂ * A t (y t x) * (velEnt (fun v => f t (x, v)) (F.gas t (y t x)) ^ α + cutRadius β t₀ t ^ (-α))) :=
          mul_le_mul (hχ.le_one x) hx (abs_nonneg _) zero_le_one
      _ ≤ 1 * (C₂ * A t (y t x) * (velEnt (fun v => f t (x, v)) (F.gas t (y t x)) ^ α + t₀ ^ (-α'))) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono_ae hpt).trans ?_
  have hym : Measurable (y t) := (y_mono h ht).measurable
  have hmA : Measurable fun x => ENNReal.ofReal (A t (y t x)) :=
    ENNReal.measurable_ofReal.comp ((h.ref.A_meas.comp (measurable_const.prodMk measurable_id)).comp hym)
  have hm1 : Measurable fun x => ENNReal.ofReal (A t (y t x)) * ex F y f t x ^ α := hmA.mul ((ex_meas h ht).pow_const _)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have i1 := A_holder h ht hα hα1
  have i2 := A_int1 h ht
  set E := weightedEnt F y f t with hE
  set k₁ : ℝ := kc c ^ 2 * (c.Cl (1 / (1 - α)) ^ (1 - α) + c.C) with hk₁
  set k₂ : ℝ := kc c * (c.Cl 1 + c.C) with hk₂
  have hk₁0 : 0 ≤ k₁ := by positivity
  have hk₂0 : 0 ≤ k₂ := by positivity
  calc _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (k₁ * t₀ ^ (-α')) * (1 + E) +
        ENNReal.ofReal (t₀ ^ (-α')) * (ENNReal.ofReal k₂ * (1 + E))) := by
        refine mul_le_mul' le_rfl (add_le_add (i1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
          (mul_le_mul' le_rfl i2))
        exact mul_le_mul_of_nonneg_left ht2 hk₁0
    _ = ENNReal.ofReal C₂ * (ENNReal.ofReal (k₁ * t₀ ^ (-α')) + ENNReal.ofReal (t₀ ^ (-α') * k₂)) * (1 + E) := by
        rw [ENNReal.ofReal_mul (p := t₀ ^ (-α')) hP]; ring
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC₂]
        congr 2; ring

/-! ### The fluxes through the cut-off tend to zero -/

lemma flux_err (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {β K : ℝ} (hcb : CB F A t₀ T χ₁ χ₄ β K)
    {Cχ : ℝ} (hCχ : 1 ≤ Cχ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤ ENNReal.ofReal M) :
    ∃ a b : ℝ, ∀ n : ℕ, ∀ χ : ℝ → ℝ, IsCut Cχ ((n : ℝ) + 1) χ → ∀ q ∈ Icc t₀ T,
      (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f q z)) ≤
        ENNReal.ofReal (a * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) + b * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) ∧
      (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal |corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v)|) ≤
        ENNReal.ofReal (a * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) + b * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) := by
  obtain ⟨K₂, hK₂, hfl⟩ := flux_vel (lo_pos h.good) (one_le_hi h.good) h.hp h.hW
  have hhi := one_le_hi h.good
  have hK := hcb.nonneg
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  have hkc := (kc_bounds h.good).1
  have hcC := h.good.one_le_C
  have hCl1 := h.good.Cl_nonneg 1
  set a₂ : ℝ := Cχ * (K * (W * angInt (p - 2))) * (kc c * (c.Cl 1 + c.C) * (1 + M)) with ha₂
  have ha₂0 : 0 ≤ a₂ := by positivity
  refine ⟨Cχ * M + a₂, 4 * Cχ * hi c * K₂, fun n χ hχ q hqI => ?_⟩
  have hL : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hL0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hV : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hVp : 0 < (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : (0 : ℝ) < ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h4 : Cχ / ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) = Cχ * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
    have h5 : ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
      rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hL0, Real.rpow_one]
    rw [h5]; ring
  constructor
  · have h1 := flux_space h hqI hL hCχ (hχ.smooth.continuous_deriv le_rfl).measurable hχ.deriv_le
      hχ.deriv_zero (a := ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / 2 : ℝ))) ENNReal.ofReal_ne_top
      (b := K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) (by positivity) (by
        filter_upwards [slice_adm h hqI] with x hx
        exact (hfl _ (state_inBox h.ref h.good hqI _) _ hx).1 _ hV)
    refine h1.trans ?_
    calc _ ≤ ENNReal.ofReal (Cχ / ((n : ℝ) + 1)) * ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) * ENNReal.ofReal M +
          ENNReal.ofReal (4 * Cχ * hi c * (K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)))) :=
          add_le_add (mul_le_mul' le_rfl (hM q hqI)) le_rfl
      _ = ENNReal.ofReal (Cχ * M * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) +
            4 * Cχ * hi c * K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), h4]
          congr 1; ring
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
  · have h1 : (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal |corrFlux F χ₁ χ₄ β t₀ T y f χ ((q, x), v)|) ≤
        ENNReal.ofReal (Cχ / ((n : ℝ) + 1) * (K * (W * angInt (p - 2)))) *
          (ENNReal.ofReal (kc c * (c.Cl 1 + c.C)) * (1 + ENNReal.ofReal M)) := by
      calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Cχ / ((n : ℝ) + 1) * (K * (W * angInt (p - 2)))) * ENNReal.ofReal (A q (y q x)) :=
            lintegral_mono_ae (by filter_upwards [corrFlux_vel h hcb hχ hqI] with x hx using hx.1)
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl ((A_int1 h hqI).trans (mul_le_mul' le_rfl (add_le_add le_rfl (hM q hqI))))
    refine h1.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hM0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h6 : 1 / ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    calc _ = a₂ * (1 / ((n : ℝ) + 1)) := by rw [ha₂]; ring
      _ ≤ a₂ * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by gcongr
      _ ≤ _ := by
          have e1 : 0 ≤ Cχ * M * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by positivity
          have e2 : 0 ≤ 4 * Cχ * hi c * K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)) := by positivity
          nlinarith

/-! ### Algebra in extended numbers -/

lemma absorb {x u B : ℝ≥0∞} {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hu : u ≠ ⊤) (hux : u ≤ x)
    (h : x ≤ B + ENNReal.ofReal d * u) : x ≤ ENNReal.ofReal (1 + 2 * d) * B := by
  by_cases hB : B = ⊤
  · rw [hB, ENNReal.mul_top (by simp; linarith)]; exact le_top
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hB, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu⟩) h
  obtain ⟨X, hX0, rfl⟩ : ∃ X : ℝ, 0 ≤ X ∧ ENNReal.ofReal X = x := ⟨x.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx⟩
  obtain ⟨U, hU0, rfl⟩ : ∃ X : ℝ, 0 ≤ X ∧ ENNReal.ofReal X = u := ⟨u.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hu⟩
  obtain ⟨V, hV0, rfl⟩ : ∃ X : ℝ, 0 ≤ X ∧ ENNReal.ofReal X = B := ⟨B.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB⟩
  rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hV0 (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [ENNReal.ofReal_le_ofReal_iff hX0] at hux
  rw [← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : X * (1 - d) ≤ V := by nlinarith
  have h2 : X * 1 ≤ X * ((1 + 2 * d) * (1 - d)) := by
    apply mul_le_mul_of_nonneg_left _ hX0
    nlinarith
  nlinarith

end EntAux

end GasFollowsEuler

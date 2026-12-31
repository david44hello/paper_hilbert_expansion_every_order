-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrMoments

public import GasFollowsEuler.Steps.CorrBounds

public import GasFollowsEuler.Steps.ErrLinearAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma abs_dens_sub_le {g M : Vec3 → ℝ} (hg : Integrable g) (hM : Integrable M)
    (i : Integrable fun v => ang v * |g v - M v|) : |dens g - dens M| ≤ ∫ v, ang v * |g v - M v| := by
  unfold dens
  rw [← integral_sub hg hM, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le i (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)

private lemma abs_flux_sub_le {g M : Vec3 → ℝ} (hg : Integrable fun v : Vec3 => v 0 * g v)
    (hM : Integrable fun v : Vec3 => v 0 * M v) (i : Integrable fun v => ang v * |g v - M v|) :
    |massFlux g - massFlux M| ≤ ∫ v, ang v * |g v - M v| := by
  unfold massFlux
  rw [← integral_sub hg hM, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le i (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (ErrAux.abs_coord_le v 0) (abs_nonneg _)

private lemma dens_flux_le {g : Vec3 → ℝ} (hg : Integrable g) (hg0 : ∀ v, 0 ≤ g v) (i : Integrable fun v => ang v * g v) :
    0 ≤ dens g ∧ dens g ≤ (∫ v, ang v * g v) ∧ |massFlux g| ≤ ∫ v, ang v * g v := by
  refine ⟨integral_nonneg hg0, integral_mono hg i fun v => le_mul_of_one_le_left (hg0 v) (one_le_ang v), ?_⟩
  unfold massFlux
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le i (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hg0 v)]
  exact mul_le_mul_of_nonneg_right (ErrAux.abs_coord_le v 0) (hg0 v)

/-- The moments of order one of the difference, and the mass and the momentum. -/
private lemma first_moments {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) {W α : ℝ} (hW : 1 ≤ W) (hα : 0 < α)
    (hα1 : α ≤ ErrAux.alphaMax p) :
    ∃ C ≥ (1 : ℝ), ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
      Integrable (fun v => ang v * |g v - F.gas t y v|) ∧ (∫ v, ang v * |g v - F.gas t y v|) ≤ C * velEnt g (F.gas t y) ^ α ∧
      0 ≤ dens g ∧ dens g ≤ C ∧ |massFlux g| ≤ C ∧ |dens g - (F.τ t y)⁻¹| ≤ C * velEnt g (F.gas t y) ^ α ∧
      |massFlux g - (F.τ t y)⁻¹ * F.u t y| ≤ C * velEnt g (F.gas t y) ^ α ∧
      |dens g - (F.τ t y)⁻¹| ≤ (∫ v, ang v * |g v - F.gas t y v|) ∧
      |massFlux g - (F.τ t y)⁻¹ * F.u t y| ≤ ∫ v, ang v * |g v - F.gas t y v| := by
  obtain ⟨hm2, hm3, hmp⟩ := ErrAux.growthExp_bounds hp
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨Ch, hCh, Hh⟩ := ErrAux.high_moment hp hp13 hK hW hα hα1
  obtain ⟨C7, hC7, H7⟩ := ErrAux.adm_moment_unif (p := p) (k := 1) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  obtain ⟨C9, hC9, H9⟩ := ErrAux.gas_moment 1 hK
  refine ⟨Ch + C7, by linarith, fun β γ t₀ T t y F A r g h => ?_⟩
  have hM := h.gasBd hKb y
  have hθ := h.ref.box_θ t h.t_mem y
  have hθ0 : 0 < F.θ t y := by linarith [hc.m_pos]
  have hdM : dens (F.gas t y) = (F.τ t y)⁻¹ := ErrAux.dens_gas hθ0
  have hfM : massFlux (F.gas t y) = (F.τ t y)⁻¹ * F.u t y := ErrAux.massFlux_gas hK hθ0 hM
  obtain ⟨ih, bh⟩ := Hh g _ h.adm hM
  obtain ⟨i7, b7⟩ := H7 g h.adm
  obtain ⟨i9, b9⟩ := H9 _ hM
  simp only [Real.rpow_one] at i7 b7 i9 b9
  set M := F.gas t y with hMdef
  have hE0 : 0 ≤ velEnt g M ^ α :=
    Real.rpow_nonneg (integral_nonneg fun v => ErrAux.relDensity_nonneg (h.adm.nonneg v) (hM.pos v)) _
  have iD1 : Integrable fun v => ang v * |g v - M v| := ErrAux.integrable_abs_sub (fun v => (ang_pos v).le) i7 i9
  have bD1 : (∫ v, ang v * |g v - M v|) ≤ Ch * velEnt g M ^ α := by
    refine (integral_mono iD1 ih fun v => ?_).trans bh
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc ang v = ang v ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := ErrAux.ang_rpow_mono v (by linarith)
  have bD1' : (∫ v, ang v * |g v - M v|) ≤ (Ch + C7) * velEnt g M ^ α :=
    bD1.trans (mul_le_mul_of_nonneg_right (by linarith) hE0)
  have ig' : Integrable fun v => ang v * |g v| := by simpa only [abs_of_nonneg (h.adm.nonneg _)] using i7
  have iM' : Integrable fun v => ang v * |M v| := by simpa only [abs_of_nonneg (hM.pos _).le] using i9
  have dD := abs_dens_sub_le (ErrAux.integrable_of_ang h.adm.meas ig') (ErrAux.integrable_of_ang hM.meas iM') iD1
  have dF := abs_flux_sub_le (ErrAux.integrable_coord h.adm.meas ig') (ErrAux.integrable_coord hM.meas iM') iD1
  obtain ⟨d0, d1, d2⟩ := dens_flux_le (ErrAux.integrable_of_ang h.adm.meas ig') h.adm.nonneg i7
  rw [hdM] at dD
  rw [hfM] at dF
  exact ⟨iD1, bD1', d0, by linarith, by linarith, dD.trans bD1', dF.trans bD1', dD, dF⟩

/-- The difference of the quadratic forms. -/
private lemma quad_error {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) {W α C2 : ℝ} (hW : 1 ≤ W) (hα : 0 < α)
    (hα1 : α ≤ ErrAux.alphaMax p) (hC2 : 1 ≤ C2) :
    ∃ C ≥ (0 : ℝ), ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g φ : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
      Measurable φ → (∀ v, |φ v| ≤ C2 * A t y * min (ang v) (cutRadius β t₀ t) ^ growthExp p) →
        |quadForm (F.θ t y) φ g - quadForm (F.θ t y) φ (F.gas t y)| ≤
          C * A t y ^ 2 * (t₀ ^ (8 * β) * velEnt g (F.gas t y) ^ α) := by
  obtain ⟨hm2, hm3, hmp⟩ := ErrAux.growthExp_bounds hp
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨Cc, hCc, Hc⟩ := cut_error hc hp hp13 hW hα hα1
  obtain ⟨C1, hC1, H1⟩ := first_moments hc hp hp13 hW hα hα1
  obtain ⟨C6, hC6, H6⟩ := ErrAux.cut_moment hp hW
  obtain ⟨C7, hC7, H7⟩ := ErrAux.adm_moment_unif (p := p) (k := 1) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  obtain ⟨C8, hC8, H8⟩ := ErrAux.cut_moment_gas hK
  obtain ⟨C9, hC9, H9⟩ := ErrAux.gas_moment 1 hK
  have hm := hc.m_pos
  refine ⟨(4 * c.m)⁻¹ * (2 * (33282 * C2 ^ 2) * ((Cc * C7 + C1 * C6) + (C8 * C1 + C9 * Cc))), by positivity,
    fun β γ t₀ T t y F A r g φ h hφm hφ => ?_⟩
  have hM := h.gasBd hKb y
  have hR := h.one_le_cut
  have hA := h.ref.A_nonneg t h.t_mem y
  have hθ := h.ref.box_θ t h.t_mem y
  have hθ0 : 0 < F.θ t y := by linarith
  have hT : 1 ≤ t₀ ^ (8 * β) := Real.one_le_rpow h.t₀_ge (by linarith [h.β_pos])
  obtain ⟨-, bc⟩ := Hc β γ t₀ T t y F A r g h
  obtain ⟨-, bD1, -⟩ := H1 β γ t₀ T t y F A r g h
  obtain ⟨i6, b6⟩ := H6 β γ t₀ t g h.β_pos h.β_γ h.t₀_ge h.t_mem.1 h.adm.meas h.adm.nonneg h.split (2 * growthExp p)
    ⟨by linarith, by linarith⟩
  obtain ⟨i7, b7⟩ := H7 g h.adm
  obtain ⟨i8, b8⟩ := H8 _ _ hR hM (2 * growthExp p) ⟨by linarith, by linarith⟩
  obtain ⟨i9, b9⟩ := H9 _ hM
  simp only [Real.rpow_one] at i7 b7 i9 b9
  have hE0 : 0 ≤ velEnt g (F.gas t y) ^ α :=
    Real.rpow_nonneg (integral_nonneg fun v => ErrAux.relDensity_nonneg (h.adm.nonneg v) (hM.pos v)) _
  have hmin0 : ∀ v : Vec3, 0 ≤ min (ang v) (cutRadius β t₀ t) := fun v => by linarith [ErrAux.one_le_min_ang hR v]
  have b := ErrAux.quad_diff (g := g) (M := F.gas t y) (μ := fun v => min (ang v) (cutRadius β t₀ t) ^ (2 * growthExp p))
    (Ψ := fun q => collDiff φ q.1.1 q.1.2 q.2.1 ^ 2) (S := 33282 * C2 ^ 2 * A t y ^ 2) (by positivity) h.adm.meas hM.meas
    ((ErrAux.measurable_collDiff hφm).pow_const 2) (fun v => Real.rpow_nonneg (hmin0 v) _)
    (fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      refine (ErrAux.collDiff_sq_le (by positivity) hR (by linarith) (by linarith) hφ q.1.1 q.1.2 q.2).trans (le_of_eq ?_)
      ring)
    h.adm.nonneg (fun v => (hM.pos v).le) i7 i6 i9 i8
  have hwn : ∀ v, 0 ≤ ang v * min (ang v) (cutRadius β t₀ t) ^ (2 * growthExp p) := fun v =>
    mul_nonneg (ang_pos v).le (Real.rpow_nonneg (hmin0 v) _)
  have n6 : 0 ≤ ∫ v, ang v * min (ang v) (cutRadius β t₀ t) ^ (2 * growthExp p) * g v := integral_nonneg fun v =>
    mul_nonneg (hwn v) (h.adm.nonneg v)
  have n7 : 0 ≤ ∫ v, ang v * g v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (h.adm.nonneg v)
  have n8 : 0 ≤ ∫ v, ang v * min (ang v) (cutRadius β t₀ t) ^ (2 * growthExp p) * F.gas t y v := integral_nonneg fun v =>
    mul_nonneg (hwn v) (hM.pos v).le
  have n9 : 0 ≤ ∫ v, ang v * F.gas t y v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (hM.pos v).le
  have n1 : 0 ≤ ∫ v, ang v * |g v - F.gas t y v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have nc : 0 ≤ ∫ v, ang v * min (ang v) (cutRadius β t₀ t) ^ (2 * growthExp p) * |g v - F.gas t y v| := integral_nonneg fun v =>
    mul_nonneg (hwn v) (abs_nonneg _)
  have hθi : (4 * F.θ t y)⁻¹ ≤ (4 * c.m)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hθn : 0 ≤ (4 * F.θ t y)⁻¹ := by positivity
  have hmn : 0 ≤ (4 * c.m)⁻¹ := by positivity
  generalize velEnt g (F.gas t y) ^ α = E at *
  generalize t₀ ^ (8 * β) = T8 at *
  have hCE : C1 * E ≤ C1 * E * T8 := le_mul_of_one_le_right (mul_nonneg (by linarith) hE0) hT
  have b' := b.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul bc b7 n7 (nc.trans bc)) (mul_le_mul bD1 b6 n6 (n1.trans bD1)))
    (add_le_add (mul_le_mul b8 (bD1.trans hCE) n1 (n8.trans b8)) (mul_le_mul b9 bc nc (n9.trans b9))))
    (by positivity : 0 ≤ 2 * (33282 * C2 ^ 2 * A t y ^ 2)))
  unfold quadForm
  rw [← mul_sub, abs_mul, abs_of_nonneg hθn]
  refine (mul_le_mul hθi b' (abs_nonneg _) hmn).trans (le_of_eq ?_)
  ring

/-- The difference of the transport terms. -/
private lemma transport_error {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) {W α C2 κ : ℝ} (hW : 1 ≤ W)
    (hα : 0 < α) (hα1 : α ≤ ErrAux.alphaMax p) (hC2 : 1 ≤ C2) (hκ : 0 < κ) :
    ∃ C ≥ (0 : ℝ), ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g φ₁ φ₂ : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
      0 ≤ r t y → Measurable φ₁ → Measurable φ₂ →
      (∀ v, |φ₁ v| + |φ₂ v| ≤ C2 * r t y * min (ang v) (cutRadius β t₀ t) ^ growthExp p +
        (if κ * cutRadius β t₀ t ≤ ang v then C2 * A t y * min (ang v) (cutRadius β t₀ t) ^ growthExp p else 0)) →
        |-(∫ v, g v * (φ₁ v + (v 0 * dens g - massFlux g) * φ₂ v)) +
          ∫ v, F.gas t y v * (φ₁ v + ((F.τ t y)⁻¹ * (v 0 - F.u t y)) * φ₂ v)| ≤
          C * (r t y + cutRadius β t₀ t ^ (-α) * A t y) * velEnt g (F.gas t y) ^ α := by
  obtain ⟨hm2, hm3, hmp⟩ := ErrAux.growthExp_bounds hp
  have hα1' : α ≤ (p - 6) / 98 := hα1
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨C1, hC1, H1⟩ := first_moments hc hp hp13 hW hα hα1
  obtain ⟨Ch, hCh, Hh⟩ := ErrAux.high_moment hp hp13 hK hW hα hα1
  obtain ⟨C5, hC5, H5⟩ := ErrAux.gas_moment (growthExp p + 1) hK
  obtain ⟨C5', hC5', H5'⟩ := ErrAux.gas_moment (growthExp p + 1 + α) hK
  obtain ⟨_, _, H10⟩ := ErrAux.adm_moment_unif (p := p) (k := growthExp p + 1 + α) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  obtain ⟨_, _, H11⟩ := ErrAux.adm_moment_unif (p := p) (k := growthExp p + 1) (by linarith) (by linarith : (0 : ℝ) ≤ W)
  have hB := hc.one_le_B
  have hP0 : 0 ≤ κ ^ (-α) := by positivity
  refine ⟨((1 + 2 * C1) * C2 * Ch + 2 * C1 * C2 * C5) + κ ^ (-α) * ((1 + 2 * C1) * C2 * Ch + 2 * C1 * C2 * C5'), by positivity,
    fun β γ t₀ T t y F A r g φ₁ φ₂ h hr0 hφ₁m hφ₂m hΨb => ?_⟩
  have hM := h.gasBd hKb y
  have hR := h.one_le_cut
  have hA := h.ref.A_nonneg t h.t_mem y
  have hτ := h.ref.box_τ t h.t_mem y
  have hu := h.ref.box_u t h.t_mem y
  have hτ0 : 0 < (F.τ t y)⁻¹ := inv_pos.mpr (by linarith [hc.m_pos])
  obtain ⟨-, bδ, d0, d1, d2, -, -, dD, dF⟩ := H1 β γ t₀ T t y F A r g h
  obtain ⟨ih, bh⟩ := Hh g _ h.adm hM
  obtain ⟨i5, b5⟩ := H5 _ hM
  obtain ⟨i5', b5'⟩ := H5' _ hM
  obtain ⟨i10, -⟩ := H10 g h.adm
  obtain ⟨i11, -⟩ := H11 g h.adm
  have hE0 : 0 ≤ velEnt g (F.gas t y) ^ α :=
    Real.rpow_nonneg (integral_nonneg fun v => ErrAux.relDensity_nonneg (h.adm.nonneg v) (hM.pos v)) _
  have hDa : Measurable fun v => |g v - F.gas t y v| := continuous_abs.measurable.comp (h.adm.meas.sub hM.meas)
  have iD2 : Integrable fun v => ang v ^ (growthExp p + 1) * |g v - F.gas t y v| :=
    ErrAux.integrable_abs_sub (fun v => (ErrAux.ang_rpow_pos v _).le) i11 i5
  have bD2 : (∫ v, ang v ^ (growthExp p + 1) * |g v - F.gas t y v|) ≤ Ch * velEnt g (F.gas t y) ^ α := by
    refine (integral_mono iD2 ih fun v => ?_).trans bh
    exact mul_le_mul_of_nonneg_right (ErrAux.ang_rpow_mono v (by linarith)) (abs_nonneg _)
  have hΨm : Measurable fun v => |φ₁ v| + |φ₂ v| :=
    (continuous_abs.measurable.comp hφ₁m).add (continuous_abs.measurable.comp hφ₂m)
  have hΨ0 : ∀ v, 0 ≤ |φ₁ v| + |φ₂ v| := fun v => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hm0 : 0 ≤ growthExp p := by linarith
  have hC20 : 0 ≤ C2 := by linarith
  obtain ⟨jg, -⟩ := ErrAux.integral_deriv_weight hκ hR hα.le hm0 hC20 hr0 hA h.adm.nonneg h.adm.meas hΨm hΨ0 hΨb i11 i10
  obtain ⟨jM, cM⟩ := ErrAux.integral_deriv_weight hκ hR hα.le hm0 hC20 hr0 hA (fun v => (hM.pos v).le) hM.meas
    hΨm hΨ0 hΨb i5 i5'
  obtain ⟨jD, cD⟩ := ErrAux.integral_deriv_weight (G := fun v => |g v - F.gas t y v|) hκ hR hα.le hm0 hC20 hr0 hA
    (fun v => abs_nonneg _) hDa hΨm hΨ0 hΨb iD2 ih
  have nδ : 0 ≤ ∫ v, ang v * |g v - F.gas t y v| := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  have nM : 0 ≤ ∫ v, ang v * F.gas t y v * (|φ₁ v| + |φ₂ v|) := integral_nonneg fun v =>
    mul_nonneg (mul_nonneg (ang_pos v).le (hM.pos v).le) (hΨ0 v)
  have b := ErrAux.transport_diff (g := g) (M := F.gas t y) (φ₁ := φ₁) (φ₂ := φ₂) (V := fun v => v 0 * dens g - massFlux g)
    (V' := fun v => (F.τ t y)⁻¹ * (v 0 - F.u t y)) (Ψ := fun v => |φ₁ v| + |φ₂ v|) (L := 2 * C1) (L' := (F.τ t y)⁻¹ * (1 + c.B))
    (δ := 2 * ∫ v, ang v * |g v - F.gas t y v|)
    h.adm.meas hM.meas h.adm.nonneg (fun v => (hM.pos v).le) hφ₁m hφ₂m (by fun_prop) (by fun_prop)
    (fun v => by
      have a1 := ErrAux.abs_coord_le v 0
      have a2 := one_le_ang v
      have a3 : |v 0| * |dens g| ≤ ang v * C1 := by
        rw [abs_of_nonneg d0]; exact mul_le_mul a1 d1 d0 (ang_pos v).le
      have a4 : C1 * 1 ≤ C1 * ang v := mul_le_mul_of_nonneg_left a2 (by linarith)
      have a5 := abs_sub (v 0 * dens g) (massFlux g)
      rw [abs_mul] at a5
      linarith)
    (fun v => by
      have a1 := ErrAux.abs_coord_le v 0
      have a2 := one_le_ang v
      have a4 : c.B * 1 ≤ c.B * ang v := mul_le_mul_of_nonneg_left a2 (by linarith)
      have a5 := abs_sub (v 0) (F.u t y)
      rw [abs_mul, abs_of_pos hτ0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hτ0.le
      linarith)
    (fun v => by
      have a1 := ErrAux.abs_coord_le v 0
      have a2 := one_le_ang v
      have a3 : v 0 * dens g - massFlux g - (F.τ t y)⁻¹ * (v 0 - F.u t y) =
        v 0 * (dens g - (F.τ t y)⁻¹) - (massFlux g - (F.τ t y)⁻¹ * F.u t y) := by ring
      have a5 := abs_sub (v 0 * (dens g - (F.τ t y)⁻¹)) (massFlux g - (F.τ t y)⁻¹ * F.u t y)
      have a6 := mul_le_mul a1 dD (abs_nonneg _) (ang_pos v).le
      have a7 := le_mul_of_one_le_right nδ a2
      rw [abs_mul] at a5
      simp only [a3]
      linarith)
    (fun v => le_rfl) jg jM jD
  have hRa : 0 ≤ cutRadius β t₀ t ^ (-α) := Real.rpow_nonneg (by linarith) _
  refine b.trans ?_
  clear b jg jM jD hΨb dD dF ih i5 i5' i10 i11 iD2 hDa hΨm hΨ0 hφ₁m hφ₂m
  generalize velEnt g (F.gas t y) ^ α = E at *
  generalize cutRadius β t₀ t ^ (-α) = X at *
  generalize κ ^ (-α) = P at *
  have hC1' : 0 ≤ C1 := by linarith
  have hC5n : 0 ≤ C5' := by linarith
  have q1 : C2 * r t y * (∫ v, ang v ^ (growthExp p + 1) * |g v - F.gas t y v|) + C2 * A t y * (P * X *
      ∫ v, ang v ^ (growthExp p + 1 + α) * |g v - F.gas t y v|) ≤ C2 * r t y * (Ch * E) + C2 * A t y * (P * X * (Ch * E)) := by
    gcongr
  have q2 : C2 * r t y * (∫ v, ang v ^ (growthExp p + 1) * F.gas t y v) + C2 * A t y * (P * X *
      ∫ v, ang v ^ (growthExp p + 1 + α) * F.gas t y v) ≤ C2 * r t y * C5 + C2 * A t y * (P * X * C5') := by
    gcongr
  have q3 := add_le_add (mul_le_mul_of_nonneg_left (cD.trans q1) (by positivity : 0 ≤ 1 + 2 * C1))
    (mul_le_mul (mul_le_mul_of_nonneg_left bδ (by norm_num : (0 : ℝ) ≤ 2)) (cM.trans q2) nM (by positivity))
  refine q3.trans ?_
  have s1 : 0 ≤ ((1 + 2 * C1) * C2 * Ch + 2 * C1 * C2 * C5) * (X * A t y * E) := by positivity
  have s2 : 0 ≤ P * ((1 + 2 * C1) * C2 * Ch + 2 * C1 * C2 * C5') * (r t y * E) := by positivity
  linear_combination s1 + s2

/-- The linear errors. -/
theorem linear_errors {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) :
    ∃ α₀ ∈ Ioc (0 : ℝ) (1 / 2), ∀ {c : RefConst}, c.Good → ∀ α ∈ Ioc (0 : ℝ) α₀, ∀ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution (growthExp p) zeta₁ χ₁ →
      IsLinSolution (growthExp p) zeta₄ χ₄ → ∀ W ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        |err₁ F χ₁ χ₄ β t₀ t y g| + |err₃ F t y g| ≤
          C * (t₀ ^ (8 * β) * r t y + cutRadius β t₀ t ^ (-α) * A t y) * velEnt g (F.gas t y) ^ α := by
  obtain ⟨hm2, hm3, hmp⟩ := ErrAux.growthExp_bounds hp
  refine ⟨ErrAux.alphaMax p, ⟨by unfold ErrAux.alphaMax; linarith, by unfold ErrAux.alphaMax; linarith⟩,
    fun {c} hc α hα χ₁ χ₄ h₁ h₄ W hW => ?_⟩
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨C2, hC2, κ, hκ, H2⟩ := corr_bounds hc hm2 hm3 h₁ h₄
  obtain ⟨C1, hC1, H1⟩ := first_moments hc hp hp13 hW hα.1 hα.2
  obtain ⟨Kq, hKq, Hq⟩ := quad_error hc hp hp13 hW hα.1 hα.2 hC2
  obtain ⟨Kt, hKt, Ht⟩ := transport_error hc hp hp13 hW hα.1 hα.2 hC2 hκ
  have hB := hc.one_le_B
  refine ⟨1 + Kq + Kt + C1 * (1 + c.B), by nlinarith, fun β γ t₀ T t y F A r g h => ?_⟩
  have hM := h.gasBd hKb y
  have hR := h.one_le_cut
  have H2' := H2 β t₀ T F A r h.β_pos h.β_le h.t₀_ge h.ref t h.t_mem y
  have hφc := fun s y' => (ErrAux.continuous_corr h₁ h₄ F β t₀ s y').measurable
  have hA := h.ref.A_nonneg t h.t_mem y
  have hrl := h.ref.r_lower t h.t_mem y
  have hu := h.ref.box_u t h.t_mem y
  have hT : 1 ≤ t₀ ^ (8 * β) := Real.one_le_rpow h.t₀_ge (by linarith [h.β_pos])
  have hr2 : A t y ^ 2 ≤ r t y ∧ |F.r₀ t y| ≤ r t y := by
    have n1 : 0 ≤ Ref.second F.τ t y := by unfold Ref.second; positivity
    have n2 : 0 ≤ Ref.second F.u t y := by unfold Ref.second; positivity
    have n3 : 0 ≤ Ref.second F.θ t y := by unfold Ref.second; positivity
    have := abs_nonneg (F.r₀ t y)
    have := sq_nonneg (A t y)
    constructor <;> linarith
  have hr0 : 0 ≤ r t y := (sq_nonneg _).trans hr2.1
  have hE0 : 0 ≤ velEnt g (F.gas t y) ^ α :=
    Real.rpow_nonneg (integral_nonneg fun v => ErrAux.relDensity_nonneg (h.adm.nonneg v) (hM.pos v)) _
  have hX0 : 0 ≤ cutRadius β t₀ t ^ (-α) := Real.rpow_nonneg (by linarith) _
  have hφ₁m : Measurable fun v => deriv (fun s => corr F χ₁ χ₄ β t₀ s y v) t :=
    ErrAux.measurable_deriv_param (f := fun s v => corr F χ₁ χ₄ β t₀ s y v) (fun s => hφc s y)
      (fun v => ((H2' v).1.differentiableAt (by norm_num)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const y)))
  have hφ₂m : Measurable fun v => deriv (fun y' => corr F χ₁ χ₄ β t₀ t y' v) y :=
    ErrAux.measurable_deriv_param (f := fun y' v => corr F χ₁ χ₄ β t₀ t y' v) (fun y' => hφc t y')
      (fun v => ((H2' v).1.differentiableAt (by norm_num)).comp y
        ((differentiableAt_const t).prodMk differentiableAt_id))
  have bq := Hq β γ t₀ T t y F A r g _ h (hφc t y) (fun v => (H2' v).2.1)
  have bt := Ht β γ t₀ T t y F A r g _ _ h hr0 hφ₁m hφ₂m (fun v => (H2' v).2.2)
  obtain ⟨-, -, -, -, -, e1, e2, -, -⟩ := H1 β γ t₀ T t y F A r g h
  have b1 : |err₁ F χ₁ χ₄ β t₀ t y g| ≤ Kq * A t y ^ 2 * (t₀ ^ (8 * β) * velEnt g (F.gas t y) ^ α) +
      Kt * (r t y + cutRadius β t₀ t ^ (-α) * A t y) * velEnt g (F.gas t y) ^ α := by
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add bq bt))
    unfold err₁ corrDeriv
    congr 1; ring
  have b3 : |err₃ F t y g| ≤ (C1 * (1 + c.B)) * (r t y * velEnt g (F.gas t y) ^ α) := by
    unfold err₃
    have a3 : massFlux g - dens g * F.u t y =
      (massFlux g - (F.τ t y)⁻¹ * F.u t y) - (dens g - (F.τ t y)⁻¹) * F.u t y := by ring
    have a4 := abs_sub (massFlux g - (F.τ t y)⁻¹ * F.u t y) ((dens g - (F.τ t y)⁻¹) * F.u t y)
    rw [abs_mul] at a4
    have a5 := mul_le_mul e1 hu (abs_nonneg _) ((abs_nonneg _).trans e1)
    rw [abs_neg, abs_mul, a3]
    refine (mul_le_mul (a4.trans (add_le_add e2 a5)) hr2.2 (abs_nonneg _) ?_).trans (le_of_eq ?_)
    · have := (abs_nonneg _).trans e1; positivity
    · ring
  refine (add_le_add b1 b3).trans ?_
  have hA2 := hr2.1
  clear b1 b3 bq bt H2' hφc H1 Hq Ht e1 e2 hφ₁m hφ₂m H2 hr2 hrl
  generalize velEnt g (F.gas t y) ^ α = E at *
  generalize cutRadius β t₀ t ^ (-α) = X at *
  generalize t₀ ^ (8 * β) = T8 at *
  have hT0 : 0 ≤ T8 := by linarith
  have hC3 : 0 ≤ C1 * (1 + c.B) := by positivity
  generalize C1 * (1 + c.B) = K3 at *
  have hrE : r t y * E ≤ T8 * (r t y * E) := le_mul_of_one_le_left (by positivity) hT
  have s1 : Kq * A t y ^ 2 * (T8 * E) ≤ Kq * r t y * (T8 * E) := by gcongr
  have s2 : Kt * (r t y * E) ≤ Kt * (T8 * (r t y * E)) := by gcongr
  have s3 : K3 * (r t y * E) ≤ K3 * (T8 * (r t y * E)) := by gcongr
  have s4 : 0 ≤ T8 * (r t y * E) := by positivity
  have s5 : 0 ≤ (1 + Kq + K3) * (X * A t y * E) := by positivity
  linear_combination s1 + s2 + s3 + s4 + s5

end GasFollowsEuler

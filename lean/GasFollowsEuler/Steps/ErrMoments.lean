-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.ErrMomentsAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The hypotheses on the function of the velocity in the estimates of the errors. -/
structure ErrorSetting (c : RefConst) (p W β γ t₀ T t : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ) : Prop where
  β_pos : 0 < β
  β_le : β ≤ 1 / 20
  β_γ : 8 * β ≤ γ
  γ_le : γ ≤ 1
  t₀_ge : 1 ≤ t₀
  t_mem : t ∈ Icc t₀ T
  ref : IsRef c t₀ T F A r
  adm : VelAdm p W g
  split : SplitAdm p W (W * Real.exp (-γ * (t - t₀))) g

/-- The two-sided bounds of the reference in the setting. -/
lemma ErrorSetting.gasBd {c : RefConst} {p W β γ t₀ T t K : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {g : Vec3 → ℝ}
    (h : ErrorSetting c p W β γ t₀ T t F A r g)
    (hK : ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), IsRef c t₀ T F A r → ∀ t ∈ Icc t₀ T, ∀ y, ErrAux.GasBd K (F.gas t y))
    (y : ℝ) : ErrAux.GasBd K (F.gas t y) := hK _ _ _ _ _ h.ref t h.t_mem y

lemma ErrorSetting.one_le_cut {c : RefConst} {p W β γ t₀ T t : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {g : Vec3 → ℝ}
    (h : ErrorSetting c p W β γ t₀ T t F A r g) : 1 ≤ cutRadius β t₀ t :=
  ErrAux.cutRadius_ge_one h.β_pos.le h.t₀_ge h.t_mem.1

/-- One of the bounds for the moments, with the weight that is cut off at `R`. -/
lemma cut_error {c : RefConst} (hc : c.Good) {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) {W α : ℝ} (hW : 1 ≤ W) (hα : 0 < α)
    (hα1 : α ≤ ErrAux.alphaMax p) :
    ∃ C ≥ (1 : ℝ), ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
      Integrable (fun v => ang v * min (ang v) (cutRadius β t₀ t) ^ (2 * growthExp p) * |g v - F.gas t y v|) ∧
      (∫ v, ang v * min (ang v) (cutRadius β t₀ t) ^ (2 * growthExp p) * |g v - F.gas t y v|) ≤
        C * t₀ ^ (8 * β) * velEnt g (F.gas t y) ^ α := by
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨hm2, hm3, hmp⟩ := ErrAux.growthExp_bounds hp
  unfold ErrAux.alphaMax at hα1
  set m := growthExp p with hm
  obtain ⟨C1, hC1, h1⟩ := ErrAux.second_moment hp hK hW
  obtain ⟨C2, hC2, h2⟩ := ErrAux.cut_moment hp hW
  obtain ⟨C3, hC3, h3⟩ := ErrAux.cut_moment_gas hK
  set ϑ : ℝ := 2 * α with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ1 : ϑ ≤ 1 / 7 := by rw [hϑ]; linarith
  have h1ϑ : 0 < 1 - ϑ := by linarith
  set k : ℝ := 2 * m / (1 - ϑ) with hk
  have hk8 : k ∈ Icc (0 : ℝ) 8 := by
    refine ⟨by positivity, ?_⟩
    rw [hk, div_le_iff₀ h1ϑ]; nlinarith
  refine ⟨C1 ^ ϑ * (C2 + C3), ?_, fun β γ t₀ T t y F A r g h => ?_⟩
  · have : 1 ≤ C1 ^ ϑ := Real.one_le_rpow hC1 hϑ0.le
    nlinarith
  have hM := h.gasBd hKb y
  have hR := h.one_le_cut
  set Rc := cutRadius β t₀ t with hRc
  set M := F.gas t y with hMdef
  obtain ⟨i1, b1⟩ := h1 g M h.adm hM
  obtain ⟨i2, b2⟩ := h2 β γ t₀ t g h.β_pos h.β_γ h.t₀_ge h.t_mem.1 h.adm.meas h.adm.nonneg h.split k hk8
  obtain ⟨i3, b3⟩ := h3 Rc M hR hM k hk8
  rw [← hRc] at i2 b2
  have he : 0 ≤ velEnt g M := integral_nonneg fun v => ErrAux.relDensity_nonneg (h.adm.nonneg v) (hM.pos v)
  have hT : 1 ≤ t₀ ^ (8 * β) := Real.one_le_rpow h.t₀_ge (by linarith [h.β_pos])
  have hwn : ∀ v, 0 ≤ ang v * min (ang v) Rc ^ k := fun v =>
    mul_nonneg (ang_pos v).le (Real.rpow_nonneg (by linarith [ErrAux.one_le_min_ang hR v]) _)
  have hle : ∀ v, ang v * min (ang v) Rc ^ k * |g v - M v| ≤ ang v * min (ang v) Rc ^ k * g v + ang v * min (ang v) Rc ^ k * M v :=
    fun v => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hwn v)
      rw [abs_le]; constructor <;> linarith [h.adm.nonneg v, (hM.pos v).le]
  have hDm : Measurable fun v => g v - M v := h.adm.meas.sub hM.meas
  have iw : Integrable (fun v => ang v * min (ang v) Rc ^ k * |g v - M v|) := by
    refine (i2.add i3).mono' ((ErrAux.measurable_ang.mul (ErrAux.measurable_min_ang Rc k)).mul
      (continuous_abs.measurable.comp hDm)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hwn v) (abs_nonneg _))]
    exact hle v
  have bw : (∫ v, ang v * min (ang v) Rc ^ k * |g v - M v|) ≤ (C2 + C3) * t₀ ^ (8 * β) := by
    refine (integral_mono iw (i2.add i3) hle).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i2 i3]
    nlinarith
  obtain ⟨i4, b4⟩ := ErrAux.interp_weight (D := fun v => g v - M v) (f := fun v => ang v * min (ang v) Rc ^ (2 * m))
    (w := fun v => ang v * min (ang v) Rc ^ k) hDm (ErrAux.measurable_ang.mul (ErrAux.measurable_min_ang Rc _))
    (fun v => mul_nonneg (ang_pos v).le (Real.rpow_nonneg (by linarith [ErrAux.one_le_min_ang hR v]) _)) hwn hϑ0 (by linarith)
    (fun v => by
      have hmin : 0 ≤ min (ang v) Rc := by linarith [ErrAux.one_le_min_ang hR v]
      rw [Real.mul_rpow (ang_pos v).le (Real.rpow_nonneg hmin _), ← Real.rpow_mul hmin, ← Real.rpow_mul (ang_pos v).le,
        show k * (1 - ϑ) = 2 * m by rw [hk]; field_simp, ← mul_assoc, ← Real.rpow_add (ang_pos v)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hmin _)
      calc ang v = ang v ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := ErrAux.ang_rpow_mono v (by linarith)) i1 iw
  refine ⟨i4, b4.trans ?_⟩
  have n1 : 0 ≤ ∫ v, ang v ^ (2 : ℝ) * |g v - M v| := integral_nonneg fun v => mul_nonneg (ErrAux.ang_rpow_pos v _).le (abs_nonneg _)
  have n2 : 0 ≤ ∫ v, ang v * min (ang v) Rc ^ k * |g v - M v| := integral_nonneg fun v => mul_nonneg (hwn v) (abs_nonneg _)
  have hX : 1 ≤ (C2 + C3) * t₀ ^ (8 * β) := by nlinarith
  calc _ ≤ (C1 * velEnt g M ^ (1 / 2 : ℝ)) ^ ϑ * ((C2 + C3) * t₀ ^ (8 * β)) := by
        refine mul_le_mul (Real.rpow_le_rpow n1 b1 hϑ0.le) ?_ (Real.rpow_nonneg n2 _) (by positivity)
        calc _ ≤ ((C2 + C3) * t₀ ^ (8 * β)) ^ (1 - ϑ) := Real.rpow_le_rpow n2 bw h1ϑ.le
          _ ≤ ((C2 + C3) * t₀ ^ (8 * β)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
          _ = _ := Real.rpow_one _
    _ = _ := by
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul he]
      rw [show (1 / 2 : ℝ) * ϑ = α by rw [hϑ]; ring]; ring

/-- The bounds for the moments and for `𝖾`: `f - M̄` is bounded by powers of `𝖾`. -/
theorem moment_errors {p : ℝ} (hp : 6 < p) (hp13 : p ≤ 13) :
    ∃ α₀ ∈ Ioc (0 : ℝ) (1 / 2), ∀ {c : RefConst}, c.Good → ∀ α ∈ Ioc (0 : ℝ) α₀, ∀ W ≥ (1 : ℝ), ∀ κ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (β γ t₀ T t y : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T t F A r g →
        let e := velEnt g (F.gas t y)
        let D := fun v => g v - F.gas t y v
        let Rc := cutRadius β t₀ t
        0 ≤ e ∧ e ≤ C ∧ wInt 2 D ≤ C * e ^ (1 / 2 : ℝ) ∧ wInt (growthExp p + 1) D ≤ C * e ^ α ∧
        (∫ v, ang v * min (ang v) Rc ^ (2 * growthExp p) * |D v|) ≤ C * t₀ ^ (8 * β) * e ^ α ∧
        (∫ v in {v | κ * Rc ≤ ang v}, ang v ^ (growthExp p + 1) * |D v|) ≤ C * Rc ^ (-α) * e ^ α := by
  refine ⟨ErrAux.alphaMax p, ⟨by unfold ErrAux.alphaMax; linarith, by unfold ErrAux.alphaMax; linarith⟩,
    fun {c} hc α hα W hW κ hκ => ?_⟩
  obtain ⟨K, hK, hKb⟩ := ErrAux.ref_gasBd hc
  obtain ⟨C1, hC1, h1⟩ := ErrAux.velEnt_bounds hp hK hW
  obtain ⟨C2, hC2, h2⟩ := ErrAux.second_moment hp hK hW
  obtain ⟨C3, hC3, h3⟩ := ErrAux.high_moment hp hp13 hK hW hα.1 hα.2
  obtain ⟨C4, hC4, h4⟩ := cut_error hc hp hp13 hW hα.1 hα.2
  have hκp : 0 ≤ κ ^ (-α) := by positivity
  refine ⟨C1 + C2 + C3 + C4 + κ ^ (-α) * C3, by nlinarith, fun β γ t₀ T t y F A r g h => ?_⟩
  have hM := h.gasBd hKb y
  have hR := h.one_le_cut
  obtain ⟨-, e0, e1⟩ := h1 g _ h.adm hM
  obtain ⟨i2, b2⟩ := h2 g _ h.adm hM
  obtain ⟨i3, b3⟩ := h3 g _ h.adm hM
  obtain ⟨i4, b4⟩ := h4 β γ t₀ T t y F A r g h
  intro e D Rc
  have hκ3 : 0 ≤ κ ^ (-α) * C3 := by positivity
  have hea : 0 ≤ e ^ α := Real.rpow_nonneg e0 _
  have he2 : 0 ≤ e ^ (1 / 2 : ℝ) := Real.rpow_nonneg e0 _
  have hT : 0 ≤ t₀ ^ (8 * β) := Real.rpow_nonneg (by linarith [h.t₀_ge]) _
  have hRc0 : 0 < Rc := by linarith
  have hDm : Measurable D := h.adm.meas.sub hM.meas
  refine ⟨e0, e1.trans (by linarith), ?_, ?_, ?_, ?_⟩
  · refine b2.trans (mul_le_mul_of_nonneg_right (by linarith) he2)
  · have : wInt (growthExp p + 1) D ≤ C3 * e ^ α := by
      refine le_trans ?_ b3
      refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (ErrAux.ang_rpow_pos v _).le (abs_nonneg _)) i3
        (Eventually.of_forall fun v => ?_)
      exact mul_le_mul_of_nonneg_right (ErrAux.ang_rpow_mono v (by linarith [hα.1])) (abs_nonneg _)
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hea)
  · refine b4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT) hea)
  · have hset : MeasurableSet {v : Vec3 | κ * Rc ≤ ang v} := measurableSet_le measurable_const ErrAux.measurable_ang
    have hb : (∫ v in {v | κ * Rc ≤ ang v}, ang v ^ (growthExp p + 1) * |D v|) ≤
        ∫ v, (κ * Rc) ^ (-α) * (ang v ^ (growthExp p + 1 + α) * |D v|) := by
      rw [← integral_indicator hset]
      refine integral_mono_of_nonneg (Eventually.of_forall fun v => indicator_nonneg
        (fun v _ => mul_nonneg (ErrAux.ang_rpow_pos v _).le (abs_nonneg _)) v) (i3.const_mul _) (Eventually.of_forall fun v => ?_)
      have hκR : 0 < κ * Rc := by positivity
      by_cases hv : v ∈ {v : Vec3 | κ * Rc ≤ ang v}
      · rw [indicator_of_mem hv]
        have h5 : (κ * Rc) ^ α ≤ ang v ^ α := Real.rpow_le_rpow hκR.le hv hα.1.le
        have h6 : 1 ≤ (κ * Rc) ^ (-α) * ang v ^ α := by
          rw [Real.rpow_neg hκR.le, inv_mul_eq_div, one_le_div (by positivity)]; exact h5
        have h7 : 0 ≤ ang v ^ (growthExp p + 1) * |D v| := mul_nonneg (ErrAux.ang_rpow_pos v _).le (abs_nonneg _)
        dsimp only
        rw [Real.rpow_add (ang_pos v) (growthExp p + 1) α]
        calc _ = 1 * (ang v ^ (growthExp p + 1) * |D v|) := (one_mul _).symm
          _ ≤ ((κ * Rc) ^ (-α) * ang v ^ α) * (ang v ^ (growthExp p + 1) * |D v|) := mul_le_mul_of_nonneg_right h6 h7
          _ = _ := by ring
      · rw [indicator_of_notMem hv]
        exact mul_nonneg (by positivity) (mul_nonneg (ErrAux.ang_rpow_pos v _).le (abs_nonneg _))
    refine hb.trans ?_
    rw [integral_const_mul, Real.mul_rpow hκ.le hRc0.le]
    have hRa : 0 ≤ Rc ^ (-α) := by positivity
    calc κ ^ (-α) * Rc ^ (-α) * ∫ v, ang v ^ (growthExp p + 1 + α) * |D v|
        ≤ κ ^ (-α) * Rc ^ (-α) * (C3 * e ^ α) := by gcongr
      _ = (κ ^ (-α) * C3) * Rc ^ (-α) * e ^ α := by ring
      _ ≤ _ := by gcongr; linarith

end GasFollowsEuler

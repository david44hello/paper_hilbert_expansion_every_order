-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Dense

public import HilbertExpansion.Steps.ProdCorr

import Mathlib.Tactic

@[expose] public section

/-!
# The far gas in the integral over the time (Section 5.3)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Facts that only unfold a definition -/

private lemma fd_nonneg {g : Vec3 → ℝ} (hg : VelFin g) : ∀ v, 0 ≤ g v := by
  first
  | exact hg.nonneg
  | exact hg.2.1
  | exact hg.1.2
  | exact hg.1
  | exact hg.2
  | (obtain ⟨p, hp, W, hW⟩ := hg
     first
     | exact hW.nonneg
     | exact hW.2.1
     | exact hW.1.2
     | exact hW.1
     | exact hW.2)
  | (obtain ⟨p, W, hp, hW⟩ := hg
     first
     | exact hW.nonneg
     | exact hW.2.1
     | exact hW.1.2
     | exact hW.1
     | exact hW.2)

private lemma fd_sol_meas {p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) :
    Measurable (Function.uncurry f) := by
  first
  | exact hf.meas
  | exact hf.measurable
  | exact hf.1
  | exact hf.2.1
  | exact hf.1.1
  | exact hf.2.2.1
  | (cases hf; assumption)

private lemma fd_rel_meas {α : Type*} [MeasurableSpace α] {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => relDensity (a x) (b x) := by
  first
  | (unfold relDensity; fun_prop)
  | (simp only [relDensity]; fun_prop)
  | (unfold relDensity; measurability)

private lemma fd_velEnt (g M : Vec3 → ℝ) : velEnt g M = ∫ v, relDensity (g v) (M v) := by
  first
  | rfl
  | (unfold velEnt; rfl)
  | simp [velEnt]

private lemma fd_ang (v : Vec3) : ‖v‖ ^ 2 ≤ ang v ^ 2 := by
  have h0 : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 := by positivity
  have h1 : Real.sqrt (1 + ‖v‖ ^ 2) ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt h0
  have h2 : ang v ^ 2 = 1 + ‖v‖ ^ 2 := by
    first
    | exact h1
    | (simp only [ang, angR]; exact h1)
    | (unfold ang angR; exact h1)
    | (simp only [ang, angR]; rw [← Real.sqrt_eq_rpow]; exact h1)
    | (simp only [ang, angR]; rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num)
  linarith only [h2]

private lemma fd_maxw {θ : ℝ} (hθ : 0 < θ) : ∃ D > (0 : ℝ), ∀ v : Vec3, maxwellian 1 0 θ v ≤ D := by
  first
  | (simp only [maxwellian]
     refine ⟨_, ?_, fun v => mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.mpr ?_)⟩
     · positivity
     · positivity
     · first
       | exact neg_nonpos.mpr (by positivity)
       | exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
       | (rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
  | (simp only [maxwellian, ← mul_assoc]
     refine ⟨_, ?_, fun v => mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.mpr ?_)⟩
     · positivity
     · positivity
     · first
       | exact neg_nonpos.mpr (by positivity)
       | exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
       | (rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))

/-! ### The entropy as a function of `(t, x)` -/

private lemma fd_ent_meas {f : ℝ → Phase → ℝ} {P : ℝ → ℝ → Loc} (hf : Measurable (Function.uncurry f))
    (hP : Measurable (fun q : (ℝ × ℝ) × Vec3 => (P q.1.1 q.1.2).gas q.2)) :
    Measurable fun q : ℝ × ℝ => velEnt (fun v => f q.1 (q.2, v)) (P q.1 q.2).gas := by
  have h0 : Measurable fun q : (ℝ × ℝ) × Vec3 => ((q.1.1, (q.1.2, q.2)) : ℝ × Phase) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) := by
    have h := hf.comp h0
    exact h
  have h2 : StronglyMeasurable fun q : ℝ × ℝ => ∫ v : Vec3, relDensity (f q.1 (q.2, v)) ((P q.1 q.2).gas v) :=
    (fd_rel_meas h1 hP).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))
  have h3 : (fun q : ℝ × ℝ => velEnt (fun v => f q.1 (q.2, v)) (P q.1 q.2).gas) =
      fun q : ℝ × ℝ => ∫ v : Vec3, relDensity (f q.1 (q.2, v)) ((P q.1 q.2).gas v) :=
    funext fun q => fd_velEnt _ _
  rw [h3]
  exact h2.measurable

private lemma fd_rel_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ relDensity a b := by
  have h := young_rel ha hb (le_refl (0 : ℝ))
  have e1 : (0 : ℝ) * |a - b| = 0 := zero_mul _
  have e2 : b * (Real.exp 0 - 1 - 0) = 0 := by rw [Real.exp_zero]; ring
  rw [e1, e2] at h
  linarith only [h]

/-! ### The gas at one point -/

/-- One Gaussian bound for all Maxwellians in the box. -/
private lemma fd_gauss {m B : ℝ} (hm : 0 < m) : ∃ β > (0 : ℝ), ∃ A > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v : Vec3,
    S.gas v ≤ A * Real.exp (-(2 * β * ‖v - 0‖ ^ 2)) := by
  obtain ⟨s₀, hs, θ₂, hθ, A, hA, h⟩ := gauss_bound (m := m) (B := B) hm 0
  obtain ⟨D, hD, hD'⟩ := fd_maxw hθ
  have hs0 : 0 < s₀ := hs.1
  refine ⟨s₀ / 2, half_pos hs0, A * D, mul_pos hA hD, fun S hS v => ?_⟩
  have h1 := h S hS v
  rw [pow_zero, one_mul] at h1
  have h2 : A * maxwellian 1 0 θ₂ v ≤ A * D := mul_le_mul_of_nonneg_left (hD' v) (le_of_lt hA)
  have h4 : Real.exp (s₀ * ‖v‖ ^ 2) ≤ Real.exp (s₀ * ang v ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (fd_ang v) hs0.le)
  have h5 : 0 < S.gas v := gas_nonneg hm hS v
  have h6 : Real.exp (s₀ * ‖v‖ ^ 2) * S.gas v ≤ A * D :=
    (mul_le_mul_of_nonneg_right h4 h5.le).trans (h1.trans h2)
  have h7 : S.gas v = Real.exp (-(s₀ * ‖v‖ ^ 2)) * (Real.exp (s₀ * ‖v‖ ^ 2) * S.gas v) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h8 : 2 * (s₀ / 2) * ‖v - 0‖ ^ 2 = s₀ * ‖v‖ ^ 2 := by rw [sub_zero]; ring
  rw [h8]
  calc S.gas v = Real.exp (-(s₀ * ‖v‖ ^ 2)) * (Real.exp (s₀ * ‖v‖ ^ 2) * S.gas v) := h7
    _ ≤ Real.exp (-(s₀ * ‖v‖ ^ 2)) * (A * D) := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = A * D * Real.exp (-(s₀ * ‖v‖ ^ 2)) := mul_comm _ _

/-- The gas below the level has at most the mass `C Λ`. -/
private lemma fd_low {β : ℝ} (hβ : 0 < β) : ∃ K₁ ≥ (1 : ℝ), ∀ Λ ≥ (0 : ℝ), ∀ g : Vec3 → ℝ,
    K₁ * Λ ≤ dens g → (∫ v, min (g v) (levelG Λ β 0 v)) ≤ dens g / 8 := by
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ v : Vec3, levelG 1 β 0 v := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact integral_nonneg fun v => levelG_nonneg zero_le_one β 0 v
  refine ⟨8 * J + 1, by linarith only [hJ0], fun Λ hΛ g hd => ?_⟩
  have h1 : (∫ v : Vec3, levelG Λ β 0 v) = Λ * J := by
    rw [hJ, ← integral_const_mul]
    simp only [levelG, one_mul]
  have h2 : (∫ v : Vec3, min (g v) (levelG Λ β 0 v)) ≤ ∫ v : Vec3, levelG Λ β 0 v := by
    by_cases hi : Integrable (fun v : Vec3 => min (g v) (levelG Λ β 0 v))
    · exact integral_mono hi (levelG_int hβ Λ 0) fun v => min_le_right _ _
    · rw [integral_undef hi]
      exact integral_nonneg fun v => levelG_nonneg hΛ β 0 v
  have h3 : (8 * J + 1) * Λ = 8 * (Λ * J) + Λ := by ring
  rw [h1] at h2
  linarith only [h2, h3, hd, hΛ]

/-- The gas above the half level at one velocity. -/
private lemma fd_above_point {β C Λ r : ℝ} (hΛ : 0 ≤ Λ) (hlog : 1 ≤ Real.log Λ) {g : Vec3 → ℝ} {v : Vec3}
    (h : levelG (Λ / 2) β 0 v ≤ g v → Real.sqrt (Real.log Λ) * ((1 + ‖v‖) * g v) ≤ C * r) :
    ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) g v) ≤ ENNReal.ofReal (C * r) := by
  have hG : 0 ≤ levelG (Λ / 2) β 0 v := levelG_nonneg (by linarith only [hΛ]) β 0 v
  have hv : 0 ≤ 1 + ‖v‖ := by positivity
  by_cases hc : levelG (Λ / 2) β 0 v ≤ g v
  · have h1 := h hc
    have hs : 1 ≤ Real.sqrt (Real.log Λ) := by
      have := Real.sqrt_le_sqrt hlog
      rwa [Real.sqrt_one] at this
    have ha : above (levelG (Λ / 2) β 0) g v ≤ g v := by
      unfold above
      exact max_le (by linarith only [hG]) (hG.trans hc)
    have h2 : (1 + ‖v‖) * g v ≤ Real.sqrt (Real.log Λ) * ((1 + ‖v‖) * g v) :=
      le_mul_of_one_le_left (mul_nonneg hv (hG.trans hc)) hs
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ha hv).trans (h2.trans h1))
  · have ha : above (levelG (Λ / 2) β 0) g v = 0 := by
      unfold above
      exact max_eq_right (by linarith only [not_le.mp hc])
    simp [ha]

private lemma fd_above_le {β Λ : ℝ} (hΛ : 0 ≤ Λ) (g : Vec3 → ℝ) (v : Vec3) :
    above (levelG Λ β 0) g v ≤ (1 + ‖v‖) * above (levelG (Λ / 2) β 0) g v := by
  have h1 : levelG (Λ / 2) β 0 v ≤ levelG Λ β 0 v := by
    unfold levelG
    exact mul_le_mul_of_nonneg_right (by linarith only [hΛ]) (Real.exp_pos _).le
  have h2 : above (levelG Λ β 0) g v ≤ above (levelG (Λ / 2) β 0) g v := by
    unfold above
    exact max_le_max (by linarith only [h1]) le_rfl
  have h3 : 0 ≤ above (levelG (Λ / 2) β 0) g v := by
    unfold above
    exact le_max_right _ _
  have h4 : 1 ≤ 1 + ‖v‖ := by linarith only [norm_nonneg v]
  exact h2.trans (le_mul_of_one_le_left h3 h4)

/-- All bounds at one point, with the entropy relative to `M̂ e^ψ`. -/
private lemma fd_level {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) :
    ∃ β > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ K₁ ≥ (1 : ℝ), ∃ K₂ ≥ (1 : ℝ), ∃ Λ₀ ≥ (2 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ Λ ≥ Λ₀, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ, VelFin g →
        (∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) g v)) ≤
          ENNReal.ofReal C * ENNReal.ofReal (velEnt g P.gas) ∧
        (∫⁻ v, ENNReal.ofReal (above (levelG Λ β 0) g v)) ≤ ENNReal.ofReal C * ENNReal.ofReal (velEnt g P.gas) ∧
        (K₁ * Λ ≤ dens g → (∫ v, min (g v) (levelG Λ β 0 v)) ≤ dens g / 8) ∧
        dens g * bulkRadius g ≤ K₂ * (1 + velEnt g P.gas) := by
  obtain ⟨β, hβ, A, hA, hgauss⟩ := fd_gauss (m := m) (B := B) hm
  have h3A : 0 < 3 * A := by linarith only [hA]
  obtain ⟨C, hC, Λ₁, hΛ₁, hlev⟩ := level_entropy hβ h3A 0
  obtain ⟨K₁, hK₁, hlow⟩ := fd_low hβ
  obtain ⟨Kr, hKr, hrad⟩ := dens_mul_radius_le (m := m) (B := B) hm
  obtain ⟨Cm, hCm, ε₁, hε₁, hmom⟩ := loc_moments (m := m) (B := B) hm K q hb hbq
  obtain ⟨ε₂, hε₂, hpsi⟩ := psi_small K q hb hbq (one_pos : (0 : ℝ) < 1)
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hCm0 : 0 ≤ Cm := by linarith only [hCm]
  have hKr0 : 0 ≤ Kr := by linarith only [hKr]
  have hK2 : 1 ≤ 2 * (Kr * Cm) := by
    have h1 : 0 ≤ (Kr - 1) * (Cm - 1) := mul_nonneg (by linarith only [hKr]) (by linarith only [hCm])
    have h2 : (Kr - 1) * (Cm - 1) = Kr * Cm - Kr - Cm + 1 := by ring
    linarith only [h1, h2, hKr, hCm]
  refine ⟨β, hβ, C, hC, K₁, hK₁, 2 * (Kr * Cm), hK2, max Λ₁ (Real.exp 1), le_trans hΛ₁ (le_max_left _ _),
    min ε₁ ε₂, ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε Λ hΛ δ P hP g hg
  have hεa : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεb : ε ∈ Ioc (0 : ℝ) ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hΛa : Λ ≥ Λ₁ := le_trans (le_max_left _ _) hΛ
  have hΛe : Real.exp 1 ≤ Λ := le_trans (le_max_right _ _) hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (Real.exp_pos 1) hΛe
  have hlog : 1 ≤ Real.log Λ := (Real.le_log_iff_exp_le hΛ0).mpr hΛe
  obtain ⟨hint, he0, -, -, -, hcomp, -⟩ := hmom ε hεa δ P hP g hg
  obtain ⟨-, hpos, hle, -⟩ := loc_gas_facts hm hP.box hP.meas (hpsi ε hεb m B δ P hP).1
  have hg0 := fd_nonneg hg
  have hgas : ∀ v, P.gas v ≤ 3 * A * Real.exp (-(2 * β * ‖v - 0‖ ^ 2)) := fun v => by
    have h1 := hle v
    have h2 := hgauss P.S hP.box v
    linarith only [h1, h2]
  have hfirst : (∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) g v)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (velEnt g P.gas) := by
    calc (∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) g v))
        ≤ ∫⁻ v, ENNReal.ofReal (C * relDensity (g v) (P.gas v)) :=
          lintegral_mono fun v => fd_above_point hΛ0.le hlog fun hv =>
            (hlev Λ hΛa v (g v) (P.gas v) (hpos v) (hgas v) hv).2
      _ = ENNReal.ofReal (∫ v, C * relDensity (g v) (P.gas v)) :=
          (ofReal_integral_eq_lintegral_ofReal (hint.const_mul C)
            (Eventually.of_forall fun v => mul_nonneg hC0 (fd_rel_nonneg (hg0 v) (hpos v)))).symm
      _ = ENNReal.ofReal C * ENNReal.ofReal (velEnt g P.gas) := by
          rw [integral_const_mul, ENNReal.ofReal_mul hC0, fd_velEnt]
  refine ⟨hfirst, le_trans (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (fd_above_le hΛ0.le g v)) hfirst,
    hlow Λ hΛ0.le g, ?_⟩
  have h1 := hrad P.S hP.box g hg
  obtain ⟨e, he⟩ : ∃ e, e = velEnt g P.gas := ⟨_, rfl⟩
  rw [← he] at hcomp he0 ⊢
  have hε1 : ε ≤ 1 := hεa.2.trans hε₁.2.le
  have hεsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε.1.le hε1
  have h2 : Cm * (e + ε ^ 2) ≤ Cm * (e + 1) := mul_le_mul_of_nonneg_left (by linarith only [hεsq]) hCm0
  have h3 : 0 ≤ Cm * e := mul_nonneg hCm0 he0
  have h4 : 1 + velEnt g P.S.gas ≤ 2 * Cm * (1 + e) := by
    have h5 : Cm * (e + 1) = Cm * e + Cm := by ring
    have h6 : 2 * Cm * (1 + e) = 2 * (Cm * e) + 2 * Cm := by ring
    linarith only [h2, h3, h5, h6, hcomp, hCm]
  calc dens g * bulkRadius g ≤ Kr * (1 + velEnt g P.S.gas) := h1
    _ ≤ Kr * (2 * Cm * (1 + e)) := mul_le_mul_of_nonneg_left h4 hKr0
    _ = 2 * (Kr * Cm) * (1 + e) := by ring

/-- Gas that is not dense by `𝖾`, dense gas by the collisions above the level. -/
private lemma fd_point {K₁ K₂ κ₀ Λ β e : ℝ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hκ : 0 < κ₀) (hΛ : 0 < Λ) {g : Vec3 → ℝ}
    (hg : VelFin g) (hd : 0 ≤ dens g) (he : κ₀ ≤ e) (h1 : dens g * bulkRadius g ≤ K₂ * (1 + e))
    (h2 : K₁ * Λ ≤ dens g → (∫ v, min (g v) (levelG Λ β 0 v)) ≤ dens g / 8) :
    ENNReal.ofReal (dens g ^ 2 * bulkRadius g) ≤ ENNReal.ofReal (K₁ * K₂ * (1 + κ₀⁻¹) * Λ) * ENNReal.ofReal e +
      ENNReal.ofReal (128 / 7) * selfColl (above (levelG Λ β 0) g) := by
  have hK₁0 : 0 < K₁ := by linarith only [hK₁]
  have hK₂0 : 0 < K₂ := by linarith only [hK₂]
  have he0 : 0 < e := lt_of_lt_of_le hκ he
  by_cases h : K₁ * Λ ≤ dens g
  · have h3 := dense_lower hg (levelG_meas Λ β 0) (levelG_nonneg hΛ.le β 0) (h2 h)
    have h4 : dens g ^ 2 * bulkRadius g = 128 / 7 * (7 / 128 * (dens g ^ 2 * bulkRadius g)) := by ring
    have h5 : (0 : ℝ) ≤ 128 / 7 := by norm_num
    have h6 : ENNReal.ofReal (dens g ^ 2 * bulkRadius g) ≤
        ENNReal.ofReal (128 / 7) * selfColl (above (levelG Λ β 0) g) := by
      calc ENNReal.ofReal (dens g ^ 2 * bulkRadius g)
          = ENNReal.ofReal (128 / 7 * (7 / 128 * (dens g ^ 2 * bulkRadius g))) := congrArg ENNReal.ofReal h4
        _ = ENNReal.ofReal (128 / 7) * ENNReal.ofReal (7 / 128 * (dens g ^ 2 * bulkRadius g)) := ENNReal.ofReal_mul h5
        _ ≤ ENNReal.ofReal (128 / 7) * selfColl (above (levelG Λ β 0) g) := mul_le_mul' le_rfl h3
    exact h6.trans le_add_self
  · have hlt : dens g ≤ K₁ * Λ := (not_le.mp h).le
    have h3 : 1 ≤ κ₀⁻¹ * e := by
      have h4 := mul_le_mul_of_nonneg_left he (inv_pos.mpr hκ).le
      rwa [inv_mul_cancel₀ hκ.ne'] at h4
    have h5 : 1 + e ≤ (1 + κ₀⁻¹) * e := by
      have : (1 + κ₀⁻¹) * e = e + κ₀⁻¹ * e := by ring
      linarith only [this, h3]
    have h6 : 0 ≤ K₂ * (1 + e) := by positivity
    have h7 : 0 ≤ K₁ * Λ * K₂ := by positivity
    have h8 : dens g ^ 2 * bulkRadius g ≤ K₁ * K₂ * (1 + κ₀⁻¹) * Λ * e := by
      calc dens g ^ 2 * bulkRadius g = dens g * (dens g * bulkRadius g) := by ring
        _ ≤ dens g * (K₂ * (1 + e)) := mul_le_mul_of_nonneg_left h1 hd
        _ ≤ K₁ * Λ * (K₂ * (1 + e)) := mul_le_mul_of_nonneg_right hlt h6
        _ = K₁ * Λ * K₂ * (1 + e) := by ring
        _ ≤ K₁ * Λ * K₂ * ((1 + κ₀⁻¹) * e) := mul_le_mul_of_nonneg_left h5 h7
        _ = K₁ * K₂ * (1 + κ₀⁻¹) * Λ * e := by ring
    have h9 : 0 ≤ K₁ * K₂ * (1 + κ₀⁻¹) * Λ := by positivity
    have h10 := ENNReal.ofReal_le_ofReal h8
    rw [ENNReal.ofReal_mul h9] at h10
    exact h10.trans le_self_add

/-! ### The integrals -/

/-- The integral of the bound at the points over a measurable set of points and over the time. -/
private lemma fd_integrate {T κ₀ : ℝ} {a c : ℝ≥0∞} (ha : a ≠ ⊤) (hc : c ≠ ⊤) {e : ℝ → ℝ → ℝ} {φ ψ : ℝ → ℝ → ℝ≥0∞}
    (he : Measurable fun q : ℝ × ℝ => e q.1 q.2)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ, κ₀ ≤ e t x → φ t x ≤ a * ENNReal.ofReal (e t x) + c * ψ t x) :
    (∫⁻ t in Icc 0 T, ∫⁻ x in {x : ℝ | κ₀ ≤ e t x}, φ t x) ≤
      a * (∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, ENNReal.ofReal (e t x)) + c * ∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, ψ t x := by
  have hE : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (e q.1 q.2) := he.ennreal_ofReal
  have hEt : Measurable fun t : ℝ => ∫⁻ x : ℝ, ENNReal.ofReal (e t x) := hE.lintegral_prod_right'
  have h1 : ∀ t ∈ Icc 0 T, (∫⁻ x in {x : ℝ | κ₀ ≤ e t x}, φ t x) ≤
      a * (∫⁻ x : ℝ, ENNReal.ofReal (e t x)) + c * ∫⁻ x : ℝ, ψ t x := by
    intro t ht
    have hex : Measurable fun x : ℝ => e t x := by
      have h2 := he.comp (measurable_prodMk_left (x := t))
      exact h2
    have hs : MeasurableSet {x : ℝ | κ₀ ≤ e t x} := measurableSet_le measurable_const hex
    calc (∫⁻ x in {x : ℝ | κ₀ ≤ e t x}, φ t x)
        ≤ ∫⁻ x in {x : ℝ | κ₀ ≤ e t x}, (a * ENNReal.ofReal (e t x) + c * ψ t x) := setLIntegral_mono_ae' hs (h t ht)
      _ ≤ ∫⁻ x : ℝ, (a * ENNReal.ofReal (e t x) + c * ψ t x) := setLIntegral_le_lintegral _ _
      _ = (∫⁻ x : ℝ, a * ENNReal.ofReal (e t x)) + ∫⁻ x : ℝ, c * ψ t x :=
          lintegral_add_left (hex.ennreal_ofReal.const_mul a) _
      _ = a * (∫⁻ x : ℝ, ENNReal.ofReal (e t x)) + c * ∫⁻ x : ℝ, ψ t x := by
          rw [lintegral_const_mul' _ _ ha, lintegral_const_mul' _ _ hc]
  calc (∫⁻ t in Icc 0 T, ∫⁻ x in {x : ℝ | κ₀ ≤ e t x}, φ t x)
      ≤ ∫⁻ t in Icc 0 T, (a * (∫⁻ x : ℝ, ENNReal.ofReal (e t x)) + c * ∫⁻ x : ℝ, ψ t x) :=
        setLIntegral_mono' measurableSet_Icc h1
    _ = (∫⁻ t in Icc 0 T, a * (∫⁻ x : ℝ, ENNReal.ofReal (e t x))) + ∫⁻ t in Icc 0 T, c * ∫⁻ x : ℝ, ψ t x :=
        lintegral_add_left (hEt.const_mul a) _
    _ = a * (∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, ENNReal.ofReal (e t x)) + c * ∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, ψ t x := by
        rw [lintegral_const_mul' _ _ ha, lintegral_const_mul' _ _ hc]

/-- The constants in the last step. -/
private lemma fd_collect {c₁ s Cd C₁ E M Λ C : ℝ} (hc₁ : 0 ≤ c₁) (hs : 0 ≤ s) (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E)
    (hM : C₁ * E ≤ M) (hΛ : 0 ≤ Λ) (hCa : c₁ + s * Cd * ((1 + M) * C₁) ≤ C) (hCb : s * Cd * C₁ ^ 2 ≤ C)
    (hCc : s * Cd * (1 + M) ^ 2 ≤ C) {L X N D W : ℝ≥0∞} (hL : L ≤ ENNReal.ofReal (c₁ * Λ) * X + ENNReal.ofReal s * N)
    (hN : N ≤ ENNReal.ofReal Cd * (ENNReal.ofReal ((C₁ * E) ^ 2) + ENNReal.ofReal ((1 + C₁ * E) ^ 2) * D +
      ENNReal.ofReal ((1 + C₁ * E) * Λ) * W)) (hW : W ≤ ENNReal.ofReal C₁ * X) :
    L ≤ ENNReal.ofReal (C * Λ) * X + ENNReal.ofReal C * (ENNReal.ofReal (E ^ 2) + D) := by
  have hsC : 0 ≤ s * Cd := mul_nonneg hs hCd
  have hm0 : 0 ≤ C₁ * E := mul_nonneg hC₁ hE
  have hm1 : 0 ≤ 1 + C₁ * E := by linarith only [hm0]
  have hC0 : 0 ≤ C := (mul_nonneg hsC (sq_nonneg C₁)).trans hCb
  have e1 : ∀ x : ℝ, ENNReal.ofReal (s * Cd * x) = ENNReal.ofReal s * ENNReal.ofReal Cd * ENNReal.ofReal x := fun x => by
    rw [ENNReal.ofReal_mul hsC, ENNReal.ofReal_mul hs]
  have r1 : c₁ * Λ + s * Cd * ((1 + C₁ * E) * Λ * C₁) ≤ C * Λ := by
    have h1 : (1 + C₁ * E) * C₁ ≤ (1 + M) * C₁ := mul_le_mul_of_nonneg_right (by linarith only [hM]) hC₁
    have h2 : c₁ + s * Cd * ((1 + C₁ * E) * C₁) ≤ C :=
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hsC)) hCa
    calc c₁ * Λ + s * Cd * ((1 + C₁ * E) * Λ * C₁) = (c₁ + s * Cd * ((1 + C₁ * E) * C₁)) * Λ := by ring
      _ ≤ C * Λ := mul_le_mul_of_nonneg_right h2 hΛ
  have r2 : s * Cd * (C₁ * E) ^ 2 ≤ C * E ^ 2 := by
    calc s * Cd * (C₁ * E) ^ 2 = s * Cd * C₁ ^ 2 * E ^ 2 := by ring
      _ ≤ C * E ^ 2 := mul_le_mul_of_nonneg_right hCb (sq_nonneg E)
  have r3 : s * Cd * (1 + C₁ * E) ^ 2 ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm1 (by linarith only [hM]) 2) hsC) hCc
  have n1 : 0 ≤ c₁ * Λ := mul_nonneg hc₁ hΛ
  have n2 : 0 ≤ (1 + C₁ * E) * Λ := mul_nonneg hm1 hΛ
  have n3 : 0 ≤ s * Cd * ((1 + C₁ * E) * Λ * C₁) := mul_nonneg hsC (mul_nonneg n2 hC₁)
  have e2 : ENNReal.ofReal (c₁ * Λ + s * Cd * ((1 + C₁ * E) * Λ * C₁)) = ENNReal.ofReal (c₁ * Λ) +
      ENNReal.ofReal s * ENNReal.ofReal Cd * (ENNReal.ofReal ((1 + C₁ * E) * Λ) * ENNReal.ofReal C₁) := by
    rw [ENNReal.ofReal_add n1 n3, e1, ENNReal.ofReal_mul n2]
  calc L ≤ ENNReal.ofReal (c₁ * Λ) * X + ENNReal.ofReal s * (ENNReal.ofReal Cd * (ENNReal.ofReal ((C₁ * E) ^ 2) +
        ENNReal.ofReal ((1 + C₁ * E) ^ 2) * D + ENNReal.ofReal ((1 + C₁ * E) * Λ) * (ENNReal.ofReal C₁ * X))) :=
        hL.trans (add_le_add le_rfl (mul_le_mul' le_rfl (hN.trans (mul_le_mul' le_rfl
          (add_le_add le_rfl (mul_le_mul' le_rfl hW))))))
    _ = (ENNReal.ofReal (c₁ * Λ) +
          ENNReal.ofReal s * ENNReal.ofReal Cd * (ENNReal.ofReal ((1 + C₁ * E) * Λ) * ENNReal.ofReal C₁)) * X +
        (ENNReal.ofReal s * ENNReal.ofReal Cd * ENNReal.ofReal ((C₁ * E) ^ 2) +
          ENNReal.ofReal s * ENNReal.ofReal Cd * ENNReal.ofReal ((1 + C₁ * E) ^ 2) * D) := by ring
    _ = ENNReal.ofReal (c₁ * Λ + s * Cd * ((1 + C₁ * E) * Λ * C₁)) * X +
        (ENNReal.ofReal (s * Cd * (C₁ * E) ^ 2) + ENNReal.ofReal (s * Cd * (1 + C₁ * E) ^ 2) * D) := by
        rw [e2, e1 ((C₁ * E) ^ 2), e1 ((1 + C₁ * E) ^ 2)]
    _ ≤ ENNReal.ofReal (C * Λ) * X + (ENNReal.ofReal (C * E ^ 2) + ENNReal.ofReal C * D) :=
        add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal r1) le_rfl)
          (add_le_add (ENNReal.ofReal_le_ofReal r2) (mul_le_mul' (ENNReal.ofReal_le_ofReal r3) le_rfl))
    _ = ENNReal.ofReal (C * Λ) * X + ENNReal.ofReal C * (ENNReal.ofReal (E ^ 2) + D) := by
        rw [ENNReal.ofReal_mul (q := E ^ 2) hC0, mul_add]

/-- The far gas in the integral over the time (Section 5.3): the collisions of the gas with `𝖾 ≥ κ₀`, if the entropy is at most `E ≤ E₀`. -/
theorem far_dense_corr {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) {κ₀ : ℝ} (hκ : 0 < κ₀) {b : ℝ} (hb : 0 < b) (hbq : b * q ≤ 1 / 2) (E₀ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ Λ₀ ≥ (2 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ Λ ≥ Λ₀, ∀ (p T δ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ)
      (P : ℝ → ℝ → Loc), 6 < p → 0 ≤ T → IsSolution 1 p 0 (Icc 0 T) f f₀ →
      Measurable (fun q : (ℝ × ℝ) × Vec3 => (P q.1.1 q.1.2).ψ q.2) → Measurable (fun q : (ℝ × ℝ) × Vec3 => (P q.1.1 q.1.2).gas q.2) →
      (∀ t ∈ Icc 0 T, ∀ x, (P t x).Adm m B K q b δ ε) → (∃ b', ∀ t x v, |(P t x).ψ v| ≤ b') → ∀ E ∈ Icc (0 : ℝ) E₀,
      (∀ t ∈ Icc 0 T, (∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas)) ≤ ENNReal.ofReal E) →
        (∫⁻ t in Icc 0 T, ∫⁻ x in {x : ℝ | κ₀ ≤ velEnt (fun v => f t (x, v)) (P t x).gas},
          ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v)))) ≤
        ENNReal.ofReal (C * Λ) * (∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas)) +
          ENNReal.ofReal C * (ENNReal.ofReal (E ^ 2) + ∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, prodψ (P t x).ψ (fun v => f t (x, v))) := by
  obtain ⟨β, hβ, C₁, hC₁, K₁, hK₁, K₂, hK₂, Λ₀, hΛ₀, ε₁, hε₁, hlev⟩ := fd_level (m := m) (B := B) hm K q hb hbq
  obtain ⟨Cd, hCd, c₀, hc₀, hdense⟩ := lemma_5_1 hβ
  have hC₁0 : 0 ≤ C₁ := by linarith only [hC₁]
  have hCd0 : 0 ≤ Cd := by linarith only [hCd]
  have hK₁0 : 0 ≤ K₁ := by linarith only [hK₁]
  have hK₂0 : 0 ≤ K₂ := by linarith only [hK₂]
  obtain ⟨M, hM⟩ : ∃ M, M = C₁ * |E₀| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg hC₁0 (abs_nonneg _)
  have hM1 : 0 < 1 + M := by linarith only [hM0]
  obtain ⟨η, hη⟩ : ∃ η, η = c₀ / (1 + M) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact div_pos hc₀ hM1
  obtain ⟨ε₂, hε₂, hpsi⟩ := psi_small K q hb hbq hη0
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = K₁ * K₂ * (1 + κ₀⁻¹) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hs : (0 : ℝ) ≤ 128 / 7 := by norm_num
  have hsC : 0 ≤ 128 / 7 * Cd := mul_nonneg hs hCd0
  have p1 : 0 ≤ 128 / 7 * Cd * ((1 + M) * C₁) := mul_nonneg hsC (mul_nonneg hM1.le hC₁0)
  have p2 : 0 ≤ 128 / 7 * Cd * C₁ ^ 2 := mul_nonneg hsC (sq_nonneg _)
  have p3 : 0 ≤ 128 / 7 * Cd * (1 + M) ^ 2 := mul_nonneg hsC (sq_nonneg _)
  refine ⟨1 + c₁ + 128 / 7 * Cd * ((1 + M) * C₁) + 128 / 7 * Cd * C₁ ^ 2 + 128 / 7 * Cd * (1 + M) ^ 2,
    by linarith only [hc₁0, p1, p2, p3], Λ₀, hΛ₀, min ε₁ ε₂,
    ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  intro ε hε Λ hΛ p T δ f f₀ P hp hT hf hψm hPm hP hψb E hE hent
  have hεa : ε ∈ Ioc (0 : ℝ) ε₁ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεb : ε ∈ Ioc (0 : ℝ) ε₂ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have hΛ2 : 2 ≤ Λ := le_trans hΛ₀ hΛ
  have hΛ0 : 0 < Λ := by linarith only [hΛ2]
  have hE0 : 0 ≤ E := hE.1
  have hEM : C₁ * E ≤ M := by
    rw [hM]
    exact mul_le_mul_of_nonneg_left (hE.2.trans (le_abs_self _)) hC₁0
  have hηc : (1 + C₁ * E) * η ≤ c₀ := by
    have h1 : (1 + C₁ * E) * η ≤ (1 + M) * η := mul_le_mul_of_nonneg_right (by linarith only [hEM]) hη0.le
    have h2 : (1 + M) * η = c₀ := by
      have hne : 1 + M ≠ 0 := hM1.ne'
      rw [hη]
      field_simp
    linarith only [h1, h2]
  have hpt : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ, VelFin (fun v => f t (x, v)) := fun t ht => (sol_dens hp hT hf ht).2.2.2
  -- the mass above the level
  have hmass : ∀ t ∈ Icc 0 T, (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (above (levelG Λ β 0) (fun v => f t (x, v)) v)) ≤
      ENNReal.ofReal (C₁ * E) := by
    intro t ht
    calc (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (above (levelG Λ β 0) (fun v => f t (x, v)) v))
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal C₁ * ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt t ht] with x hx
          exact (hlev ε hεa Λ hΛ δ (P t x) (hP t ht x) _ hx).2.1
      _ = ENNReal.ofReal C₁ * ∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal E := mul_le_mul' le_rfl (hent t ht)
      _ = ENNReal.ofReal (C₁ * E) := (ENNReal.ofReal_mul hC₁0).symm
  -- the flux above the half level
  have hflux₁ : ∀ t ∈ Icc 0 T, (∫⁻ x : ℝ, ∫⁻ v,
      ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) (fun v => f t (x, v)) v)) ≤
      ENNReal.ofReal C₁ * ∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas) := by
    intro t ht
    calc (∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) (fun v => f t (x, v)) v))
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal C₁ * ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt t ht] with x hx
          exact (hlev ε hεa Λ hΛ δ (P t x) (hP t ht x) _ hx).1
      _ = ENNReal.ofReal C₁ * ∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hflux : (∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, ∫⁻ v,
      ENNReal.ofReal ((1 + ‖v‖) * above (levelG (Λ / 2) β 0) (fun v => f t (x, v)) v)) ≤
      ENNReal.ofReal C₁ * ∫⁻ t in Icc 0 T, ∫⁻ x : ℝ, ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas) :=
    (setLIntegral_mono' measurableSet_Icc hflux₁).trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le
  -- Lemma 5.1
  have hN := hdense p Λ (C₁ * E) η 0 T f f₀ (fun t x => (P t x).ψ) hp (by linarith only [hΛ2]) (mul_nonneg hC₁0 hE0)
    hη0.le hηc hT hf hψm hψb (fun t ht x v w σ => (hpsi ε hεb m B δ (P t x) (hP t ht x)).2 v w σ) hmass
  -- the bound at the points
  have hem := fd_ent_meas (f := f) (P := P) (fd_sol_meas hf) hPm
  have hbd : ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ, κ₀ ≤ velEnt (fun v => f t (x, v)) (P t x).gas →
      ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v))) ≤
        ENNReal.ofReal (c₁ * Λ) * ENNReal.ofReal (velEnt (fun v => f t (x, v)) (P t x).gas) +
          ENNReal.ofReal (128 / 7) * selfColl (above (levelG Λ β 0) (fun v => f t (x, v))) := by
    intro t ht
    filter_upwards [hpt t ht] with x hx hxe
    obtain ⟨-, -, h3, h4⟩ := hlev ε hεa Λ hΛ δ (P t x) (hP t ht x) _ hx
    rw [hc₁]
    exact fd_point hK₁ hK₂ hκ hΛ0 hx ((sol_dens hp hT hf ht).2.1 x) hxe h4 h3
  have hL := fd_integrate (T := T) (κ₀ := κ₀) (a := ENNReal.ofReal (c₁ * Λ)) (c := ENNReal.ofReal (128 / 7))
    (e := fun t x => velEnt (fun v => f t (x, v)) (P t x).gas)
    (φ := fun t x => ENNReal.ofReal (dens (fun v => f t (x, v)) ^ 2 * bulkRadius (fun v => f t (x, v))))
    (ψ := fun t x => selfColl (above (levelG Λ β 0) (fun v => f t (x, v))))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hem hbd
  exact fd_collect hc₁0 hs hCd0 hC₁0 hE0 hEM hΛ0.le (by linarith only [p2, p3]) (by linarith only [hc₁0, p1, p3])
    (by linarith only [hc₁0, p1, p2]) hL hN hflux

end HilbertExpansion

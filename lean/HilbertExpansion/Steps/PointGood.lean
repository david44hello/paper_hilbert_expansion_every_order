-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointForms

public import HilbertExpansion.Steps.Cancel

public import HilbertExpansion.Steps.PointGoodOuter

public import HilbertExpansion.Steps.PointGoodLin

public import HilbertExpansion.Steps.PointGoodHeat

public import HilbertExpansion.Steps.PointGoodSource

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound at the points of `𝒢` (Proposition 4.2)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The error `r` of the reference is not negative, and a high power of `ε` is at most a multiple of `r²`. -/
private lemma pg_error (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (b δ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ),
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ε ∈ Ioc (0 : ℝ) 1 → ∀ t ∈ Icc 0 (T / ε),
        0 ≤ r t ∧ ε ^ (2 * K₀ + 10) ≤ C * r t ^ 2 := by
  refine ⟨1, le_rfl, fun b δ T ε U F r hF hε t ht => ?_⟩
  have h1 : ε ^ K₀ ≤ r t := hF.r_lower t ht
  have h0 : 0 ≤ ε ^ K₀ := pow_nonneg hε.1.le _
  refine ⟨h0.trans h1, ?_⟩
  calc ε ^ (2 * K₀ + 10) ≤ ε ^ (2 * K₀) := pow_le_pow_of_le_one hε.1.le hε.2 (by omega)
    _ = (ε ^ K₀) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ r t ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 * r t ^ 2 := (one_mul _).symm

/-- The integral of `𝖩` is split into the ball and its complement, and on the ball into three terms. -/
private lemma pg_split {J h L S : Vec3 → ℝ} {s : Set Vec3} {θ : ℝ} (hs : MeasurableSet s) (hJ : Integrable J)
    (hh : IntegrableOn h s) (hL : IntegrableOn L s) (e : ∀ v, J v = (h v - θ * L v) + S v) :
    (∫ v, J v) = (∫ v in s, h v) - θ * (∫ v in s, L v) + (∫ v in s, S v) + ∫ v in sᶜ, J v := by
  have hh' : Integrable h (volume.restrict s) := hh
  have hL' : Integrable (fun v => θ * L v) (volume.restrict s) := Integrable.const_mul hL θ
  have hJ' : Integrable J (volume.restrict s) := hJ.integrableOn
  have h1 : Integrable (fun v => h v - θ * L v) (volume.restrict s) := hh'.sub hL'
  have eS : S = fun v => J v - (h v - θ * L v) := funext fun v => by linarith [e v]
  have hS : Integrable S (volume.restrict s) := by rw [eS]; exact hJ'.sub h1
  have i1 : (∫ v in s, J v) = ∫ v in s, ((h v - θ * L v) + S v) := integral_congr_ae (Eventually.of_forall e)
  have i2 : (∫ v in s, ((h v - θ * L v) + S v)) = (∫ v in s, (h v - θ * L v)) + ∫ v in s, S v := integral_add h1 hS
  have i3 : (∫ v in s, (h v - θ * L v)) = (∫ v in s, h v) - ∫ v in s, θ * L v := integral_sub hh' hL'
  have i4 : (∫ v in s, θ * L v) = θ * ∫ v in s, L v := integral_const_mul θ L
  have i5 : (∫ v in s, J v) + (∫ v in sᶜ, J v) = ∫ v, J v := integral_add_compl hs hJ
  linarith only [i1, i2, i3, i4, i5]

/-- A positive number below five positive numbers. -/
private lemma pg_min5 {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (h₄ : 0 < a₄) (h₅ : 0 < a₅) :
    ∃ a : ℝ, 0 < a ∧ a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ a₃ ∧ a ≤ a₄ ∧ a ≤ a₅ :=
  ⟨min a₁ (min a₂ (min a₃ (min a₄ a₅))), lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ h₅))), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- The sum of all bounds, only numbers. -/
private lemma pg_sum {m B θ D e w γ ε n s X L Ht S Jo C₁ C₂ C₃ C₄ Cr : ℝ} (hm : 0 < m) (hθ : m ≤ θ) (hθB : θ ≤ B) (hD : 0 ≤ D)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : ε ≤ γ) (hn : 0 ≤ n) (hs : 0 ≤ s) (hns : n ≤ Cr * s)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) (hCr : 1 ≤ Cr) (hsmall : C₂ * ε ≤ m / 8)
    (h1 : 3 / 4 * D - C₁ * ε * e - C₁ * n ≤ X + L) (h2 : Ht ≤ m / 8 * D + C₃ * ε * e + C₃ * n)
    (h3 : S ≤ m / 8 * D + C₄ * γ * (e + w) + C₄ * s + C₄ * n) (h4 : Jo ≤ C₂ * ε * (D + n + e)) :
    -(θ * X) + (Ht - θ * L + S + Jo) ≤
      -(m / 4 * D) + (B * C₁ + C₂ + C₃ + C₄) * (Cr + 1) * γ * (e + w) + (B * C₁ + C₂ + C₃ + C₄) * (Cr + 1) * s := by
  have hθ0 : 0 ≤ θ := hm.le.trans hθ
  have hB : 0 ≤ B := hθ0.trans hθB
  have hεe : 0 ≤ ε * e := mul_nonneg hε.le he
  have hG0 : ε * e ≤ γ * (e + w) := by
    have a1 : ε * e ≤ γ * e := mul_le_mul_of_nonneg_right hγ he
    have a2 : 0 ≤ γ * w := mul_nonneg (hε.le.trans hγ) hw
    linarith only [a1, a2, mul_add γ e w]
  obtain ⟨G, hG⟩ : ∃ G, G = γ * (e + w) := ⟨_, rfl⟩
  have hGn : 0 ≤ G := by linarith only [hG, hG0, hεe]
  have hBC : 0 ≤ B * C₁ := mul_nonneg hB (by linarith only [hC₁])
  obtain ⟨M, hM⟩ : ∃ M, M = B * C₁ + C₂ + C₃ + C₄ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by linarith only [hM, hBC, hC₂, hC₃, hC₄]
  have p1 : θ * (3 / 4 * D - C₁ * ε * e - C₁ * n) ≤ θ * (X + L) := mul_le_mul_of_nonneg_left h1 hθ0
  have p2 : m * D ≤ θ * D := mul_le_mul_of_nonneg_right hθ hD
  have p3 : θ * (C₁ * (ε * e + n)) ≤ B * (C₁ * (ε * e + n)) :=
    mul_le_mul_of_nonneg_right hθB (mul_nonneg (by linarith only [hC₁]) (by linarith only [hεe, hn]))
  have p4 : C₂ * ε * D ≤ m / 8 * D := mul_le_mul_of_nonneg_right hsmall hD
  have p5 : C₂ * n * ε ≤ C₂ * n * 1 := mul_le_mul_of_nonneg_left hε1 (mul_nonneg (by linarith only [hC₂]) hn)
  have p6 : (B * C₁ + C₂ + C₃) * (ε * e) ≤ (B * C₁ + C₂ + C₃) * G :=
    mul_le_mul_of_nonneg_left (hG ▸ hG0) (by linarith only [hBC, hC₂, hC₃])
  have p7 : M * n ≤ M * (Cr * s) := mul_le_mul_of_nonneg_left hns hM0
  have p8 : C₄ * s ≤ M * s := mul_le_mul_of_nonneg_right (by linarith only [hM, hBC, hC₂, hC₃]) hs
  have p9 : 0 ≤ M * Cr * G := mul_nonneg (mul_nonneg hM0 (by linarith only [hCr])) hGn
  have q0 : -(θ * X) + (Ht - θ * L + S + Jo) ≤ -(m / 4 * D) + M * G + M * n + C₄ * s := by
    rw [mul_assoc C₄ γ, ← hG] at h3
    subst hM
    have e1 : 0 ≤ m * D := mul_nonneg hm.le hD
    linarith only [p1, p2, p3, p4, p5, p6, h2, h3, h4, e1]
  have q1 : M * (Cr + 1) * γ * (e + w) = M * Cr * G + M * G := by rw [hG]; ring
  rw [← hM, q1]
  linarith only [q0, p7, p8, p9]

/-- The points of the set `𝒢`. -/
theorem point_good (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ κ₁ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ c₁ > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), entProd g ≠ ⊤ →
          (F.hat Y t x y').Near κ₁ A (ε ^ (-b)) g →
            F.iRate Y t x y' g ≤ -(c₁ * (prodψ (F.hat Y t x y').ψ g).toReal) +
              C * (ε + ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t))) * (velEnt g (F.hat Y t x y').gas + Approx.z Y ε t x y' ^ 2) +
              C * (r t * Real.sqrt (velEnt g (F.hat Y t x y').gas) + r t ^ 2) := by
  obtain ⟨m, hm, B, K', hadm⟩ := hat_adm K c C₀ q K₀
  obtain ⟨mθ, hmθ, Bθ, hθ⟩ := pg_theta K c C₀ q K₀
  obtain ⟨Cr, hCr, herr⟩ := pg_error K c C₀ q K₀
  have hη : 0 < mθ / 8 := by linarith only [hmθ]
  obtain ⟨κ1, hκ1, δ1, hδ1, A1, h1⟩ := lemma_3_3 H (B := B) hm K' q
  obtain ⟨κ2, hκ2, δ2, hδ2, A2, h2⟩ := pg_outer H K c C₀ q K₀
  obtain ⟨κ3, hκ3, δ3, hδ3, A3, h3⟩ := pg_heat H K c C₀ q K₀ hη
  obtain ⟨κ4, hκ4, δ4, hδ4, A4, h4⟩ := pg_source H K c C₀ q K₀ hη
  obtain ⟨κ5, hκ5, δ5, hδ5, A5, h5⟩ := pg_linear_int H K c C₀ q K₀
  obtain ⟨κ, hκ0, k1, k2, k3, k4, k5⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ1 ∧ κ ≤ κ2 ∧ κ ≤ κ3 ∧ κ ≤ κ4 ∧ κ ≤ κ5 :=
    pg_min5 hκ1.1 hκ2.1 hκ3.1 hκ4.1 hκ5.1
  obtain ⟨δ₀, hδ0, d1, d2, d3, d4, d5⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ1 ∧ δ₀ ≤ δ2 ∧ δ₀ ≤ δ3 ∧ δ₀ ≤ δ4 ∧ δ₀ ≤ δ5 :=
    pg_min5 hδ1.1 hδ2.1 hδ3.1 hδ4.1 hδ5.1
  refine ⟨κ, ⟨hκ0, k1.trans_lt hκ1.2⟩, δ₀, ⟨hδ0, d1.trans_lt hδ1.2⟩, A1 + A2 + A3 + A4 + A5, fun A hA => ?_⟩
  obtain ⟨b1, hb1, h1⟩ := h1 A (by omega)
  obtain ⟨b2, hb2, h2⟩ := h2 A (by omega)
  obtain ⟨b3, hb3, h3⟩ := h3 A (by omega)
  obtain ⟨b4, hb4, h4⟩ := h4 A (by omega)
  obtain ⟨b5, hb5, h5⟩ := h5 A (by omega)
  obtain ⟨b', hb', l1, l2, l3, l4, l5⟩ : ∃ b' : ℝ, 0 < b' ∧ b' ≤ b1 ∧ b' ≤ b2 ∧ b' ≤ b3 ∧ b' ≤ b4 ∧ b' ≤ b5 :=
    pg_min5 hb1 hb2 hb3 hb4 hb5
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hq2 : (0 : ℝ) < 2 * ((q : ℝ) + 1) := by linarith only [hq0]
  refine ⟨min b' (1 / (2 * ((q : ℝ) + 1))), lt_min hb' (div_pos one_pos hq2), fun b hb δ hδ => ?_⟩
  have hbb : b ≤ b' := hb.2.trans (min_le_left _ _)
  have hbq : b * q ≤ 1 / 2 := by
    have a1 : b * (2 * ((q : ℝ) + 1)) ≤ 1 := (le_div_iff₀ hq2).mp (hb.2.trans (min_le_right _ _))
    have a2 : b * (2 * ((q : ℝ) + 1)) = 2 * (b * q) + 2 * b := by ring
    linarith only [a1, a2, hb.1]
  obtain ⟨C₁, hC₁, ε1, hε1, h1⟩ := h1 b ⟨hb.1, hbb.trans l1⟩ (2 * K₀ + 10) (by omega)
  obtain ⟨C₂, hC₂, ε2, hε2, h2⟩ := h2 b ⟨hb.1, hbb.trans l2⟩ δ ⟨hδ.1, hδ.2.trans d2⟩
  obtain ⟨C₃, hC₃, ε3, hε3, h3⟩ := h3 b ⟨hb.1, hbb.trans l3⟩ δ ⟨hδ.1, hδ.2.trans d3⟩
  obtain ⟨C₄, hC₄, ε4, hε4, h4⟩ := h4 b ⟨hb.1, hbb.trans l4⟩ δ ⟨hδ.1, hδ.2.trans d4⟩
  obtain ⟨ε5, hε5, h5⟩ := h5 b ⟨hb.1, hbb.trans l5⟩ δ ⟨hδ.1, hδ.2.trans d5⟩
  obtain ⟨C₆, hC₆, ε6, hε6, h6⟩ := loc_moments (B := B) hm K' q hb.1 hbq
  obtain ⟨ε', hε', m1, m2, m3, m4, m5⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε1 ∧ ε' ≤ ε2 ∧ ε' ≤ ε3 ∧ ε' ≤ ε4 ∧ ε' ≤ ε5 :=
    pg_min5 hε1.1 hε2.1 hε3.1 hε4.1 hε5.1
  have hC₂0 : 0 < C₂ := by linarith only [hC₂]
  have hM : 1 ≤ (max Bθ 0 * C₁ + C₂ + C₃ + C₄) * (Cr + 1) := by
    have a1 : 0 ≤ max Bθ 0 * C₁ := mul_nonneg (le_max_right _ _) (by linarith only [hC₁])
    have a2 : 1 ≤ max Bθ 0 * C₁ + C₂ + C₃ + C₄ := by linarith only [a1, hC₂, hC₃, hC₄]
    exact one_le_mul_of_one_le_of_one_le a2 (by linarith only [hCr])
  refine ⟨mθ / 4, by linarith only [hmθ], (max Bθ 0 * C₁ + C₂ + C₃ + C₄) * (Cr + 1), hM, min (min ε' ε6) (mθ / 8 / C₂),
    ⟨lt_min (lt_min hε' hε6.1) (div_pos hη hC₂0), ((min_le_left _ _).trans (min_le_right _ _)).trans_lt hε6.2⟩, ?_⟩
  intro ε hε T U F r Y hF t ht x y' g hg hN
  have n1 : ε ≤ ε' := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have n2 : ε ≤ ε6 := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have n3 : C₂ * ε ≤ mθ / 8 := by
    have a1 := (le_div_iff₀ hC₂0).mp (hε.2.trans (min_le_right _ _))
    linarith only [a1, mul_comm C₂ ε]
  have n4 : ε ≤ 1 := n2.trans hε6.2.le
  have hP := hadm b δ T ε U F r Y hF t ht x y'
  have hfin : VelFin g := pg_near_fin hN
  have he : 0 ≤ velEnt g (F.hat Y t x y').gas := (h6 ε ⟨hε.1, n2⟩ δ _ hP g hfin).2.1
  obtain ⟨t1, t2⟩ := hθ b δ T ε U F r Y hF t ht x y'
  obtain ⟨r1, r2⟩ := herr b δ T ε U F r hF ⟨hε.1, n4⟩ t ht
  have g1 := h1 ε ⟨hε.1, n1.trans m1⟩ δ ⟨hδ.1, hδ.2.trans d1⟩ _ hP g (pg_near_mono k1 hN)
  have g2 := h2 ε ⟨hε.1, n1.trans m2⟩ T U F r Y hF t ht x y' g hg (pg_near_mono k2 hN)
  obtain ⟨g3, g3'⟩ := h3 ε ⟨hε.1, n1.trans m3⟩ T U F r Y hF t ht x y' g hg (pg_near_mono k3 hN)
  have g4 := h4 ε ⟨hε.1, n1.trans m4⟩ T U F r Y hF t ht x y' g hg (pg_near_mono k4 hN)
  have g5 := h5 ε ⟨hε.1, n1.trans m5⟩ T U F r Y hF t ht x y' g hg (pg_near_mono k5 hN)
  have hR : 0 ≤ ε * (ε ^ (-b)) ^ (q + 1) * Real.exp (-(c * t)) :=
    mul_nonneg (mul_nonneg hε.1.le (pow_nonneg (Real.rpow_nonneg hε.1.le _) _)) (Real.exp_pos _).le
  have hrs : 0 ≤ r t * Real.sqrt (velEnt g (F.hat Y t x y').gas) := mul_nonneg r1 (Real.sqrt_nonneg _)
  have hns : ε ^ (2 * K₀ + 10) ≤ Cr * (r t * Real.sqrt (velEnt g (F.hat Y t x y').gas) + r t ^ 2) := by
    have a1 : 0 ≤ Cr * (r t * Real.sqrt (velEnt g (F.hat Y t x y').gas)) := mul_nonneg (by linarith only [hCr]) hrs
    linarith only [a1, r2, mul_add Cr (r t * Real.sqrt (velEnt g (F.hat Y t x y').gas)) (r t ^ 2)]
  have hJ := (jRate_integral (Y := Y) hF ht x y' hfin).1
  have split := pg_split (θ := F.θ t y') (pg_ball_meas (ε ^ (-b)) g) hJ g3 g5
    (S := fun v => -(F.θ t y' * ((g v - (F.hat Y t x y').gas v) *
      (F.logRate Y t x y' g v - Q (F.hat Y t x y').gas v / (F.hat Y t x y').gas v))))
    (fun v => by rw [pg_jRate F Y t x y' g v]; ring)
  rw [pg_iRate F Y t x y' g, split]
  exact pg_sum hmθ t1 (t2.trans (le_max_left _ _)) ENNReal.toReal_nonneg he (sq_nonneg _) hε.1 n4 (by linarith only [hR])
    (pow_nonneg hε.1.le _) (add_nonneg hrs (sq_nonneg _)) hns hC₁ hC₂ hC₃ hC₄ hCr n3 g1 g3' g4 g2

end HilbertExpansion

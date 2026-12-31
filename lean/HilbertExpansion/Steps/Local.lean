-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocalExists

public import HilbertExpansion.Steps.LogMean

public import HilbertExpansion.Steps.LocalAux

public import HilbertExpansion.Steps.LocalDual

public import HilbertExpansion.Steps.LocalSplit

public import HilbertExpansion.Steps.LocalQuantOne

public import HilbertExpansion.Steps.LocalQuantTwo

import Mathlib.Tactic

@[expose] public section

/-!
# The local family: the bounds (Lemma 3.2)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private noncomputable def lbSg (q : ℕ) (G : Vec3 → ℝ) (v : Vec3) : ℝ := if 0 ≤ G v then ang v ^ (q + 4) else -(ang v ^ (q + 4))

private lemma lbSg_meas (q : ℕ) {G : Vec3 → ℝ} (hG : Measurable G) : Measurable (lbSg q G) := by
  have h : lbSg q G = fun v => if 0 ≤ G v then ang v ^ (q + 4) else -(ang v ^ (q + 4)) := rfl
  rw [h]
  exact Measurable.ite (measurableSet_le measurable_const hG) (lb_ang_meas.pow_const _) (lb_ang_meas.pow_const _).neg

private lemma lbSg_le (q : ℕ) (G : Vec3 → ℝ) (v : Vec3) : |lbSg q G v| ≤ ang v ^ (q + 4) := by
  have h4 : 0 ≤ ang v ^ (q + 4) := pow_nonneg (lb_ang_nonneg v) _
  unfold lbSg
  split_ifs with h
  · rw [abs_of_nonneg h4]
  · rw [abs_neg, abs_of_nonneg h4]

private lemma lbSg_mul (q : ℕ) (G : Vec3 → ℝ) (v : Vec3) : G v * lbSg q G v = ang v ^ (q + 4) * |G v| := by
  unfold lbSg
  split_ifs with h
  · rw [abs_of_nonneg h]
    ring
  · rw [abs_of_neg (not_le.1 h)]
    ring

private lemma lbM_nonneg (q : ℕ) (R : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ) : 0 ≤ lbM q R P g a V ϑ :=
  integral_nonneg fun v => mul_nonneg (pow_nonneg (lb_ang_nonneg v) _) (abs_nonneg _)

private lemma lb_ineq_one (H : CitedInputs) {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∃ R₁ : ℝ, ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → R₁ ≤ R → BallOrth R g (P.locGas a V ϑ) → lbM q R P g a V ϑ ≤ Cb * (R ^ (2 * q + 8))⁻¹ →
        lbM q R P g a V ϑ ≤ C * Real.sqrt t + C * ((ε * R ^ q + lbM q R P g a V ϑ) * lbM q R P g a V ϑ) +
          C * (R ^ (q + 4) * t) := by
  obtain ⟨Lg, -, hLg⟩ := lb_locGas hCb
  obtain ⟨Ca, hCa, Ra, hA⟩ := lb_dual H hCb Ct q n (q + 4) (by omega) le_rfl
  obtain ⟨Cs, hCs, hS⟩ := lb_split hCb Ct q n
  obtain ⟨Cq, hCq, Rq, hQ⟩ := lb_quant_one hCb Ct q n Ca
  have c1 := mul_nonneg (by linarith : 0 ≤ Cs) (by linarith : 0 ≤ Cq)
  have c2 := mul_nonneg (by linarith : 0 ≤ Cq) (abs_nonneg Ct)
  refine ⟨Ca + 4 * Cq + 2 * (Cs * Cq) + 2 * (Cq * |Ct|), by linarith, max Ra Rq, ?_⟩
  intro ε R t P g a V ϑ hc hp hR ho hy
  have hR0 : 0 ≤ R := zero_le_one.trans hc.one_le_R
  have ht := lb_t_nonneg hc
  obtain ⟨hFm, -⟩ := hLg P a V ϑ hc.psi_meas hc.psi_one hp
  have hGm : Measurable (lbG P g a V ϑ) := (lb_velfin hc.fin).1.sub hFm
  obtain ⟨ζ, z1, z2, z3, -, z5⟩ := hA ε R t P g a V ϑ hc hp ((le_max_left _ _).trans hR) ho (lbSg q (lbG P g a V ϑ))
    (lbSg_meas q hGm) (lbSg_le q _)
  have e0 : (∫ v in ballB R g, lbG P g a V ϑ v * lbSg q (lbG P g a V ϑ) v) = lbM q R P g a V ϑ := by
    unfold lbM
    exact integral_congr_ae (ae_of_all _ fun v => lbSg_mul q (lbG P g a V ϑ) v)
  rw [e0] at z5
  have s := hS ε R t P g a V ϑ hc hp Ca (q + 4 - 1) ζ z1 z2 z3
  obtain ⟨i1, i2, i3, i4, i5⟩ := hQ ε R t P g a V ϑ hc hp ((le_max_right _ _).trans hR) hy ζ z1 z2 z3
  have he0 : 0 ≤ ε * R ^ q := mul_nonneg hc.eps_pos.le (pow_nonneg hR0 _)
  have he1 : ε * R ^ q ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hc.one_le_R he0
    have h' := lb_eps_pow hc (k := q) (by omega)
    linarith only [h, h']
  exact lb_sum_one hCa hCs hCq (abs_nonneg Ct) (lbM_nonneg q R P g a V ϑ) (mul_nonneg (pow_nonneg hR0 _) ht)
    ((lb_pow_t hc (by omega)).trans (le_abs_self Ct)) he0 he1 (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hc.prod_le) rfl z5 s i1 i2 i3 i4 i5

private lemma lb_first (H : CitedInputs) {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∃ R₁ : ℝ, ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → R₁ ≤ R → BallOrth R g (P.locGas a V ϑ) → lbM q R P g a V ϑ ≤ Cb * (R ^ (2 * q + 8))⁻¹ →
        lbM q R P g a V ϑ ≤ C * Real.sqrt t := by
  obtain ⟨C, hC, R₁, h⟩ := lb_ineq_one H hCb Ct q n
  have hC0 : 0 < C := by linarith
  have c2 := mul_nonneg hC0.le (abs_nonneg Ct)
  refine ⟨2 * C * (1 + |Ct|), by linarith only [hC, c2], max R₁ (2 * (C * (1 + Cb))), ?_⟩
  intro ε R t P g a V ϑ hc hp hR ho hy
  have hR1 := hc.one_le_R
  have hR0 : 0 < R := by linarith
  have ht := lb_t_nonneg hc
  have hCt := hc.two_le
  have h1 := h ε R t P g a V ϑ hc hp ((le_max_left _ _).trans hR) ho hy
  refine lb_absorb_one hC (lbM_nonneg q R P g a V ϑ) ?_ ?_ h1
  · have a1 := lb_eps_pow hc (k := q) (by omega)
    have a2 : lbM q R P g a V ϑ * R ≤ Cb := by
      have hpw : 0 < R ^ (2 * q + 8) := pow_pos hR0 _
      have b1 := mul_le_mul_of_nonneg_right hy hR0.le
      have b2 : (R ^ (2 * q + 8))⁻¹ * R ≤ 1 := by
        calc (R ^ (2 * q + 8))⁻¹ * R ≤ (R ^ (2 * q + 8))⁻¹ * R ^ (2 * q + 8) :=
              mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 (by omega)) (inv_nonneg.2 hpw.le)
          _ = 1 := inv_mul_cancel₀ hpw.ne'
      have b3 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ Cb)
      linarith only [b1, b3]
    have a3 : (ε * R ^ q + lbM q R P g a V ϑ) * R ≤ 1 + Cb := by linarith only [a1, a2]
    have a4 := mul_le_mul_of_nonneg_left a3 hC0.le
    have a5 := (le_max_right _ _).trans hR
    refine le_of_mul_le_mul_right ?_ hR0
    linarith only [a4, a5]
  · have b1 : R ^ (q + 4) * Real.sqrt t ≤ |Ct| := by
      refine (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hR0.le _) (Real.sqrt_nonneg _)) (abs_nonneg Ct) two_ne_zero).1 ?_
      have e : (R ^ (q + 4) * Real.sqrt t) ^ 2 = R ^ (2 * q + 8) * t := by
        rw [mul_pow, Real.sq_sqrt ht, ← pow_mul]
        congr 2
        ring
      rw [e, sq_abs]
      have b := lb_pow_t hc (k := 2 * q + 8) (by omega)
      nlinarith only [b, hCt]
    have b2 := mul_le_mul_of_nonneg_right b1 (Real.sqrt_nonneg t)
    have b3 := Real.mul_self_sqrt ht
    calc R ^ (q + 4) * t = R ^ (q + 4) * Real.sqrt t * Real.sqrt t := by rw [mul_assoc, b3]
      _ ≤ |Ct| * Real.sqrt t := b2

/-! ### The second claim -/

private lemma lb_ineq_two (H : CitedInputs) {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n : ℕ) (C₁ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ R₁ : ℝ, ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → R₁ ≤ R → BallOrth R g (P.locGas a V ϑ) → lbM q R P g a V ϑ ≤ C₁ * Real.sqrt t →
        ∀ χ : Vec3 → ℝ, Measurable χ → (∀ v, |χ v| ≤ ang v ^ 4) → |∫ v in ballB R g, lbG P g a V ϑ v * χ v| ≤
          C * (Real.sqrt (prodψ P.ψ g).toReal * Real.sqrt (lbN (volume.restrict (ballB R g)) (P.locGas a V ϑ) χ +
            R ^ 7 * (lbJ (volume.restrict (ballB R g)) g (P.locGas a V ϑ) + t))) +
          C * (ε * R ^ (q + 4) * (lbJ (volume.restrict (ballB R g)) g (P.locGas a V ϑ) + t +
            Real.sqrt (lbY (volume.restrict (ballB R g)) g (P.locGas a V ϑ)) *
              Real.sqrt (lbN (volume.restrict (ballB R g)) (P.locGas a V ϑ) χ))) + C * (R ^ 4 * t) := by
  obtain ⟨Lg, -, hLg⟩ := lb_locGas hCb
  obtain ⟨Ca, hCa, Ra, hA⟩ := lb_dual H hCb Ct q n 4 le_rfl (by omega)
  obtain ⟨Cs, hCs, hS⟩ := lb_split hCb Ct q n
  obtain ⟨Cq, hCq, Rq, hQ⟩ := lb_quant_two hCb Ct q n C₁ Ca
  have c1 := mul_nonneg (by linarith : 0 ≤ Cs) (by linarith : 0 ≤ Cq)
  refine ⟨Ca + Cq + Cs * Cq, by linarith, max Ra Rq, ?_⟩
  intro ε R t P g a V ϑ hc hp hR ho hy χ hχ hχ4
  have hR0 : 0 ≤ R := zero_le_one.trans hc.one_le_R
  have ht := lb_t_nonneg hc
  obtain ⟨-, hF⟩ := hLg P a V ϑ hc.psi_meas hc.psi_one hp
  have hF0 : ∀ v, 0 < P.locGas a V ϑ v := fun v => (hF v).1
  obtain ⟨ζ, z1, z2, z3, z4, z5⟩ := hA ε R t P g a V ϑ hc hp ((le_max_left _ _).trans hR) ho χ hχ hχ4
  have s := hS ε R t P g a V ϑ hc hp Ca (4 - 1) ζ z1 z2 z3
  obtain ⟨i1, i2, i3, i4, i5⟩ := hQ ε R t P g a V ϑ hc hp ((le_max_right _ _).trans hR) hy ζ z1 z2 z3 _
    (lb_norm_nonneg (volume.restrict (ballB R g)) hF0 χ) z4
  have hJ0 : 0 ≤ lbJ (volume.restrict (ballB R g)) g (P.locGas a V ϑ) := integral_nonneg fun v => lbJi_nonneg hF0 v
  have htr : t ≤ R ^ 4 * t := by
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hc.one_le_R : 1 ≤ R ^ 4) ht
    linarith only [h]
  exact lb_sum_two hCs hCq hCa ht htr (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg hc.eps_pos.le (pow_nonneg hR0 _))
      (add_nonneg (add_nonneg hJ0 ht) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) rfl z5 s i1 i2 i3 i4 i5

private lemma lb_second (H : CitedInputs) {Cb : ℝ} (hCb : 1 ≤ Cb) (Ct : ℝ) (q n : ℕ) (C₁ : ℝ) :
    ∃ C ≥ (1 : ℝ), ∃ R₁ : ℝ, ∀ (ε R t : ℝ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ), LbCtx Ct q n ε R t P g →
      LbPar Cb a V ϑ → R₁ ≤ R → BallOrth R g (P.locGas a V ϑ) → lbM q R P g a V ϑ ≤ C₁ * Real.sqrt t →
        (∫ v in ballB R g, ang v * relDensity (g v) (P.locGas a V ϑ v)) ≤ C * (R ^ 7 * t) := by
  by_cases hCt : 2 ≤ Ct
  swap
  · exact ⟨1, le_rfl, 0, fun ε R t P g a V ϑ hc => absurd hc.two_le hCt⟩
  obtain ⟨L, hL, hLg⟩ := lb_locGas hCb
  obtain ⟨C, hC, R₁, hI⟩ := lb_ineq_two H hCb Ct q n C₁
  have hC0 : 0 < C := by linarith
  have hT : 0 ≤ (3 * Ct) ^ 3 := by positivity
  have hlog : 0 ≤ Real.log Ct := Real.log_nonneg (by linarith)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 13 * C ^ 2 * (1 + (3 * Ct) ^ 3) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hcW := mul_nonneg (by linarith : 0 ≤ 1 + 2 * Real.log Ct + 2 * L) hW0
  refine ⟨(1 + 2 * Real.log Ct + 2 * L) * W + Ct, by linarith, max R₁ (8 * (C * (1 + (3 * Ct) ^ 3))), ?_⟩
  intro ε R t P g a V ϑ hc hp hR ho hy
  have hR1 := hc.one_le_R
  have hR0 : 0 < R := by linarith
  have ht := lb_t_nonneg hc
  obtain ⟨hFm, hF⟩ := hLg P a V ϑ hc.psi_meas hc.psi_one hp
  obtain ⟨hgm, hg0, hgi⟩ := lb_velfin hc.fin
  have hF0 : ∀ v, 0 < P.locGas a V ϑ v := fun v => (hF v).1
  have hfinm : IsFiniteMeasure (volume.restrict (ballB R g)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    unfold ballB
    exact measure_closedBall_lt_top
  have hFi : Integrable (P.locGas a V ϑ) (volume.restrict (ballB R g)) := by
    refine (integrable_const L).mono' hFm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hF0 v)]
    exact (hF v).2.1
  have hgi' : Integrable g (volume.restrict (ballB R g)) := hgi.integrableOn
  have hS : ∀ᵐ v ∂(volume.restrict (ballB R g)), ang v ≤ 3 * Ct * R :=
    (ae_restrict_mem (lb_ball_meas R g)).mono fun v hv => lb_ang_ball hc hv
  have hsmall : 8 * (C * (ε * R ^ (q + 4) * ((1 + (3 * Ct) ^ 3) * R ^ 3))) ≤ 1 := by
    have a1 : ε * R ^ (q + 4) * R ^ 3 * R ≤ 1 := by
      have h := lb_eps_pow hc (k := q + 7) le_rfl
      have e : ε * R ^ (q + 4) * R ^ 3 * R = ε * R ^ (q + 7) * R := by ring
      rw [e]
      exact h
    have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 8 * (C * (1 + (3 * Ct) ^ 3)))
    have a3 := (le_max_right _ _).trans hR
    refine le_of_mul_le_mul_right ?_ hR0
    calc 8 * (C * (ε * R ^ (q + 4) * ((1 + (3 * Ct) ^ 3) * R ^ 3))) * R =
          8 * (C * (1 + (3 * Ct) ^ 3)) * (ε * R ^ (q + 4) * R ^ 3 * R) := by ring
      _ ≤ 8 * (C * (1 + (3 * Ct) ^ 3)) * 1 := a2
      _ ≤ 1 * R := by linarith only [a3]
  have hjy := lb_jy hgm hFm hg0 hF0 hgi' hFi hS hC (by linarith : 0 ≤ 3 * Ct) hR1
    (mul_nonneg hc.eps_pos.le (pow_nonneg hR0.le _)) ht ENNReal.toReal_nonneg hc.prod_le hsmall
    (hI ε R t P g a V ϑ hc hp ((le_max_left _ _).trans hR) ho hy)
  rw [← hW] at hjy
  obtain ⟨hKi, hKb⟩ := lb_large (ballB R g) hgm hCt (mul_nonneg (by linarith) ht) hc.large
  have hent := lb_entropy (μ := volume.restrict (ballB R g)) hCt (by linarith : 0 ≤ L) hg0 hF0 (fun v => (hF v).2.2)
    (lbJi_int hgm hFm hg0 hF0 hgi' hFi hS) (lbYi_int hgm hFm hg0 hF0 hgi' hFi hS) hKi
  have hJ0 : 0 ≤ lbJ (volume.restrict (ballB R g)) g (P.locGas a V ϑ) := integral_nonneg fun v => lbJi_nonneg hF0 v
  have hY0 : 0 ≤ lbY (volume.restrict (ballB R g)) g (P.locGas a V ϑ) := integral_nonneg fun v => lbYi_nonneg hF0 v
  have b1 := mul_le_mul_of_nonneg_left hjy (by linarith : 0 ≤ 1 + 2 * Real.log Ct + 2 * L)
  have b2 := mul_nonneg (by linarith : 0 ≤ 2 * Real.log Ct + 2 * L) hY0
  have b3 : Ct * t ≤ Ct * (R ^ 7 * t) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hR1 : 1 ≤ R ^ 7) ht
    linarith only [h]
  linarith only [hent, hKb, b1, b2, b3, hJ0]

/-- The case of the constant zero, where the Maxwellian and the gas vanish on the ball. -/
private lemma lb_zero {P : Loc} {R : ℝ} {g : Vec3 → ℝ} {V : Vec3} {ϑ : ℝ} (hg : VelFin g) (ho : BallOrth R g (P.locGas 0 V ϑ)) :
    (∫ v in ballB R g, ang v * relDensity (g v) (P.locGas 0 V ϑ v)) = 0 := by
  have hF : ∀ v, P.locGas 0 V ϑ v = 0 := fun v => by simp [Loc.locGas, lb_max_eq]
  obtain ⟨-, hg0, hgi⟩ := lb_velfin hg
  have h0 : (∫ v in ballB R g, g v) = 0 := by
    have h := ho.1
    simp only [hF, sub_zero] at h
    exact h
  have hz := (integral_eq_zero_iff_of_nonneg (fun v => hg0 v) hgi.integrableOn).1 h0
  refine integral_eq_zero_of_ae (hz.mono fun v hv => ?_)
  have hv' : g v = 0 := hv
  show ang v * relDensity (g v) (P.locGas 0 V ϑ v) = 0
  rw [hv', hF v]
  simp [relDensity]

/-- The bounds (3.6) of **Lemma 3.2** for each Maxwellian as in `local_exists`, with `l = q + 4`. No error comes from the flow. -/
theorem local_bounds (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) (Cb : ℝ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ N ≥ 1, ∃ C ≥ (1 : ℝ),
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ,
        P.Near κ₀ A (ε ^ (-b)) g → ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), Cb⁻¹ ≤ a → a ≤ Cb → ‖V‖ ≤ Cb → Cb⁻¹ ≤ ϑ → ϑ ≤ Cb →
          BallOrth (ε ^ (-b)) g (P.locGas a V ϑ) →
          (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ Cb * ((ε ^ (-b)) ^ (2 * q + 8))⁻¹ →
            (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ C * Real.sqrt (P.tt ε N g) ∧
            (∫ v in ballB (ε ^ (-b)) g, ang v * relDensity (g v) (P.locGas a V ϑ v)) ≤ C * (ε ^ (-b)) ^ 7 * P.tt ε N g := by
  by_cases hCb : 1 ≤ Cb
  · obtain ⟨κ₀, hκ₀, δ₀, hδ₀, A₀, h0⟩ := lb_context (m := m) (B := B) H hm K q
    refine ⟨κ₀, hκ₀, δ₀, hδ₀, A₀, fun A hA => ?_⟩
    obtain ⟨b₀, hb₀, h0⟩ := h0 A hA
    refine ⟨b₀, hb₀, fun b hb N hN => ?_⟩
    obtain ⟨Ct, n, ε₁, hε₁, h0⟩ := h0 b hb N hN
    obtain ⟨C₁, hC₁, R₁, h1⟩ := lb_first H hCb Ct q n
    obtain ⟨C₂, hC₂, R₂, h2⟩ := lb_second H hCb Ct q n C₁
    obtain ⟨ε₂, hε₂, hlarge⟩ := R_large hb.1 (max R₁ R₂)
    refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), min ε₁ ε₂, ⟨lt_min hε₁.1 hε₂.1, (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
    intro ε hε δ hδ P hP g hg a V ϑ g1 g2 g3 g4 g5 ho hy
    have hc := h0 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ δ hδ P hP g hg
    have hR := hlarge ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
    have hp : LbPar Cb a V ϑ := ⟨g1, g2, g3, g4, g5⟩
    have ht := lb_t_nonneg hc
    have f1 := h1 ε (ε ^ (-b)) (P.tt ε N g) P g a V ϑ hc hp ((le_max_left _ _).trans hR) ho hy
    have f2 := h2 ε (ε ^ (-b)) (P.tt ε N g) P g a V ϑ hc hp ((le_max_right _ _).trans hR) ho f1
    refine ⟨le_trans f1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), ?_⟩
    rw [mul_assoc]
    refine f2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (pow_nonneg ?_ _) ht))
    exact Real.rpow_nonneg hε.1.le _
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, 0, fun A _ =>
      ⟨1, one_pos, fun b _ N _ => ⟨1, le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩⟩
    intro ε hε δ hδ P hP g hg a V ϑ g1 g2 g3 g4 g5 ho hy
    have hCb0 : Cb = 0 := by
      have h0 : 0 ≤ Cb := (norm_nonneg V).trans g3
      rcases h0.eq_or_lt with h | h
      · exact h.symm
      · exfalso
        have hlt : Cb < 1 := not_le.1 hCb
        have hinv : 1 < Cb⁻¹ := (one_lt_inv₀ h).2 hlt
        linarith
    have ha : a = 0 := by
      rw [hCb0, inv_zero] at g1
      rw [hCb0] at g2
      exact le_antisymm g2 g1
    rw [hCb0, zero_mul] at hy
    rw [ha] at ho hy ⊢
    refine ⟨hy.trans (mul_nonneg zero_le_one (Real.sqrt_nonneg _)), ?_⟩
    rw [lb_zero hg.fin ho]
    exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg (Real.rpow_nonneg hε.1.le _) _)) (lb_tt_nonneg hε.1.le N g)

end HilbertExpansion

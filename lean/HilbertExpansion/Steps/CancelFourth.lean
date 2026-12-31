-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelQuot

public import GasFollowsEuler.Steps.EntropyCutoffAuxD

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: from the local family to the reference, the second order
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma cu_exp (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * (1 + Real.exp x) := by
  have h0 := Real.add_one_le_exp x
  have hE := Real.exp_pos x
  rw [abs_of_nonneg (by linarith)]
  rcases le_total 0 x with h | h
  · have h1 := exp_rem_le h
    linarith only [h1, sq_nonneg x]
  · have h2 := mul_nonneg (sq_nonneg x) hE.le
    rcases le_total (-1) x with h' | h'
    · have h1 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨h', by linarith⟩))
      linarith only [h1, h2]
    · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h
      nlinarith only [h1, h2, h']

/-- The logarithm of a Maxwellian is a collision invariant. -/
private lemma cu_inv {a ϑ : ℝ} (ha : 0 < a) (hϑ : 0 < ϑ) (V v w : Vec3) (σ : Sphere2) :
    ErrDenseAux.logM a V ϑ (vPost v w σ.1) + ErrDenseAux.logM a V ϑ (wPost v w σ.1) =
      ErrDenseAux.logM a V ϑ v + ErrDenseAux.logM a V ϑ w := by
  have h := maxwellian_mul_post a ϑ V v w σ
  rw [ErrDenseAux.exp_logM ha hϑ, ErrDenseAux.exp_logM ha hϑ, ErrDenseAux.exp_logM ha hϑ, ErrDenseAux.exp_logM ha hϑ,
    ← Real.exp_add, ← Real.exp_add] at h
  exact Real.exp_injective h

private lemma cu_meas (a : ℝ) (V : Vec3) (ϑ : ℝ) : Measurable (ErrDenseAux.logM a V ϑ) := by
  unfold ErrDenseAux.logM
  fun_prop

/-- A collision invariant with quadratic growth is orthogonal to `Q(h, h)`. -/
private lemma cu_zero {h p : Vec3 → ℝ} (hh : VelFin h) (hp : Measurable p) {M : ℝ} (hM : 0 ≤ M) (hpM : ∀ v, |p v| ≤ M * ang v ^ 2)
    (hinv : ∀ (v w : Vec3) (σ : Sphere2), p (vPost v w σ.1) + p (wPost v w σ.1) = p v + p w) :
    Integrable (fun v => p v * Q h v) ∧ (∫ v, p v * Q h v) = 0 := by
  obtain ⟨s, hs, W, hW, hadm⟩ := hh.adm
  obtain ⟨h1, _, h3⟩ := integral_mul_Q_eq_quarter hs (zero_le_one.trans hW) hM hadm.meas hp hadm.nonneg hadm.bound hpM
  refine ⟨h1, ?_⟩
  rw [h3]
  have e : (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ *
      (p q.1.1 + p q.1.2 - p (vPost q.1.1 q.1.2 q.2.1) - p (wPost q.1.1 q.1.2 q.2.1)) *
      (h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1) - h q.1.1 * h q.1.2)) = fun _ => 0 := by
    funext q
    have := hinv q.1.1 q.1.2 q.2
    have h0 : p q.1.1 + p q.1.2 - p (vPost q.1.1 q.1.2 q.2.1) - p (wPost q.1.1 q.1.2 q.2.1) = 0 := by linarith
    rw [h0, mul_zero, zero_mul]
  rw [e, integral_zero, mul_zero]

/-- From `F_b` to `F̂`, the part of the second order in the parameters. -/
theorem cn_fourth {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) (Cb Kn C2 C4 : ℝ) {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (δ : ℝ) (P : Loc), P.Adm m B K q b δ ε → ∀ (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ),
      CnData Cb Kn C2 C4 q b ε N P g a V ϑ →
        Integrable (fun v => (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)) (volume.restrict (ballB (ε ^ (-b)) g)) ∧
        |∫ v in ballB (ε ^ (-b)) g, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)| ≤
          C * (ε * velEnt g P.gas + ε ^ N) := by
  by_cases hCb : 1 ≤ Cb
  swap
  · exact ⟨1, le_rfl, fun ε _ δ P _ g a V ϑ D => absurd D.one_le_Cb hCb⟩
  by_cases hKn : 1 ≤ Kn
  swap
  · exact ⟨1, le_rfl, fun ε _ δ P _ g a V ϑ D => absurd D.one_le_Kn hKn⟩
  obtain ⟨Λ, hΛ, hbox1, hbox2⟩ := cq_box hm B hCb
  obtain ⟨C₁, hC₁, hdiff⟩ := cq_diff K q
  obtain ⟨L₁, hL₁, hmom1⟩ := bd_F hΛ (q + 1)
  obtain ⟨L₂, hL₂, hmom2⟩ := bd_F hΛ (q + 5)
  obtain ⟨k, hk⟩ := exists_nat_ge ((N : ℝ) / b)
  obtain ⟨L₃, hL₃, hmom3⟩ := bd_F hΛ (q + 1 + k)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (Kn * (1 + Kn)) ^ k := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = 8 * C₁ * L₁ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hz1 : 0 ≤ 162 * Λ ^ 8 * Cb ^ 2 * X * L₂ := by positivity
  have hz2 : 0 ≤ 2 * X * κ * L₃ := by positivity
  refine ⟨162 * Λ ^ 8 * Cb ^ 2 * X * L₂ + 2 * X * κ * L₃ + 1, by linarith, fun ε hε δ P hP g a V ϑ D => ?_⟩
  have hd : ∀ z, |cnD P.ψ z| ≤ 1 / 2 := fun z => D.half z.1.1 z.1.2 z.2
  have hb1 := hdiff ε hε b hb m B δ P hP
  have hp : ErrDenseAux.ParBox Λ a V ϑ := hbox2 a V ϑ ⟨D.a_lo, D.a_hi, D.V_le, D.t_lo, D.t_hi⟩
  have hp' := hbox1 P.S hP.box
  have hΛ0 : 0 < Λ⁻¹ := by positivity
  have ha := hΛ0.trans_le hp.ρ_ge
  have hϑ := hΛ0.trans_le hp.θ_ge
  have ha' := hΛ0.trans_le hp'.ρ_ge
  have hϑ' := hΛ0.trans_le hp'.θ_ge
  have hD0 : 0 ≤ C₁ * ε := mul_nonneg (by linarith) hε.1.le
  have q2 := cq_quot hP.meas D.psi hd (P.S.u • e1) ha' hϑ'
  rw [← cq_gas P] at q2
  have fF := cn_fine_loc (P := P) V ha hϑ hP.meas D.psi
  have fH := cn_fine_loc (P := P) (P.S.u • e1) ha' hϑ' hP.meas D.psi
  rw [← cq_gas P] at fH
  have hF0 := cn_loc_pos P V ha hϑ
  have hH0 := cn_loc_pos P (P.S.u • e1) ha' hϑ'
  rw [← cq_gas P] at hH0
  obtain ⟨iF1, _⟩ := hmom1 P a V ϑ hp hP.meas D.psi
  obtain ⟨iH1, eH1⟩ := hmom1 P P.S.ρ (P.S.u • e1) P.S.θ hp' hP.meas D.psi
  obtain ⟨iF2, eF2⟩ := hmom2 P a V ϑ hp hP.meas D.psi
  obtain ⟨iH2, eH2⟩ := hmom2 P P.S.ρ (P.S.u • e1) P.S.θ hp' hP.meas D.psi
  obtain ⟨iF3, eF3⟩ := hmom3 P a V ϑ hp hP.meas D.psi
  obtain ⟨iH3, eH3⟩ := hmom3 P P.S.ρ (P.S.u • e1) P.S.θ hp' hP.meas D.psi
  rw [← cq_gas P] at iH1 eH1 iH2 eH2 iH3 eH3
  have hvf : VelFin P.gas := (loc_gas_facts hm hP.box hP.meas fun v => (D.psi v).trans (by norm_num)).1
  -- the kernel
  have key : ∀ v, |Q P.gas v / P.gas v| ≤ X * ε * ang v ^ (q + 1) := by
    intro v
    have iH' : Integrable fun v => ang v ^ (q + 1) * |P.gas v| :=
      iH1.congr (Filter.Eventually.of_forall fun v => by simp only [abs_of_pos (hH0 v)])
    have eH' : (∫ v, ang v ^ (q + 1) * |P.gas v|) ≤ L₁ :=
      le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun v => by simp only [abs_of_pos (hH0 v)])) eH1
    have j2 := (cq_kernel hP.meas hd fH.meas hD0 hb1 iH' v).2
    rw [q2]
    have k2 : 0 ≤ 8 * (C₁ * ε) * ang v ^ (q + 1) := mul_nonneg (by linarith) (pow_nonneg (ang_pos v).le _)
    have k3 := mul_le_mul_of_nonneg_left eH' k2
    rw [hX]
    linarith only [j2, k3]
  have hXε : 0 ≤ X * ε := mul_nonneg hX0 hε.1.le
  have mQ : Measurable fun v => Q P.gas v := ec_Q_meas_vel fH.meas
  have mf : Measurable fun v => (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v) := (fF.meas.sub fH.meas).mul (mQ.div fH.meas)
  have hf1 : ∀ v, ‖(P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)‖ ≤
      X * ε * (ang v ^ (q + 1) * P.locGas a V ϑ v + ang v ^ (q + 1) * P.gas v) := fun v => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have k1 : |P.locGas a V ϑ v - P.gas v| ≤ P.locGas a V ϑ v + P.gas v :=
      abs_le.2 ⟨by linarith [hF0 v, hH0 v], by linarith [hF0 v, hH0 v]⟩
    have k2 := mul_le_mul k1 (key v) (abs_nonneg _) (by linarith [hF0 v, hH0 v])
    linarith only [k2]
  have iff : Integrable fun v => (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v) :=
    ((iF1.add iH1).const_mul (X * ε)).mono' mf.aestronglyMeasurable (Filter.Eventually.of_forall hf1)
  have hS : MeasurableSet (ballB (ε ^ (-b)) g) := lb_ball_meas _ _
  refine ⟨iff.integrableOn, ?_⟩
  -- the exponent
  obtain ⟨p, hpd⟩ : ∃ p : Vec3 → ℝ, p = fun v => ErrDenseAux.logM a V ϑ v - ErrDenseAux.logM P.S.ρ (P.S.u • e1) P.S.θ v := ⟨_, rfl⟩
  obtain ⟨ς, hς⟩ : ∃ ς, ς = ErrDenseAux.parDist a V ϑ P.S.ρ (P.S.u • e1) P.S.θ := ⟨_, rfl⟩
  have hς0 : 0 ≤ ς := by rw [hς]; exact ErrDenseAux.parDist_nonneg _ _ _ _ _ _
  have hς1 : ς ^ 2 ≤ Cb ^ 2 * velEnt g P.gas := by
    have k1 : ς ≤ Cb * Real.sqrt (velEnt g P.gas) := by rw [hς]; exact D.par
    have k2 := pow_le_pow_left₀ hς0 k1 2
    rwa [mul_pow, Real.sq_sqrt D.ent_nonneg] at k2
  have hpb : ∀ v, |p v| ≤ 9 * Λ ^ 4 * ς * ang v ^ 2 := fun v => by
    rw [hpd, hς]
    exact ErrDenseAux.logM_sub_le hΛ hp hp' v
  have hpm : Measurable p := by
    rw [hpd]
    exact (cu_meas _ _ _).sub (cu_meas _ _ _)
  have hpi : ∀ (v w : Vec3) (σ : Sphere2), p (vPost v w σ.1) + p (wPost v w σ.1) = p v + p w := fun v w σ => by
    rw [hpd]
    have k1 := cu_inv ha hϑ V v w σ
    have k2 := cu_inv ha' hϑ' (P.S.u • e1) v w σ
    show ErrDenseAux.logM a V ϑ (vPost v w σ.1) - ErrDenseAux.logM P.S.ρ (P.S.u • e1) P.S.θ (vPost v w σ.1) +
      (ErrDenseAux.logM a V ϑ (wPost v w σ.1) - ErrDenseAux.logM P.S.ρ (P.S.u • e1) P.S.θ (wPost v w σ.1)) = _
    linarith only [k1, k2]
  have hFH : ∀ v, P.locGas a V ϑ v = P.gas v * Real.exp (p v) := fun v => by
    have k1 : P.locGas a V ϑ v = maxwellian a V ϑ v * Real.exp (P.ψ v) := rfl
    have k2 : P.gas v = maxwellian P.S.ρ (P.S.u • e1) P.S.θ v * Real.exp (P.ψ v) := rfl
    rw [k1, k2, ErrDenseAux.exp_logM ha hϑ, ErrDenseAux.exp_logM ha' hϑ', ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hpd]
    congr 1
    ring
  obtain ⟨iz, ez⟩ := cu_zero hvf hpm (by positivity : 0 ≤ 9 * Λ ^ 4 * ς) hpb hpi
  -- the integral over all velocities
  have hall : |∫ v, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)| ≤ 162 * Λ ^ 8 * Cb ^ 2 * X * L₂ * (ε * velEnt g P.gas) := by
    have e1 : (∫ v, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)) =
        ∫ v, ((P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v) - p v * Q P.gas v) := by
      have := integral_sub iff iz
      rw [ez, sub_zero] at this
      exact this.symm
    rw [e1, ← Real.norm_eq_abs]
    have hZ : 0 ≤ 81 * Λ ^ 8 * ς ^ 2 * (X * ε) := by positivity
    have hle : ∀ v, ‖(P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v) - p v * Q P.gas v‖ ≤
        81 * Λ ^ 8 * ς ^ 2 * (X * ε) * (ang v ^ (q + 5) * P.locGas a V ϑ v + ang v ^ (q + 5) * P.gas v) := fun v => by
      have hH := hH0 v
      have k0 : Q P.gas v = P.gas v * (Q P.gas v / P.gas v) := (mul_div_cancel₀ _ hH.ne').symm
      obtain ⟨y, hy⟩ : ∃ y, y = Q P.gas v / P.gas v := ⟨_, rfl⟩
      have ky := key v
      rw [← hy] at k0 ky ⊢
      have k1 : (P.locGas a V ϑ v - P.gas v) * y - p v * Q P.gas v = (Real.exp (p v) - 1 - p v) * (P.gas v * y) := by
        rw [k0, hFH v]
        ring
      rw [k1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hH]
      have k2 := cu_exp (p v)
      have k3 : p v ^ 2 ≤ 81 * Λ ^ 8 * ς ^ 2 * ang v ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hpb v) 2
        rw [sq_abs] at this
        refine this.trans (le_of_eq ?_)
        ring
      have hE := Real.exp_pos (p v)
      have k4 : |Real.exp (p v) - 1 - p v| ≤ 81 * Λ ^ 8 * ς ^ 2 * ang v ^ 4 * (1 + Real.exp (p v)) :=
        k2.trans (mul_le_mul_of_nonneg_right k3 (by linarith))
      have k5 := mul_le_mul k4 (mul_le_mul_of_nonneg_left ky hH.le) (mul_nonneg hH.le (abs_nonneg _)) ((abs_nonneg _).trans k4)
      refine k5.trans (le_of_eq ?_)
      rw [hFH v]
      ring
    refine (norm_integral_le_of_norm_le ((iF2.add iH2).const_mul _) (Filter.Eventually.of_forall hle)).trans ?_
    have e2 : (∫ v, 81 * Λ ^ 8 * ς ^ 2 * (X * ε) * (ang v ^ (q + 5) * P.locGas a V ϑ v + ang v ^ (q + 5) * P.gas v)) =
        81 * Λ ^ 8 * ς ^ 2 * (X * ε) * ((∫ v, ang v ^ (q + 5) * P.locGas a V ϑ v) + ∫ v, ang v ^ (q + 5) * P.gas v) :=
      (integral_const_mul _ _).trans (congrArg (fun x => 81 * Λ ^ 8 * ς ^ 2 * (X * ε) * x) (integral_add iF2 iH2))
    refine le_of_eq_of_le e2 ?_
    have k6 := mul_le_mul_of_nonneg_left (add_le_add eF2 eH2) hZ
    have k7 : 0 ≤ 162 * Λ ^ 8 * (X * ε) * L₂ := by positivity
    have k8 := mul_le_mul_of_nonneg_left hς1 k7
    linarith only [k6, k8]
  -- the tail
  have htail : |∫ v in (ballB (ε ^ (-b)) g)ᶜ, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)| ≤ 2 * X * κ * L₃ * ε ^ N := by
    have hεN : 0 ≤ ε ^ N := pow_nonneg hε.1.le N
    have hR1 := one_le_R hb.le hε
    have hN : 1 ≤ ε ^ N * (ε ^ (-b)) ^ k := by
      rw [eps_R_pow hε.1]
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2 ?_
      have := (div_le_iff₀ hb).1 hk
      linarith
    have hZ : 0 ≤ X * κ * ε ^ N := by positivity
    have i3 : Integrable fun v => X * κ * ε ^ N * (ang v ^ (q + 1 + k) * P.locGas a V ϑ v + ang v ^ (q + 1 + k) * P.gas v) :=
      (iF3.add iH3).const_mul _
    have n3 : ∀ v, 0 ≤ ang v ^ (q + 1 + k) * P.locGas a V ϑ v + ang v ^ (q + 1 + k) * P.gas v := fun v =>
      add_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le _) (hF0 v).le) (mul_nonneg (pow_nonneg (ang_pos v).le _) (hH0 v).le)
    have hle : ∀ᵐ v ∂(volume.restrict (ballB (ε ^ (-b)) g)ᶜ), ‖(P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)‖ ≤
        X * κ * ε ^ N * (ang v ^ (q + 1 + k) * P.locGas a V ϑ v + ang v ^ (q + 1 + k) * P.gas v) := by
      refine (ae_restrict_iff' hS.compl).2 (Filter.Eventually.of_forall fun v hv => (hf1 v).trans ?_)
      have h6 : (ε ^ (-b)) ^ k ≤ κ * ang v ^ k := by
        rw [hκ, ← mul_pow]
        exact pow_le_pow_left₀ (by linarith) (bd_out hKn (by linarith : 0 < ε ^ (-b)) D.rad_lo D.cen hv).2 k
      have h7 : 1 ≤ κ * ε ^ N * ang v ^ k := by
        have := mul_le_mul_of_nonneg_left h6 hεN
        linarith only [this, hN]
      have h8 : ε ≤ κ * ε ^ N * ang v ^ k := hε.2.trans h7
      have h9 : 0 ≤ X * (ang v ^ (q + 1) * P.locGas a V ϑ v + ang v ^ (q + 1) * P.gas v) :=
        mul_nonneg hX0 (add_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le _) (hF0 v).le) (mul_nonneg (pow_nonneg (ang_pos v).le _) (hH0 v).le))
      have h10 := mul_le_mul_of_nonneg_right h8 h9
      have h11 : X * κ * ε ^ N * (ang v ^ (q + 1 + k) * P.locGas a V ϑ v + ang v ^ (q + 1 + k) * P.gas v) =
          κ * ε ^ N * ang v ^ k * (X * (ang v ^ (q + 1) * P.locGas a V ϑ v + ang v ^ (q + 1) * P.gas v)) := by
        rw [pow_add (ang v) (q + 1) k]
        ring
      rw [h11]
      linarith only [h10]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i3.integrableOn hle).trans ?_
    refine (setIntegral_le_integral i3 (Filter.Eventually.of_forall fun v => mul_nonneg hZ (n3 v))).trans ?_
    have e2 : (∫ v, X * κ * ε ^ N * (ang v ^ (q + 1 + k) * P.locGas a V ϑ v + ang v ^ (q + 1 + k) * P.gas v)) =
        X * κ * ε ^ N * ((∫ v, ang v ^ (q + 1 + k) * P.locGas a V ϑ v) + ∫ v, ang v ^ (q + 1 + k) * P.gas v) :=
      (integral_const_mul _ _).trans (congrArg (fun x => X * κ * ε ^ N * x) (integral_add iF3 iH3))
    refine le_of_eq_of_le e2 ?_
    have k6 := mul_le_mul_of_nonneg_left (add_le_add eF3 eH3) hZ
    linarith only [k6]
  have hsplit := integral_add_compl hS iff
  have hsplit' : (∫ v in ballB (ε ^ (-b)) g, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)) =
      (∫ v, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)) -
        ∫ v in (ballB (ε ^ (-b)) g)ᶜ, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v) := by
    linarith only [hsplit]
  rw [hsplit']
  refine (abs_sub _ _).trans ?_
  have w1 : 0 ≤ ε * velEnt g P.gas := mul_nonneg hε.1.le D.ent_nonneg
  have w2 : 0 ≤ ε ^ N := pow_nonneg hε.1.le N
  have w3 := mul_nonneg hz2 w1
  have w4 := mul_nonneg hz1 w2
  linarith only [hall, htail, w1, w2, w3, w4]

end HilbertExpansion

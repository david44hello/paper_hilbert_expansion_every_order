-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomNearAuxC

public import GasFollowsEuler.Steps.ProfileAux

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # The nonlinear homogeneous equation near the Maxwellian

The bound on a bounded time interval and the conservation of the moments come from the solution on the torus
that `near_bounded_window` constructs; it agrees with the given solution. -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open GasFollowsEuler.Profile (VelSol)

open scoped ENNReal Topology

private lemma ae_phase {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) : ∀ᵐ z : NearPhase, P z.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

private lemma ae_vel {P : Vec3 → Prop} (h : ∀ᵐ z : NearPhase, P z.2) : ∀ᵐ v : Vec3, P v := by
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod (μ := (volume : Measure Torus3)) h).exists
  exact hx

private lemma std_moments : Integrable stdGas ∧ Integrable (fun v => stdGas v • v) ∧
    Integrable (fun v => ‖v‖ ^ 2 * stdGas v) ∧ (∫ v, stdGas v) = 1 ∧ (∫ v, stdGas v • v) = 0 ∧
    (∫ v, ‖v‖ ^ 2 * stdGas v) = 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := near_maxwellian_moments one_pos one_pos (0 : Vec3)
  have hm0 : (∫ v, stdGas v) = 1 := integral_maxwellian one_pos (0 : Vec3)
  have hm1 : (∫ v, stdGas v • v) = (1 : ℝ) • (0 : Vec3) := integral_maxwellian_smul one_pos (0 : Vec3)
  refine ⟨h0, h1, h2, hm0, by rw [hm1, smul_zero], ?_⟩
  have h3' : (∫ v, ‖v‖ ^ 2 * stdGas v) = 1 * (‖(0 : Vec3)‖ ^ 2 + 3 * 1) := h3
  rw [h3']; norm_num

lemma zm_iff {g : Vec3 → ℝ}
    (hg : Integrable g ∧ Integrable (fun v => g v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ZM (fun v => g v - stdGas v) ↔ (∫ v, g v) = 1 ∧ (∫ v, g v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * g v) = 3 := by
  obtain ⟨i0, i1, i2, m0, m1, m2⟩ := std_moments
  have e0 : ∫ v, (g v - stdGas v) = (∫ v, g v) - 1 := by rw [integral_sub hg.1 i0, m0]
  have e1 : ∫ v, (g v - stdGas v) • v = ∫ v, g v • v := by
    simp only [sub_smul]
    rw [integral_sub hg.2.1 i1, m1, sub_zero]
  have e2 : ∫ v, ‖v‖ ^ 2 * (g v - stdGas v) = (∫ v, ‖v‖ ^ 2 * g v) - 3 := by
    simp only [mul_sub]
    rw [integral_sub hg.2.2 i2, m2]
  unfold ZM
  rw [e0, e1, e2, sub_eq_zero, sub_eq_zero]

/-! ### The bound on a bounded time interval -/

set_option maxHeartbeats 1000000 in
/-- Two solutions on the torus with the same datum agree on a bounded time interval. -/
private lemma torus_unique (H : CitedInputs) {p T P : ℝ} (hp : 6 < p) (hT : 0 ≤ T) (hP : 0 ≤ P)
    {F k : ℝ → NearPhase → ℝ} (hFm : Measurable (Function.uncurry F)) (hkm : Measurable (Function.uncurry k))
    (hFn : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ F s z) (hkn : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ k s z)
    (hFb : ∀ s ∈ Icc 0 T, ∀ᵐ z : NearPhase, ang z.2 ^ p * |F s z| ≤ P)
    (hkb : ∀ s ∈ Icc 0 T, ∀ᵐ z : NearPhase, ang z.2 ^ p * |k s z| ≤ P)
    (hFc : ∀ᵐ z : NearPhase, ∀ s ∈ Icc 0 T, NearChar F z s) (hkc : ∀ᵐ z : NearPhase, ∀ s ∈ Icc 0 T, NearChar k z s)
    (h0 : F 0 =ᵐ[volume] k 0) : ∀ t ∈ Icc 0 T, F t =ᵐ[volume] k t := by
  obtain ⟨Cq, hCq, hstab⟩ := lem_L1stab H.gainLoss p hp
  have hchar : ∀ {f : ℝ → NearPhase → ℝ} {z : NearPhase} {s : ℝ}, NearChar f z s →
      f s (shift3D s z) = f 0 z + ∫ r in (0 : ℝ)..s, Q (fun u => f r ((shift3D r z).1, u)) z.2 := by
    intro f z s h
    exact h.2
  have hle := hstab T P hT hP F k hFm hkm (fun s hs z => ⟨hFn s hs z, hkn s hs z⟩)
    (fun s hs => ⟨near_sup_of_ae_bound (hFb s hs), near_sup_of_ae_bound (hkb s hs)⟩)
    (by
      filter_upwards [hFc, hkc] with z h1 h2 s hs
      exact ⟨hchar (h1 s hs), hchar (h2 s hs)⟩)
  have h00 : (∫ z : NearPhase, ang z.2 ^ 2 * |F 0 z - k 0 z|) = 0 := by
    have e : (fun z : NearPhase => ang z.2 ^ 2 * |F 0 z - k 0 z|) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h0] with z hz
      rw [hz]; simp
    rw [integral_congr_ae e]; simp
  intro t ht
  have h1 := hle t ht
  rw [h00, mul_zero] at h1
  let D : NearPhase → ℝ := fun z => ang z.2 ^ 2 * |F t z - k t z|
  have hD0 (z : NearPhase) : 0 ≤ D z := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hFtm : Measurable (F t) := hFm.comp (measurable_const.prodMk measurable_id)
  have hktm : Measurable (k t) := hkm.comp (measurable_const.prodMk measurable_id)
  have hDm : Measurable D :=
    ((measurable_ang.comp measurable_snd).pow_const (2 : ℕ)).mul
      (continuous_abs.measurable.comp (hFtm.sub hktm))
  obtain ⟨hWi, _⟩ := near_lift_integral nearWeight (by unfold nearWeight; fun_prop) nearWeight_integrable
  have hDi : Integrable D := by
    apply (hWi.const_mul (P + P)).mono' hDm.aestronglyMeasurable
    filter_upwards [hFb t ht, hkb t ht] with z hz hz'
    have hdiff : ang z.2 ^ p * |F t z - k t z| ≤ P + P := by
      have h2 := mul_le_mul_of_nonneg_left (abs_sub (F t z) (k t z)) (Real.rpow_nonneg (ang_pos z.2).le p)
      rw [mul_add] at h2
      exact h2.trans (add_le_add hz hz')
    change ‖D z‖ ≤ (P + P) * nearWeight z.2
    rw [Real.norm_of_nonneg (hD0 z)]
    unfold D
    rw [mul_comm]
    exact near_perturbation_weight hp (add_nonneg hP hP) z.2 _ hdiff
  have hzero : (∫ z, D z) = 0 := le_antisymm h1 (integral_nonneg hD0)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hD0 hDi).mp hzero] with z hz
  change ang z.2 ^ 2 * |F t z - k t z| = 0 at hz
  have hw : ang z.2 ^ 2 ≠ 0 := (sq_pos_of_pos (ang_pos z.2)).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw))

set_option maxHeartbeats 800000 in
private lemma apriori (H : CitedInputs) {p : ℝ} (hp : 6 < p) {T : ℝ} (hT : 0 < T) :
    ∃ B ≥ (1 : ℝ), ∃ r > (0 : ℝ), ∀ (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ), VelSol p φ g₀ →
      ZM (fun v => φ 0 v - stdGas v) → ∀ d ∈ Ioc 0 r, (∀ᵐ v : Vec3, ang v ^ p * |φ 0 v - stdGas v| ≤ d) →
      ∀ t ∈ Icc 0 T, (∀ᵐ v : Vec3, ang v ^ p * |φ t v - stdGas v| ≤ B * d) ∧ ZM (fun v => φ t v - stdGas v) := by
  have hZ4 := H.gainLoss
  obtain ⟨B, r, hB, hr, hsolve⟩ := near_bounded_window hZ4 H.carleman p 1 1 0 hp one_pos one_pos T hT
  obtain ⟨W, hW, hWb⟩ := hom_std_bound p (by linarith)
  refine ⟨B, hB, r, hr, ?_⟩
  intro φ g₀ hφ hz0 d hd h0
  have hB0 : 0 ≤ B := by linarith
  have hd0 := hd.1
  have hφm : ∀ s, Measurable (φ s) := fun s => hφ.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  obtain ⟨Wt, hWt0, hWt⟩ := hφ.bounded T hT.le
  have hφb : ∀ s ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |φ s v| ≤ Wt := fun s hs =>
    (hom_velNorm_iff hWt0 (φ s)).mp (hWt s hs)
  have hφi : ∀ s ∈ Icc 0 T, Integrable (φ s) ∧ Integrable (fun v => φ s v • v) ∧
      Integrable (fun v => ‖v‖ ^ 2 * φ s v) := fun s hs => int_moments (by linarith) (hφm s) (hφb s hs)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let F : ℝ → NearPhase → ℝ := fun s z => φ s z.2
  have hFm : Measurable (Function.uncurry F) :=
    hφ.meas.comp (by fun_prop : Measurable fun q : ℝ × NearPhase => (q.1, q.2.2))
  -- moments of the datum
  have hz := (zm_iff (hφi 0 h0T)).mp hz0
  have hmom : HasMoments3D (F 0) 1 0 1 := by
    refine ⟨one_pos, one_pos, ?_, ?_, ?_⟩
    · exact (near_lift_integral (φ 0) (hφm 0) (hφi 0 h0T).1).2.trans hz.1
    · rw [smul_zero]
      exact (near_lift_integral (fun v => φ 0 v • v) ((hφm 0).smul measurable_id) (hφi 0 h0T).2.1).2.trans hz.2.1
    · refine (near_lift_integral (fun v => ‖v‖ ^ 2 * φ 0 v) ((measurable_norm.pow_const 2).mul (hφm 0))
        (hφi 0 h0T).2.2).2.trans (hz.2.2.trans ?_)
      norm_num
  have herr : nearError p (maxwellian 1 0 1) (F 0) ≤ ENNReal.ofReal d :=
    near_sup_of_ae_bound (f := fun z => F 0 z - maxwellian 1 0 1 z.2) (ae_phase h0)
  obtain ⟨a, ha, haz, hab, han, hae, _⟩ := near_normalize_data hp hd0.le (F 0)
    ((hφm 0).comp measurable_snd) (fun z => hφ.nonneg 0 le_rfl z.2) hmom herr
  obtain ⟨h, hprof⟩ := hsolve 1 0 1 one_pos one_pos (fun v => by
    simp only [sub_self, abs_zero, mul_zero]; exact hr.le) d hd a ha haz hab han
  obtain ⟨hhm, hh0, _, hhb, hhn, hhc⟩ := hprof
  let k : ℝ → NearPhase → ℝ := fun s => nearState (maxwellian 1 0 1) d (h s)
  have hkm : Measurable (Function.uncurry k) :=
    (hom_std_cont.measurable.comp measurable_snd.snd).add (measurable_const.mul hhm)
  have hkb : ∀ s ∈ Icc 0 T, ∀ z, ang z.2 ^ p * |k s z| ≤ W + d * B := by
    intro s hs z
    have h1 : |k s z| ≤ |stdGas z.2| + d * |h s z| := by
      have := abs_add_le (stdGas z.2) (d * h s z)
      rwa [abs_mul, abs_of_pos hd0] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (ang_pos z.2).le p)
    have h3 : ang z.2 ^ p * |stdGas z.2| ≤ W := by
      rw [abs_of_pos (hom_std_pos _)]; exact hom_unweight.mpr (hWb _)
    have h4 := mul_le_mul_of_nonneg_left (hhb s hs z) hd0.le
    rw [mul_add] at h2
    linarith
  have hk0 : 0 ≤ W + d * B := by positivity
  have hFc : ∀ᵐ z : NearPhase, ∀ s ∈ Icc 0 T, NearChar F z s := by
    filter_upwards [ae_phase hφ.mild] with z hz s hs
    have h1 := hz s hs.1
    exact ⟨h1.1, h1.2⟩
  have h00 : F 0 =ᵐ[volume] k 0 := by
    filter_upwards [hae] with z hz
    have : k 0 z = F 0 z := by
      change nearState (maxwellian 1 0 1) d (h 0) z = _
      rw [hh0]; exact hz.symm
    exact this.symm
  have heq : ∀ t ∈ Icc 0 T, F t =ᵐ[volume] k t :=
    torus_unique H hp hT.le (le_max_of_le_left hWt0 : 0 ≤ max Wt (W + d * B)) hFm hkm
      (fun s hs z => hφ.nonneg s hs.1 z.2) hhn
      (fun s hs => ae_phase ((hφb s hs).mono fun v hv => hv.trans (le_max_left _ _)))
      (fun s hs => Eventually.of_forall fun z => (hkb s hs z).trans (le_max_right _ _)) hFc
      (Eventually.of_forall hhc) h00
  intro t ht
  refine ⟨?_, ?_⟩
  · refine ae_vel ?_
    filter_upwards [heq t ht] with z hz
    have e : φ t z.2 - stdGas z.2 = d * h t z := by
      have : φ t z.2 = stdGas z.2 + d * h t z := hz
      rw [this]; ring
    rw [e, abs_mul, abs_of_pos hd0]
    have := mul_le_mul_of_nonneg_left (hhb t ht z) hd0.le
    linarith
  · -- conservation
    have hcons : ∀ ψ : Vec3 → ℝ, Measurable ψ → (∀ v, |ψ v| ≤ ang v ^ 2) →
        (∀ v w : Vec3, ∀ σ : Sphere2, ψ v + ψ w = ψ (vPost v w σ.1) + ψ (wPost v w σ.1)) →
        ∫ v, ψ v * φ t v = ∫ v, ψ v * φ 0 v := by
      intro ψ hψm hψb hψi
      have hlift : ∀ s ∈ Icc 0 T, ∫ v, ψ v * φ s v = ∫ z : NearPhase, ψ z.2 * k s z := by
        intro s hs
        have hi : Integrable fun v => ψ v * φ s v := by
          refine (int_sq (by linarith) (hφm s) (hφb s hs)).1.mono' (hψm.mul (hφm s)).aestronglyMeasurable
            (Eventually.of_forall fun v => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hψb v) (abs_nonneg _)
        rw [← (near_lift_integral (fun v => ψ v * φ s v) (hψm.mul (hφm s)) hi).2]
        refine integral_congr_ae ?_
        filter_upwards [heq s hs] with z hz
        change ψ z.2 * F s z = _
        rw [hz]
      rw [hlift t ht, hlift 0 h0T]
      rcases ht.1.eq_or_lt with h1 | h1
      · rw [← h1]
      · have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
        exact near_moment_conserved hp h1 hk0 hZ4 hkm (fun s hs z => hhn s (hsub s hs) z)
          (fun s hs z => hkb s (hsub s hs) z) (fun z s hs => hhc z s (hsub s hs)) ψ hψm hψb hψi
    refine (zm_iff (hφi t ht)).mpr ⟨?_, ?_, ?_⟩
    · have h1 := hcons (fun _ => 1) measurable_const
        (fun v => by rw [abs_one, ang_sq]; linarith [sq_nonneg ‖v‖]) (fun _ _ _ => rfl)
      simp only [one_mul] at h1
      rw [h1]; exact hz.1
    · ext j
      have h1 := hcons (fun v => v j) (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable
        (fun v => by
          have h1 : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
          have h2 : ‖v‖ ≤ ang v := norm_le_ang v
          have h3 : ang v ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
          linarith)
        (fun v w σ => by
          have hv : (vPost v w σ.1 + wPost v w σ.1) j = (v + w) j := by
            unfold vPost wPost
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          simpa only [PiLp.add_apply] using hv.symm)
      have h2 : ∀ s ∈ Icc 0 T, ∫ v, v j * φ s v = (∫ v, φ s v • v) j := by
        intro s hs
        rw [← (coord_int (hφi s hs).2.1 j).2]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        ring
      rw [← h2 t ht, h1, h2 0 h0T, hz.2.1]
    · have h1 := hcons (fun v => ‖v‖ ^ 2) (continuous_norm.pow 2).measurable
        (fun v => by rw [abs_of_nonneg (sq_nonneg _), ang_sq]; linarith)
        (fun v w σ => (norm_sq_vPost_add_wPost v w σ).symm)
      rw [h1]; exact hz.2.2

/-! ### The contraction and its iteration -/

end GasFollowsEuler.HomNear

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointGoodAux

import Mathlib.Tactic

@[expose] public section

/-!
# Proposition 4.2: the linear term is integrable
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Facts that depend on the text of the definitions -/

private lemma pl_fin : IsFiniteMeasure sphereProb := by
  first
  | infer_instance
  | (unfold sphereProb; infer_instance)

private lemma pl_vel_meas {F : Vec3 → ℝ} (h : VelFin F) : Measurable F := by
  first
  | exact h.meas
  | exact h.measurable
  | exact h.1
  | exact h.2.1
  | exact h.1.1
  | (cases h; assumption)

private lemma pl_vel_int {F : Vec3 → ℝ} (h : VelFin F) : Integrable F := by
  first
  | exact h.integrable
  | exact VelFin.integrable h

private lemma pl_adm_box {m B K b δ ε : ℝ} {q : ℕ} {P : Loc} (h : P.Adm m B K q b δ ε) : P.S.InBox m B := by
  first
  | exact h.box
  | exact h.1
  | exact h.2.1
  | exact h.2.2.1
  | (cases h; assumption)

private lemma pl_adm_meas {m B K b δ ε : ℝ} {q : ℕ} {P : Loc} (h : P.Adm m B K q b δ ε) : Measurable P.ψ := by
  first
  | exact h.meas
  | exact h.2.1
  | exact h.2
  | exact h.1
  | exact h.2.2.1
  | exact h.2.2.2.1
  | (cases h; assumption)

/-- The set `𝖡₀` is bounded. -/
private lemma pl_ball_center (R : ℝ) (g : Vec3 → ℝ) : ∃ r : ℝ, ∀ v ∈ ballB R g, ‖v - bulkCenter g‖ ≤ r := by
  first
  | exact ⟨_, fun v hv => hv⟩
  | exact ⟨_, fun v hv => le_of_lt hv⟩
  | exact ⟨_, fun v hv => mem_closedBall_iff_norm.1 hv⟩
  | exact ⟨_, fun v hv => le_of_lt (mem_ball_iff_norm.1 hv)⟩
  | exact ⟨_, fun v hv => (norm_sub_le v (bulkCenter g)).trans (add_le_add hv le_rfl)⟩
  | exact ⟨_, fun v hv => (norm_sub_le v (bulkCenter g)).trans (add_le_add (le_of_lt hv) le_rfl)⟩

private lemma pl_ang_eq (w : Vec3) : ang w = Real.sqrt (1 + ‖w‖ ^ 2) := by
  first
  | rfl
  | (unfold ang; rfl)

/-- The momentum before and after a collision. -/
private lemma pl_sum (v w : Vec3) (σ : Sphere2) : vPost v w σ.1 + wPost v w σ.1 = v + w := by
  first
  | (unfold vPost wPost; module)
  | (unfold vPost wPost; abel)
  | (simp only [vPost, wPost]; module)
  | exact vPost_add_wPost v w σ.1

/-- The Maxwellian of a state is a multiple of a Gaussian. -/
private lemma pl_gas_form (S : State) :
    ∃ A k : ℝ, ∀ z : Vec3, S.gas z = A * Real.exp (-(k * ‖z - S.u • (e1 : Vec3)‖ ^ 2)) := by
  first
  | (refine ⟨S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2), (2 * S.θ)⁻¹, fun z => ?_⟩; simp only [State.gas, maxwellian]; ring_nf; done)
  | (refine ⟨S.ρ / (2 * Real.pi * S.θ) ^ ((3 : ℝ) / 2), (2 * S.θ)⁻¹, fun z => ?_⟩; simp only [State.gas, maxwellian]; ring_nf; done)
  | (refine ⟨S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2), (2 * S.θ)⁻¹, fun z => ?_⟩; unfold State.gas maxwellian; ring_nf; done)
  | (refine ⟨S.ρ / (2 * Real.pi * S.θ) ^ ((3 : ℝ) / 2), (2 * S.θ)⁻¹, fun z => ?_⟩; unfold State.gas maxwellian; ring_nf; done)

/-! ### The Maxwellian before and after a collision -/

private lemma pl_energy (v w : Vec3) (σ : Sphere2) (U : Vec3) :
    ‖vPost v w σ.1 - U‖ ^ 2 + ‖wPost v w σ.1 - U‖ ^ 2 = ‖v - U‖ ^ 2 + ‖w - U‖ ^ 2 := by
  have h1 := parallelogram_law_with_norm ℝ (vPost v w σ.1 - U) (wPost v w σ.1 - U)
  have h2 := parallelogram_law_with_norm ℝ (v - U) (w - U)
  have hs := pl_sum v w σ
  have ha : (vPost v w σ.1 - U) + (wPost v w σ.1 - U) = (v - U) + (w - U) := by
    calc (vPost v w σ.1 - U) + (wPost v w σ.1 - U) = (vPost v w σ.1 + wPost v w σ.1) - (U + U) := by abel
      _ = (v + w) - (U + U) := by rw [hs]
      _ = (v - U) + (w - U) := by abel
  have hb : ‖(vPost v w σ.1 - U) - (wPost v w σ.1 - U)‖ = ‖(v - U) - (w - U)‖ := by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact norm_vPost_sub_wPost v w σ
  rw [ha, hb] at h1
  linarith

private lemma pl_gas_inv (S : State) (v w : Vec3) (σ : Sphere2) :
    S.gas (vPost v w σ.1) * S.gas (wPost v w σ.1) = S.gas v * S.gas w := by
  obtain ⟨A, k, h⟩ := pl_gas_form S
  have e := pl_energy v w σ (S.u • (e1 : Vec3))
  have e2 : Real.exp (-(k * ‖vPost v w σ.1 - S.u • (e1 : Vec3)‖ ^ 2)) *
      Real.exp (-(k * ‖wPost v w σ.1 - S.u • (e1 : Vec3)‖ ^ 2)) =
      Real.exp (-(k * ‖v - S.u • (e1 : Vec3)‖ ^ 2)) * Real.exp (-(k * ‖w - S.u • (e1 : Vec3)‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination (-k) * e
  rw [h (vPost v w σ.1), h (wPost v w σ.1), h v, h w]
  linear_combination A ^ 2 * e2

/-- A function between two multiples of the Maxwellian. -/
private lemma pl_four {S : State} {F : Vec3 → ℝ} (h0 : ∀ v, 0 < F v) (h3 : ∀ v, F v ≤ 3 * S.gas v)
    (h4 : ∀ v, S.gas v ≤ 3 * F v) (v w : Vec3) (σ : Sphere2) :
    F (vPost v w σ.1) * F (wPost v w σ.1) ≤ 81 * (F v * F w) := by
  have hM : ∀ z, 0 ≤ S.gas z := fun z => by
    have h1 := h0 z
    have h2 := h3 z
    linarith
  have a1 : F (vPost v w σ.1) * F (wPost v w σ.1) ≤ (3 * S.gas (vPost v w σ.1)) * (3 * S.gas (wPost v w σ.1)) :=
    mul_le_mul (h3 _) (h3 _) (h0 _).le (mul_nonneg (by norm_num) (hM _))
  have a2 : S.gas v * S.gas w ≤ (3 * F v) * (3 * F w) :=
    mul_le_mul (h4 v) (h4 w) (hM w) (mul_nonneg (by norm_num) (h0 v).le)
  have a3 := pl_gas_inv S v w σ
  calc F (vPost v w σ.1) * F (wPost v w σ.1)
      ≤ (3 * S.gas (vPost v w σ.1)) * (3 * S.gas (wPost v w σ.1)) := a1
    _ = 9 * (S.gas (vPost v w σ.1) * S.gas (wPost v w σ.1)) := by ring
    _ = 9 * (S.gas v * S.gas w) := by rw [a3]
    _ ≤ 9 * ((3 * F v) * (3 * F w)) := mul_le_mul_of_nonneg_left a2 (by norm_num)
    _ = 81 * (F v * F w) := by ring

/-! ### The weight -/

private lemma pl_ang (w : Vec3) : 1 ≤ ang w ∧ ‖w‖ ≤ ang w := by
  rw [pl_ang_eq]
  constructor
  · refine (Real.le_sqrt' one_pos).2 ?_
    have h := sq_nonneg ‖w‖
    linarith
  · refine Real.le_sqrt_of_sq_le ?_
    linarith

private lemma pl_weight (v w : Vec3) : ‖v - w‖ ≤ (1 + ‖v‖) * ang w := by
  obtain ⟨h1, h2⟩ := pl_ang w
  have h3 := norm_sub_le v w
  have h4 := mul_nonneg (norm_nonneg v) (sub_nonneg.2 h1)
  nlinarith only [h1, h2, h3, h4]

private lemma pl_moment {F M : Vec3 → ℝ} (hFm : AEStronglyMeasurable F volume) (h0 : ∀ v, 0 < F v)
    (h3 : ∀ v, F v ≤ 3 * M v) (hM : Integrable (fun v => ang v ^ 1 * M v)) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * F w) ∧
      (∫ w, ‖v - w‖ * F w) ≤ (3 * ∫ w, ang w ^ 1 * M w) * (1 + ‖v‖) := by
  have hpt : ∀ w, ‖v - w‖ * F w ≤ (3 * (1 + ‖v‖)) * (ang w ^ 1 * M w) := fun w => by
    calc ‖v - w‖ * F w ≤ ((1 + ‖v‖) * ang w) * (3 * M w) :=
          mul_le_mul (pl_weight v w) (h3 w) (h0 w).le ((norm_nonneg _).trans (pl_weight v w))
      _ = (3 * (1 + ‖v‖)) * (ang w ^ 1 * M w) := by ring
  have hb : Integrable (fun w => (3 * (1 + ‖v‖)) * (ang w ^ 1 * M w)) := hM.const_mul _
  have hc : Continuous (fun w : Vec3 => ‖v - w‖) := (continuous_const.sub continuous_id).norm
  have hm : AEStronglyMeasurable (fun w => ‖v - w‖ * F w) volume := hc.aestronglyMeasurable.mul hFm
  have hi : Integrable (fun w => ‖v - w‖ * F w) := by
    refine Integrable.mono' hb hm (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (h0 w).le)]
    exact hpt w
  refine ⟨hi, ?_⟩
  calc (∫ w, ‖v - w‖ * F w) ≤ ∫ w, (3 * (1 + ‖v‖)) * (ang w ^ 1 * M w) := integral_mono hi hb (fun w => hpt w)
    _ = (3 * (1 + ‖v‖)) * ∫ w, ang w ^ 1 * M w := integral_const_mul _ _
    _ = (3 * ∫ w, ang w ^ 1 * M w) * (1 + ‖v‖) := by ring

/-! ### The bound for the collision operator -/

private lemma pl_ker {n X X' : ℝ} (hn : 0 ≤ n) (hX : 0 ≤ X) (hX' : 0 ≤ X') (h : X' ≤ 81 * X) :
    |n * (X' - X)| ≤ 81 * (n * X) := by
  rw [abs_mul, abs_of_nonneg hn]
  have h1 : |X' - X| ≤ 81 * X := abs_le.2 ⟨by linarith, by linarith⟩
  calc n * |X' - X| ≤ n * (81 * X) := mul_le_mul_of_nonneg_left h1 hn
    _ = 81 * (n * X) := by ring

private lemma pl_ker_gain {n X X' : ℝ} (hn : 0 ≤ n) (hX' : 0 ≤ X') (h : X' ≤ 81 * X) :
    |n * X'| ≤ 81 * (n * X) := by
  rw [abs_of_nonneg (mul_nonneg hn hX')]
  calc n * X' ≤ n * (81 * X) := mul_le_mul_of_nonneg_left h hn
    _ = 81 * (n * X) := by ring

private lemma pl_ker_loss {n X : ℝ} (hn : 0 ≤ n) (hX : 0 ≤ X) : |n * X| ≤ 81 * (n * X) := by
  have h := mul_nonneg hn hX
  rw [abs_of_nonneg h]
  linarith

private lemma pl_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := norm_sub_le a b
  simpa only [Real.norm_eq_abs] using h

private lemma pl_iter {F : Vec3 → ℝ} {C : ℝ} (h0 : ∀ v, 0 < F v) (hi : ∀ v, Integrable (fun w => ‖v - w‖ * F w))
    (hJ : ∀ v, (∫ w, ‖v - w‖ * F w) ≤ C * (1 + ‖v‖)) (v : Vec3) (G : Vec3 → Sphere2 → ℝ)
    (hG : ∀ w σ, |G w σ| ≤ 81 * (‖v - w‖ * (F v * F w))) :
    |∫ w, ∫ σ, G w σ ∂sphereProb| ≤ (81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v := by
  haveI := pl_fin
  have hs : 0 ≤ sphereProb.real univ := measureReal_nonneg
  have hb : ∀ w, ‖∫ σ, G w σ ∂sphereProb‖ ≤ (81 * F v * sphereProb.real univ) * (‖v - w‖ * F w) := fun w => by
    have h1 : ‖∫ σ, G w σ ∂sphereProb‖ ≤ (81 * (‖v - w‖ * (F v * F w))) * sphereProb.real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hG w σ))
    refine h1.trans (le_of_eq ?_)
    ring
  have hI : Integrable (fun w => (81 * F v * sphereProb.real univ) * (‖v - w‖ * F w)) := (hi v).const_mul _
  rw [← Real.norm_eq_abs]
  calc ‖∫ w, ∫ σ, G w σ ∂sphereProb‖ ≤ ∫ w, (81 * F v * sphereProb.real univ) * (‖v - w‖ * F w) :=
        norm_integral_le_of_norm_le hI (Eventually.of_forall hb)
    _ = (81 * F v * sphereProb.real univ) * ∫ w, ‖v - w‖ * F w := integral_const_mul _ _
    _ ≤ (81 * F v * sphereProb.real univ) * (C * (1 + ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hJ v) (mul_nonneg (mul_nonneg (by norm_num) (h0 v).le) hs)
    _ = (81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v := by ring

private lemma pl_Q_key {F : Vec3 → ℝ} {C : ℝ} (h0 : ∀ v, 0 < F v)
    (h81 : ∀ (v w : Vec3) (σ : Sphere2), F (vPost v w σ.1) * F (wPost v w σ.1) ≤ 81 * (F v * F w))
    (hi : ∀ v, Integrable (fun w => ‖v - w‖ * F w)) (hJ : ∀ v, (∫ w, ‖v - w‖ * F w) ≤ C * (1 + ‖v‖)) (v : Vec3) :
    |Q F v| ≤ 2 * ((81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v) := by
  have hk : ∀ (w : Vec3) (σ : Sphere2),
      |‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1) - F v * F w)| ≤ 81 * (‖v - w‖ * (F v * F w)) := fun w σ =>
    pl_ker (norm_nonneg _) (mul_nonneg (h0 _).le (h0 _).le) (mul_nonneg (h0 _).le (h0 _).le) (h81 v w σ)
  have hg : ∀ (w : Vec3) (σ : Sphere2),
      |‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1))| ≤ 81 * (‖v - w‖ * (F v * F w)) := fun w σ =>
    pl_ker_gain (norm_nonneg _) (mul_nonneg (h0 _).le (h0 _).le) (h81 v w σ)
  have hl : ∀ (w : Vec3) (_ : Sphere2), |‖v - w‖ * (F v * F w)| ≤ 81 * (‖v - w‖ * (F v * F w)) := fun w _ =>
    pl_ker_loss (norm_nonneg _) (mul_nonneg (h0 _).le (h0 _).le)
  have hn : 0 ≤ (81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v :=
    (abs_nonneg _).trans (pl_iter h0 hi hJ v _ hk)
  have hle : (81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v ≤
      2 * ((81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v) := by linarith
  have hu : sphereProb.real univ = 1 := probReal_univ
  have hnu : 0 ≤ nu F v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (h0 w).le
  have hnu' : nu F v ≤ C * (1 + ‖v‖) := hJ v
  have h1 : |Qplus F F v| ≤ (81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v := pl_iter h0 hi hJ v _ hg
  have h2 : |F v * nu F v| ≤ (81 * sphereProb.real univ * C) * (1 + ‖v‖) * F v := by
    rw [hu, abs_of_nonneg (mul_nonneg (h0 v).le hnu)]
    have h3 := mul_le_mul_of_nonneg_left hnu' (h0 v).le
    have h4 : 0 ≤ F v * (C * (1 + ‖v‖)) := (mul_nonneg (h0 v).le hnu).trans h3
    linarith
  unfold Q
  refine (pl_abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add h1 h2

private lemma pl_Q_bound {F : Vec3 → ℝ} {C : ℝ} (h0 : ∀ v, 0 < F v)
    (h81 : ∀ (v w : Vec3) (σ : Sphere2), F (vPost v w σ.1) * F (wPost v w σ.1) ≤ 81 * (F v * F w))
    (hi : ∀ v, Integrable (fun w => ‖v - w‖ * F w)) (hJ : ∀ v, (∫ w, ‖v - w‖ * F w) ≤ C * (1 + ‖v‖)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v, |Q F v| ≤ D * (1 + ‖v‖) * F v := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 81 * sphereProb.real univ * C := ⟨_, rfl⟩
  refine ⟨|2 * E|, abs_nonneg _, fun v => ?_⟩
  have h := pl_Q_key h0 h81 hi hJ v
  rw [← hE] at h
  have hv : 0 ≤ (1 + ‖v‖) * F v := mul_nonneg (add_nonneg zero_le_one (norm_nonneg v)) (h0 v).le
  calc |Q F v| ≤ 2 * (E * (1 + ‖v‖) * F v) := h
    _ = (2 * E) * ((1 + ‖v‖) * F v) := by ring
    _ ≤ |2 * E| * ((1 + ‖v‖) * F v) := mul_le_mul_of_nonneg_right (le_abs_self _) hv
    _ = |2 * E| * (1 + ‖v‖) * F v := by ring

/-! ### Measurability of the collision operator -/

private lemma pl_meas_iter {k : (Vec3 × Vec3) × Sphere2 → ℝ} (hk : Measurable k) :
    Measurable (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2, k ((v, w), σ) ∂sphereProb) := by
  haveI := pl_fin
  have h1 : StronglyMeasurable (fun p : Vec3 × Vec3 => ∫ σ : Sphere2, k (p, σ) ∂sphereProb) :=
    hk.stronglyMeasurable.integral_prod_right'
  have h2 : StronglyMeasurable (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2, k ((v, w), σ) ∂sphereProb) :=
    h1.integral_prod_right'
  exact h2.measurable

private lemma pl_Q_meas {F : Vec3 → ℝ} (hF : Measurable F) : Measurable (Q F) := by
  have hn : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) :=
    (measurable_fst.fst.sub measurable_fst.snd).norm
  have hp : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => F (vPost q.1.1 q.1.2 q.2.1) * F (wPost q.1.1 q.1.2 q.2.1)) :=
    (hF.comp measurable_vPost_triple).mul (hF.comp measurable_wPost_triple)
  have hb : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => F q.1.1 * F q.1.2) :=
    (hF.comp measurable_fst.fst).mul (hF.comp measurable_fst.snd)
  have hall : Measurable (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
      ‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1) - F v * F w) ∂sphereProb) := pl_meas_iter (hn.mul (hp.sub hb))
  have hgain : Measurable (fun v : Vec3 => ∫ w : Vec3, ∫ σ : Sphere2,
      ‖v - w‖ * (F (vPost v w σ.1) * F (wPost v w σ.1)) ∂sphereProb) := pl_meas_iter (hn.mul hp)
  have hloss : Measurable (fun v : Vec3 => ∫ w : Vec3, ∫ _σ : Sphere2, ‖v - w‖ * (F v * F w) ∂sphereProb) :=
    pl_meas_iter (hn.mul hb)
  first
  | exact ec_Q_meas_vel hF
  | exact ec_Q_meas_vel _ hF
  | (apply ec_Q_meas_vel <;> assumption)
  | (change Measurable (fun v => Q F v); unfold Q; exact hall)
  | (change Measurable (fun v => Q F v); unfold Q; exact hgain.sub hloss)

/-! ### The integral over the ball -/

private lemma pl_ball (R : ℝ) (g : Vec3 → ℝ) : ∃ L : ℝ, ∀ v ∈ ballB R g, ‖v‖ ≤ L := by
  obtain ⟨r, hr⟩ := pl_ball_center R g
  refine ⟨r + ‖bulkCenter g‖, fun v hv => ?_⟩
  have h1 := hr v hv
  have h2 := norm_add_le (v - bulkCenter g) (bulkCenter g)
  rw [sub_add_cancel] at h2
  linarith

/-- A bounded quotient beside an integrable function. -/
private lemma pl_assemble {F G g : Vec3 → ℝ} {s : Set Vec3} {D L : ℝ} (hs : MeasurableSet s) (hL : ∀ v ∈ s, ‖v‖ ≤ L)
    (hD : 0 ≤ D) (hg : Integrable g) (hF : Integrable F) (hFm : Measurable F) (hGm : Measurable G) (h0 : ∀ v, 0 < F v)
    (hG : ∀ v, |G v| ≤ D * (1 + ‖v‖) * F v) : IntegrableOn (fun v => (g v - F v) * (G v / F v)) s := by
  have hd : Integrable (fun v => g v - F v) := hg.sub hF
  have hq : Measurable (fun v => G v / F v) := hGm.div hFm
  have hm : AEStronglyMeasurable (fun v => (g v - F v) * (G v / F v)) volume :=
    hd.aestronglyMeasurable.mul hq.aestronglyMeasurable
  have hb : Integrable (fun v => ‖g v - F v‖ * (D * (1 + L))) := hd.norm.mul_const _
  change Integrable (fun v => (g v - F v) * (G v / F v)) (volume.restrict s)
  refine Integrable.mono' hb.integrableOn hm.restrict ((ae_restrict_iff' hs).2 (Eventually.of_forall fun v hv => ?_))
  have h1 : ‖G v / F v‖ ≤ D * (1 + L) := by
    rw [norm_div, Real.norm_of_nonneg (h0 v).le, div_le_iff₀ (h0 v), Real.norm_eq_abs]
    have h2 : 1 + ‖v‖ ≤ 1 + L := by
      have h3 := hL v hv
      linarith
    exact (hG v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hD) (h0 v).le)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

private lemma pl_core {m B : ℝ} (hm : 0 < m) {P : Loc} (hS : P.S.InBox m B) (hψm : Measurable P.ψ)
    (hψ : ∀ v, |P.ψ v| ≤ 1) {g : Vec3 → ℝ} (hg : VelFin g) (R : ℝ) :
    IntegrableOn (fun v => (g v - P.gas v) * (Q P.gas v / P.gas v)) (ballB R g) := by
  obtain ⟨hF, h0, h3, h4⟩ := loc_gas_facts hm hS hψm hψ
  obtain ⟨A, _, hA⟩ := gauss_moment (B := B) hm 1
  have hM : Integrable (fun v => ang v ^ 1 * P.S.gas v) := (hA P.S hS).1
  have hFi : Integrable P.gas := pl_vel_int hF
  have hFm : Measurable P.gas := pl_vel_meas hF
  have hmom := pl_moment hFi.aestronglyMeasurable h0 h3 hM
  obtain ⟨D, hD, hQ⟩ := pl_Q_bound h0 (pl_four h0 h3 h4) (fun v => (hmom v).1) (fun v => (hmom v).2)
  obtain ⟨L, hL⟩ := pl_ball R g
  exact pl_assemble (pg_ball_meas R g) hL hD (pl_vel_int hg) hFi hFm (pl_Q_meas hFm) h0 hQ

/-- On the ball `𝖡₀` the function `Q̂/F̂` is bounded, so the linear term is integrable. -/
theorem pg_linear_int (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), entProd g ≠ ⊤ →
          (F.hat Y t x y').Near κ₀ A (ε ^ (-b)) g →
            IntegrableOn (fun v => (g v - (F.hat Y t x y').gas v) * (Q (F.hat Y t x y').gas v / (F.hat Y t x y').gas v))
              (ballB (ε ^ (-b)) g) := by
  obtain ⟨m, hm, B, K', hadm⟩ := hat_adm K c C₀ q K₀
  have hq : (0 : ℝ) < 2 * ((q : ℝ) + 1) := by positivity
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, 0, fun A _ => ?_⟩
  refine ⟨1 / (2 * ((q : ℝ) + 1)), one_div_pos.2 hq, fun b hb δ _ => ?_⟩
  have hbq : b * q ≤ 1 / 2 := by
    have h1 : b * (2 * ((q : ℝ) + 1)) ≤ 1 := (le_div_iff₀ hq).1 hb.2
    have h2 := hb.1
    nlinarith only [h1, h2]
  obtain ⟨ε₀, hε₀, hs⟩ := psi_small K' q hb.1 hbq (η := 1) one_pos
  refine ⟨ε₀, hε₀, fun ε hε T U F r Y hF t ht x y' g _ hN => ?_⟩
  have hP := hadm b δ T ε U F r Y hF t ht x y'
  exact pl_core hm (pl_adm_box hP) (pl_adm_meas hP) (hs ε hε m B δ _ hP).1 (pg_near_fin hN) _

end HilbertExpansion

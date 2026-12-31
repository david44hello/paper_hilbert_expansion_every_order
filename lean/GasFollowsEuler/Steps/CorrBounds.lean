-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CorrBoundsAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux

open scoped ENNReal Topology

private lemma corr_contDiffAt {c : RefConst} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : ContDiff ℝ 1 χ₁) (h₄ : ContDiff ℝ 1 χ₄)
    {β t₀ T : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} (ht₀ : 1 ≤ t₀) (H : IsRef c t₀ T F A r) {t : ℝ} (ht : t ∈ Icc t₀ T) (y : ℝ)
    (v : Vec3) : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => corr F χ₁ χ₄ β t₀ q.1 q.2 v) (t, y) := by
  have hθ0 : F.θ t y ≠ 0 := by
    have := (H.box_θ t ht y).1
    have := hc.m_pos
    linarith
  have ha : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.a q.1 q.2) (t, y) := slope_contDiffAt (H.smooth_u t ht y)
  have hb : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.b q.1 q.2) (t, y) := slope_contDiffAt (H.smooth_θ t ht y)
  have hθ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.θ q.1 q.2) (t, y) := (H.smooth_θ t ht y).of_le (by norm_num)
  have hu : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.u q.1 q.2) (t, y) := (H.smooth_u t ht y).of_le (by norm_num)
  have hs : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.sqrt (F.θ q.1 q.2)) (t, y) := hθ.sqrt hθ0
  have hs0 : Real.sqrt (F.θ t y) ≠ 0 := by
    have : 0 < F.θ t y := lt_of_lt_of_le hc.m_pos (H.box_θ t ht y).1
    exact (Real.sqrt_pos.mpr this).ne'
  have hW : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1)) (t, y) :=
    (hs.inv hs0).smul (contDiffAt_const.sub (hu.smul contDiffAt_const))
  have hρ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => cutRadius β t₀ q.1) (t, y) := by
    unfold cutRadius
    fun_prop
  have hcut : ∀ χ : Vec3 → ℝ, ContDiff ℝ 1 χ → ContDiffAt ℝ 1 (fun q : ℝ × ℝ =>
      cutAt (cutRadius β t₀ q.1) χ ((Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1))) (t, y) := by
    intro χ hχ
    have e : (fun q : ℝ × ℝ => cutAt (cutRadius β t₀ q.1) χ ((Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1))) =
        fun q : ℝ × ℝ => cutEta (‖(Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1)‖ ^ 2 / cutRadius β t₀ q.1 ^ 2) *
          χ ((Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1)) := by
      funext q
      exact cutAt_eq (cutRadius_pos ht₀ q.1) χ _
    rw [e]
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ =>
        ‖(Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1)‖ ^ 2 / cutRadius β t₀ q.1 ^ 2) (t, y) :=
      (hW.norm_sq ℝ).div (hρ.pow 2) (pow_ne_zero 2 (cutRadius_pos ht₀ t).ne')
    exact (cutEta_contDiff.contDiffAt.comp (t, y) h1).mul (hχ.contDiffAt.comp (t, y) hW)
  unfold corr corrector
  exact ((hs.mul ha).mul (hcut χ₁ h₁)).neg.sub (hb.mul (hcut χ₄ h₄))

/-- The bound for the derivatives of the correction at a point. -/
private lemma corrD_bound {L K P A r a b θ lam a' b' θ' u' N : ℝ} {χ₁ χ₄ : Vec3 → ℝ} {ρ : ℝ} {w : Vec3} {S : Prop} [Decidable S]
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hP : 1 ≤ P) (hN : 0 ≤ N) (hA : 0 ≤ A) (hAr : A ^ 2 ≤ r)
    (hθ : |Real.sqrt θ| ≤ L ∧ ∀ x X : ℝ, |x| ≤ X → |x / (2 * Real.sqrt θ)| ≤ L * X ∧ |x / (2 * θ)| ≤ L * X ∧
      |x / Real.sqrt θ| ≤ L * X)
    (ha : |a| ≤ K * A) (hb : |b| ≤ K * A) (hθ' : |θ'| ≤ K * A) (hu' : |u'| ≤ K * A) (ha' : |a'| ≤ r) (hb' : |b'| ≤ r)
    (hlam : |lam| ≤ 1)
    (h₁ : |cutAt ρ χ₁ w| ≤ P * N ∧ |cutDir ρ χ₁ w w| ≤ P * N ∧ |cutDir ρ χ₁ w e1| ≤ P * N ∧
      |cutG ρ χ₁ w| ≤ (if S then P * N else 0))
    (h₄ : |cutAt ρ χ₄ w| ≤ P * N ∧ |cutDir ρ χ₄ w w| ≤ P * N ∧ |cutDir ρ χ₄ w e1| ≤ P * N ∧
      |cutG ρ χ₄ w| ≤ (if S then P * N else 0)) :
    |corrD χ₁ χ₄ ρ a b θ lam a' b' θ' u' w| ≤
      7 * L ^ 2 * K ^ 2 * P * r * N + (if S then 2 * L * K * P * A * N else 0) := by
  have hr : 0 ≤ r := (sq_nonneg A).trans hAr
  obtain ⟨hs, hθ⟩ := hθ
  have hKA : 0 ≤ K * A := by positivity
  have c1 := aadd (amul (hθ θ' _ hθ').1 ha) (amul hs ha')
  have c2 := aneg (hθ θ' _ hθ').2.1
  have c3 := (hθ u' _ hu').2.2
  have d₁ := asub (asub (amul c2 h₁.2.1) (amul c3 h₁.2.2.1)) (amul hlam h₁.2.2.2)
  have d₄ := asub (asub (amul c2 h₄.2.1) (amul c3 h₄.2.2.1)) (amul hlam h₄.2.2.2)
  have t := asub (aneg (aadd (amul c1 h₁.1) (amul (amul hs ha) d₁))) (aadd (amul hb' h₄.1) (amul hb d₄))
  unfold corrD
  refine t.trans ?_
  have hPN : 0 ≤ P * N := by positivity
  have q1 : L * (K * A) * (K * A) * (P * N) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L * 1 * K ^ 2 * P * A ^ 2 * N := by ring
      _ ≤ L * L * K ^ 2 * P * r * N := by gcongr
      _ = _ := by ring
  have q2 : L * r * (P * N) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L * 1 * 1 ^ 2 * P * r * N := by ring
      _ ≤ L * L * K ^ 2 * P * r * N := by gcongr
      _ = _ := by ring
  have q3 : L * (K * A) * (L * (K * A) * (P * N)) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L ^ 2 * K ^ 2 * P * A ^ 2 * N := by ring
      _ ≤ _ := by gcongr
  have q4 : r * (P * N) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = 1 ^ 2 * 1 ^ 2 * P * r * N := by ring
      _ ≤ _ := by gcongr
  have q5 : K * A * (L * (K * A) * (P * N)) ≤ L ^ 2 * K ^ 2 * P * r * N := by
    calc _ = L * 1 * K ^ 2 * P * A ^ 2 * N := by ring
      _ ≤ L * L * K ^ 2 * P * r * N := by gcongr
      _ = _ := by ring
  have q6 : K * A * (P * N) ≤ L * K * P * A * N := by
    calc _ = 1 * K * P * A * N := by ring
      _ ≤ _ := by gcongr
  split_ifs
  · linarith
  · linarith

/-- The correction is continuously differentiable in `(t, y)`, with bounds for it and its derivatives. -/
theorem corr_bounds {c : RefConst} (hc : c.Good) {m : ℝ} (hm : 2 < m) (hm3 : m ≤ 3) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution m zeta₁ χ₁) (h₄ : IsLinSolution m zeta₄ χ₄) :
    ∃ C ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ (β t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), 0 < β → β ≤ 1 / 20 → 1 ≤ t₀ →
      IsRef c t₀ T F A r → ∀ t ∈ Icc t₀ T, ∀ y, ∀ v : Vec3,
        ContDiffAt ℝ 1 (fun q : ℝ × ℝ => corr F χ₁ χ₄ β t₀ q.1 q.2 v) (t, y) ∧
        |corr F χ₁ χ₄ β t₀ t y v| ≤ C * A t y * min (ang v) (cutRadius β t₀ t) ^ m ∧
        |deriv (fun s => corr F χ₁ χ₄ β t₀ s y v) t| + |deriv (fun y' => corr F χ₁ χ₄ β t₀ t y' v) y| ≤
          C * r t y * min (ang v) (cutRadius β t₀ t) ^ m +
            (if κ * cutRadius β t₀ t ≤ ang v then C * A t y * min (ang v) (cutRadius β t₀ t) ^ m else 0) := by
  obtain ⟨K, hK, hKref⟩ := ref_at hc
  obtain ⟨P₁, hP₁, hb₁⟩ := cut_bounds h₁
  obtain ⟨P₄, hP₄, hb₄⟩ := cut_bounds h₄
  obtain ⟨Ka, hKa, hang⟩ := scaledV_ang hc
  obtain ⟨L, hL, hθL⟩ := theta_bounds hc
  set P := max P₁ P₄ with hPdef
  have hP : 1 ≤ P := hP₁.trans (le_max_left _ _)
  set C := 14 * L ^ 2 * K ^ 2 * P * Ka ^ 3 with hC
  have hC1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
    have h2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
    have h3 : (1 : ℝ) ≤ Ka ^ 3 := one_le_pow₀ (by linarith)
    calc (1 : ℝ) ≤ 14 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by rw [hC]; gcongr
  refine ⟨C, hC1, Ka⁻¹, by positivity, ?_⟩
  intro β t₀ T F A r hβ hβ1 ht₀ H t ht y v
  refine ⟨corr_contDiffAt hc h₁.smooth h₄.smooth ht₀ H ht y v, ?_, ?_⟩
  all_goals
    have hθ1 := (H.box_θ t ht y).1
    have hθ0 : 0 < F.θ t y := lt_of_lt_of_le hc.m_pos hθ1
    obtain ⟨at', bt, θt, ut, ay, by', R⟩ := hKref t₀ T F A r ht₀ H t ht y
    have hρ := one_le_cutRadius ht₀ hβ ht.1
    set ρ := cutRadius β t₀ t with hρdef
    set w := scaledV (F.θ t y) (F.u t y) v with hw
    have hwv : ang w ≤ Ka * ang v := hang _ _ hθ1 (H.box_u t ht y) v
    have hN0 := cutN_nonneg m ρ w
    have hN1 := cutN_le (by linarith) hm3 hKa hρ hwv
    have hθb := hθL _ hθ1 (H.box_θ t ht y).2
    have hA := R.A0
    have hr : 0 ≤ r t y := (sq_nonneg _).trans R.Ar
    have hmin : 0 ≤ min (ang v) ρ ^ m := Real.rpow_nonneg (le_min (ang_pos v).le (by linarith)) _
    have B₁ : |cutAt ρ χ₁ w| ≤ P * cutN m ρ w ∧ |cutDir ρ χ₁ w w| ≤ P * cutN m ρ w ∧
        |cutDir ρ χ₁ w e1| ≤ P * cutN m ρ w ∧ |cutG ρ χ₁ w| ≤ (if ρ ≤ ‖w‖ then P * cutN m ρ w else 0) := by
      obtain ⟨_, x1, x2, x3, x4⟩ := hb₁ ρ hρ w
      have hle : P₁ * cutN m ρ w ≤ P * cutN m ρ w := by gcongr; exact le_max_left _ _
      refine ⟨x1.trans hle, x2.trans hle, x3.trans hle, x4.trans ?_⟩
      split_ifs
      · exact hle
      · exact le_rfl
    have B₄ : |cutAt ρ χ₄ w| ≤ P * cutN m ρ w ∧ |cutDir ρ χ₄ w w| ≤ P * cutN m ρ w ∧
        |cutDir ρ χ₄ w e1| ≤ P * cutN m ρ w ∧ |cutG ρ χ₄ w| ≤ (if ρ ≤ ‖w‖ then P * cutN m ρ w else 0) := by
      obtain ⟨_, x1, x2, x3, x4⟩ := hb₄ ρ hρ w
      have hle : P₄ * cutN m ρ w ≤ P * cutN m ρ w := by gcongr; exact le_max_right _ _
      refine ⟨x1.trans hle, x2.trans hle, x3.trans hle, x4.trans ?_⟩
      split_ifs
      · exact hle
      · exact le_rfl
  · have e : corr F χ₁ χ₄ β t₀ t y v = -(Real.sqrt (F.θ t y) * F.a t y * cutAt ρ χ₁ w) - F.b t y * cutAt ρ χ₄ w := rfl
    rw [e]
    refine (asub (aneg (amul (amul hθb.1 R.ba) B₁.1)) (amul R.bb B₄.1)).trans ?_
    calc L * (K * A t y) * (P * cutN m ρ w) + K * A t y * (P * cutN m ρ w)
        = (L * 1 * K * 1 + 1 ^ 2 * K * 1) * P * A t y * cutN m ρ w := by ring
      _ ≤ (L * L * K * K + L ^ 2 * K * K) * P * A t y * (Ka ^ 3 * min (ang v) ρ ^ m) := by gcongr
      _ = 2 * L ^ 2 * K ^ 2 * P * Ka ^ 3 * A t y * min (ang v) ρ ^ m := by ring
      _ ≤ C * A t y * min (ang v) ρ ^ m := by
          rw [hC]
          gcongr
          norm_num
  · obtain ⟨e1', e2⟩ := corr_partials h₁.smooth h₄.smooth (β := β) ht₀ hθ0 R v
    rw [e1', e2]
    have g1 := corrD_bound (S := ρ ≤ ‖w‖) (lam := β) hL hK hP hN0 hA R.Ar hθb R.ba R.bb R.bθt R.but R.bat R.bbt
      (by rw [abs_of_pos hβ]; linarith) B₁ B₄
    have g2 := corrD_bound (S := ρ ≤ ‖w‖) (lam := 0) hL hK hP hN0 hA R.Ar hθb R.ba R.bb R.bb R.ba R.bay R.bby
      (by simp) B₁ B₄
    refine (add_le_add g1 g2).trans ?_
    have m1 : 14 * L ^ 2 * K ^ 2 * P * r t y * cutN m ρ w ≤ C * r t y * min (ang v) ρ ^ m := by
      calc _ ≤ 14 * L ^ 2 * K ^ 2 * P * r t y * (Ka ^ 3 * min (ang v) ρ ^ m) := by gcongr
        _ = _ := by rw [hC]; ring
    have m2 : 4 * L * K * P * A t y * cutN m ρ w ≤ C * A t y * min (ang v) ρ ^ m := by
      calc _ = 4 * (L * 1) * (K * 1) * P * A t y * cutN m ρ w := by ring
        _ ≤ 14 * (L * L) * (K * K) * P * A t y * (Ka ^ 3 * min (ang v) ρ ^ m) := by
            gcongr
            norm_num
        _ = _ := by rw [hC]; ring
    have h0 : 0 ≤ C * A t y * min (ang v) ρ ^ m := by positivity
    by_cases hS : ρ ≤ ‖w‖
    · have hS' : Ka⁻¹ * ρ ≤ ang v := by
        rw [inv_mul_le_iff₀ (by linarith)]
        exact (hS.trans (norm_le_ang w)).trans hwv
      rw [ite_eq_left hS, ite_eq_left hS']
      linarith
    · rw [ite_eq_right hS]
      split_ifs <;> linarith

end GasFollowsEuler

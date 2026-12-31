-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.UpperSmall

public import HilbertExpansion.Steps.SeriesPre

public import HilbertExpansion.Steps.SeriesMom

public import HilbertExpansion.Steps.SeriesRes

import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.1, the upper bound for every `k`
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma ue_bound_mono {C K ε : ℝ} {p q : ℕ} {F : Approx} {z : ℝ × ℝ} (h : ExpBound C ε p F z) (hC : 0 ≤ C) (hCK : C ≤ K) (hε : 0 < ε) (hq : p ≤ q) :
    ExpBound K ε q F z := by
  have up : ∀ (e : ℝ) (c : Vec3), 0 ≤ e → C * e * ang c ^ p ≤ K * e * ang c ^ q := fun e c he =>
    mul_le_mul (mul_le_mul_of_nonneg_right hCK he) (pow_le_pow_right₀ (one_le_ang c) hq)
      (pow_nonneg (by have := one_le_ang c; linarith only [this]) p) (mul_nonneg (hC.trans hCK) he)
  intro c
  obtain ⟨h1, h2, h3, h4⟩ := h c
  exact ⟨h1, h2.trans (up _ c hε.le), h3.trans (up _ c (sq_nonneg _)), h4.trans (up _ c (sq_nonneg _))⟩

private lemma ue_fields_mono {K K' C₀ T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (h : IsFields K C₀ T ε U F) (hK : 0 < K) (hKK : K ≤ K') (hε : 0 < ε) :
    IsFields K' C₀ T ε U F := by
  have up : ∀ {x z : ℝ}, x ≤ K * z → 0 ≤ z → x ≤ K' * z := fun h hz => h.trans (mul_le_mul_of_nonneg_right hKK hz)
  exact
    { smooth_τ := h.smooth_τ, smooth_u := h.smooth_u, smooth_θ := h.smooth_θ, mass := h.mass
      box_τ := fun t ht y => ⟨(inv_anti₀ hK hKK).trans (h.box_τ t ht y).1, (h.box_τ t ht y).2.trans hKK⟩
      box_u := fun t ht y => (h.box_u t ht y).trans hKK
      box_θ := fun t ht y => ⟨(inv_anti₀ hK hKK).trans (h.box_θ t ht y).1, (h.box_θ t ht y).2.trans hKK⟩
      near := fun t ht x => ⟨up (h.near t ht x).1 hε.le, up (h.near t ht x).2.1 hε.le, up (h.near t ht x).2.2 hε.le⟩
      first_τ := fun t ht y => ⟨up (h.first_τ t ht y).1 hε.le, up (h.first_τ t ht y).2 hε.le⟩
      first_u := fun t ht y => ⟨up (h.first_u t ht y).1 hε.le, up (h.first_u t ht y).2 hε.le⟩
      first_θ := fun t ht y => ⟨up (h.first_θ t ht y).1 hε.le, up (h.first_θ t ht y).2 hε.le⟩
      second := fun t ht y => ⟨up (h.second t ht y).1 (sq_nonneg _), up (h.second t ht y).2.1 (sq_nonneg _), up (h.second t ht y).2.2 (sq_nonneg _)⟩
      left := h.left, right := h.right }

private lemma ue_gas_nonneg {K C₀ T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (h : IsFields K C₀ T ε U F) (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (y : ℝ) (c : Vec3) :
    0 ≤ F.gas t y c := by
  have h6 : 0 < F.τ t y := (inv_pos.2 hK).trans_le (h.box_τ t ht y).1
  have h7 : 0 < F.θ t y := (inv_pos.2 hK).trans_le (h.box_θ t ht y).1
  have h8 : 0 < (F.τ t y)⁻¹ := inv_pos.2 h6
  unfold Approx.gas Approx.maxw Approx.ρ maxwellian
  positivity

/-- The upper bound for every `k` and small `ε`. The numbers `b` and `δ` of the cut-off are chosen before `ε₀` and `C`. -/
private theorem ue_small (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) {C₀ : ℝ} (hC₀ : 0 < C₀)
    {p₀ : ℕ} (hpre : ∀ m > (0 : ℝ), ∀ e ∈ Ioc (0 : ℝ) 1, (∀ ε ∈ Ioc (0 : ℝ) e, ∀ t ∈ Icc 0 T, ∀ y, m ≤ X.τs k ε t y ∧ m ≤ X.θs k ε t y) →
      ∃ K ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) e, ∀ Rs, ∀ n ≤ k + 1, IsFields K C₀ T ε U (X.approx k n ε Rs) ∧ ∀ t ∈ Icc 0 (T / ε), ∀ y,
        (∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ExpBound K ε p₀ (X.approx k n ε Rs) p) ∧ (C₀ / ε ≤ |y| → ∀ c, (X.approx k n ε Rs).ψ₀ t y c = 0)) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ Y : ℝ → ℝ → ℝ,
      IsMassMap (X.approx k k ε (δ * ε ^ (-b))) (T / ε) Y →
        ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
          relEnt f₀ ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
            relEnt (f t) ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε t) ≤
              ENNReal.ofReal C * (relEnt f₀ ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε 0) + ENNReal.ofReal (ε ^ (2 * (k + 1)))) := by
  have hT := hU.T_pos
  obtain ⟨q₁, hres⟩ := exp_res hU hX
  obtain ⟨A, qA, hgrow⟩ := hX.growth
  obtain ⟨q, hq⟩ : ∃ q, q = q₁ + 2 * p₀ + 1 + qA := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by omega
  have q2 : p₀ ≤ q := by omega
  have q3 : qA ≤ q := by omega
  obtain ⟨m, hm, e₂, he₂, hbox⟩ := exp_box hU hX
  obtain ⟨Ka, hKa, hpre⟩ := hpre m hm e₂ he₂ hbox
  have hKa0 : 0 < Ka := by linarith only [hKa]
  obtain ⟨Cd, hCd, hdef⟩ := exp_defect hU hX Ka C₀ q
  obtain ⟨Cr, hCr, hres⟩ := hres Ka C₀ q p₀ (by omega)
  obtain ⟨Kb, hKb⟩ : ∃ Kb, Kb = Ka + Cd + Cr + |A| := ⟨_, rfl⟩
  have hA0 := abs_nonneg A
  have b1 : Ka ≤ Kb := by linarith only [hKb, hCd, hCr, hA0]
  have b2 : Cd ≤ Kb := by linarith only [hKb, hKa, hCr, hA0]
  have b3 : Cr ≤ Kb := by linarith only [hKb, hKa, hCd, hA0]
  have b4 : A ≤ Kb := by linarith only [hKb, hKa, hCd, hCr, le_abs_self A]
  have hKb0 : 0 ≤ Kb := by linarith only [hKa0, b1]
  obtain ⟨b₁, hb₁, δ₁, hδ₁, hup⟩ := upper_small H hU Kb C₀ q1 (n := k + 1) (by omega)
  refine ⟨min b₁ (1 / (2 * (q + 1))), lt_min hb₁ (by positivity), δ₁, hδ₁, ?_⟩
  intro b hb δ hδ
  have hbq : b * q ≤ 1 / 2 := by
    have h1 : b ≤ 1 / (2 * (q + 1)) := hb.2.trans (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc b * q ≤ 1 / (2 * (q + 1)) * (q + 1) := mul_le_mul h1 (by linarith only) h2 (by positivity)
      _ = 1 / 2 := by field_simp
  obtain ⟨C, hC, e₁, he₁, hup⟩ := hup b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ δ hδ
  obtain ⟨e₃, he₃, hdef⟩ := hdef ⟨Ka, 1, C₀, q, k + 2, b, δ⟩ ⟨rfl, rfl, rfl⟩
  obtain ⟨e₄, he₄, hres⟩ := hres ⟨Ka, 1, C₀, q, k + 2, b, δ⟩ ⟨rfl, rfl, rfl⟩
  refine ⟨C, hC, min (min e₁ e₂) (min e₃ e₄), ⟨lt_min (lt_min he₁.1 he₂.1) (lt_min he₃.1 he₄.1),
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt he₁.2⟩, ?_⟩
  intro ε hε Y hY p hp f f₀ hm0 h0 hn hfin hf t ht
  have hε0 := hε.1
  have l1 : ε ≤ e₁ := hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ e₂ := hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ e₃ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε ≤ e₄ := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := l1.trans he₁.2.le
  obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = δ * ε ^ (-b) := ⟨_, rfl⟩
  rw [← hRs] at hY hfin ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = X.approx k (k + 1) ε Rs := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = X.approx k k ε Rs := ⟨_, rfl⟩
  have pF := hpre ε ⟨hε0, l2⟩ Rs (k + 1) le_rfl
  have pG := hpre ε ⟨hε0, l2⟩ Rs k (Nat.le_succ k)
  rw [← hF] at pF
  rw [← hG] at pG hY hfin ⊢
  have pre : ∀ K' ≥ Ka, IsPre ⟨K', 1, C₀, q, k + 2, b, δ⟩ T ε U F := fun K' hK' =>
    { toIsFields := ue_fields_mono pF.1 hKa0 hK' hε0
      good := ⟨hKa.trans hK', one_pos, hC₀, hb.1, hδ.1, hδ.2.trans hδ₁.2.le⟩, hbq := hbq, T_pos := hT, ε_pos := hε0, ε_le := hε1
      radius := by rw [hF]; exact hRs
      ψ_near := fun t ht y => by
        filter_upwards [(pF.2 t ht y).1] with z hz
        exact ue_bound_mono hz hKa0.le hK' hε0 q2
      ψ_far := fun t ht y hy c => (pF.2 t ht y).2 hy c }
  have hFR : F = X.approx k (k + 1) ε (δ * (Consts.mk Ka 1 C₀ q (k + 2) b δ).R ε) := by rw [hF, hRs]; rfl
  have hd := hdef ε F l3 hFR (pre Ka le_rfl)
  have hr := hres ε F l4 hFR (pre Ka le_rfl) (fun t ht y => (pF.2 t ht y).1.self_of_nhds)
  have hN : (0 : ℝ) ≤ ε ^ (k + 2) := pow_nonneg hε0.le _
  have hang : ∀ c : Vec3, (0 : ℝ) ≤ ang c ^ q := fun c => pow_nonneg (by have := one_le_ang c; linarith only [this]) q
  have hraw : IsRaw ⟨Kb, 1, C₀, q, k + 1 + 1, b, δ⟩ (k + 1 + 1) T ε U F :=
    { toIsPre := pre Kb b1
      defect_le := fun t ht y j => ⟨(hd t ht y j).1.trans (mul_le_mul_of_nonneg_right b2 hN), (hd t ht y j).2.1.trans (mul_le_mul_of_nonneg_right b2 hN),
        (hd t ht y j).2.2.trans (mul_le_mul_of_nonneg_right b2 hN)⟩
      res := fun t ht y c => by
        refine (hr t ht y c).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b3 ?_) (hang c)) (ue_gas_nonneg pF.1 hKa0 ht y c))
        split_ifs
        · linarith only [hN, hε0]
        · linarith only [hN] }
  have hεt : ∀ t ∈ Icc 0 (T / ε), ε * t ∈ Icc 0 T := fun t ht => ⟨mul_nonneg hε0.le ht.1, by
    calc ε * t ≤ ε * (T / ε) := mul_le_mul_of_nonneg_left ht.2 hε0.le
      _ = T := mul_div_cancel₀ _ hε0.ne'⟩
  have htr : IsTrunc Kb C₀ T ε q (k + 1) F G :=
    { τ := by rw [hF, hG]; rfl, u := by rw [hF, hG]; rfl, θ := by rw [hF, hG]; rfl, Rs := by rw [hF, hG]; rfl
      meas := fun t ht => by
        refine Continuous.measurable (continuous_iff_continuousAt.2 fun z => ?_)
        have h4 := ((pG.2 t ht z.1).1.self_of_nhds z.2).1.continuousAt
        exact h4.comp (f := fun z : ℝ × Vec3 => ((t, z.1), z.2)) (by fun_prop)
      bound := fun t ht y c => by
        have h5 := (ue_bound_mono (pG.2 t ht y).1.self_of_nhds hKa0.le b1 hε0 q2 c).2.1
        exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h5
      diff := fun t ht y c => by
        have e1 : F.ψ₀ t y c - G.ψ₀ t y c = ε ^ (k + 1) * X.ψ (k + 1) (ε * t) (ε * y) c := by
          rw [hF, hG]
          change X.ψs (k + 1) ε (ε * t) (ε * y) c - X.ψs k ε (ε * t) (ε * y) c = _
          unfold Series.ψs
          rw [Finset.sum_range_succ, add_sub_cancel_left]
        have h6 := ((hgrow (k + 1) (by omega) le_rfl (ε * t) (hεt t ht) (ε * y)).self_of_nhds c).2
        have h7 : |X.ψ (k + 1) (ε * t) (ε * y) c| ≤ Kb * ang c ^ q := by
          have h8 : |X.ψ (k + 1) (ε * t) (ε * y) c| ≤ A * ang c ^ qA := by
            refine le_trans ?_ h6
            have n1 := norm_nonneg (fderiv ℝ (X.ψ (k + 1) (ε * t) (ε * y)) c)
            have n2 := abs_nonneg (deriv (fun s => X.ψ (k + 1) s (ε * y) c) (ε * t))
            have n3 := abs_nonneg (deriv (fun z => X.ψ (k + 1) (ε * t) z c) (ε * y))
            linarith only [n1, n2, n3]
          have hap : (0 : ℝ) ≤ ang c ^ qA := pow_nonneg (by have := one_le_ang c; linarith only [this]) qA
          exact h8.trans ((mul_le_mul_of_nonneg_right b4 hap).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_ang c) q3) hKb0))
        have hE : (0 : ℝ) ≤ ε ^ (k + 1) := pow_nonneg hε0.le _
        rw [e1, abs_mul, abs_of_nonneg hE]
        calc ε ^ (k + 1) * |X.ψ (k + 1) (ε * t) (ε * y) c| ≤ ε ^ (k + 1) * (Kb * ang c ^ q) := mul_le_mul_of_nonneg_left h7 hE
          _ = _ := by ring
      far := fun t ht y hy c => (pG.2 t ht y).2 hy c }
  have eτ : G.τ = F.τ := htr.τ
  have eu : G.u = F.u := htr.u
  have hYF : IsMassMap F (T / ε) Y := by
    have eρ : G.ρ = F.ρ := by unfold Approx.ρ; rw [eτ]
    exact ⟨hY.zero, by rw [← eρ]; exact hY.space, by rw [← eρ, ← eu]; exact hY.time⟩
  exact hup ε ⟨hε0, l1⟩ F G Y hraw htr hYF p hp f f₀ hm0 h0 hn hfin hf t ht

/-- **Theorem 1.1, the upper bound for every `k`.** Let `U` be a smooth flow of Euler on `[0, T]`, and let `X` be Hilbert's expansion at `U` up to the order `k` (with `ψ_{k+1}`, which
is determined by the terms before it). Let `F_k = X.approx k k ε (δ ε^{-b})`, with small numbers `b` and `δ` in the cut-off, and let its fields lie in a compact set of states with
positive density and temperature for `0 < ε ≤ ε₁`. Then there is `C` such that `H(f(t) | F_k(t)) ≤ C (H(f₀ | F_k(0)) + ε^{2k+2})` on `[0, T]`, for all `ε ∈ (0, ε₁]` and all data. Here
`Y` is the mass coordinate that belongs to the truncated series. -/
theorem theorem_1_1_upper (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {X : Series} {k : ℕ} (hX : IsExpansion T U X k) :
    ∃ b₀ > (0 : ℝ), ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ ε₁ ∈ Ioc (0 : ℝ) 1,
      (∃ m > (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ t ∈ Icc 0 T, ∀ y, m ≤ X.τs k ε t y ∧ m ≤ X.θs k ε t y) →
        ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ Y : ℝ → ℝ → ℝ, IsMassMap (X.approx k k ε (δ * ε ^ (-b))) (T / ε) Y →
          ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
            relEnt f₀ ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
              relEnt (f t) ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε t) ≤
                ENNReal.ofReal C * (relEnt f₀ ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε 0) + ENNReal.ofReal (ε ^ (2 * k + 2))) := by
  obtain ⟨C₀, hC₀, p₀, hpre⟩ := exp_pre hU hX
  obtain ⟨b₀, hb₀, δ₀, hδ₀, hsmall⟩ := ue_small H hU hX hC₀ hpre
  refine ⟨min b₀ (1 / (2 * (p₀ + 1))), lt_min hb₀ (by positivity), δ₀, hδ₀, ?_⟩
  intro b hb δ hδ ε₁ hε₁ hbox
  obtain ⟨m, hm, hbox⟩ := hbox
  have hbq : b * p₀ ≤ 1 / 2 := by
    have h1 : b ≤ 1 / (2 * (p₀ + 1)) := hb.2.trans (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg p₀
    calc b * p₀ ≤ 1 / (2 * (p₀ + 1)) * (p₀ + 1) := mul_le_mul h1 (by linarith only) h2 (by positivity)
      _ = 1 / 2 := by field_simp
  obtain ⟨C₁, hC₁, e, he, hsmall⟩ := hsmall b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ δ hδ
  obtain ⟨K, hK, hpre⟩ := hpre m hm ε₁ hε₁ hbox
  obtain ⟨C₂, hC₂, hlarge⟩ := close_first_pass H hU ⟨K, 1, C₀, p₀, 1, b, δ⟩ ⟨hK, one_pos, hC₀, hb.1, hδ.1, hδ.2.trans hδ₀.2.le⟩ hbq
  have hC20 : 0 ≤ C₂ := by linarith only [hC₂]
  obtain ⟨w, hw⟩ : ∃ w, w = (e ^ (2 * k + 2))⁻¹ := ⟨_, rfl⟩
  have hep : 0 < e ^ (2 * k + 2) := pow_pos he.1 _
  have hw1 : 1 ≤ w := by rw [hw]; exact (one_le_inv₀ hep).2 (pow_le_one₀ he.1.le he.2.le)
  have hw0 : 0 ≤ w := by linarith only [hw1]
  refine ⟨C₁ + C₂ * w, ?_⟩
  intro ε hε Y hY p hp f f₀ hm0 h0 hn hfin hf t ht
  have hεI : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₁.2⟩
  by_cases h : ε ≤ e
  · refine (hsmall ε ⟨hε.1, h⟩ Y hY p hp f f₀ hm0 h0 hn hfin hf t ht).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    linarith only [mul_nonneg hC20 hw0]
  · have pG := hpre ε hε (δ * ε ^ (-b)) k (Nat.le_succ k)
    have hcl : IsClose ⟨K, 1, C₀, p₀, 1, b, δ⟩ T ε U (X.approx k k ε (δ * ε ^ (-b))) :=
      { T_pos := hU.T_pos, ε_pos := hε.1, ε_le := hεI.2, radius := rfl, smooth_τ := pG.1.smooth_τ, smooth_u := pG.1.smooth_u, smooth_θ := pG.1.smooth_θ
        box_τ := pG.1.box_τ, box_u := pG.1.box_u, box_θ := pG.1.box_θ, near := pG.1.near, first_τ := pG.1.first_τ, first_u := pG.1.first_u, first_θ := pG.1.first_θ
        left := pG.1.left, right := pG.1.right, ψ_le := fun t ht y c => ((pG.2 t ht y).1.self_of_nhds c).2.1, ψ_far := fun t ht y hy c => (pG.2 t ht y).2 hy c }
    have h1 : ε ≤ w * ε ^ (2 * k + 2) := by
      have h2 : e ^ (2 * k + 2) ≤ ε ^ (2 * k + 2) := pow_le_pow_left₀ he.1.le (not_le.1 h).le _
      calc ε ≤ 1 := hεI.2
        _ = w * e ^ (2 * k + 2) := by rw [hw, inv_mul_cancel₀ hep.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hw0
    obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = relEnt f₀ ((X.approx k k ε (δ * ε ^ (-b))).fieldEps Y ε 0) := ⟨_, rfl⟩
    have h3 : X₀ + ENNReal.ofReal ε ≤ ENNReal.ofReal w * (X₀ + ENNReal.ofReal (ε ^ (2 * k + 2))) := by
      rw [mul_add, ← ENNReal.ofReal_mul hw0]
      refine add_le_add ?_ (ENNReal.ofReal_le_ofReal h1)
      calc X₀ = 1 * X₀ := (one_mul _).symm
        _ ≤ _ := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hw1) le_rfl
    have h4 := hlarge ε hεI _ Y hcl hY p hp f f₀ hm0 h0 hn hf t ht
    rw [← hX₀] at h4 ⊢
    calc _ ≤ ENNReal.ofReal C₂ * (X₀ + ENNReal.ofReal ε) := h4
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal w * (X₀ + ENNReal.ofReal (ε ^ (2 * k + 2)))) := mul_le_mul' le_rfl h3
      _ = ENNReal.ofReal (C₂ * w) * (X₀ + ENNReal.ofReal (ε ^ (2 * k + 2))) := by rw [ENNReal.ofReal_mul hC20, mul_assoc]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith only [hC₁])) le_rfl

end HilbertExpansion

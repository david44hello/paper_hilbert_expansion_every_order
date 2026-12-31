-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.UpperSmall

public import HilbertExpansion.Steps.FirstFields

public import HilbertExpansion.Steps.FirstMom

public import HilbertExpansion.Steps.FirstRes

import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.1, the upper bound for `k = 0`
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- The function of the order zero: the local Maxwellian with the fields of `F`. -/
noncomputable def Approx.zero (F : Approx) : Approx where
  τ := F.τ
  u := F.u
  θ := F.θ
  ψ₀ := fun _ _ _ => 0
  Rs := F.Rs

private lemma oz_flowMass (U : ℝ → ℝ → State) {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    ε * flowMass (scaleFlow ε U) t x = flowMass U (ε * t) (ε * x) := by
  have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) (fun s => (U s 0).ρ * (U s 0).u) hε.ne'
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (fun z => (U (ε * t) z).ρ) hε.ne'
  rw [mul_zero, smul_eq_mul] at h1 h2
  have e1 : (∫ s in (0 : ℝ)..t, (scaleFlow ε U s 0).ρ * (scaleFlow ε U s 0).u) = ε⁻¹ * ∫ s in (0 : ℝ)..(ε * t), (U s 0).ρ * (U s 0).u := by
    rw [← h1]; simp only [scaleFlow, mul_zero]
  have e2 : (∫ z in (0 : ℝ)..x, (scaleFlow ε U t z).ρ) = ε⁻¹ * ∫ z in (0 : ℝ)..(ε * x), (U (ε * t) z).ρ := by
    rw [← h2]; rfl
  unfold flowMass
  rw [e1, e2]
  field_simp

private lemma oz_shift (ρ u θ : ℝ) (v : Vec3) (x : ℝ) : maxwellian ρ 0 θ (v - u • e1) * Real.exp (x * 0) = maxwellian ρ (u • e1) θ v := by
  rw [mul_zero, Real.exp_zero, mul_one]
  unfold maxwellian
  rw [sub_zero]

private lemma oz_zero_field (F : Approx) (Y : ℝ → ℝ → ℝ) (ε t : ℝ) (z : Phase) (S : State) (h : F.state (t / ε) (Y (t / ε) (z.1 / ε)) = S) :
    F.zero.fieldEps Y ε t z = S.gas z.2 := by
  subst h
  exact oz_shift _ _ _ _ _

private lemma oz_field {T L₀ m B K : ℝ} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsSmoothFlow T L₀ U) (hG : FlowUnit T m B K U G X)
    (χ₁ χ₄ : Vec3 → ℝ) {ε : ℝ} (hε : 0 < ε) (Rs : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (firstApprox G χ₁ χ₄ ε Rs).zero.fieldEps (flowMass (scaleFlow ε U)) ε t = flowGas U t := by
  funext z
  refine oz_zero_field _ _ ε t z (U t z.1) ?_
  have e1 : ε * flowMass (scaleFlow ε U) (t / ε) (z.1 / ε) = flowMass U t z.1 := by
    rw [oz_flowMass U hε, mul_div_cancel₀ _ hε.ne', mul_div_cancel₀ _ hε.ne']
  have e2 : ε * (t / ε) = t := mul_div_cancel₀ _ hε.ne'
  have hs := (first_mass hU hG t ht z.1).2
  obtain ⟨w, hw⟩ : ∃ w, w = flowMass (scaleFlow ε U) (t / ε) (z.1 / ε) := ⟨_, rfl⟩
  rw [← hw] at e1 ⊢
  have h1 : (firstApprox G χ₁ χ₄ ε Rs).state (t / ε) w = G.state (ε * (t / ε)) (ε * w) := rfl
  rw [h1, e2, e1]
  exact hs

private lemma oz_ang {m n : ℕ} (h : m ≤ n) (c : Vec3) : ang c ^ m ≤ ang c ^ n := pow_le_pow_right₀ (one_le_ang c) h

private lemma oz_bound_mono {C K ε : ℝ} {q : ℕ} {F : Approx} {p : ℝ × ℝ} (h : ExpBound C ε 3 F p) (hC : 0 ≤ C) (hCK : C ≤ K) (hε : 0 < ε) (hq : 3 ≤ q) :
    ExpBound K ε q F p := by
  have up : ∀ (e : ℝ) (c : Vec3), 0 ≤ e → C * e * ang c ^ 3 ≤ K * e * ang c ^ q := fun e c he =>
    mul_le_mul (mul_le_mul_of_nonneg_right hCK he) (oz_ang hq c) (pow_nonneg (by have := one_le_ang c; linarith only [this]) 3)
      (mul_nonneg (hC.trans hCK) he)
  intro c
  obtain ⟨h1, h2, h3, h4⟩ := h c
  exact ⟨h1, h2.trans (up _ c hε.le), h3.trans (up _ c (sq_nonneg _)), h4.trans (up _ c (sq_nonneg _))⟩

private lemma oz_fields_mono {K K' C₀ T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} (h : IsFields K C₀ T ε U F) (hK : 0 < K) (hKK : K ≤ K') (hε : 0 < ε) :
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

/-- The upper bound for `k = 0` and small `ε`. -/
private theorem oz_small (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ p > (6 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ < ⊤ → relEnt f₀ (flowGas U 0) < ⊤ → IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
        relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2)) := by
  have hT := hU.T_pos
  obtain ⟨m, B, K, G, X, hG⟩ := flowUnit_exists hU
  obtain ⟨χ₁, χ₄, hχ₁, hχ₄⟩ := exists_linSolutions₂ H (m := 3) (by norm_num)
  obtain ⟨K₁, hK₁, C₀, hC₀, hfields⟩ := first_fields hU hG χ₁ χ₄
  obtain ⟨Ce, hCe, hexp⟩ := first_exp hG hχ₁.toIsLinSolution hχ₄.toIsLinSolution
  have hC₀0 : 0 < C₀ := by linarith only [hC₀, hG.one_le_K]
  obtain ⟨Ka, hKa⟩ : ∃ Ka, Ka = max K₁ Ce := ⟨_, rfl⟩
  have a1 : K₁ ≤ Ka := by rw [hKa]; exact le_max_left _ _
  have a2 : Ce ≤ Ka := by rw [hKa]; exact le_max_right _ _
  have hKa1 : 1 ≤ Ka := le_trans hK₁ a1
  have hKa0 : 0 < Ka := by linarith only [hKa1]
  obtain ⟨Cd, hCd, hdef⟩ := first_defect Ka C₀ 8
  obtain ⟨Cr, hCr, hres⟩ := first_res hG hχ₁.toIsLinSolution hχ₄.toIsLinSolution Ka C₀
  obtain ⟨Kb, hKb⟩ : ∃ Kb, Kb = max Ka (max Cd Cr) := ⟨_, rfl⟩
  have b1 : Ka ≤ Kb := by rw [hKb]; exact le_max_left _ _
  have b2 : Cd ≤ Kb := by rw [hKb]; exact (le_max_left _ _).trans (le_max_right _ _)
  have b3 : Cr ≤ Kb := by rw [hKb]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hKb1 : 1 ≤ Kb := hKa1.trans b1
  obtain ⟨b₀, hb₀, δ₀, hδ₀, hup⟩ := upper_small H hU Kb C₀ (q := 8) (by norm_num) (n := 1) le_rfl
  obtain ⟨b, hb⟩ : ∃ b, b = min b₀ (1 / 16) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact lt_min hb₀ (by norm_num)
  have hbb : b ≤ b₀ := by rw [hb]; exact min_le_left _ _
  have hb16 : b ≤ 1 / 16 := by rw [hb]; exact min_le_right _ _
  have hbq : b * ((8 : ℕ) : ℝ) ≤ 1 / 2 := by push_cast; linarith only [hb16]
  obtain ⟨C, hC, e₁, he₁, hup⟩ := hup b ⟨hb0, hbb⟩ δ₀ ⟨hδ₀.1, le_rfl⟩
  obtain ⟨e₂, he₂, hdef⟩ := hdef ⟨Ka, 1, C₀, 8, 2, b, δ₀⟩ ⟨rfl, rfl, rfl⟩
  obtain ⟨e₃, he₃, hres⟩ := hres ⟨Ka, 1, C₀, 8, 2, b, δ₀⟩ ⟨rfl, rfl, rfl⟩
  refine ⟨C, hC, min e₁ (min e₂ e₃), ⟨lt_min he₁.1 (lt_min he₂.1 he₃.1), (min_le_left _ _).trans_lt he₁.2⟩, ?_⟩
  intro ε hε p hp f f₀ hm h0 hn hfin hf t ht
  have hε0 := hε.1
  have l1 : ε ≤ e₁ := hε.2.trans (min_le_left _ _)
  have l2 : ε ≤ e₂ := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l3 : ε ≤ e₃ := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := l1.trans he₁.2.le
  have hεI : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε0, hε1⟩
  obtain ⟨Rs, hRs⟩ : ∃ Rs, Rs = δ₀ * (Consts.mk Ka 1 C₀ 8 2 b δ₀).R ε := ⟨_, rfl⟩
  have hRs' : Rs = δ₀ * ε ^ (-b) := hRs
  obtain ⟨F, hF⟩ : ∃ F, F = firstApprox G χ₁ χ₄ ε Rs := ⟨_, rfl⟩
  have goodOf : ∀ K' : ℝ, 1 ≤ K' → (Consts.mk K' 1 C₀ 8 2 b δ₀).Good := fun K' h => ⟨h, one_pos, hC₀0, hb0, hδ₀.1, hδ₀.2.le⟩
  have far : ∀ t ∈ Icc 0 (T / ε), ∀ y, C₀ / ε ≤ |y| → ∀ c, F.ψ₀ t y c = 0 := fun t ht y hy c => by
    rw [hF]
    exact (hexp ε hεI Rs t ht y).2 ((div_le_div_of_nonneg_right hC₀ hε0.le).trans hy) c
  have near : ∀ K' ≥ Ce, ∀ t ∈ Icc 0 (T / ε), ∀ y, ∀ᶠ p in 𝓝 ((t, y) : ℝ × ℝ), ExpBound K' ε 8 F p := fun K' hK' t ht y => by
    filter_upwards [(hexp ε hεI Rs t ht y).1] with p hp
    rw [hF]
    exact oz_bound_mono hp (by linarith only [hCe]) hK' hε0 (by norm_num)
  have hfa : IsFields Ka C₀ T ε U F := by rw [hF]; exact hfields Ka a1 C₀ le_rfl ε hεI Rs
  have pre : ∀ K' ≥ Ka, IsPre ⟨K', 1, C₀, 8, 2, b, δ₀⟩ T ε U F := fun K' hK' =>
    { toIsFields := oz_fields_mono hfa hKa0 hK' hε0
      good := goodOf K' (hKa1.trans hK'), hbq := hbq, T_pos := hT, ε_pos := hε0, ε_le := hε1
      radius := by rw [hF]; exact hRs
      ψ_near := near K' (a2.trans hK'), ψ_far := far }
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg _
  have horth : ∀ t ∈ Icc 0 (T / ε), ∀ y, OrthInv (F.maxw t y) (F.ψ₀ t y) := fun t ht y =>
    (first_lin hG hχ₁.toIsLinSolution hχ₄.toIsLinSolution hεI Rs hF ht y).2
  have hd := hdef T ε U F l2 (pre Ka le_rfl) horth
  have hr := hres ε ⟨hε0, l3⟩ (by rw [← hRs, ← hF]; exact pre Ka le_rfl)
  rw [← hRs, ← hF] at hr
  have hpos : ∀ t ∈ Icc 0 (T / ε), ∀ y c, 0 ≤ F.gas t y c := fun t ht y c => by
    have h6 : 0 < F.τ t y := (inv_pos.2 hKa0).trans_le (hfa.box_τ t ht y).1
    have h7 : 0 < F.θ t y := (inv_pos.2 hKa0).trans_le (hfa.box_θ t ht y).1
    have h8 : 0 < (F.τ t y)⁻¹ := inv_pos.2 h6
    unfold Approx.gas Approx.maxw Approx.ρ maxwellian
    positivity
  have eRs : F.Rs = Rs := by rw [hF]; rfl
  have hraw : IsRaw ⟨Kb, 1, C₀, 8, 1 + 1, b, δ₀⟩ (1 + 1) T ε U F :=
    { toIsPre := pre Kb b1
      defect_le := fun t ht y j => ⟨(hd t ht y j).1.trans (mul_le_mul_of_nonneg_right b2 hε2),
        (hd t ht y j).2.1.trans (mul_le_mul_of_nonneg_right b2 hε2), (hd t ht y j).2.2.trans (mul_le_mul_of_nonneg_right b2 hε2)⟩
      res := fun t ht y c => by
        refine (hr t ht y c).trans ?_
        rw [eRs]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b3 ?_)
          (pow_nonneg (by have := one_le_ang c; linarith only [this]) _)) (hpos t ht y c)
        split_ifs
        · linarith only [hε2, hε0]
        · linarith only [hε2] }
  have hKb0 : 0 ≤ Kb := by linarith only [hKb1]
  have htr : IsTrunc Kb C₀ T ε 8 1 F F.zero :=
    { τ := rfl, u := rfl, θ := rfl, Rs := rfl, meas := fun _ _ => measurable_const
      bound := fun t ht y c => by
        change |(0 : ℝ)| ≤ _
        rw [abs_zero]
        exact mul_nonneg (mul_nonneg hKb0 hε0.le) (pow_nonneg (by have := one_le_ang c; linarith only [this]) _)
      diff := fun t ht y c => by
        have h5 := ((near Kb (a2.trans b1) t ht y).self_of_nhds c).2.1
        change |F.ψ₀ t y c - 0| ≤ _
        rw [sub_zero, pow_one]
        exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h5
      far := fun _ _ _ _ _ => rfl }
  have hmap : IsMassMap F (T / ε) (flowMass (scaleFlow ε U)) := by rw [hF]; exact first_map hU hG χ₁ χ₄ hεI Rs
  have hfld : ∀ s ∈ Icc 0 T, F.zero.fieldEps (flowMass (scaleFlow ε U)) ε s = flowGas U s := fun s hs => by
    rw [hF]; exact oz_field hU hG χ₁ χ₄ hε0 Rs hs
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hfinal := hup ε ⟨hε0, l1⟩ F F.zero _ hraw htr hmap p hp f f₀ hm h0 hn (by rw [hfld 0 hT0]; exact hfin) hf t ht
  rw [hfld 0 hT0, hfld t ht] at hfinal
  exact hfinal

/-- **Theorem 1.1, the upper bound for `k = 0`:** for every smooth flow of Euler there is `C` such that for all `ε ∈ (0, 1]` and all data there is exactly one solution on
`[0, T]`, and its entropy relative to the local Maxwellian of the flow is at most `C (H₀ + ε²)`, where `H₀` is its value at the time zero. -/
theorem theorem_1_1_upper_zero (H : CitedInputs) {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ C : ℝ, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ < ⊤ →
      relEnt f₀ (flowGas U 0) < ⊤ →
        ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) f f₀ ∧ (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) g f₀ → ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f t) ∧
          ∀ t ∈ Icc 0 T, relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2)) := by
  obtain ⟨C₁, hC₁, e, he, hsmall⟩ := oz_small H hU
  obtain ⟨C₂, hlarge⟩ := flow_first_pass H hU
  obtain ⟨A, hA⟩ : ∃ A, A = max C₂ 0 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact le_max_right _ _
  have hA2 : C₂ ≤ A := by rw [hA]; exact le_max_left _ _
  have hei : 1 ≤ e⁻¹ := (one_le_inv₀ he.1).2 he.2.le
  refine ⟨C₁ + A * e⁻¹, ?_⟩
  intro p hp ε hε f₀ hm h0 hn hfin
  obtain ⟨f, hf, huniq, hbound⟩ := hlarge p hp ε hε f₀ hm h0 hn hfin
  refine ⟨f, hf, huniq, fun t ht => ?_⟩
  by_cases h : ε ≤ e
  · refine (hsmall ε ⟨hε.1, h⟩ p hp f f₀ hm h0 hn hfin hf t ht).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    linarith only [mul_nonneg hA0 (by linarith only [hei] : (0 : ℝ) ≤ e⁻¹)]
  · have h1 : ε ≤ e⁻¹ * ε ^ 2 := by
      have h2 : e ≤ ε := (not_le.1 h).le
      calc ε = e⁻¹ * (e * ε) := by rw [← mul_assoc, inv_mul_cancel₀ he.1.ne', one_mul]
        _ ≤ e⁻¹ * (ε * ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hε.1.le) (by linarith only [hei])
        _ = _ := by ring
    have hE : (0 : ℝ) ≤ e⁻¹ := by linarith only [hei]
    have h3 : relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε ≤ ENNReal.ofReal e⁻¹ * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2)) := by
      rw [mul_add, ← ENNReal.ofReal_mul hE]
      refine add_le_add ?_ (ENNReal.ofReal_le_ofReal h1)
      calc relEnt f₀ (flowGas U 0) = 1 * relEnt f₀ (flowGas U 0) := (one_mul _).symm
        _ ≤ _ := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hei) le_rfl
    calc relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C₂ * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) := hbound t ht
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal e⁻¹ * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2))) := mul_le_mul' (ENNReal.ofReal_le_ofReal hA2) h3
      _ = ENNReal.ofReal (A * e⁻¹) * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal (ε ^ 2)) := by rw [ENNReal.ofReal_mul hA0, mul_assoc]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith only [hC₁])) le_rfl

end HilbertExpansion

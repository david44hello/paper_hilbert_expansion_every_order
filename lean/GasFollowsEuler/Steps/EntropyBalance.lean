-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCrude

public import GasFollowsEuler.Steps.ErrPoint

public import GasFollowsEuler.Steps.TestBalance

public import GasFollowsEuler.Steps.EntropyBalanceAuxG

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The part of the balance that has no sign for a general reference: the places with a small density and the term with `𝖯`. It is
zero for an expanding reference with `A = ∂_y ū`. -/
noncomputable def signDefect (C₀ : ℝ) (F : Ref) (A : ℝ → ℝ → ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (A t (y t x) / 2 *
      min (macroP (F.τ t (y t x)) (F.ent t (y t x)) (fun v => f t (x, v)))
        (C₀ * velEnt (fun v => f t (x, v)) (F.gas t (y t x)))
    - F.a t (y t x) * macroP (F.τ t (y t x)) (F.ent t (y t x)) (fun v => f t (x, v)))

section Parts

open EntAux

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

private lemma errBound_meas {α' : Type*} [MeasurableSpace α'] (α β γ t₀ : ℝ) {t a ρ e : α' → ℝ} (ht : Measurable t)
    (ha : Measurable a) (hρ : Measurable ρ) (he : Measurable e) :
    Measurable fun s => errBound α β γ t₀ (t s) (a s) (ρ s) (e s) := by
  have hR : Measurable fun s => cutRadius β t₀ (t s) ^ (-α) := ((cutRadius_meas β t₀).comp ht).pow_const _
  have hx : Measurable fun s => Real.exp (-(α * γ * (t s - t₀))) := by fun_prop
  unfold errBound
  exact ((measurable_const.mul ((((hρ.mul (he.pow_const _)).add ((ha.pow_const 2).mul he)).add
    ((ha.pow_const 2).mul (he.pow_const _))).add (ha.pow_const _))).add
    ((ha.mul (hx.add hR)).mul (he.pow_const _))).add ((ha.add hρ).mul hR)

/-- The balance of `𝓔 - 𝓒` on the whole line, for fixed constants. -/
private lemma balance_line (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {p₁ : ℝ} (hp₁ : p ≤ p₁) {χ₁ χ₄ : Vec3 → ℝ}
    {α β γ K C C₀ d : ℝ} (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β ≤ 1 / 20) (hβγ : 8 * β ≤ γ) (hγ : γ ≤ 1)
    (hC : 0 ≤ C) (hcb : CB F A t₀ T χ₁ χ₄ β K) (hs : TailSplit p₁ 13 W γ t₀ T f) (hE : weightedEnt F y f t₀ < ⊤)
    (hd : 0 ≤ d) (hd1 : d ≤ 1 / 2)
    (hpb : ∀ q ∈ Icc t₀ T, ∀ (y' : ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T q F A r g → entProd g ≠ ⊤ →
          -(F.θ q y' * (entProd g).toReal) + balance F q y' g - (∫ v, Q g v * corr F χ₁ χ₄ β t₀ q y' v)
              - (∫ v, g v * corrDeriv F χ₁ χ₄ β t₀ q y' (fun v => v 0 * dens g - massFlux g) v) ≤
            -(c.m / 2 * (entProdCorr (F.θ q y') (corr F χ₁ χ₄ β t₀ q y') g).toReal)
              + (A q y' / 2 * min (macroP (F.τ q y') (F.ent q y') g) (C₀ * velEnt g (F.gas q y'))
                - F.a q y' * macroP (F.τ q y') (F.ent q y') g)
              + C * errBound α β γ t₀ q (A q y') (r q y') (velEnt g (F.gas q y')))
    (hcorr : ∀ (Cχ L : ℝ) (χ : ℝ → ℝ), IsCut Cχ L χ → ∀ t ∈ Icc t₀ T,
      ENNReal.ofReal |corrInt F χ₁ χ₄ β t₀ y f χ t| ≤ ENNReal.ofReal d * (1 + weightedEnt F y f t))
    {gr : ℝ → ℝ} (hgr : ∀ t ∈ Icc t₀ T, ∀ y', r t y' ≤ gr t) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    weightedEnt F y f t + ENNReal.ofReal (c.m / 2) * corrProd F χ₁ χ₄ β t₀ y f t₀ t ≤
      ENNReal.ofReal (1 + 2 * d) * (weightedEnt F y f t₀ + ENNReal.ofReal d * (1 + weightedEnt F y f t₀) + ENNReal.ofReal d
        + (∫⁻ q in Icc t₀ t, signDefect C₀ F A y f q)
        + ∫⁻ q in Icc t₀ t, ENNReal.ofReal C * (errG c α β γ t₀ gr r q * (1 + weightedEnt F y f q))) := by
  obtain ⟨⟨M, hM0, hM⟩, hprod⟩ := prod_finite h hE
  obtain ⟨Cχ, hCχ, hχe⟩ := exists_cut
  obtain ⟨a, b, hab⟩ := flux_err h hcb hCχ hM0 hM
  have hsub : ∀ q ∈ Icc t₀ t, q ∈ Icc t₀ T := fun q hq => ⟨hq.1, hq.2.trans ht.2⟩
  have ht₀I : t₀ ∈ Icc t₀ T := ⟨le_rfl, h.hT⟩
  have hm2 : 0 ≤ c.m / 2 := by have := h.good.m_pos; linarith
  have hDfin : (∫⁻ q in Icc t₀ t, ∫⁻ x : ℝ, entProd (fun v => f q (x, v))) < ⊤ :=
    (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans_lt hprod
  set er : ℝ × ℝ → ℝ := fun q => C * errBound α β γ t₀ (pj t₀ T q.1) (A (pj t₀ T q.1) (y (pj t₀ T q.1) q.2))
    (r (pj t₀ T q.1) (y (pj t₀ T q.1) q.2))
    (velEnt (fun v => f q.1 (q.2, v)) (F.gas (pj t₀ T q.1) (y (pj t₀ T q.1) q.2))) with her
  have herm : Measurable er := measurable_const.mul
    (errBound_meas α β γ t₀ (pj_cont.measurable.comp measurable_fst) (A_gl h) (r_gl h) (velEnt_joint h))
  set sd : ℝ × ℝ → ℝ := fun q => A q.1 (y q.1 q.2) / 2 *
      min (macroP (F.τ q.1 (y q.1 q.2)) (F.ent q.1 (y q.1 q.2)) (fun v => f q.1 (q.2, v)))
        (C₀ * velEnt (fun v => f q.1 (q.2, v)) (F.gas q.1 (y q.1 q.2)))
    - F.a q.1 (y q.1 q.2) * macroP (F.τ q.1 (y q.1 q.2)) (F.ent q.1 (y q.1 q.2)) (fun v => f q.1 (q.2, v)) with hsd
  have hpt : ∀ q ∈ Icc t₀ t, ∀ᵐ x : ℝ, entProd (fun v => f q (x, v)) ≠ ⊤ → dφ F χ₁ χ₄ β t₀ y f q x ≠ ⊤ ∧
      -(F.θ q (y q x) * (entProd (fun v => f q (x, v))).toReal) + balance F q (y q x) (fun v => f q (x, v))
        - (∫ v, Q (fun v => f q (x, v)) v * corr F χ₁ χ₄ β t₀ q (y q x) v)
        - (∫ v, f q (x, v) * corrDeriv F χ₁ χ₄ β t₀ q (y q x)
            (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v) ≤
        -(c.m / 2 * (dφ F χ₁ χ₄ β t₀ y f q x).toReal) + sd (q, x) + er (q, x) := by
    intro q hq
    have hqI := hsub q hq
    filter_upwards [err_setting h hp₁ hβ hβ1 hβγ hγ hs hqI] with x hx hD
    have hcm : Measurable fun v => corr F χ₁ χ₄ β t₀ q (y q x) v := by
      have h1 := s_corr h hcb q x
      rwa [pj_eq hqI] at h1
    refine ⟨(complete_square h.hp (θ_pos h hqI _) hx.adm hcm (hcb.b q hqI _) hD).1, ?_⟩
    have h2 := hpb q hqI (y q x) _ hx hD
    simp only [hsd, her, pj_eq hqI]
    exact h2
  set R : ℝ≥0∞ := weightedEnt F y f t₀ + ENNReal.ofReal d * (1 + weightedEnt F y f t₀)
    + ENNReal.ofReal d * (1 + weightedEnt F y f t)
    + (∫⁻ q in Icc t₀ t, ENNReal.ofReal C * (errG c α β γ t₀ gr r q * (1 + weightedEnt F y f q)))
    + ∫⁻ q in Icc t₀ t, signDefect C₀ F A y f q with hR
  set e₀ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (a * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) +
    b * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) with he₀
  have hEr : (∫⁻ q in Icc t₀ t, ∫⁻ x : ℝ, ENNReal.ofReal (er (q, x))) ≤
      ∫⁻ q in Icc t₀ t, ENNReal.ofReal C * (errG c α β γ t₀ gr r q * (1 + weightedEnt F y f q)) := by
    refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
    have hqI := hsub q hq
    have h1 := err_space h hqI (α := α) (β := β) (γ := γ) hα hα1 (hgr q hqI)
    calc _ = ∫⁻ x : ℝ, ENNReal.ofReal C * ENNReal.ofReal (errBound α β γ t₀ q (A q (y q x)) (r q (y q x))
          (velEnt (fun v => f q (x, v)) (F.gas q (y q x)))) := by
          refine lintegral_congr fun x => ?_
          simp only [her, pj_eq hqI]
          rw [ENNReal.ofReal_mul hC]
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl h1
  -- the measurable version of the production with the completed square
  set Dg : ℝ × ℝ → ℝ≥0∞ := fun q => entProdCorr (F.θ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2))
    (corr F χ₁ χ₄ β t₀ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)) fun v => f q.1 (q.2, v) with hDg
  have hDgm : Measurable Dg := entProdCorr_joint h.sol.meas (θ_gl h)
    (φ := fun q => corr F χ₁ χ₄ β t₀ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)) (corr_joint h hcb.c₁ hcb.c₄ β)
  have hDgeq : ∀ q ∈ Icc t₀ t, ∀ x, Dg (q, x) = dφ F χ₁ χ₄ β t₀ y f q x := by
    intro q hq x
    simp only [hDg, dφ, pj_eq (hsub q hq)]
  have key : ∀ n : ℕ, (∫⁻ z in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (wEnt F y f t z)) +
      ENNReal.ofReal (c.m / 2) * (∫⁻ q in Icc t₀ t, ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), Dg (q, x)) ≤
      R + (e₀ n * volume (Icc t₀ t) + e₀ n * volume (Icc t₀ t)) := by
    intro n
    have hL : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    obtain ⟨χ, hχ⟩ := hχe _ hL
    have h1 := cut_level h hcb hL hχ le_rfl ht.1 ht.2 hDfin hm2 herm hpt
      (Y := fun _ => e₀ n) (Y₂ := fun _ => e₀ n) (fun q hq => (hab n χ hχ q (hsub q hq)).1)
      (fun q hq => (hab n χ hχ q (hsub q hq)).2)
    have h2 : ENNReal.ofReal (c.m / 2) * (∫⁻ q in Icc t₀ t, ∫⁻ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), Dg (q, x)) ≤
        ∫⁻ q in Icc t₀ t, ∫⁻ x : ℝ, wt χ x * (ENNReal.ofReal (c.m / 2) * dφ F χ₁ χ₄ β t₀ y f q x) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_ (setLIntegral_le_lintegral (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) _)
      refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
      rw [hDgeq q hq, show wt χ x = 1 by unfold wt; rw [hχ.eq_one x hx]; simp, one_mul]
    refine (add_le_add (entW_ge hχ t) h2).trans (h1.trans ?_)
    rw [setLIntegral_const, ← add_assoc]
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    rw [hR]
    refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) hEr) (le_of_eq rfl)
    · exact entW_le _ (wt_le hχ) t₀
    · exact hcorr _ _ χ hχ t₀ ht₀I
    · exact hcorr _ _ χ hχ t ht
  have herr : Tendsto (fun n => e₀ n * volume (Icc t₀ t) + e₀ n * volume (Icc t₀ t)) atTop (𝓝 0) := by
    have hp6 : (0 : ℝ) < (p - 6) / 2 := by linarith [h.hp]
    have h1 := ENNReal.Tendsto.mul_const (b := volume (Icc t₀ t)) (err_tendsto hp6 a b)
      (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    rw [zero_mul] at h1
    have h2 := h1.add h1
    rwa [add_zero] at h2
  have hlim := cut_limit (g := fun z => ENNReal.ofReal (wEnt F y f t z)) hDgm (a := ENNReal.ofReal (c.m / 2))
    ENNReal.ofReal_ne_top herr (s := t₀) (t := t) key
  have hcp : (∫⁻ q in Icc t₀ t, ∫⁻ x : ℝ, Dg (q, x)) = corrProd F χ₁ χ₄ β t₀ y f t₀ t := by
    refine setLIntegral_congr_fun measurableSet_Icc fun q hq => ?_
    exact lintegral_congr fun x => hDgeq q hq x
  rw [hcp] at hlim
  refine absorb hd hd1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM t ht)) le_self_add ?_
  refine hlim.trans (le_of_eq ?_)
  rw [hR]; ring

/-- The second inequality: the entropy production is bounded by the one with the completed square. -/
private lemma prod_le_corr (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {p₁ : ℝ} (hp₁ : p ≤ p₁) {χ₁ χ₄ : Vec3 → ℝ}
    {β γ K C₂ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 20) (hβ2 : 8 * β ≤ 1 / 2) (hβγ : 8 * β ≤ γ) (hγ : γ ≤ 1) (hC₂ : 0 ≤ C₂)
    (hcb : CB F A t₀ T χ₁ χ₄ β K) (hsp : TailSplit p₁ 13 W γ t₀ T f) (hE : weightedEnt F y f t₀ < ⊤)
    (hq : ∀ q ∈ Icc t₀ T, ∀ (y' : ℝ) (g : Vec3 → ℝ), ErrorSetting c p W β γ t₀ T q F A r g →
      quadForm (F.θ q y') (corr F χ₁ χ₄ β t₀ q y') g ≤ C₂ * t₀ ^ (8 * β) * A q y' ^ 2)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₀ y f s t +
      ENNReal.ofReal (2 / c.m * C₂ * c.C * (kc c * (c.Cl 1 + c.C))) *
        ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + weightedEnt F y f q) := by
  obtain ⟨-, hprod⟩ := prod_finite h hE
  have hsub : ∀ q ∈ Icc s t, q ∈ Icc t₀ T := fun q hq => ⟨hs.trans hq.1, hq.2.trans ht⟩
  have hm := h.good.m_pos
  have hcC := h.good.one_le_C
  have hkc := (kc_bounds h.good).1
  have hCl1 := h.good.Cl_nonneg 1
  have ht₀0 : 0 < t₀ := by linarith [h.ht₀]
  have hDfin : (∫⁻ q in Icc s t, ∫⁻ x : ℝ, entProd (fun v => f q (x, v))) < ⊤ :=
    (lintegral_mono_set (Icc_subset_Icc hs ht)).trans_lt hprod
  have hDq : ∀ᵐ q ∂(volume.restrict (Icc s t)), (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) < ⊤ :=
    ae_lt_top ((entProd_meas h.sol.meas).lintegral_prod_right') hDfin.ne
  set Dg : ℝ × ℝ → ℝ≥0∞ := fun q => entProdCorr (F.θ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2))
    (corr F χ₁ χ₄ β t₀ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)) fun v => f q.1 (q.2, v) with hDg
  have hDgm : Measurable Dg := entProdCorr_joint h.sol.meas (θ_gl h)
    (φ := fun q => corr F χ₁ χ₄ β t₀ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)) (corr_joint h hcb.c₁ hcb.c₄ β)
  have hDgeq : ∀ q ∈ Icc s t, ∀ x, Dg (q, x) = dφ F χ₁ χ₄ β t₀ y f q x := by
    intro q hq x
    simp only [hDg, dφ, pj_eq (hsub q hq)]
  set k₂ : ℝ := kc c * (c.Cl 1 + c.C) with hk₂
  have hk₂0 : 0 ≤ k₂ := by positivity
  have key : ∀ᵐ q ∂(volume.restrict (Icc s t)), (∫⁻ x : ℝ, entProd (fun v => f q (x, v))) ≤
      2 * (∫⁻ x : ℝ, Dg (q, x)) + ENNReal.ofReal (2 / c.m * C₂ * c.C * k₂) *
        (ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + weightedEnt F y f q)) := by
    filter_upwards [hDq, ae_restrict_mem measurableSet_Icc] with q hqD hqm
    have hqI := hsub q hqm
    have hq0 : 0 < q := by linarith [hqI.1]
    have hq1 : 1 ≤ q := h.ht₀.trans hqI.1
    have hpr : Measurable fun x : ℝ => (q, x) := measurable_prodMk_left
    have hDx : ∀ᵐ x : ℝ, entProd (fun v => f q (x, v)) < ⊤ :=
      ae_lt_top ((entProd_meas h.sol.meas).comp hpr) hqD.ne
    have hqp : 0 < q ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hq0 _
    have hpt : ∀ᵐ x : ℝ, entProd (fun v => f q (x, v)) ≤ 2 * Dg (q, x) +
        ENNReal.ofReal (2 / c.m * C₂ * c.C * q ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (A q (y q x)) := by
      filter_upwards [hDx, err_setting h hp₁ hβ hβ1 hβγ hγ hsp hqI] with x hxD hx
      have hcm : Measurable fun v => corr F χ₁ χ₄ β t₀ q (y q x) v := by
        have h1 := s_corr h hcb q x
        rwa [pj_eq hqI] at h1
      have hθ := θ_pos h hqI (y q x)
      obtain ⟨h1, -, h3⟩ := complete_square h.hp hθ hx.adm hcm (hcb.b q hqI _) hxD.ne
      have h4 := hq q hqI (y q x) _ hx
      have hA0 := h.ref.A_nonneg q hqI (y q x)
      have hA1 := h.ref.A_le q hqI (y q x)
      have hθm := (h.ref.box_θ q hqI (y q x)).1
      have h5 : t₀ ^ (8 * β) * A q (y q x) ≤ c.C * q ^ (-(1 / 2) : ℝ) := by
        calc _ ≤ q ^ (8 * β) * (c.C / q) :=
              mul_le_mul (Real.rpow_le_rpow ht₀0.le hqI.1 (by linarith)) hA1 hA0 (Real.rpow_nonneg hq0.le _)
          _ = c.C * q ^ (8 * β - 1) := by rw [Real.rpow_sub hq0, Real.rpow_one]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by linarith)
      have h6 : 2 / F.θ q (y q x) * quadForm (F.θ q (y q x)) (corr F χ₁ χ₄ β t₀ q (y q x)) (fun v => f q (x, v)) ≤
          2 / c.m * C₂ * c.C * q ^ (-(1 / 2) : ℝ) * A q (y q x) := by
        have h7 : 0 ≤ t₀ ^ (8 * β) := Real.rpow_nonneg ht₀0.le _
        calc _ ≤ 2 / F.θ q (y q x) * (C₂ * t₀ ^ (8 * β) * A q (y q x) ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ 2 / c.m * (C₂ * t₀ ^ (8 * β) * A q (y q x) ^ 2) := by gcongr
          _ = 2 / c.m * C₂ * A q (y q x) * (t₀ ^ (8 * β) * A q (y q x)) := by ring
          _ ≤ 2 / c.m * C₂ * A q (y q x) * (c.C * q ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring
      have h8 : dφ F χ₁ χ₄ β t₀ y f q x ≠ ⊤ := h1
      rw [hDgeq q hqm, ← ENNReal.ofReal_toReal hxD.ne, ← ENNReal.ofReal_toReal h8,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (h3.trans (add_le_add le_rfl h6))
    refine (lintegral_mono_ae hpt).trans ?_
    have m1 : Measurable fun x : ℝ => 2 * Dg (q, x) := (hDgm.comp hpr).const_mul 2
    rw [lintegral_add_left m1, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add le_rfl ((mul_le_mul' le_rfl (A_int1 h hqI)).trans (le_of_eq ?_))
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  unfold totalProd
  refine (lintegral_mono_ae key).trans ?_
  have m2 : Measurable fun q : ℝ => 2 * ∫⁻ x : ℝ, Dg (q, x) := hDgm.lintegral_prod_right'.const_mul 2
  rw [lintegral_add_left m2, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (mul_le_mul' le_rfl (le_of_eq ?_)) le_rfl
  refine setLIntegral_congr_fun measurableSet_Icc fun q hq => ?_
  exact lintegral_congr fun x => hDgeq q hq x

/-- The last step in the algebra. -/
private lemma final_sum {E₀ S I J : ℝ≥0∞} {d b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hdb : 4 * d ≤ b)
    (hI : ENNReal.ofReal (1 + 2 * d) * I ≤ J) :
    ENNReal.ofReal (1 + 2 * d) * (E₀ + ENNReal.ofReal d * (1 + E₀) + ENNReal.ofReal d + S + I) ≤
      ENNReal.ofReal (1 + b) * E₀ + ENNReal.ofReal b + ENNReal.ofReal (1 + b) * S + J := by
  have hfirst : ENNReal.ofReal (1 + 2 * d) * (E₀ + ENNReal.ofReal d * (1 + E₀) + ENNReal.ofReal d) ≤
      ENNReal.ofReal (1 + b) * E₀ + ENNReal.ofReal b := by
    have e1 : E₀ + ENNReal.ofReal d * (1 + E₀) + ENNReal.ofReal d = ENNReal.ofReal (1 + d) * E₀ + ENNReal.ofReal (2 * d) := by
      rw [ENNReal.ofReal_add zero_le_one hd0, ENNReal.ofReal_one, two_mul, ENNReal.ofReal_add hd0 hd0]; ring
    rw [e1, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
    refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) (ENNReal.ofReal_le_ofReal ?_) <;> nlinarith
  have hSS : ENNReal.ofReal (1 + 2 * d) * S ≤ ENNReal.ofReal (1 + b) * S :=
    mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add hfirst hSS) hI

end Parts

/-- The balance of the weighted entropy, integrated over space and time, for a general reference. -/
theorem entropy_balance (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ l₁ > (1 : ℝ), ∀ c : RefConst, c.Good → c.l₀ ≤ l₁ → ∃ C₀ ≥ (1 : ℝ), ∀ χ₁ χ₄ : Vec3 → ℝ,
      IsLinSolution (growthExp (min p 13)) zeta₁ χ₁ → IsLinSolution (growthExp (min p 13)) zeta₄ χ₄ →
      ∀ W ≥ (1 : ℝ), ∀ γ ∈ Ioc (0 : ℝ) 1,
        ∃ C ≥ (1 : ℝ), ∃ ts ≥ (1 : ℝ), ∃ α ∈ Ioo (0 : ℝ) 1, ∃ β ∈ Ioo (0 : ℝ) 1,
          ∀ (t₀ T x₀ : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
            ts ≤ t₀ → t₀ ≤ T → IsRef c t₀ T F A r → IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
            (∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W) → TailSplit p 13 W γ t₀ T f →
            IsMassCoord t₀ x₀ (Icc t₀ T) f y → weightedEnt F y f t₀ < ⊤ →
              (∃ g : ℝ → ℝ, Measurable g ∧ (∫⁻ q in Icc t₀ T, ENNReal.ofReal (g q)) ≤ ENNReal.ofReal (C * t₀ ^ (-α)) ∧
                ∀ t ∈ Icc t₀ T, weightedEnt F y f t + ENNReal.ofReal (c.m / 2) * corrProd F χ₁ χ₄ β t₀ y f t₀ t ≤
                  ENNReal.ofReal (1 + C * t₀ ^ (-α)) * weightedEnt F y f t₀ + ENNReal.ofReal (C * t₀ ^ (-α)) +
                    ENNReal.ofReal (1 + C * t₀ ^ (-α)) * (∫⁻ q in Icc t₀ t, signDefect C₀ F A y f q) +
                    ∫⁻ q in Icc t₀ t, ENNReal.ofReal (g q) * (1 + weightedEnt F y f q)) ∧
              (∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → totalProd f s t ≤ 2 * corrProd F χ₁ χ₄ β t₀ y f s t +
                ENNReal.ofReal C * ∫⁻ q in Icc s t, ENNReal.ofReal (q ^ (-(1 / 2) : ℝ)) * (1 + weightedEnt F y f q)) := by
  have hp' : 6 < min p 13 := lt_min hp (by norm_num)
  have hp13 : min p 13 ≤ 13 := min_le_right _ _
  have hpp : min p 13 ≤ p := min_le_left _ _
  obtain ⟨α₀, hα₀, hpb⟩ := pointwise_balance H hp' hp13
  have hα1 : α₀ < 1 := by linarith [hα₀.2]
  refine ⟨1 / (1 - α₀), by rw [gt_iff_lt, lt_div_iff₀ (by linarith)]; linarith [hα₀.1], fun c hc hl => ?_⟩
  obtain ⟨C₀, hC₀, hpb⟩ := hpb hc
  refine ⟨C₀, hC₀, fun χ₁ χ₄ h₁ h₄ W hW γ hγ => ?_⟩
  obtain ⟨C₁, hC₁, ts₁, hts₁, hpb⟩ := hpb α₀ ⟨hα₀.1, le_rfl⟩ χ₁ χ₄ h₁ h₄ W hW
  obtain ⟨α₂, hα₂, hcs⟩ := corr_small hp' hp13
  obtain ⟨C₂, hC₂, hcs⟩ := hcs hc α₂ ⟨hα₂.1, le_rfl⟩ χ₁ χ₄ h₁ h₄ W hW
  have hα21 : α₂ < 1 := by linarith [hα₂.2]
  have hcα := hc.α_pos
  have hcC := hc.one_le_C
  have hkc := (EntAux.kc_bounds hc).1
  have hCl1 := hc.Cl_nonneg 1
  have hm := hc.m_pos
  have hγ0 : 0 < γ := hγ.1
  have hγ1 : γ ≤ 1 := hγ.2
  set β : ℝ := min (c.α / 16) (γ / 32) with hβ
  have hβ0 : 0 < β := lt_min (by positivity) (by positivity)
  have hβa : 16 * β ≤ c.α := by have := min_le_left (c.α / 16) (γ / 32); linarith
  have hβg : 32 * β ≤ γ := by have := min_le_right (c.α / 16) (γ / 32); linarith
  set α' : ℝ := β * min α₀ α₂ with hα'
  have hmin0 : 0 < min α₀ α₂ := lt_min hα₀.1 hα₂.1
  have hα'0 : 0 < α' := mul_pos hβ0 hmin0
  have hα'a : α' ≤ α₀ * β := by
    rw [hα', mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hβ0.le
  have hα'b : α' ≤ α₂ * β := by
    rw [hα', mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hβ0.le
  have hα'1 : α' < 1 := by nlinarith [hα₀.1]
  obtain ⟨K₃, hK₃, hG⟩ := EntAux.errG_int hc (γ := γ) hα₀.1 hα1 hβ0 (by linarith) hβa hγ0 hl hα'a
  have hCl2 : 0 ≤ c.Cl (1 / (1 - α₂)) ^ (1 - α₂) := Real.rpow_nonneg (hc.Cl_nonneg _) _
  set K₄ : ℝ := C₂ * (EntAux.kc c ^ 2 * (c.Cl (1 / (1 - α₂)) ^ (1 - α₂) + c.C) + EntAux.kc c * (c.Cl 1 + c.C)) with hK₄
  have hK₄0 : 0 ≤ K₄ := by positivity
  set K₅ : ℝ := 2 / c.m * C₂ * c.C * (EntAux.kc c * (c.Cl 1 + c.C)) with hK₅
  have hK₅0 : 0 ≤ K₅ := by positivity
  set Cf : ℝ := 4 * K₄ + 2 * C₁ * K₃ + K₅ + 1 with hCf
  have hC₁K₃ : 0 ≤ 2 * C₁ * K₃ := by positivity
  refine ⟨Cf, by linarith, max ts₁ (max 1 ((2 * K₄ + 1) ^ (1 / α'))), (le_max_left 1 _).trans (le_max_right _ _),
    α', ⟨hα'0, hα'1⟩, β, ⟨hβ0, by linarith⟩, ?_⟩
  intro t₀ T x₀ F A r f f₀ y hts hT hF hf hb hs hy hE
  have hts1 : ts₁ ≤ t₀ := (le_max_left _ _).trans hts
  have ht₀ : 1 ≤ t₀ := ((le_max_left 1 _).trans (le_max_right _ _)).trans hts
  have ht₀0 : 0 < t₀ := by linarith
  have hts2 : (2 * K₄ + 1) ^ (1 / α') ≤ t₀ := ((le_max_right 1 _).trans (le_max_right _ _)).trans hts
  have hctx : EntAux.Ctx c (min p 13) W t₀ T x₀ F A r f f₀ y :=
    ⟨hc, hp', hW, ht₀, hT, hF, EntAux.sol_mono hpp hf, fun t ht => (EntAux.phaseNorm_mono hpp _).trans (hb t ht), hy⟩
  obtain ⟨K, hcb⟩ := EntAux.cb_exists (T := T) hc hp' h₁ h₄ hβ0 (by linarith) ht₀ hF
  set τ : ℝ := t₀ ^ (-α') with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ht₀0 _
  set d : ℝ := K₄ * τ with hd
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 / 2 := by
    have e1 : 2 * K₄ + 1 ≤ t₀ ^ α' := by
      calc 2 * K₄ + 1 = ((2 * K₄ + 1) ^ (1 / α')) ^ α' := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα'0.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hts2 hα'0.le
    have e2 : τ * t₀ ^ α' = 1 := by rw [hτ, ← Real.rpow_add ht₀0]; simp
    have e3 : τ * (2 * K₄ + 1) ≤ 1 := (mul_le_mul_of_nonneg_left e1 hτ0.le).trans e2.le
    rw [hd]; nlinarith
  obtain ⟨gr, hgrm, hgr, hgri⟩ := hF.r_sup
  have hset : ∀ q ∈ Icc t₀ T, ∀ᵐ x : ℝ, ErrorSetting c (min p 13) W β γ t₀ T q F A r fun v => f q (x, v) :=
    fun q hq => EntAux.err_setting hctx hpp hβ0 (by linarith) (by linarith) hγ1 hs hq
  refine ⟨?_, ?_⟩
  · set Gm : ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (2 * C₁) * EntAux.errG c α₀ β γ t₀ gr r q with hGm
    have hGmm : Measurable Gm := (EntAux.errG_meas hF.r_meas hgrm α₀ β γ t₀).const_mul _
    have hGi : (∫⁻ q in Icc t₀ T, Gm q) ≤ ENNReal.ofReal (2 * C₁ * K₃ * τ) := by
      rw [hGm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ENNReal.ofReal (2 * C₁) * ENNReal.ofReal (K₃ * τ) := mul_le_mul' le_rfl (hG ht₀ hT hF hgrm hgri)
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    refine ⟨fun q => (Gm q).toReal, hGmm.ennreal_toReal, ?_, fun t ht => ?_⟩
    · calc _ ≤ ∫⁻ q in Icc t₀ T, Gm q := lintegral_mono fun q => ENNReal.ofReal_toReal_le
        _ ≤ _ := hGi
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hτ0.le)
    · have hline := balance_line hctx hpp hα₀.1 hα1 hβ0 (by linarith) (by linarith) hγ1 (by linarith : (0 : ℝ) ≤ C₁) hcb hs hE
        hd0 hd1 (C₀ := C₀) (fun q hq y' g hg hD => hpb β γ t₀ T q y' F A r g hg hts1 hD)
        (fun Cχ L χ hχ q hq => EntAux.corrInt_bound hctx hcb hβ0 (by linarith) hχ hq (by linarith) hα₂.1 hα21 hα'b (by
          filter_upwards [hset q hq] with x hx
          exact (hcs β γ t₀ T q (y q x) F A r _ hx).1)) hgr ht
      refine hline.trans ?_
      have hGfin : ∀ᵐ q ∂(volume.restrict (Icc t₀ t)), Gm q < ⊤ :=
        ae_lt_top hGmm ((lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans_lt
          (hGi.trans_lt ENNReal.ofReal_lt_top)).ne
      have hI : ENNReal.ofReal (1 + 2 * d) * (∫⁻ q in Icc t₀ t, ENNReal.ofReal C₁ *
          (EntAux.errG c α₀ β γ t₀ gr r q * (1 + weightedEnt F y f q))) ≤
          ∫⁻ q in Icc t₀ t, ENNReal.ofReal (Gm q).toReal * (1 + weightedEnt F y f q) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [hGfin] with q hq
        rw [ENNReal.ofReal_toReal hq.ne, hGm]
        simp only
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C₁ * (EntAux.errG c α₀ β γ t₀ gr r q * (1 + weightedEnt F y f q))) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
          _ = _ := by ring
      have hdC : 4 * d ≤ Cf * τ := by
        have e1 : 4 * K₄ ≤ Cf := by linarith
        calc 4 * d = 4 * K₄ * τ := by rw [hd]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e1 hτ0.le
      exact final_sum hd0 hd1 hdC hI
  · intro s t hst0 hst ht
    have h2 := prod_le_corr hctx hpp hβ0 (by linarith) (by linarith) (by linarith) hγ1 (by linarith : (0 : ℝ) ≤ C₂) hcb hs hE
      (fun q hq y' g hg => (hcs β γ t₀ T q y' F A r g hg).2.2) hst0 hst ht
    refine h2.trans (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl))
    change K₅ ≤ Cf
    linarith

end GasFollowsEuler

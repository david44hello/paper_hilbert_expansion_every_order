-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.Local

public import HilbertExpansion.Steps.CancelAux

public import HilbertExpansion.Steps.CancelProd

public import HilbertExpansion.Steps.CancelForm

public import HilbertExpansion.Steps.CancelFirst

public import HilbertExpansion.Steps.CancelSecond

public import HilbertExpansion.Steps.CancelThird

public import HilbertExpansion.Steps.CancelFourth

import Mathlib.Tactic

@[expose] public section

/-!
# The linear terms cancel (Lemma 3.3)
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma cn_combine {α : Type*} [MeasurableSpace α] {μ : Measure α} {A A' J W U E : α → ℝ}
    (iA : Integrable A μ) (iA' : Integrable A' μ) (iW : Integrable W μ) (iU : Integrable U μ)
    (hA : (∫ q, A' q ∂μ) = ∫ q, A q ∂μ) (hJ : ∀ q, J q = -(A q) - A' q - W q) (hE : ∀ q, E q = A q - U q) :
    1 / 4 * (∫ q, W q ∂μ) + 1 / 2 * (∫ q, U q ∂μ) = -(1 / 2) * (∫ q, E q ∂μ) - 1 / 4 * (∫ q, J q ∂μ) := by
  have e1 : (∫ q, J q ∂μ) = (∫ q, (-(A q) - A' q - W q) ∂μ) := integral_congr_ae (Filter.Eventually.of_forall hJ)
  have e2 : (∫ q, (-(A q) - A' q - W q) ∂μ) = (∫ q, (-(A q) - A' q) ∂μ) - (∫ q, W q ∂μ) :=
    integral_sub (iA.neg.sub iA') iW
  have e3 : (∫ q, (-(A q) - A' q) ∂μ) = (∫ q, -(A q) ∂μ) - (∫ q, A' q ∂μ) := integral_sub iA.neg iA'
  have e4 : (∫ q, -(A q) ∂μ) = -(∫ q, A q ∂μ) := by rw [integral_neg]
  have e5 : (∫ q, E q ∂μ) = (∫ q, (A q - U q) ∂μ) := integral_congr_ae (Filter.Eventually.of_forall hE)
  have e6 : (∫ q, (A q - U q) ∂μ) = (∫ q, A q ∂μ) - (∫ q, U q ∂μ) := integral_sub iA iU
  linarith only [e1, e2, e3, e4, e5, e6, hA]

/-- (3.12): `𝖶₁ + 𝖶₂` has no term that is linear in `G` on the ball. -/
private lemma cn_exact {ψ g h : Vec3 → ℝ} {S : Set Vec3} (hψ : Measurable ψ) (hd : ∀ q, |cnD ψ q| ≤ 1 / 2)
    (hg : CnFine g) (hh : CnFine h) (hpos : ∀ v, 0 < h v) (hc : ∀ q, cnY h q = Real.exp (cnD ψ q) * cnX h q)
    (iW : Integrable (cnW ψ g) collMeasure) (iU : Integrable (cnU ψ g h S) collMeasure) :
    1 / 4 * (∫ q, cnW ψ g q ∂collMeasure) + 1 / 2 * (∫ q, cnU ψ g h S q ∂collMeasure) =
      -(1 / 2) * (∫ q, cnE ψ g h S q ∂collMeasure) - 1 / 4 * (∫ q, cnJ ψ g h q ∂collMeasure) := by
  have hs := cn_swap_A hψ hd hg hh
  refine cn_combine (cn_int_A hψ hd hg hh) hs.1 iW iU hs.2 (fun q => ?_) (fun q => ?_)
  · have h0 : 0 < cnX h q := mul_pos (hpos _) (hpos _)
    have h1 := cn_point (cnR q) (cnD ψ q) (cnX g q) (cnY g q) h0
    rw [← hc q] at h1
    exact h1
  · exact cn_ring_first (cnR q) (Real.exp (cnD ψ q) - 1) (cnX g q - cnX h q) (cnT g h S q)

private lemma cn_split {α : Type*} [MeasurableSpace α] {μ : Measure α} {f a b c : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (h : ∀ x, f x = a x + b x + c x) :
    (∫ x, f x ∂μ) = (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + (∫ x, c x ∂μ) := by
  have e1 : (∫ x, f x ∂μ) = (∫ x, (a x + b x + c x) ∂μ) := integral_congr_ae (Filter.Eventually.of_forall h)
  have e2 : (∫ x, (a x + b x + c x) ∂μ) = (∫ x, (a x + b x) ∂μ) + (∫ x, c x ∂μ) := integral_add (ha.add hb) hc
  have e3 : (∫ x, (a x + b x) ∂μ) = (∫ x, a x ∂μ) + (∫ x, b x ∂μ) := integral_add ha hb
  linarith only [e1, e2, e3]

/-! ### The numbers -/

private lemma cn_min {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : min x y ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_min hx.1 hy.1, (min_le_left _ _).trans_lt hx.2⟩

private lemma cn_small {b : ℝ} {q : ℕ} (hbq : b * (2 * (q : ℝ) + 7) ≤ 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ε * (ε ^ (-b)) ^ (2 * q + 7) ≤ η := by
  obtain ⟨ε₀, h0, h1⟩ := eps_small (a := (1 / 2 : ℝ)) (by norm_num) hη
  refine ⟨ε₀, h0, fun ε hε => ?_⟩
  have he := h1 ε hε
  have e1 : ε ≤ 1 := hε.2.trans h0.2.le
  have h := eps_R_pow (b := b) hε.1 1 (2 * q + 7)
  rw [pow_one] at h
  rw [h]
  refine (Real.rpow_le_rpow_of_exponent_ge hε.1 e1 ?_).trans he
  push_cast
  linarith only [hbq]

private lemma cn_final {D W₁ W₂ I₁ I₂ T₅ T₆ y ε e t s c₃ c₄ c₅ c₆ : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : t = D + s)
    (he : 0 ≤ e) (hε : 0 ≤ ε) (hεy : ε ≤ y) (p₃ : 0 ≤ c₃) (p₄ : 0 ≤ c₄) (p₅ : 0 ≤ c₅)
    (hy : 12 * (c₃ + c₄ + c₅) * y ≤ 1) (hW : W₁ + W₂ = -(1 / 2) * I₁ - 1 / 4 * I₂)
    (h₁ : |I₁| ≤ c₃ * y * t) (h₂ : |I₂| ≤ c₄ * y * t) (h₅ : |T₅| ≤ c₅ * ε * (Real.sqrt e * Real.sqrt t))
    (h₆ : |T₆| ≤ c₆ * (ε * e + s)) :
    3 / 4 * D - (c₅ + c₆ + 1) * ε * e - (c₅ + c₆ + 1) * s ≤ D + W₁ + (W₂ + T₅ + T₆) := by
  have ht0 : 0 ≤ t := by linarith
  have hy0 : 0 ≤ y := hε.trans hεy
  have hst : Real.sqrt e * Real.sqrt t ≤ e + t := by
    have a1 := Real.sq_sqrt he
    have a2 := Real.sq_sqrt ht0
    have a3 := sq_nonneg (Real.sqrt e - Real.sqrt t)
    have a4 : (Real.sqrt e - Real.sqrt t) ^ 2 =
        Real.sqrt e ^ 2 + Real.sqrt t ^ 2 - 2 * (Real.sqrt e * Real.sqrt t) := by ring
    linarith only [a1, a2, a3, a4, he, ht0]
  have k5 := h₅.trans (mul_le_mul_of_nonneg_left hst (mul_nonneg p₅ hε))
  have k5' : c₅ * ε * t ≤ c₅ * y * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεy p₅) ht0
  have ky : 12 * (c₃ + c₄ + c₅) * y * t ≤ 1 * t := mul_le_mul_of_nonneg_right hy ht0
  have n3 : 0 ≤ c₃ * y * t := mul_nonneg (mul_nonneg p₃ hy0) ht0
  have n4 : 0 ≤ c₄ * y * t := mul_nonneg (mul_nonneg p₄ hy0) ht0
  have n5 : 0 ≤ ε * e := mul_nonneg hε he
  have n6 : 0 ≤ c₅ * s := mul_nonneg p₅ hs
  have u1 := (abs_le.1 h₁).2
  have u2 := (abs_le.1 h₂).2
  have u5 := (abs_le.1 k5).1
  have u6 := (abs_le.1 h₆).1
  have l5 : c₅ * ε * (e + t) = c₅ * (ε * e) + c₅ * ε * t := by ring
  have l6 : c₆ * (ε * e + s) = c₆ * (ε * e) + c₆ * s := by ring
  have ly : 12 * (c₃ + c₄ + c₅) * y * t = 12 * (c₃ * y * t) + 12 * (c₄ * y * t) + 12 * (c₅ * y * t) := by ring
  have lg : 3 / 4 * D - (c₅ + c₆ + 1) * ε * e - (c₅ + c₆ + 1) * s =
      3 / 4 * D - c₅ * (ε * e) - c₆ * (ε * e) - ε * e - c₅ * s - c₆ * s - s := by ring
  rw [lg]
  rw [l5] at u5
  rw [l6] at u6
  rw [ly] at ky
  linarith only [hW, u1, u2, u5, u6, ky, k5', n3, n4, n5, n6, ht, hD, hs]

/-! ### The data at a point of `𝒢` -/

private lemma cn_near {κ κ' R : ℝ} {A A' : ℕ} {P : Loc} {g : Vec3 → ℝ} (hR : 1 ≤ R) (h : P.Near κ A R g)
    (hκ : velEnt g P.gas < κ') (hA : A' ≤ A) : P.Near κ' A' R g :=
  ⟨h.fin, hκ, h.small.trans (ENNReal.ofReal_le_ofReal
    (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hR) A') (pow_le_pow_right₀ hR hA)))⟩

private lemma cn_setup (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ Cb Kn : ℝ, ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∃ b₀ > (0 : ℝ),
      ∀ b ∈ Ioc (0 : ℝ) b₀, b * (2 * (q : ℝ) + 7) ≤ 1 / 2 ∧ ∀ N : ℕ, 1 ≤ N → ∃ C2 C4 : ℝ,
        ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε →
          ∀ g : Vec3 → ℝ, P.Near κ₀ A (ε ^ (-b)) g →
            ∃ (a : ℝ) (V : Vec3) (ϑ : ℝ), CnData Cb Kn C2 C4 q b ε N P g a V ϑ := by
  obtain ⟨Cb, hCb, κ1, hκ1, δ1, hδ1, A1, h1⟩ := local_exists H (B := B) hm K q
  obtain ⟨κ2, hκ2, δ2, hδ2, A2, h2⟩ := local_bounds H (B := B) hm K q Cb
  obtain ⟨κ3, hκ3, δ3, hδ3, h3⟩ := tt_small (B := B) hm K q
  obtain ⟨κ4, hκ4, δ4, hδ4, Al, hAl, A4, b4, hb4, h4⟩ := lemma_3_1 H (B := B) hm K q
  obtain ⟨κ5, hκ5, δ5, hδ5, Kn, hKn, h5⟩ := loc_near (B := B) hm
  obtain ⟨Ae, hAe, h6⟩ := loc_entropy (B := B) hm K q
  refine ⟨Cb, Kn, min κ1 (min κ2 (min κ3 (min κ4 κ5))), cn_min hκ1 (cn_min hκ2 (cn_min hκ3 (cn_min hκ4 hκ5))),
    min δ1 (min δ2 (min δ3 (min δ4 δ5))), cn_min hδ1 (cn_min hδ2 (cn_min hδ3 (cn_min hδ4 hδ5))),
    max A1 (max A2 (max A4 1)), fun A hA => ?_⟩
  simp only [max_le_iff] at hA
  obtain ⟨hA1, hA2, hA4, hA0⟩ := hA
  obtain ⟨b1, hb1, g1⟩ := h1 A hA1
  obtain ⟨b2, hb2, g2⟩ := h2 A hA2
  obtain ⟨b3, hb3, g3⟩ := h3 A
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hq7 : (0 : ℝ) < 2 * (2 * (q : ℝ) + 7) := by linarith
  have hb5 : (0 : ℝ) < 1 / (2 * (2 * (q : ℝ) + 7)) := div_pos one_pos hq7
  refine ⟨min b1 (min b2 (min b3 (min b4 (1 / (2 * (2 * (q : ℝ) + 7)))))),
    lt_min hb1 (lt_min hb2 (lt_min hb3 (lt_min hb4 hb5))), fun b hb => ?_⟩
  obtain ⟨hb0, hb'⟩ := hb
  simp only [le_min_iff] at hb'
  obtain ⟨l1, l2, l3, l4, l5⟩ := hb'
  have l6 := (le_div_iff₀ hq7).1 l5
  have hbb : b * (2 * (q : ℝ) + 7) ≤ 1 / 2 := by linarith only [l6]
  have hbn : 0 ≤ b * (q : ℝ) := mul_nonneg hb0.le hq0
  have hbq : b * (q : ℝ) ≤ 1 / 2 := by linarith only [hbb, hbn, hb0]
  refine ⟨hbb, fun N hN => ?_⟩
  obtain ⟨ε1, hε1, f1⟩ := g1 b ⟨hb0, l1⟩
  obtain ⟨C2, hC2, ε2, hε2, f2⟩ := g2 b ⟨hb0, l2⟩ N hN
  obtain ⟨C3, hC3, ε3, hε3, f3⟩ := g3 b ⟨hb0, l3⟩
  obtain ⟨C4, hC4, ε4, hε4, f4⟩ := h4 b ⟨hb0, l4⟩ N Kn⁻¹ (inv_pos.2 (by linarith))
  obtain ⟨ε5, hε5, f5⟩ := h5 K q b hb0 hbq
  obtain ⟨ε6, hε6, f6⟩ := R_large hb0 C3
  obtain ⟨ε7, hε7, f7⟩ := psi_small K q hb0 hbq (η := 1 / 2) (by norm_num)
  refine ⟨C2, C4, min ε1 (min ε2 (min ε3 (min ε4 (min ε5 (min ε6 ε7))))),
    cn_min hε1 (cn_min hε2 (cn_min hε3 (cn_min hε4 (cn_min hε5 (cn_min hε6 hε7))))), fun ε hε δ hδ P hP g hg => ?_⟩
  obtain ⟨he0, he⟩ := hε
  simp only [le_min_iff] at he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := he
  obtain ⟨hd0, hd⟩ := hδ
  simp only [le_min_iff] at hd
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  have hεone : ε ≤ 1 := e1.trans hε1.2.le
  have hR : 1 ≤ ε ^ (-b) := one_le_R hb0.le ⟨he0, hεone⟩
  have hk := hg.near
  simp only [lt_min_iff] at hk
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨a, V, ϑ, p1, p2, p3, p4, p5, par, orth, small⟩ :=
    f1 ε ⟨he0, e1⟩ δ ⟨hd0, d1⟩ P hP g (cn_near hR hg k1 (le_refl A))
  obtain ⟨mom, rel⟩ := f2 ε ⟨he0, e2⟩ δ ⟨hd0, d2⟩ P hP g (cn_near hR hg k2 (le_refl A)) a V ϑ p1 p2 p3 p4 p5 orth small
  have ht := (f3 ε ⟨he0, e3⟩ δ ⟨hd0, d3⟩ P hP g (cn_near hR hg k3 (le_refl A))).2
  have tail := (f4 ε ⟨he0, e4⟩ δ ⟨hd0, d4⟩ P hP g (cn_near hR hg k4 hA4)).1
  obtain ⟨⟨r0, r1⟩, ⟨r2, r3⟩, r4, r5⟩ := f5 ε ⟨he0, e5⟩ δ ⟨hd0, d5⟩ P hP g hg.fin k5
  obtain ⟨s1, s2⟩ := f7 ε ⟨he0, e7⟩ m B δ P hP
  have en := (h6 b δ ε P he0 hP (fun v => (s1 v).trans (by norm_num)) g hg.fin).2.1
  have tt1 : P.tt ε N g ≤ 1 := by
    have x := ht N hN
    have y := f6 ε ⟨he0, e6⟩
    have z : ε ^ (-b) ≤ (ε ^ (-b)) ^ A := le_of_eq_of_le (pow_one _).symm (pow_le_pow_right₀ hR hA0)
    have pos : 0 < (ε ^ (-b)) ^ A := pow_pos (lt_of_lt_of_le one_pos hR) A
    refine x.trans ?_
    rw [← div_eq_mul_inv]
    exact (div_le_one pos).2 (y.trans z)
  exact ⟨a, V, ϑ,
    { one_le_Cb := hCb
      one_le_Kn := hKn
      fin := hg.fin
      prod := cn_finite hg.fin ((inv_pos.2 (by linarith)).trans_le r0) hg.small
      psi := s1
      half := s2
      a_lo := p1
      a_hi := p2
      V_le := p3
      t_lo := p4
      t_hi := p5
      par := par
      ent_nonneg := en
      ent_le := k1.le.trans hκ1.2.le
      dens_le := r1
      rad_lo := r2
      rad_hi := r3
      cen := r4
      far := r5
      tt_le := tt1
      mom := mom
      rel := rel
      tail := tail }⟩

/-- **Lemma 3.3.** The linear terms cancel. Here `Q̂ = Q(F̂, F̂)`. -/
theorem lemma_3_3 (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (K : ℝ) (q : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ N ≥ 1, ∃ C ≥ (1 : ℝ),
      ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ P : Loc, P.Adm m B K q b δ ε → ∀ g : Vec3 → ℝ,
        P.Near κ₀ A (ε ^ (-b)) g →
          3 / 4 * (prodψ P.ψ g).toReal - C * ε * velEnt g P.gas - C * ε ^ N ≤
            (entProd g).toReal + (∫ v, Q g v * P.ψ v) + ∫ v in ballB (ε ^ (-b)) g, (g v - P.gas v) * (Q P.gas v / P.gas v) := by
  obtain ⟨Cb, Kn, κ₀, hκ, δ₀, hδ₀, A₀, h⟩ := cn_setup H (B := B) hm K q
  refine ⟨κ₀, hκ, δ₀, hδ₀, A₀, fun A hA => ?_⟩
  obtain ⟨b₀, hb₀, hb⟩ := h A hA
  refine ⟨b₀, hb₀, fun b hbm N hN => ?_⟩
  obtain ⟨hbq, hb2⟩ := hb b hbm
  obtain ⟨C2, C4, ε1, hε1, h1⟩ := hb2 N hN
  obtain ⟨c₃, hc₃, h3⟩ := cn_first (B := B) hm K q Cb Kn C2 C4 hbm.1 N
  obtain ⟨c₄, hc₄, h4⟩ := cn_second (B := B) hm K q Cb Kn C2 C4 hbm.1 N
  obtain ⟨c₅, hc₅, h5⟩ := cn_third (B := B) hm K q Cb Kn C2 C4 hbm.1 N
  obtain ⟨c₆, hc₆, h6⟩ := cn_fourth (B := B) hm K q Cb Kn C2 C4 hbm.1 N
  have hpos : 0 < 12 * (c₃ + c₄ + c₅) := by linarith
  obtain ⟨ε2, hε2, hs⟩ := cn_small hbq (inv_pos.2 hpos)
  refine ⟨c₅ + c₆ + 1, by linarith, min ε1 ε2, cn_min hε1 hε2, fun ε hε δ hδ P hP g hg => ?_⟩
  have he1 : ε ∈ Ioc (0 : ℝ) ε1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have he2 : ε ∈ Ioc (0 : ℝ) ε2 := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have heo : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, he1.2.trans hε1.2.le⟩
  obtain ⟨a, V, ϑ, D⟩ := h1 ε he1 δ hδ P hP g hg
  have hCbi : 0 < Cb⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos D.one_le_Cb)
  have ha : 0 < a := lt_of_lt_of_le hCbi D.a_lo
  have hϑ : 0 < ϑ := lt_of_lt_of_le hCbi D.t_lo
  have hR : 1 ≤ ε ^ (-b) := one_le_R hbm.1.le heo
  have hd : ∀ z, |cnD P.ψ z| ≤ 1 / 2 := fun z => D.half z.1.1 z.1.2 z.2
  have fg := cn_fine_of_fin D.fin
  have fh := cn_fine_loc (P := P) V ha hϑ hP.meas D.psi
  have hp := cn_loc_pos P V ha hϑ
  have hc := cn_loc_coll P a V ϑ
  have hS : MeasurableSet (ballB (ε ^ (-b)) g) := by
    unfold ballB
    exact measurableSet_closedBall
  obtain ⟨iW, hprod⟩ := cn_production D.fin D.prod hP.meas D.psi
  obtain ⟨i1, iU, hW2⟩ := cn_second_form hS hP.meas hd fg fh hp hc
  have hex := cn_exact hP.meas hd fg fh hp hc iW iU
  have b3 := h3 ε heo δ P hP g a V ϑ D
  have b4 := h4 ε heo δ P hP g a V ϑ D
  obtain ⟨i5, b5⟩ := h5 ε heo δ P hP g a V ϑ D
  obtain ⟨i6, b6⟩ := h6 ε heo δ P hP g a V ϑ D
  have hsp : (∫ v in ballB (ε ^ (-b)) g, (g v - P.gas v) * (Q P.gas v / P.gas v)) =
      (∫ v in ballB (ε ^ (-b)) g, (g v - P.locGas a V ϑ v) * (Q (P.locGas a V ϑ) v / P.locGas a V ϑ v)) +
      (∫ v in ballB (ε ^ (-b)) g,
        (g v - P.locGas a V ϑ v) * (Q P.gas v / P.gas v - Q (P.locGas a V ϑ) v / P.locGas a V ϑ v)) +
      (∫ v in ballB (ε ^ (-b)) g, (P.locGas a V ϑ v - P.gas v) * (Q P.gas v / P.gas v)) :=
    cn_split i1 i5 i6 (fun v => cn_ring_split (g v) (P.locGas a V ϑ v) (P.gas v) (Q P.gas v / P.gas v)
      (Q (P.locGas a V ϑ) v / P.locGas a V ϑ v))
  have hy := mul_le_mul_of_nonneg_left (hs ε he2) hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at hy
  have hεy : ε ≤ ε * (ε ^ (-b)) ^ (2 * q + 7) := le_mul_of_one_le_right hε.1.le (one_le_pow₀ hR)
  have htt : P.tt ε N g = (prodψ P.ψ g).toReal + ε ^ N := rfl
  have hfin := cn_final (D := (prodψ P.ψ g).toReal) (s := ε ^ N) ENNReal.toReal_nonneg (pow_nonneg hε.1.le N) htt
    D.ent_nonneg hε.1.le hεy (by linarith) (by linarith) (by linarith) hy hex b3 b4 b5 b6
  rw [hsp, hW2, hprod]
  exact hfin

end HilbertExpansion

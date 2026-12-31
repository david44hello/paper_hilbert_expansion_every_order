-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.PointGoodAux

public import HilbertExpansion.Steps.DisplaceAux

import Mathlib.Tactic

@[expose] public section

/-!
# Proposition 4.2: the velocities outside of the ball
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Reading the definitions -/

private lemma pgo_ang (v : Vec3) : ang v = Real.sqrt (1 + ‖v‖ ^ 2) := by
  first
    | rfl
    | (unfold ang; rfl)
    | (simp [ang]; done)

private lemma pgo_fin_nonneg {g : Vec3 → ℝ} (hg : VelFin g) (v : Vec3) : 0 ≤ g v := by
  first
    | exact hg.2.1 v
    | exact hg.1 v
    | exact hg.nonneg v
    | exact hg.2.2 v
    | exact hg.1.2 v
    | exact hg.1.2.1 v

private lemma pgo_fin_meas {g : Vec3 → ℝ} (hg : VelFin g) : Measurable g := hg.meas

private lemma pgo_fin_int {g : Vec3 → ℝ} (hg : VelFin g) : Integrable (fun v => ang v ^ 2 * g v) :=
  velFin_int hg (φ := fun v => ang v ^ 2) (tb_ang_meas.pow_const 2) zero_le_one fun v => by rw [abs_of_nonneg (sq_nonneg _), one_mul]

private lemma pgo_dens (g : Vec3 → ℝ) : dens g = ∫ v, g v := by
  first
    | rfl
    | (simp [dens]; done)

private lemma pgo_flux (g : Vec3 → ℝ) : massFlux g = ∫ v : Vec3, v 0 * g v := by
  first
    | rfl
    | (simp only [massFlux]; done)
    | (simp only [massFlux, mul_comm]; done)

private lemma pgo_rel {b : ℝ} (hb : 0 < b) : relDensity 1 b = -Real.log b - 1 + b := by
  first
    | (unfold relDensity; rw [Real.log_div one_ne_zero hb.ne', Real.log_one]; ring)
    | (simp only [relDensity, one_div, Real.log_inv, one_mul]; ring)
    | (simp [relDensity]; ring)

private lemma pgo_logRate (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) {g g' : Vec3 → ℝ} (v : Vec3) (h1 : dens g' = dens g)
    (h2 : massFlux g' = massFlux g) : F.logRate Y t x y' g' v = F.logRate Y t x y' g v := by
  first
    | (unfold Approx.logRate; rw [h1, h2]; done)
    | (simp only [Approx.logRate, h1, h2]; done)

private lemma pgo_box {m B : ℝ} {S : State} (h : S.InBox m B) :
    m ≤ S.ρ ∧ S.ρ ≤ B ∧ |S.u| ≤ B ∧ m ≤ S.θ ∧ S.θ ≤ B := by
  first
    | exact h
    | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    | exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩
    | (cases h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption)

private lemma pgo_adm {m B K b δ ε : ℝ} {q : ℕ} {P : Loc} (h : P.Adm m B K q b δ ε) : P.S.InBox m B ∧ Measurable P.ψ := by
  first
    | exact ⟨h.1, h.2.1⟩
    | exact ⟨h.1, h.2.2.1⟩
    | exact ⟨h.box, h.meas⟩
    | (cases h; exact ⟨by assumption, by assumption⟩)

private lemma pgo_near_ent {P : Loc} {κ R : ℝ} {A : ℕ} {g : Vec3 → ℝ} (h : P.Near κ A R g) : velEnt g P.gas < κ := by
  first
    | exact h.2.1
    | exact h.2.2
    | exact h.2.2.1
    | exact h.1
    | exact h.ent
    | (cases h; assumption)

private lemma pgo_tt (P : Loc) (ε : ℝ) (N : ℕ) (g : Vec3 → ℝ) : P.tt ε N g = (prodψ P.ψ g).toReal + ε ^ N := by
  first
    | rfl
    | (simp [Loc.tt]; done)

/-- `Near` with an exponent gives `Near` with every smaller one. -/
private lemma pgo_near_anti {P : Loc} {κ R : ℝ} {A A' : ℕ} {g : Vec3 → ℝ} (hR : 1 ≤ R) (hA : A' ≤ A) (h : P.Near κ A R g) :
    P.Near κ A' R g := by
  have hp : (R ^ A)⁻¹ ≤ (R ^ A')⁻¹ := inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hR) _) (pow_le_pow_right₀ hR hA)
  exact ⟨h.fin, h.near, h.small.trans (ENNReal.ofReal_le_ofReal hp)⟩

private lemma pgo_e1 : ‖(e1 : Vec3)‖ = 1 := stdBasis_norm 0

private lemma pgo_ball {R : ℝ} {g : Vec3 → ℝ} {v : Vec3} (h : v ∈ (ballB R g)ᶜ) : R * bulkRadius g < ‖v - bulkCenter g‖ := by
  first
    | (simpa [ballB, dist_eq_norm] using h)
    | (simpa [ballB, dist_eq_norm, mul_comm] using h)

private lemma pgo_log_max {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (U v : Vec3) :
    Real.log (maxwellian a U θ v) = Real.log a - 3 / 2 * Real.log (2 * Real.pi * θ) - ‖v - U‖ ^ 2 / (2 * θ) := by
  have hp : 0 < 2 * Real.pi * θ := by positivity
  first
    | (unfold maxwellian
       rw [Real.log_mul (mul_pos ha (Real.rpow_pos_of_pos hp _)).ne' (Real.exp_ne_zero _),
         Real.log_mul ha.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp, Real.log_exp]
       ring)
    | (unfold maxwellian
       rw [Real.log_mul (div_pos ha (Real.rpow_pos_of_pos hp _)).ne' (Real.exp_ne_zero _),
         Real.log_div ha.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp, Real.log_exp]
       ring)

private lemma pgo_state_gas (S : State) (v : Vec3) : S.gas v = maxwellian S.ρ (S.u • e1) S.θ v := by
  first
    | rfl
    | (simp [State.gas]; done)

private lemma pgo_psi_zero (F : Approx) (hR : 0 < F.Rs) (t y : ℝ) {w : Vec3} (hw : 2 * F.Rs ≤ ‖w‖) : F.ψ t y w = 0 := by
  have h : 2 - ‖w‖ / F.Rs ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hR]
    exact hw
  first
    | (unfold Approx.ψ; rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]; done)
    | (unfold Approx.ψ; rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]; done)
    | (simp [Approx.ψ, Real.smoothTransition.zero_of_nonpos h]; done)

/-- The radius `R_* = δ R` of the cut-off. -/
private lemma pgo_Rs {K c C₀ b δ T ε : ℝ} {q K₀ : ℕ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ}
    (h : IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r) : F.Rs = δ * ε ^ (-b) := by
  first
    | exact h.Rs_eq
    | exact h.Rs
    | exact h.hRs
    | exact h.cut
    | exact h.radius
    | (cases h; assumption)

/-- The bounds for the fields of an approximate solution (`first_τ`, `first_u`, `first_θ` and the box). -/
private lemma pgo_fields (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (b δ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ), 0 < ε → ε ≤ 1 →
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ y : ℝ,
        (DifferentiableAt ℝ (fun s => F.ρ s y) t ∧ DifferentiableAt ℝ (F.ρ t) y ∧
          DifferentiableAt ℝ (fun s => F.θ s y) t ∧ DifferentiableAt ℝ (F.θ t) y) ∧
        (|deriv (fun s => F.ρ s y) t| ≤ C * ε ∧ |deriv (F.ρ t) y| ≤ C * ε ∧
          |deriv (fun s => F.θ s y) t| ≤ C * ε ∧ |deriv (F.θ t) y| ≤ C * ε) ∧
        (|F.acc t y| ≤ C * ε ∧ |F.ux t y| ≤ C * ε ∧ |F.u t y| ≤ C) ∧
        (C⁻¹ ≤ F.ρ t y ∧ F.ρ t y ≤ C ∧ C⁻¹ ≤ F.θ t y ∧ F.θ t y ≤ C) := by
  by_cases hK : 1 ≤ K
  swap
  · exact ⟨1, le_rfl, fun b δ T ε U F r _ _ hF => absurd hF.good.one_le_K hK⟩
  have hK0 : 0 < K := by linarith
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have hK2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  refine ⟨K ^ 3, one_le_pow₀ hK, fun b δ T ε U F r hε hε1 hF t ht y => ?_⟩
  obtain ⟨d1, d2, d3, d4⟩ := pf_ρ hF ht y
  obtain ⟨d5, d6⟩ := pf_θ hF ht y
  obtain ⟨-, hρ0, hθ0⟩ := pf_pos hF ht y
  obtain ⟨r1, r2⟩ := approx_ρ_box hF ht y
  obtain ⟨r3, r4⟩ := hF.box_θ t ht y
  have hεK := mul_le_mul_of_nonneg_right hK3 hε.le
  have hεK2 := mul_le_mul_of_nonneg_right hK2 hε.le
  have hi : (K ^ 3)⁻¹ ≤ K⁻¹ := inv_anti₀ hK0 hK3
  have hq : ∀ w : ℝ, |w / F.ρ t y| ≤ K * ε * K → |w| ≤ K ^ 3 * ε := fun w hw => by
    rw [abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0] at hw
    have := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ K * ε * K)
    refine (hw.trans this).trans (le_of_eq ?_)
    show K * ε * K * K = _
    ring
  have hux : |F.ux t y| ≤ K ^ 3 * ε := by
    unfold Approx.ux
    rw [abs_mul, abs_of_pos hρ0]
    have := mul_le_mul r2 (hF.first_u t ht y).2 (abs_nonneg _) hK0.le
    refine this.trans ?_
    show K * (K * ε) ≤ _
    linarith only [hεK2]
  exact ⟨⟨d1.differentiableAt, d2.differentiableAt, d5.differentiableAt, d6.differentiableAt⟩,
    ⟨hq _ d3, hq _ d4, (hF.first_θ t ht y).1.trans hεK, (hF.first_θ t ht y).2.trans hεK⟩,
    ⟨(hF.first_u t ht y).1.trans hεK, hux, (hF.box_u t ht y).trans hK3⟩,
    hi.trans r1, r2.trans hK3, hi.trans r3, r4.trans hK3⟩

/-! ### The weight -/

private lemma pgo_one_le (v : Vec3) : 1 ≤ ang v := by
  first
    | (rw [pgo_ang]
       have h : |(1 : ℝ)| ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.abs_le_sqrt (by nlinarith only [sq_nonneg ‖v‖])
       rwa [abs_one] at h)

private lemma pgo_norm_le (v : Vec3) : ‖v‖ ≤ ang v := by
  first
    | (rw [pgo_ang]
       exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith)))

private lemma pgo_ang_meas : Measurable (ang : Vec3 → ℝ) := by
  first
    | (have h : (ang : Vec3 → ℝ) = fun v => Real.sqrt (1 + ‖v‖ ^ 2) := funext pgo_ang
       rw [h]
       have hc : Continuous (fun v : Vec3 => Real.sqrt (1 + ‖v‖ ^ 2)) := by fun_prop
       exact hc.measurable)

private lemma pgo_coord (v : Vec3) : |v 0| ≤ ‖v‖ := by
  first
    | (have h := PiLp.norm_apply_le v 0
       rwa [Real.norm_eq_abs] at h)
    | (rw [EuclideanSpace.norm_eq]
       apply Real.abs_le_sqrt
       simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
       nlinarith only [sq_nonneg (v 1), sq_nonneg (v 2)])

/-! ### Logarithms -/

private lemma pgo_log_abs {m B x : ℝ} (hm : 0 < m) (h1 : m ≤ x) (h2 : x ≤ B) :
    |Real.log x| ≤ |Real.log m| + |Real.log B| := by
  first
    | (have hx : 0 < x := lt_of_lt_of_le hm h1
       have a1 := Real.log_le_log hm h1
       have a2 := Real.log_le_log hx h2
       have a3 := neg_abs_le (Real.log m)
       have a4 := le_abs_self (Real.log B)
       have a5 := abs_nonneg (Real.log m)
       have a6 := abs_nonneg (Real.log B)
       rw [abs_le]
       constructor <;> linarith)

private lemma pgo_abs3 {a b c A B D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc0 : 0 ≤ c) (hc : c ≤ D) :
    |a - 3 / 2 * b - c| ≤ A + 3 / 2 * B + D := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The logarithm of a Maxwellian in a box grows at most like the square of the velocity. -/
private lemma pgo_logS {m : ℝ} (hm : 0 < m) (B : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ v, |Real.log (S.gas v)| ≤ C * ang v ^ 2 := by
  first
    | (obtain ⟨L₁, hL₁⟩ : ∃ L, L = |Real.log m| + |Real.log B| := ⟨_, rfl⟩
       obtain ⟨L₂, hL₂⟩ : ∃ L, L = |Real.log (2 * Real.pi * m)| + |Real.log (2 * Real.pi * B)| := ⟨_, rfl⟩
       obtain ⟨L₃, hL₃⟩ : ∃ L, L = (1 + |B|) ^ 2 / (2 * m) := ⟨_, rfl⟩
       have p1 : 0 ≤ L₁ := by rw [hL₁]; positivity
       have p2 : 0 ≤ L₂ := by rw [hL₂]; positivity
       have p3 : 0 ≤ L₃ := by rw [hL₃]; positivity
       refine ⟨1 + L₁ + 3 / 2 * L₂ + L₃, by linarith, fun S hS v => ?_⟩
       obtain ⟨b1, b2, b3, b4, b5⟩ := pgo_box hS
       have hρ : 0 < S.ρ := lt_of_lt_of_le hm b1
       have hθ : 0 < S.θ := lt_of_lt_of_le hm b4
       have hpi : 0 < 2 * Real.pi := by positivity
       have a1 : |Real.log S.ρ| ≤ L₁ := by rw [hL₁]; exact pgo_log_abs hm b1 b2
       have a2 : |Real.log (2 * Real.pi * S.θ)| ≤ L₂ := by
         rw [hL₂]
         exact pgo_log_abs (mul_pos hpi hm) (mul_le_mul_of_nonneg_left b4 hpi.le) (mul_le_mul_of_nonneg_left b5 hpi.le)
       have h1 := pgo_one_le v
       have hn : ‖v - S.u • (e1 : Vec3)‖ ≤ (1 + |B|) * ang v := by
         have c1 := norm_sub_le v (S.u • (e1 : Vec3))
         rw [norm_smul, pgo_e1, mul_one, Real.norm_eq_abs] at c1
         have c2 := pgo_norm_le v
         have c3 := le_abs_self B
         have c4 : |B| * 1 ≤ |B| * ang v := mul_le_mul_of_nonneg_left h1 (abs_nonneg B)
         linarith
       have a3 : ‖v - S.u • (e1 : Vec3)‖ ^ 2 / (2 * S.θ) ≤ L₃ * ang v ^ 2 := by
         calc ‖v - S.u • (e1 : Vec3)‖ ^ 2 / (2 * S.θ) ≤ ((1 + |B|) * ang v) ^ 2 / (2 * m) :=
               div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by linarith) (by linarith)
           _ = L₃ * ang v ^ 2 := by rw [hL₃]; ring
       have h2 : 1 ≤ ang v ^ 2 := one_le_pow₀ h1
       rw [pgo_state_gas, pgo_log_max hρ hθ]
       have h3 := pgo_abs3 a1 a2 (by positivity) a3
       have q1 : L₁ * 1 ≤ L₁ * ang v ^ 2 := mul_le_mul_of_nonneg_left h2 p1
       have q2 : L₂ * 1 ≤ L₂ * ang v ^ 2 := mul_le_mul_of_nonneg_left h2 p2
       linarith)

private lemma pgo_log_near {x y X : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ 3 * y) (h2 : y ≤ 3 * x) (h : |Real.log y| ≤ X) :
    |Real.log x| ≤ X + 2 := by
  have a1 := Real.log_le_log hx h1
  have a2 := Real.log_le_log hy h2
  rw [Real.log_mul (by norm_num) hy.ne'] at a1
  rw [Real.log_mul (by norm_num) hx.ne'] at a2
  have a3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The derivative of `𝗄 = θ (-log ρ + (3/2) log (2π θ) - 1)` along a line. -/
private lemma pgo_k {C : ℝ} (hC : 1 ≤ C) :
    ∃ C' ≥ (1 : ℝ), ∀ (f h : ℝ → ℝ) (t e : ℝ), 0 ≤ e → DifferentiableAt ℝ f t → DifferentiableAt ℝ h t →
      |deriv f t| ≤ C * e → |deriv h t| ≤ C * e → C⁻¹ ≤ f t → f t ≤ C → C⁻¹ ≤ h t → h t ≤ C →
        |deriv (fun s => f s * (-Real.log (h s) + 3 / 2 * Real.log (2 * Real.pi * f s) - 1)) t| ≤ C' * e := by
  first
    | (have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
       have hCi : 0 < C⁻¹ := inv_pos.mpr hC0
       have hpi : 0 < 2 * Real.pi := by positivity
       obtain ⟨L₁, hL₁⟩ : ∃ L, L = |Real.log C⁻¹| + |Real.log C| := ⟨_, rfl⟩
       obtain ⟨L₂, hL₂⟩ : ∃ L, L = |Real.log (2 * Real.pi * C⁻¹)| + |Real.log (2 * Real.pi * C)| := ⟨_, rfl⟩
       have p1 : 0 ≤ L₁ := by rw [hL₁]; positivity
       have p2 : 0 ≤ L₂ := by rw [hL₂]; positivity
       have p3 : 0 ≤ C * (L₁ + 3 / 2 * L₂ + 1) + C * (5 / 2 * (C * C)) := by positivity
       refine ⟨1 + (C * (L₁ + 3 / 2 * L₂ + 1) + C * (5 / 2 * (C * C))), by linarith, ?_⟩
       intro f h t e he hf hh df dh f1 f2 h1 h2
       have hft : 0 < f t := lt_of_lt_of_le hCi f1
       have hht : 0 < h t := lt_of_lt_of_le hCi h1
       have H := hf.hasDerivAt.mul (((hh.hasDerivAt.log hht.ne').neg.add
         (((hf.hasDerivAt.const_mul (2 * Real.pi)).log (mul_pos hpi hft).ne').const_mul (3 / 2))).sub_const 1)
       have H' : HasDerivAt (fun s => f s * (-Real.log (h s) + 3 / 2 * Real.log (2 * Real.pi * f s) - 1))
           (deriv f t * (-Real.log (h t) + 3 / 2 * Real.log (2 * Real.pi * f t) - 1) +
             f t * (-(deriv h t / h t) + 3 / 2 * (2 * Real.pi * deriv f t / (2 * Real.pi * f t)))) t := H
       rw [H'.deriv, mul_div_mul_left _ _ hpi.ne']
       have a1 : |Real.log (h t)| ≤ L₁ := by rw [hL₁]; exact pgo_log_abs hCi h1 h2
       have a2 : |Real.log (2 * Real.pi * f t)| ≤ L₂ := by
         rw [hL₂]
         exact pgo_log_abs (mul_pos hpi hCi) (mul_le_mul_of_nonneg_left f1 hpi.le) (mul_le_mul_of_nonneg_left f2 hpi.le)
       have i1 : (h t)⁻¹ ≤ C := inv_le_of_inv_le₀ hC0 h1
       have i2 : (f t)⁻¹ ≤ C := inv_le_of_inv_le₀ hC0 f1
       have a3 : |deriv h t / h t| ≤ C * e * C := by
         rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hht)]
         exact mul_le_mul dh i1 (inv_pos.mpr hht).le (mul_nonneg hC0.le he)
       have a4 : |deriv f t / f t| ≤ C * e * C := by
         rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hft)]
         exact mul_le_mul df i2 (inv_pos.mpr hft).le (mul_nonneg hC0.le he)
       have b1 : |-Real.log (h t) + 3 / 2 * Real.log (2 * Real.pi * f t) - 1| ≤ L₁ + 3 / 2 * L₂ + 1 := by
         rw [abs_le] at a1 a2 ⊢
         constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
       have b2 : |-(deriv h t / h t) + 3 / 2 * (deriv f t / f t)| ≤ 5 / 2 * (C * e * C) := by
         rw [abs_le] at a3 a4 ⊢
         constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]
       have b3 := mul_le_mul df b1 (abs_nonneg _) (mul_nonneg hC0.le he)
       have hfa : |f t| ≤ C := by rw [abs_of_pos hft]; exact f2
       have b4 := mul_le_mul hfa b2 (abs_nonneg _) hC0.le
       rw [← abs_mul] at b3 b4
       refine (abs_add_le _ _).trans ((add_le_add b3 b4).trans ?_)
       linarith)

/-! ### The velocities outside of the support of the cut-off -/

private lemma pgo_phi (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' : ℝ) (g : Vec3 → ℝ) {v : Vec3} (hR : 0 < F.Rs)
    (hw : 2 * F.Rs < ‖v - F.u t (Y t x) • (e1 : Vec3)‖) : F.phiRate Y t x y' g v = 0 := by
  first
    | (have z : ∀ s y, F.ψ s y (v - F.u t (Y t x) • (e1 : Vec3)) = 0 := fun s y => pgo_psi_zero F hR s y hw.le
       have d1 : (fun s => F.θ s y' * F.ψ s y' (v - F.u t (Y t x) • (e1 : Vec3))) = fun _ => (0 : ℝ) := by
         funext s
         rw [z, mul_zero]
       have d2 : (fun y => F.θ t y * F.ψ t y (v - F.u t (Y t x) • (e1 : Vec3))) = fun _ => (0 : ℝ) := by
         funext y
         rw [z, mul_zero]
       have d3 : fderiv ℝ (F.ψ t y') (v - F.u t (Y t x) • (e1 : Vec3)) = 0 := by
         have hev : F.ψ t y' =ᶠ[𝓝 (v - F.u t (Y t x) • (e1 : Vec3))] fun _ => (0 : ℝ) := by
           filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with c hc
           exact pgo_psi_zero F hR t y' (le_of_lt hc)
         rw [hev.fderiv_eq]
         simp
       unfold Approx.phiRate
       rw [d1, d2, d3]
       simp)

/-- The geometry: outside of the ball the velocity is large, also relative to the velocity of the reference. -/
private lemma pgo_geo {R rb Kn Cu δ u : ℝ} {v ce : Vec3} (hKn : 1 ≤ Kn) (hCu : 0 ≤ Cu) (hR : 2 * Kn * (Kn + Cu + 1) ≤ R)
    (hδ : δ ≤ (4 * Kn)⁻¹) (hrb : Kn⁻¹ ≤ rb) (hc : ‖ce‖ ≤ Kn) (hu : |u| ≤ Cu) (hv : R * rb < ‖v - ce‖) :
    Kn⁻¹ * R ≤ ‖v - ce‖ ∧ (2 * Kn)⁻¹ * R ≤ ‖v‖ ∧ 2 * (δ * R) < ‖v - u • (e1 : Vec3)‖ := by
  first
    | (have hK0 : 0 < Kn := lt_of_lt_of_le one_pos hKn
       have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
       obtain ⟨s, hs⟩ : ∃ s, s = (2 * Kn)⁻¹ * R := ⟨_, rfl⟩
       have s1 : Kn⁻¹ * R = 2 * s := by rw [hs, mul_inv]; ring
       have s2 : (4 * Kn)⁻¹ * R = s / 2 := by rw [hs, mul_inv, mul_inv]; ring
       have s3 : Kn + Cu + 1 ≤ s := by
         have h := mul_le_mul_of_nonneg_left hR (inv_pos.mpr (show 0 < 2 * Kn by positivity)).le
         rwa [← mul_assoc, inv_mul_cancel₀ (show 2 * Kn ≠ 0 by positivity), one_mul, ← hs] at h
       have h1 : Kn⁻¹ * R ≤ R * rb := by
         rw [mul_comm]
         exact mul_le_mul_of_nonneg_left hrb hR0.le
       have h2 : δ * R ≤ (4 * Kn)⁻¹ * R := mul_le_mul_of_nonneg_right hδ hR0.le
       have h3 := norm_sub_le v ce
       have h4 := norm_add_le (v - u • (e1 : Vec3)) (u • (e1 : Vec3) - ce)
       rw [sub_add_sub_cancel] at h4
       have h5 := norm_sub_le (u • (e1 : Vec3)) ce
       have h6 : ‖u • (e1 : Vec3)‖ = |u| := by rw [norm_smul, pgo_e1, mul_one, Real.norm_eq_abs]
       rw [h6] at h5
       rw [s1] at h1 ⊢
       rw [s2] at h2
       rw [← hs]
       refine ⟨by linarith, by linarith, by linarith⟩)

/-! ### The form of `𝖩` without the rate of `log F̂` -/

private noncomputable def pgoD (F : Approx) (t y' J : ℝ) : ℝ := deriv (fun s => F.θ s y') t + J * deriv (F.θ t) y'

private noncomputable def pgoX (F : Approx) (Y : ℝ → ℝ → ℝ) (t x y' J v₀ : ℝ) : ℝ :=
  deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t
    + J * deriv (fun y => F.θ t y * (-Real.log (F.ρ t y) + 3 / 2 * Real.log (2 * Real.pi * F.θ t y) - 1)) y'
    - (v₀ - F.u t (Y t x)) * (F.acc t (Y t x) + (v₀ - F.u t (Y t x)) * F.ux t (Y t x))

private lemma pgo_update (g : Vec3 → ℝ) (v : Vec3) :
    ∃ g' : Vec3 → ℝ, g' v = 1 ∧ dens g' = dens g ∧ massFlux g' = massFlux g := by
  first
    | (classical
       have hae : Function.update g v 1 =ᵐ[volume] g := by
         filter_upwards [compl_mem_ae_iff.mpr (measure_singleton v)] with w hw
         have hne : w ≠ v := by simpa using hw
         simp [Function.update, hne]
       refine ⟨Function.update g v 1, by simp, ?_, ?_⟩
       · rw [pgo_dens, pgo_dens]
         exact integral_congr_ae hae
       · rw [pgo_flux, pgo_flux]
         refine integral_congr_ae ?_
         filter_upwards [hae] with w hw
         simp only [hw])

/-- The two forms of `𝖩` for a function with the value one at `v` give the rate of `log F̂`. -/
private lemma pgo_form {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} (hF : IsApprox k T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ} {v : Vec3} (hg : 0 ≤ g v)
    (hφ : ∀ g' : Vec3 → ℝ, F.phiRate Y t x y' g' v = 0) (hpos : 0 < (F.hat Y t x y').gas v) :
    F.jRate Y t x y' g v =
      pgoD F t y' (v 0 * dens g - massFlux g) * (g v * Real.log (g v)) + g v * pgoX F Y t x y' (v 0 * dens g - massFlux g) (v 0)
      - (F.hat Y t x y').gas v * (pgoD F t y' (v 0 * dens g - massFlux g) * Real.log ((F.hat Y t x y').gas v)
        + pgoX F Y t x y' (v 0 * dens g - massFlux g) (v 0)) := by
  first
    | (obtain ⟨g', h1, h2, h3⟩ := pgo_update g v
       have f1 := jRate_form (Y := Y) hF ht x y' (g := g') (v := v) (by rw [h1]; norm_num)
       have f2 := pg_jRate F Y t x y' g' v
       have f3 := jRate_form (Y := Y) hF ht x y' (g := g) (v := v) hg
       have hL := pgo_logRate F Y t x y' v h2 h3
       rw [hφ g', h1, h2, h3, hL, Real.log_one] at f1
       rw [h1, h2, h3, hL, pgo_rel hpos] at f2
       rw [hφ g] at f3
       have f4 := f1.symm.trans f2
       rw [f3]
       unfold pgoD pgoX
       linear_combination ((F.hat Y t x y').gas v) * f4)

private lemma pgo_algD {C e a J p s : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e) (ha : 1 ≤ a) (hJ : |J| ≤ C * a) (hp : |p| ≤ C * e)
    (hs : |s| ≤ C * e) : |p + J * s| ≤ 2 * (C * e) * (C * a) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hP : 0 ≤ C * e := mul_nonneg hC0 he
  have hq : 1 ≤ C * a := one_le_mul_of_one_le_of_one_le hC ha
  have h1 := mul_le_mul hJ hs (abs_nonneg s) (mul_nonneg hC0 ha0)
  rw [← abs_mul] at h1
  have h2 := abs_add_le p (J * s)
  have h3 := mul_le_mul_of_nonneg_left hq hP
  linarith

private lemma pgo_algX {C e a J p s w ac ux : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e) (ha : 1 ≤ a) (hJ : |J| ≤ C * a) (hp : |p| ≤ C * e)
    (hs : |s| ≤ C * e) (hw : |w| ≤ 2 * (C * a)) (hac : |ac| ≤ C * e) (hux : |ux| ≤ C * e) :
    |p + J * s - w * (ac + w * ux)| ≤ 8 * (C * e) * (C * a) ^ 2 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hP : 0 ≤ C * e := mul_nonneg hC0 he
  have hq : 1 ≤ C * a := one_le_mul_of_one_le_of_one_le hC ha
  have hq0 : 0 ≤ C * a := zero_le_one.trans hq
  have h1 := pgo_algD hC he ha hJ hp hs
  have h2 := mul_le_mul hw hux (abs_nonneg ux) (by linarith)
  rw [← abs_mul] at h2
  have h3 : |ac + w * ux| ≤ C * e + 2 * (C * a) * (C * e) := (abs_add_le _ _).trans (add_le_add hac h2)
  have h4 := mul_le_mul hw h3 (abs_nonneg _) (by linarith)
  rw [← abs_mul] at h4
  have h5 := abs_sub (p + J * s) (w * (ac + w * ux))
  have h6 : (C * e) * (C * a) * 1 ≤ (C * e) * (C * a) * (C * a) := mul_le_mul_of_nonneg_left hq (mul_nonneg hP hq0)
  linarith

private lemma pgo_algJ {C e a D X g lg Fh lF M : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e) (ha : 1 ≤ a) (hg : 0 ≤ g) (hFh : 0 ≤ Fh)
    (hM : Fh ≤ 3 * M) (hD : |D| ≤ 2 * (C * e) * (C * a)) (hX : |X| ≤ 8 * (C * e) * (C * a) ^ 2) (hl : |lF| ≤ C * a ^ 2) :
    D * (g * lg) + g * X - Fh * (D * lF + X) ≤
      30 * C ^ 3 * e * (a * ((1 + |lg|) * g + Fh) + a ^ 2 * g + a ^ 3 * M) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hM0 : 0 ≤ M := by linarith
  have h1 : D * (g * lg) ≤ 2 * (C * e) * (C * a) * (g * |lg|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_right hD (mul_nonneg hg (abs_nonneg _))
  have h2 : g * X ≤ g * (8 * (C * e) * (C * a) ^ 2) := mul_le_mul_of_nonneg_left ((le_abs_self X).trans hX) hg
  have h3 : |D * lF| ≤ 2 * (C * e) * (C * a) * (C * a ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hD hl (abs_nonneg _) (by positivity)
  have h4 : -(D * lF + X) ≤ 2 * (C * e) * (C * a) * (C * a ^ 2) + 8 * (C * e) * (C * a) ^ 2 := by
    have h5 := neg_abs_le (D * lF)
    have h6 := neg_abs_le X
    linarith
  have hCC : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have haa : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h7 : 2 * (C * e) * (C * a) * (C * a ^ 2) + 8 * (C * e) * (C * a) ^ 2 ≤ 10 * (C ^ 3 * e * a ^ 3) := by
    have h8 : C ^ 3 * e * a ^ 2 ≤ C ^ 3 * e * a ^ 3 := mul_le_mul_of_nonneg_left haa (by positivity)
    linarith
  have h9 : Fh * -(D * lF + X) ≤ 3 * M * (10 * (C ^ 3 * e * a ^ 3)) :=
    (mul_le_mul_of_nonneg_left (h4.trans h7) hFh).trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have h10 : C ^ 2 * (e * a * (g * |lg|)) ≤ C ^ 3 * (e * a * (g * |lg|)) := mul_le_mul_of_nonneg_right hCC (by positivity)
  have h11 : 0 ≤ C ^ 3 * (e * a * (g * |lg|)) := by positivity
  have h12 : 0 ≤ C ^ 3 * (e * a * g) := by positivity
  have h13 : 0 ≤ C ^ 3 * (e * a * Fh) := by positivity
  have h14 : 0 ≤ C ^ 3 * (e * a ^ 2 * g) := by positivity
  linarith

/-! ### The integrals -/

private lemma pgo_flux_le {g : Vec3 → ℝ} (hg : VelFin g) {X : ℝ} (hX : (∫ v, ang v ^ 2 * g v) ≤ X) : |massFlux g| ≤ X := by
  first
    | (rw [pgo_flux]
       refine (abs_integral_le_integral_abs).trans (le_trans ?_ hX)
       refine integral_mono_of_nonneg (Eventually.of_forall fun v => abs_nonneg _) (pgo_fin_int hg)
         (Eventually.of_forall fun v => ?_)
       have h0 := pgo_fin_nonneg hg v
       have h1 := pgo_one_le v
       have h2 : |v 0| ≤ ang v ^ 2 :=
         ((pgo_coord v).trans (pgo_norm_le v)).trans (le_self_pow₀ h1 (by norm_num))
       show |v 0 * g v| ≤ ang v ^ 2 * g v
       rw [abs_mul, abs_of_nonneg h0]
       exact mul_le_mul_of_nonneg_right h2 h0)

private lemma pgo_J {g : Vec3 → ℝ} {Kn X : ℝ} (hd0 : 0 ≤ dens g) (hd : dens g ≤ Kn) (hX : |massFlux g| ≤ X) (v : Vec3) :
    |v 0 * dens g - massFlux g| ≤ (Kn + X) * ang v := by
  have h1 := pgo_one_le v
  have h2 := (pgo_coord v).trans (pgo_norm_le v)
  have hX0 : 0 ≤ X := (abs_nonneg _).trans hX
  have h3 : |v 0 * dens g| ≤ ang v * Kn := by
    rw [abs_mul, abs_of_nonneg hd0]
    exact mul_le_mul h2 hd hd0 (zero_le_one.trans h1)
  have h4 := abs_sub (v 0 * dens g) (massFlux g)
  have h5 := mul_le_mul_of_nonneg_left h1 hX0
  linarith

/-- An upper bound for a real integral from bounds for three integrals with values in `[0, ∞]`. -/
private lemma pgo_integral {S : Set Vec3} {f a₁ a₂ a₃ : Vec3 → ℝ} {X₁ X₂ X₃ k : ℝ} (hS : MeasurableSet S) (hf : Integrable f)
    (hk : 0 ≤ k) (h2 : Measurable a₂) (h3 : AEMeasurable a₃ volume) (x1 : 0 ≤ X₁) (x2 : 0 ≤ X₂) (x3 : 0 ≤ X₃)
    (hp : ∀ v ∈ S, f v ≤ k * (a₁ v + a₂ v + a₃ v))
    (i1 : (∫⁻ v in S, ENNReal.ofReal (a₁ v)) ≤ ENNReal.ofReal X₁) (i2 : (∫⁻ v in S, ENNReal.ofReal (a₂ v)) ≤ ENNReal.ofReal X₂)
    (i3 : (∫⁻ v in S, ENNReal.ofReal (a₃ v)) ≤ ENNReal.ofReal X₃) :
    (∫ v in S, f v) ≤ k * (X₁ + X₂ + X₃) := by
  first
    | (have hX : 0 ≤ k * (X₁ + X₂ + X₃) := by positivity
       have l : (∫⁻ v in S, ENNReal.ofReal (f v)) ≤ ENNReal.ofReal (k * (X₁ + X₂ + X₃)) := by
         calc (∫⁻ v in S, ENNReal.ofReal (f v))
             ≤ ∫⁻ v in S, ENNReal.ofReal k * ((ENNReal.ofReal (a₁ v) + ENNReal.ofReal (a₂ v)) + ENNReal.ofReal (a₃ v)) := by
               refine setLIntegral_mono' hS fun v hv => ?_
               refine (ENNReal.ofReal_le_ofReal (hp v hv)).trans ?_
               rw [ENNReal.ofReal_mul hk]
               exact mul_le_mul' le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
           _ = ENNReal.ofReal k * (((∫⁻ v in S, ENNReal.ofReal (a₁ v)) + ∫⁻ v in S, ENNReal.ofReal (a₂ v)) +
                 ∫⁻ v in S, ENNReal.ofReal (a₃ v)) := by
               rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ h3.restrict.ennreal_ofReal,
                 lintegral_add_right _ h2.ennreal_ofReal]
           _ ≤ ENNReal.ofReal k * ((ENNReal.ofReal X₁ + ENNReal.ofReal X₂) + ENNReal.ofReal X₃) := by gcongr
           _ = ENNReal.ofReal (k * (X₁ + X₂ + X₃)) := by
               rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_add (add_nonneg x1 x2) x3, ENNReal.ofReal_add x1 x2]
       rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hf.mono_measure Measure.restrict_le_self)]
       have l1 := ENNReal.toReal_le_of_le_ofReal hX l
       have l2 : 0 ≤ (∫⁻ v in S, ENNReal.ofReal (-f v)).toReal := ENNReal.toReal_nonneg
       linarith)

/-- The Gaussian tail of the reference. -/
private lemma pgo_gauss {m B : ℝ} (hm : 0 < m) :
    ∃ s > (0 : ℝ), ∃ A > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ (R : ℝ) (D : Set Vec3), 0 ≤ R → MeasurableSet D → (∀ v ∈ D, R ≤ ‖v‖) →
      (∫⁻ v in D, ENNReal.ofReal (ang v ^ 3 * S.gas v)) ≤ ENNReal.ofReal (A * Real.exp (-(s * R ^ 2))) := by
  first
    | (obtain ⟨s, hs, θ₂, hθ₂, A, hA, h⟩ := gauss_bound (B := B) hm 3
       refine ⟨s, hs.1, A, hA, fun S hS R D hR hD hDR => ?_⟩
       have hM : ∀ v : Vec3, 0 ≤ maxwellian 1 0 θ₂ v := by
         intro v
         have h1 := h S hS v
         have h2 := gas_nonneg hm hS v
         have h3 := pgo_one_le v
         have h4 : 0 ≤ ang v ^ 3 * Real.exp (s * ang v ^ 2) * S.gas v :=
           mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans h3) 3) (Real.exp_pos _).le) h2.le
         exact nonneg_of_mul_nonneg_right (h4.trans h1) hA
       have hE : 0 ≤ A * Real.exp (-(s * R ^ 2)) := mul_nonneg hA.le (Real.exp_pos _).le
       calc (∫⁻ v in D, ENNReal.ofReal (ang v ^ 3 * S.gas v))
           ≤ ∫⁻ v in D, ENNReal.ofReal (A * Real.exp (-(s * R ^ 2)) * maxwellian 1 0 θ₂ v) := by
             refine setLIntegral_mono' hD fun v hv => ENNReal.ofReal_le_ofReal ?_
             have h1 := h S hS v
             have h2 : R ^ 2 ≤ ang v ^ 2 := pow_le_pow_left₀ hR ((hDR v hv).trans (pgo_norm_le v)) 2
             have h3 : Real.exp (-(s * ang v ^ 2)) ≤ Real.exp (-(s * R ^ 2)) :=
               Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h2 hs.1.le))
             have h4 : Real.exp (s * ang v ^ 2) * Real.exp (-(s * ang v ^ 2)) = 1 := by
               rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
             calc ang v ^ 3 * S.gas v
                 = ang v ^ 3 * Real.exp (s * ang v ^ 2) * S.gas v * Real.exp (-(s * ang v ^ 2)) := by
                   linear_combination (-(ang v ^ 3 * S.gas v)) * h4
               _ ≤ A * maxwellian 1 0 θ₂ v * Real.exp (-(s * R ^ 2)) :=
                   mul_le_mul h1 h3 (Real.exp_pos _).le (mul_nonneg hA.le (hM v))
               _ = A * Real.exp (-(s * R ^ 2)) * maxwellian 1 0 θ₂ v := by ring
         _ ≤ ∫⁻ v, ENNReal.ofReal (A * Real.exp (-(s * R ^ 2)) * maxwellian 1 0 θ₂ v) := setLIntegral_le_lintegral _ _
         _ = ENNReal.ofReal (A * Real.exp (-(s * R ^ 2))) := by
             rw [← ofReal_integral_eq_lintegral_ofReal ((gauss_int hθ₂).const_mul (A * Real.exp (-(s * R ^ 2))))
               (Eventually.of_forall fun v => mul_nonneg hE (hM v)), integral_const_mul, gauss_mass hθ₂, mul_one])

/-- A Gaussian tail at `R = ε^(-b)` is smaller than every power of `ε`. -/
private lemma pgo_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, Real.exp (-(a * (ε ^ (-b)) ^ 2)) ≤ ε ^ N := by
  first
    | (obtain ⟨n, hn⟩ := exists_nat_ge (((N : ℝ) + 1) / (2 * b))
       have hn' : (N : ℝ) + 1 ≤ b * (2 * (n : ℝ)) := by
         rw [div_le_iff₀ (by positivity)] at hn
         linarith
       obtain ⟨κ, hκ⟩ : ∃ κ, κ = a ^ n / (n.factorial : ℝ) := ⟨_, rfl⟩
       have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
       have hκ0 : 0 < κ := by rw [hκ]; positivity
       refine ⟨min (1 / 2) κ, ⟨lt_min (by norm_num) hκ0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, fun ε hε => ?_⟩
       have hε0 : 0 < ε := hε.1
       have hε1 : ε ≤ 1 := (hε.2.trans (min_le_left _ _)).trans (by norm_num)
       have hεκ : ε ≤ κ := hε.2.trans (min_le_right _ _)
       have hR : 0 < ε ^ (-b) := Real.rpow_pos_of_pos hε0 _
       have h1 : 1 ≤ ε ^ (N + 1) * (ε ^ (-b)) ^ (2 * n) := by
         rw [eps_R_pow hε0]
         apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1
         push_cast
         linarith
       have h2 : (a * (ε ^ (-b)) ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (a * (ε ^ (-b)) ^ 2) := by
         have h0 : 0 ≤ a * (ε ^ (-b)) ^ 2 := by positivity
         first
           | exact Real.pow_div_factorial_le_exp _ h0 n
           | exact Real.pow_div_factorial_le_exp h0 n
       have h3 : (a * (ε ^ (-b)) ^ 2) ^ n / (n.factorial : ℝ) = κ * (ε ^ (-b)) ^ (2 * n) := by
         rw [hκ, mul_pow, ← pow_mul]
         ring
       rw [h3] at h2
       have h4 : ε * (ε ^ (-b)) ^ (2 * n) ≤ Real.exp (a * (ε ^ (-b)) ^ 2) :=
         (mul_le_mul_of_nonneg_right hεκ (pow_pos hR _).le).trans h2
       have h5 : 1 ≤ ε ^ N * Real.exp (a * (ε ^ (-b)) ^ 2) := by
         refine h1.trans ?_
         rw [pow_succ, mul_assoc]
         exact mul_le_mul_of_nonneg_left h4 (pow_pos hε0 _).le
       have h6 : Real.exp (-(a * (ε ^ (-b)) ^ 2)) * Real.exp (a * (ε ^ (-b)) ^ 2) = 1 := by
         rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
       refine le_of_mul_le_mul_right ?_ (Real.exp_pos (a * (ε ^ (-b)) ^ 2))
       rw [h6]
       exact h5)

/-! ### The bound at one velocity -/

/-- The bound for `𝖩` at a velocity outside of the support of the cut-off, from the bounds for the fields. -/
private lemma pgo_point {k : Consts} {T ε : ℝ} {U : ℝ → ℝ → State} {F : Approx} {r : ℝ → ℝ} {Y : ℝ → ℝ → ℝ} (hF : IsApprox k T ε U F r)
    {t : ℝ} (ht : t ∈ Icc 0 (T / ε)) (x y' : ℝ) {g : Vec3 → ℝ} {v : Vec3} {C M : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε) (hg : 0 ≤ g v)
    (hφ : ∀ g' : Vec3 → ℝ, F.phiRate Y t x y' g' v = 0) (hpos : 0 < (F.hat Y t x y').gas v) (hM : (F.hat Y t x y').gas v ≤ 3 * M)
    (hl : |Real.log ((F.hat Y t x y').gas v)| ≤ C * ang v ^ 2) (hJ : |v 0 * dens g - massFlux g| ≤ C * ang v)
    (d1 : |deriv (fun s => F.θ s y') t| ≤ C * ε) (d2 : |deriv (F.θ t) y'| ≤ C * ε)
    (d3 : |deriv (fun s => F.θ s y' * (-Real.log (F.ρ s y') + 3 / 2 * Real.log (2 * Real.pi * F.θ s y') - 1)) t| ≤ C * ε)
    (d4 : |deriv (fun y => F.θ t y * (-Real.log (F.ρ t y) + 3 / 2 * Real.log (2 * Real.pi * F.θ t y) - 1)) y'| ≤ C * ε)
    (d5 : |F.acc t (Y t x)| ≤ C * ε) (d6 : |F.ux t (Y t x)| ≤ C * ε) (d7 : |F.u t (Y t x)| ≤ C) :
    F.jRate Y t x y' g v ≤ 30 * C ^ 3 * ε * (ang v * ((1 + |Real.log (g v)|) * g v + (F.hat Y t x y').gas v)
      + ang v ^ 2 * g v + ang v ^ 3 * M) := by
  first
    | (have h1 := pgo_one_le v
       have hC0 : 0 ≤ C := zero_le_one.trans hC
       have hw : |v 0 - F.u t (Y t x)| ≤ 2 * (C * ang v) := by
         have e1' := abs_sub (v 0) (F.u t (Y t x))
         have e2' := (pgo_coord v).trans (pgo_norm_le v)
         have e3' := mul_le_mul_of_nonneg_left h1 hC0
         have e4' := mul_le_mul_of_nonneg_right hC (zero_le_one.trans h1)
         linarith
       have hD : |pgoD F t y' (v 0 * dens g - massFlux g)| ≤ 2 * (C * ε) * (C * ang v) := by
         unfold pgoD
         exact pgo_algD hC hε h1 hJ d1 d2
       have hX : |pgoX F Y t x y' (v 0 * dens g - massFlux g) (v 0)| ≤ 8 * (C * ε) * (C * ang v) ^ 2 := by
         unfold pgoX
         exact pgo_algX hC hε h1 hJ d3 d4 hw d5 d6
       rw [pgo_form hF ht x y' hg hφ hpos]
       exact pgo_algJ hC hε h1 hg hpos.le hM hD hX hl)

/-! ### The sum of the integrals -/

private lemma pgo_sum {CL CM A C₄ e p z en E₁ E₂ : ℝ} (hL : 0 ≤ CL) (hM : 0 ≤ CM) (hA : 0 ≤ A) (h4 : 0 ≤ C₄) (he : 0 ≤ e)
    (hp : 0 ≤ p) (hz : 0 ≤ z) (hen : 0 ≤ en) (h1 : E₁ ≤ z) (h2 : E₂ ≤ z) :
    C₄ * e * (CL * (p + z) + (CM * en + CM * E₁) + A * E₂) ≤ (1 + C₄ * (CL + CM + A)) * e * (p + z + en) := by
  have a1 := mul_le_mul_of_nonneg_left h1 hM
  have a2 := mul_le_mul_of_nonneg_left h2 hA
  have b1 : 0 ≤ CL * en := mul_nonneg hL hen
  have b2 : 0 ≤ CM * p := mul_nonneg hM hp
  have b3 : 0 ≤ A * p := mul_nonneg hA hp
  have b4 : 0 ≤ A * en := mul_nonneg hA hen
  have a3 : CL * (p + z) + (CM * en + CM * E₁) + A * E₂ ≤ (CL + CM + A) * (p + z + en) := by linarith
  have a4 := mul_le_mul_of_nonneg_left a3 (mul_nonneg h4 he)
  have a5 : 0 ≤ e * (p + z + en) := by positivity
  linarith

/-- The integral over the velocities outside of the ball at one point, from the bound at each velocity. -/
private lemma pgo_total {P : Loc} {f g : Vec3 → ℝ} {m B R Kn CL CM A C₄ ε s : ℝ} {N : ℕ} (hm : 0 < m) (hS : P.S.InBox m B)
    (hf : Integrable f) (hg : VelFin g) (hKn : 1 ≤ Kn) (hR : 0 ≤ R) (hL : 0 ≤ CL) (hM : 0 ≤ CM) (hA : 0 ≤ A) (h4 : 0 ≤ C₄) (he : 0 ≤ ε)
    (hen : 0 ≤ velEnt g P.gas)
    (hout : ∀ v ∈ (ballB R g)ᶜ, Kn⁻¹ * R ≤ ‖v - bulkCenter g‖ ∧ (2 * Kn)⁻¹ * R ≤ ‖v‖)
    (hp : ∀ v ∈ (ballB R g)ᶜ, f v ≤ C₄ * ε * (ang v * ((1 + |Real.log (g v)|) * g v + P.gas v) + ang v ^ 2 * g v + ang v ^ 3 * P.S.gas v))
    (hT : (∫⁻ v in {v : Vec3 | Kn⁻¹ * R ≤ ‖v - bulkCenter g‖}, ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v + P.gas v))) ≤
      ENNReal.ofReal (CL * P.tt ε N g))
    (hE : (∫ v in {v : Vec3 | (2 * Kn)⁻¹ * R ≤ ‖v‖}, ang v ^ 2 * g v) ≤
      CM * velEnt g P.gas + CM * Real.exp (-(CM⁻¹ * ((2 * Kn)⁻¹ * R) ^ 2)))
    (hG : (∫⁻ v in (ballB R g)ᶜ, ENNReal.ofReal (ang v ^ 3 * P.S.gas v)) ≤ ENNReal.ofReal (A * Real.exp (-(s * ((2 * Kn)⁻¹ * R) ^ 2))))
    (x1 : Real.exp (-(CM⁻¹ * ((2 * Kn)⁻¹ * R) ^ 2)) ≤ ε ^ N) (x2 : Real.exp (-(s * ((2 * Kn)⁻¹ * R) ^ 2)) ≤ ε ^ N) :
    (∫ v in (ballB R g)ᶜ, f v) ≤ (1 + C₄ * (CL + CM + A)) * ε * ((prodψ P.ψ g).toReal + ε ^ N + velEnt g P.gas) := by
  first
    | (have hSm : MeasurableSet (ballB R g)ᶜ := (pg_ball_meas R g).compl
       have hz : 0 ≤ ε ^ N := pow_nonneg he N
       have hpr : 0 ≤ (prodψ P.ψ g).toReal := ENNReal.toReal_nonneg
       have m2 : Measurable (fun v => ang v ^ 2 * g v) := (pgo_ang_meas.pow_const 2).mul (pgo_fin_meas hg)
       obtain ⟨A₃, _, hA₃⟩ := gauss_moment (B := B) hm 3
       have m3 : AEMeasurable (fun v => ang v ^ 3 * P.S.gas v) volume := (hA₃ P.S hS).1.aemeasurable
       rw [pgo_tt] at hT
       have t1 : (ballB R g)ᶜ ⊆ {v : Vec3 | Kn⁻¹ * R ≤ ‖v - bulkCenter g‖} := fun v hv => (hout v hv).1
       have t2 : (ballB R g)ᶜ ⊆ {v : Vec3 | (2 * Kn)⁻¹ * R ≤ ‖v‖} := fun v hv => (hout v hv).2
       have i1 := (lintegral_mono_set t1).trans hT
       have i2 : (∫⁻ v in (ballB R g)ᶜ, ENNReal.ofReal (ang v ^ 2 * g v)) ≤
           ENNReal.ofReal (CM * velEnt g P.gas + CM * Real.exp (-(CM⁻¹ * ((2 * Kn)⁻¹ * R) ^ 2))) := by
         refine (lintegral_mono_set t2).trans ?_
         rw [← ofReal_integral_eq_lintegral_ofReal ((pgo_fin_int hg).mono_measure Measure.restrict_le_self)
           (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (pgo_fin_nonneg hg v))]
         exact ENNReal.ofReal_le_ofReal hE
       have h := pgo_integral hSm hf (mul_nonneg h4 he) m2 m3 (mul_nonneg hL (add_nonneg hpr hz))
         (add_nonneg (mul_nonneg hM hen) (mul_nonneg hM (Real.exp_pos _).le)) (mul_nonneg hA (Real.exp_pos _).le) hp i1 i2 hG
       exact h.trans (pgo_sum hL hM hA h4 he hpr hz hen x1 x2))

/-- The constant for the point does not depend on `b` and `δ`. -/
private lemma pgo_rate (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (b δ T ε : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ), 0 < ε → ε ≤ 1 →
      IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ y : ℝ,
        (|deriv (fun s => F.θ s y) t| ≤ C * ε ∧ |deriv (F.θ t) y| ≤ C * ε) ∧
        (|deriv (fun s => F.θ s y * (-Real.log (F.ρ s y) + 3 / 2 * Real.log (2 * Real.pi * F.θ s y) - 1)) t| ≤ C * ε ∧
          |deriv (fun z => F.θ t z * (-Real.log (F.ρ t z) + 3 / 2 * Real.log (2 * Real.pi * F.θ t z) - 1)) y| ≤ C * ε) ∧
        (|F.acc t y| ≤ C * ε ∧ |F.ux t y| ≤ C * ε ∧ |F.u t y| ≤ C) := by
  first
    | (obtain ⟨C₁, hC₁, h₁⟩ := pgo_fields K c C₀ q K₀
       obtain ⟨C₂, hC₂, h₂⟩ := pgo_k hC₁
       refine ⟨C₁ + C₂, by linarith, fun b δ T ε U F r hε0 hε1 hF t ht y => ?_⟩
       obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, d1, d2, d3, d4⟩ := h₁ b δ T ε U F r hε0 hε1 hF t ht y
       have k1 := h₂ (fun s => F.θ s y) (fun s => F.ρ s y) t ε hε0.le a3 a1 b3 b1 d3 d4 d1 d2
       have k2 := h₂ (F.θ t) (F.ρ t) y ε hε0.le a4 a2 b4 b2 d3 d4 d1 d2
       have l1 : C₁ * ε ≤ (C₁ + C₂) * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
       have l2 : C₂ * ε ≤ (C₁ + C₂) * ε := mul_le_mul_of_nonneg_right (by linarith) hε0.le
       exact ⟨⟨b3.trans l1, b4.trans l1⟩, ⟨k1.trans l2, k2.trans l2⟩, c1.trans l1, c2.trans l1, c3.trans (by linarith)⟩)

set_option maxHeartbeats 1000000 in
/-- Velocities outside of the ball `𝖡₀`: the form (4.3), Lemma 3.1 and the tail in (3.2). -/
theorem pg_outer (H : CitedInputs) (K c C₀ : ℝ) (q K₀ : ℕ) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ b₀ > (0 : ℝ), ∀ b ∈ Ioc (0 : ℝ) b₀, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ C ≥ (1 : ℝ), ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (T : ℝ) (U : ℝ → ℝ → State) (F : Approx) (r : ℝ → ℝ) (Y : ℝ → ℝ → ℝ),
        IsApprox ⟨K, c, C₀, q, K₀, b, δ⟩ T ε U F r → ∀ t ∈ Icc 0 (T / ε), ∀ (x y' : ℝ) (g : Vec3 → ℝ), entProd g ≠ ⊤ →
          (F.hat Y t x y').Near κ₀ A (ε ^ (-b)) g →
            (∫ v in (ballB (ε ^ (-b)) g)ᶜ, F.jRate Y t x y' g v) ≤
              C * ε * ((prodψ (F.hat Y t x y').ψ g).toReal + ε ^ (2 * K₀ + 10) + velEnt g (F.hat Y t x y').gas) := by
  first
    | (obtain ⟨m, hm, B, K', hAdm⟩ := hat_adm K c C₀ q K₀
       obtain ⟨κ₁, hκ₁, δ₁, hδ₁, _, _, AL, b₁, hb₁, h31⟩ := lemma_3_1 H (B := B) hm K' q
       obtain ⟨κ₂, hκ₂, δ₂, hδ₂, Kn, hKn, hnear⟩ := loc_near (B := B) hm
       obtain ⟨Cr, hCr, hrate⟩ := pgo_rate K c C₀ q K₀
       obtain ⟨Cl, hCl, hlog⟩ := pgo_logS hm B
       obtain ⟨s, hs, Ag, hAg, hgauss⟩ := pgo_gauss (B := B) hm
       have hK0 : 0 < Kn := lt_of_lt_of_le one_pos hKn
       have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
       refine ⟨min κ₁ κ₂, ⟨lt_min hκ₁.1 hκ₂.1, (min_le_left _ _).trans_lt hκ₁.2⟩, min δ₁ (min δ₂ (4 * Kn)⁻¹),
         ⟨lt_min hδ₁.1 (lt_min hδ₂.1 (by positivity)), (min_le_left _ _).trans_lt hδ₁.2⟩, AL, fun A hA =>
         ⟨min b₁ (1 / (2 * ((q : ℝ) + 1))), lt_min hb₁ (by positivity), fun b hb δ hδ => ?_⟩⟩
       have hb0 : 0 < b := hb.1
       have hbq : b * (q : ℝ) ≤ 1 / 2 := by
         have h1 : b ≤ 1 / (2 * ((q : ℝ) + 1)) := hb.2.trans (min_le_right _ _)
         rw [le_div_iff₀ (by positivity)] at h1
         linarith
       have hδ1 : δ ∈ Ioc (0 : ℝ) δ₁ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
       have hδ2 : δ ∈ Ioc (0 : ℝ) δ₂ := ⟨hδ.1, (hδ.2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
       have hδ3 : δ ≤ (4 * Kn)⁻¹ := (hδ.2.trans (min_le_right _ _)).trans (min_le_right _ _)
       obtain ⟨CL, hCL, e₁, he₁, h31⟩ := h31 b ⟨hb0, hb.2.trans (min_le_left _ _)⟩ (2 * K₀ + 10) Kn⁻¹ (inv_pos.mpr hK0)
       obtain ⟨e₂, he₂, hnear⟩ := hnear K' q b hb0 hbq
       obtain ⟨e₃, he₃, hpsi⟩ := psi_small K' q hb0 hbq (η := 1) one_pos
       obtain ⟨CM, hCM, e₄, he₄, hmom⟩ := loc_moments (B := B) hm K' q hb0 hbq
       have hCM0 : 0 < CM := lt_of_lt_of_le one_pos hCM
       obtain ⟨e₅, he₅, hRl⟩ := R_large hb0 (2 * Kn * (Kn + Cr + 1))
       obtain ⟨e₆, he₆, hx1⟩ := pgo_exp (a := CM⁻¹ * ((2 * Kn)⁻¹) ^ 2) (by positivity) hb0 (2 * K₀ + 10)
       obtain ⟨e₇, he₇, hx2⟩ := pgo_exp (a := s * ((2 * Kn)⁻¹) ^ 2) (by positivity) hb0 (2 * K₀ + 10)
       obtain ⟨C, hCdef⟩ : ∃ C, C = Cr + (Cl + 2) + (Kn + 2 * CM) := ⟨_, rfl⟩
       have hC : 1 ≤ C := by linarith
       have hC0 : 0 ≤ C := zero_le_one.trans hC
       have hC4 : 0 ≤ 30 * C ^ 3 := by positivity
       have hCL0 : 0 ≤ CL := zero_le_one.trans hCL
       have hfin : 0 ≤ 30 * C ^ 3 * (CL + CM + Ag) := mul_nonneg hC4 (by linarith)
       refine ⟨1 + 30 * C ^ 3 * (CL + CM + Ag), by linarith,
         min e₁ (min e₂ (min e₃ (min e₄ (min e₅ (min e₆ e₇))))),
         ⟨lt_min he₁.1 (lt_min he₂.1 (lt_min he₃.1 (lt_min he₄.1 (lt_min he₅.1 (lt_min he₆.1 he₇.1))))),
           (min_le_left _ _).trans_lt he₁.2⟩, ?_⟩
       intro ε hε T U F r Y hF t ht x y' g hprod hN
       obtain ⟨hε0, hε'⟩ := hε
       simp only [le_min_iff] at hε'
       obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hε'
       have hε1 : ε ≤ 1 := l1.trans he₁.2.le
       have hR1 : 1 ≤ ε ^ (-b) := one_le_R hb0.le ⟨hε0, hε1⟩
       have hR0 : 0 < ε ^ (-b) := lt_of_lt_of_le one_pos hR1
       have hP := hAdm b δ T ε U F r Y hF t ht x y'
       obtain ⟨hS, hψm⟩ := pgo_adm hP
       have hg := pg_near_fin hN
       have hent := pgo_near_ent hN
       have hψ := (hpsi ε ⟨hε0, l3⟩ m B δ _ hP).1
       obtain ⟨_, hpos, hle1, hle2⟩ := loc_gas_facts hm hS hψm hψ
       obtain ⟨⟨n1, n2⟩, ⟨n3, n4⟩, n5, _⟩ := hnear ε ⟨hε0, l2⟩ δ hδ2 _ hP g hg (hent.trans_le (min_le_right _ _))
       obtain ⟨_, m1, _, m2, m3, _, _⟩ := hmom ε ⟨hε0, l4⟩ δ _ hP g hg
       have hflux : |massFlux g| ≤ 2 * CM := by
         refine pgo_flux_le hg (m2.trans ?_)
         have h1 : velEnt g (F.hat Y t x y').gas ≤ 1 := (hent.le.trans (min_le_right _ _)).trans hκ₂.2.le
         have h2 := mul_le_mul_of_nonneg_left h1 hCM0.le
         linarith
       have hd0 : 0 ≤ dens g := (inv_pos.mpr hK0).le.trans n1
       obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, _⟩ := hrate b δ T ε U F r hε0 hε1 hF t ht y'
       obtain ⟨_, _, ⟨r5, r6, r7⟩⟩ := hrate b δ T ε U F r hε0 hε1 hF t ht (Y t x)
       have hrC : Cr ≤ C := by linarith
       have hrCε : Cr * ε ≤ C * ε := mul_le_mul_of_nonneg_right hrC hε0.le
       have hRs := pgo_Rs hF
       have hRs0 : 0 < F.Rs := by rw [hRs]; exact mul_pos hδ.1 hR0
       have geo : ∀ v ∈ (ballB (ε ^ (-b)) g)ᶜ, Kn⁻¹ * ε ^ (-b) ≤ ‖v - bulkCenter g‖ ∧ (2 * Kn)⁻¹ * ε ^ (-b) ≤ ‖v‖ ∧
           2 * (δ * ε ^ (-b)) < ‖v - F.u t (Y t x) • (e1 : Vec3)‖ := fun v hv =>
         pgo_geo hKn (zero_le_one.trans hCr) (hRl ε ⟨hε0, l5⟩) hδ3 n3 n5 r7 (pgo_ball hv)
       have hpt : ∀ v ∈ (ballB (ε ^ (-b)) g)ᶜ, F.jRate Y t x y' g v ≤ 30 * C ^ 3 * ε *
           (ang v * ((1 + |Real.log (g v)|) * g v + (F.hat Y t x y').gas v) + ang v ^ 2 * g v
             + ang v ^ 3 * (F.hat Y t x y').S.gas v) := by
         intro v hv
         have ha := pgo_one_le v
         have ha0 : 0 ≤ ang v := zero_le_one.trans ha
         have ha2 : 1 ≤ ang v ^ 2 := one_le_pow₀ ha
         have hw := (geo v hv).2.2
         rw [← hRs] at hw
         have hlg : |Real.log ((F.hat Y t x y').gas v)| ≤ C * ang v ^ 2 := by
           have h1 := pgo_log_near (hpos v) (gas_nonneg hm hS v) (hle1 v) (hle2 v) (hlog _ hS v)
           have h2 : (Cl + 2) * ang v ^ 2 ≤ C * ang v ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
           linarith
         have hJ : |v 0 * dens g - massFlux g| ≤ C * ang v :=
           (pgo_J hd0 n2 hflux v).trans (mul_le_mul_of_nonneg_right (by linarith) ha0)
         exact pgo_point hF ht x y' hC hε0.le (pgo_fin_nonneg hg v) (fun g' => pgo_phi F Y t x y' g' hRs0 hw) (hpos v) (hle1 v)
           hlg hJ (r1.trans hrCε) (r2.trans hrCε) (r3.trans hrCε) (r4.trans hrCε) (r5.trans hrCε) (r6.trans hrCε) (r7.trans hrC)
       have hNL : (F.hat Y t x y').Near κ₁ AL (ε ^ (-b)) g := pg_near_mono (min_le_left _ _) (pgo_near_anti hR1 hA hN)
       have hT := (h31 ε ⟨hε0, l1⟩ δ hδ1 _ hP g hNL).1
       have hR' : 0 ≤ (2 * Kn)⁻¹ * ε ^ (-b) := by positivity
       have hG := hgauss _ hS ((2 * Kn)⁻¹ * ε ^ (-b)) (ballB (ε ^ (-b)) g)ᶜ hR' (pg_ball_meas _ g).compl
         (fun v hv => (geo v hv).2.1)
       have y1 := hx1 ε ⟨hε0, l6⟩
       have y2 := hx2 ε ⟨hε0, l7⟩
       rw [mul_assoc, ← mul_pow] at y1 y2
       exact pgo_total hm hS (jRate_integral hF ht x y' hg).1 hg hKn hR0.le hCL0 hCM0.le hAg.le hC4 hε0.le m1
         (fun v hv => ⟨(geo v hv).1, (geo v hv).2.1⟩) hpt hT (m3 _ hR') hG y1 y2)

end HilbertExpansion

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.CancelForm

public import HilbertExpansion.Steps.CancelBd

public import GasFollowsEuler.Steps.ErrDenseAux

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: the quotient `Q(h, h)/h` for the functions `h = M e^ψ`, and the parameters in a box
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-- One box for the parameters of the reference and of the local family. -/
theorem cq_box {m : ℝ} (hm : 0 < m) (B : ℝ) {Cb : ℝ} (hCb : 1 ≤ Cb) :
    ∃ Λ ≥ (1 : ℝ), (∀ S : State, S.InBox m B → ErrDenseAux.ParBox Λ S.ρ (S.u • e1) S.θ) ∧
      ∀ (a : ℝ) (V : Vec3) (ϑ : ℝ), ErrDenseAux.ParBox Cb a V ϑ → ErrDenseAux.ParBox Λ a V ϑ := by
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have hB := abs_nonneg B
  have hB' := le_abs_self B
  refine ⟨Cb + m⁻¹ + |B| + 1, by linarith, fun S hS => ?_, fun a V ϑ h => h.mono (by linarith) (by linarith)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hi : (Cb + m⁻¹ + |B| + 1)⁻¹ ≤ m := inv_le_of_inv_le₀ hm (by linarith)
  have he : ‖(e1 : Vec3)‖ = 1 := stdBasis_norm 0
  refine ⟨hi.trans h1, by linarith, ?_, hi.trans h4, by linarith⟩
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  linarith

theorem cq_gas (P : Loc) : P.gas = P.locGas P.S.ρ (P.S.u • e1) P.S.θ := rfl

/-- `|Δψ| ≤ C ε (⟨v⟩^q + ⟨w⟩^q)`. -/
theorem cq_diff (K : ℝ) (q : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ b > (0 : ℝ), ∀ (m B δ : ℝ) (P : Loc), P.Adm m B K q b δ ε →
      ∀ z : (Vec3 × Vec3) × Sphere2, |cnD P.ψ z| ≤ C * ε * (ang z.1.1 ^ q + ang z.1.2 ^ q) := by
  obtain ⟨C, hC, h⟩ := collDiff_le K q
  refine ⟨C, hC, fun ε hε b hb m B δ P hP z => ((h ε hε b hb m B δ P hP z.1.1 z.1.2 z.2).1).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg (by linarith) hε.1.le)
  · exact pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_ang _ _) q
  · exact pow_le_pow_left₀ (angCut_nonneg _ _) (angCut_le_ang _ _) q

/-- The bound of the kernel of `Q(h, h)/h`. -/
theorem cq_kernel {ψ u : Vec3 → ℝ} {D : ℝ} {q : ℕ} (hψ : Measurable ψ) (hd : ∀ z, |cnD ψ z| ≤ 1 / 2) (hu : Measurable u) (hD : 0 ≤ D)
    (hb : ∀ z : (Vec3 × Vec3) × Sphere2, |cnD ψ z| ≤ D * (ang z.1.1 ^ q + ang z.1.2 ^ q))
    (iu : Integrable fun v => ang v ^ (q + 1) * |u v|) (v : Vec3) :
    Integrable (fun p : Vec3 × Sphere2 => ‖v - p.1‖ * (u p.1 * (Real.exp (cnD ψ ((v, p.1), p.2)) - 1)))
      ((volume : Measure Vec3).prod sphereProb) ∧
    |cfK ψ u v| ≤ 8 * D * ang v ^ (q + 1) * ∫ w, ang w ^ (q + 1) * |u w| := by
  have i1 : Integrable (fun p : Vec3 × Sphere2 => 8 * D * ang v ^ (q + 1) * (ang p.1 ^ (q + 1) * |u p.1|))
      ((volume : Measure Vec3).prod sphereProb) := (iu.const_mul (8 * D * ang v ^ (q + 1))).comp_fst sphereProb
  have hmap : Measurable fun p : Vec3 × Sphere2 => ((v, p.1), p.2) := by fun_prop
  have mE : Measurable fun p : Vec3 × Sphere2 => Real.exp (cnD ψ ((v, p.1), p.2)) - 1 :=
    (Real.measurable_exp.comp ((ErrAux.measurable_collDiff hψ).comp hmap)).sub measurable_const
  have mN : Measurable fun p : Vec3 × Sphere2 => ‖v - p.1‖ := by fun_prop
  have hpt : ∀ p : Vec3 × Sphere2, ‖‖v - p.1‖ * (u p.1 * (Real.exp (cnD ψ ((v, p.1), p.2)) - 1))‖ ≤
      8 * D * ang v ^ (q + 1) * (ang p.1 ^ (q + 1) * |u p.1|) := fun p => by
    have h1 : ‖v - p.1‖ ≤ 2 * ang v * ang p.1 := norm_sub_le_two_ang_mul v p.1
    have h2 := Real.abs_exp_sub_one_le (x := cnD ψ ((v, p.1), p.2)) ((hd _).trans (by norm_num))
    have h3 : |cnD ψ ((v, p.1), p.2)| ≤ D * (ang v ^ q + ang p.1 ^ q) := hb ((v, p.1), p.2)
    have a1 : 1 ≤ ang v ^ q := one_le_pow₀ (one_le_ang v)
    have a2 : 1 ≤ ang p.1 ^ q := one_le_pow₀ (one_le_ang p.1)
    have h4 : ang v ^ q + ang p.1 ^ q ≤ 2 * (ang v ^ q * ang p.1 ^ q) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), a1, a2]
    have h5 : |Real.exp (cnD ψ ((v, p.1), p.2)) - 1| ≤ 4 * D * (ang v ^ q * ang p.1 ^ q) := by
      have := mul_le_mul_of_nonneg_left h4 hD
      linarith only [h2, h3, this]
    have a3 := (ang_pos v).le
    have a4 := (ang_pos p.1).le
    rw [norm_mul, norm_mul, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖v - p.1‖ * (|u p.1| * |Real.exp (cnD ψ ((v, p.1), p.2)) - 1|)
        ≤ 2 * ang v * ang p.1 * (|u p.1| * (4 * D * (ang v ^ q * ang p.1 ^ q))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = 8 * D * ang v ^ (q + 1) * (ang p.1 ^ (q + 1) * |u p.1|) := by ring
  refine ⟨i1.mono' (mN.mul ((hu.comp measurable_fst).mul mE)).aestronglyMeasurable (Filter.Eventually.of_forall hpt), ?_⟩
  rw [← Real.norm_eq_abs]
  unfold cfK
  refine (norm_integral_le_of_norm_le i1 (Filter.Eventually.of_forall hpt)).trans (le_of_eq ?_)
  have h7 := integral_fun_fst (μ := (volume : Measure Vec3)) (ν := sphereProb) (fun w => 8 * D * ang v ^ (q + 1) * (ang w ^ (q + 1) * |u w|))
  simp only [probReal_univ, one_smul] at h7
  exact h7.trans (integral_const_mul _ _)

/-- `Q(h, h)/h` is the integral with the kernel, for `h = M e^ψ`. -/
theorem cq_quot {P : Loc} (hψ : Measurable P.ψ) (hb : ∀ v, |P.ψ v| ≤ 1 / 2) (hd : ∀ z, |cnD P.ψ z| ≤ 1 / 2) {a ϑ : ℝ} (V : Vec3)
    (ha : 0 < a) (hϑ : 0 < ϑ) (v : Vec3) :
    Q (P.locGas a V ϑ) v / P.locGas a V ϑ v = cfK P.ψ (P.locGas a V ϑ) v := by
  rw [cf_quot hψ hd (cn_fine_loc V ha hϑ hψ hb) (cn_loc_coll P a V ϑ) v, mul_div_cancel_left₀ _ (cn_loc_pos P V ha hϑ v).ne']

/-- Powers of the velocity are integrable on the ball. -/
theorem cq_ball_int {u : Vec3 → ℝ} (hu : Measurable u) (iu : Integrable fun v => ang v * |u v|) (n : ℕ) (R : ℝ) (g : Vec3 → ℝ) :
    IntegrableOn (fun v => ang v ^ n * |u v|) (ballB R g) := by
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + ‖bulkCenter g‖ + R * bulkRadius g := ⟨_, rfl⟩
  have hball : ∀ v ∈ ballB R g, ang v ≤ X := fun v hv => by
    have b1 : ‖v - bulkCenter g‖ ≤ R * bulkRadius g := mem_closedBall_iff_norm.1 hv
    have b2 := norm_le_norm_sub_add v (bulkCenter g)
    rw [hX]
    linarith [lb_ang_le v]
  refine Integrable.mono' (iu.integrableOn.const_mul (|X| ^ n)) ((ErrDenseAux.measurable_ang.pow_const n).mul
    (continuous_abs.measurable.comp hu)).aestronglyMeasurable ((ae_restrict_iff' (lb_ball_meas R g)).2 (Filter.Eventually.of_forall fun v hv => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (ang_pos v).le _) (abs_nonneg _))]
  exact mul_le_mul (pow_le_pow_left₀ (ang_pos v).le ((hball v hv).trans (le_abs_self _)) _)
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_ang v)) (abs_nonneg _) (by positivity)

end HilbertExpansion

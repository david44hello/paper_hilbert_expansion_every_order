-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyCutoffAuxF

public import GasFollowsEuler.Steps.EntropyCutoffAuxG

@[expose] public section

/-!
# Tools for the entropy inequality with a cut-off, part H: the reference

The coefficients of `-θ̄ - θ̄ log M̄ = α + β v₁ + |v|² / 2`, their derivatives and bounds, and the splitting of `wEnt`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The coefficient of `1` in `-θ̄ - θ̄ log M̄`. -/
noncomputable def ecA (F : Ref) (r y' : ℝ) : ℝ :=
  F.θ r y' * (F.ent r y' + 3 / 2 * Real.log (2 * Real.pi) - 1) + F.u r y' ^ 2 / 2

/-- The coefficient of `v₁` in `-θ̄ - θ̄ log M̄`. -/
noncomputable def ecB (F : Ref) (r y' : ℝ) : ℝ := -F.u r y'

/-- `p̄ ū`. -/
noncomputable def ecPu (F : Ref) (r y' : ℝ) : ℝ := F.pres r y' * F.u r y'

/-- `θ̄ M̄`. -/
noncomputable def ecM (F : Ref) (r y' : ℝ) (v : Vec3) : ℝ := F.θ r y' * F.gas r y' v

section reference

variable {c : RefConst} {t₀ T : ℝ} {F : Ref} {A R : ℝ → ℝ → ℝ}

theorem ec_ref_pos (hc : c.Good) (hF : IsRef c t₀ T F A R) {r : ℝ} (hr : r ∈ Icc t₀ T) (Y : ℝ) :
    0 < F.τ r Y ∧ 0 < F.θ r Y :=
  ⟨hc.m_pos.trans_le (hF.box_τ r hr Y).1, hc.m_pos.trans_le (hF.box_θ r hr Y).1⟩

theorem ec_ref_C1 (hc : c.Good) (hF : IsRef c t₀ T F A R) {r : ℝ} (hr : r ∈ Icc t₀ T) (Y : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry F.τ) (r, Y) ∧ ContDiffAt ℝ 1 (Function.uncurry F.u) (r, Y) ∧
      ContDiffAt ℝ 1 (Function.uncurry F.θ) (r, Y) ∧ ContDiffAt ℝ 1 (Function.uncurry F.pres) (r, Y) ∧
      ContDiffAt ℝ 1 (Function.uncurry (ecA F)) (r, Y) ∧ ContDiffAt ℝ 1 (Function.uncurry (ecB F)) (r, Y) ∧
      ContDiffAt ℝ 1 (Function.uncurry (ecPu F)) (r, Y) := by
  obtain ⟨hτ, hθ⟩ := ec_ref_pos hc hF hr Y
  have h1 : ContDiffAt ℝ 1 (Function.uncurry F.τ) (r, Y) := (hF.smooth_τ r hr Y).of_le (by norm_num)
  have h2 : ContDiffAt ℝ 1 (Function.uncurry F.u) (r, Y) := (hF.smooth_u r hr Y).of_le (by norm_num)
  have h3 : ContDiffAt ℝ 1 (Function.uncurry F.θ) (r, Y) := (hF.smooth_θ r hr Y).of_le (by norm_num)
  have h4 : ContDiffAt ℝ 1 (Function.uncurry F.pres) (r, Y) := h3.div h1 hτ.ne'
  have h5 : ContDiffAt ℝ 1 (Function.uncurry (ecA F)) (r, Y) := by
    have e1 := h1.log hτ.ne'
    have e2 := h3.log hθ.ne'
    exact (h3.mul (((e1.add (contDiffAt_const.mul e2)).add contDiffAt_const).sub contDiffAt_const)).add
      ((h2.pow 2).div_const 2)
  exact ⟨h1, h2, h3, h4, h5, h2.neg, h4.mul h2⟩

/-- The partial derivatives of a function that is continuously differentiable at `(r, Y)`. -/
theorem ec_partial {k : ℝ → ℝ → ℝ} {r Y : ℝ} (hk : ContDiffAt ℝ 1 (Function.uncurry k) (r, Y)) :
    HasDerivAt (fun s => k s Y) (deriv (fun s => k s Y) r) r ∧ HasDerivAt (fun y' => k r y') (deriv (k r) Y) Y := by
  have d := hk.differentiableAt one_ne_zero
  have d1 : DifferentiableAt ℝ (fun s => k s Y) r := d.comp r (f := fun s : ℝ => (s, Y)) (by fun_prop)
  have d2 : DifferentiableAt ℝ (fun y' => k r y') Y := d.comp Y (f := fun s : ℝ => (r, s)) (by fun_prop)
  exact ⟨d1.hasDerivAt, d2.hasDerivAt⟩

theorem ec_ref_derivs (hc : c.Good) (hF : IsRef c t₀ T F A R) {r : ℝ} (hr : r ∈ Icc t₀ T) (Y : ℝ) :
    deriv (fun s => ecA F s Y) r = (-(2 / 3) * F.pres r Y * F.a r Y) *
        (F.ent r Y + 3 / 2 * Real.log (2 * Real.pi) - 1) + F.u r Y * deriv (fun s => F.u s Y) r ∧
      deriv (fun s => ecB F s Y) r = -deriv (fun s => F.u s Y) r ∧
      deriv (ecB F r) Y = -F.a r Y ∧
      deriv (fun s => F.pres s Y) r = -(5 / 3) * F.pres r Y * F.a r Y / F.τ r Y ∧
      deriv (ecPu F r) Y = deriv (F.pres r) Y * F.u r Y + F.pres r Y * F.a r Y ∧
      deriv (ecA F r) Y = F.b r Y * (F.ent r Y + 3 / 2 * Real.log (2 * Real.pi) - 1) +
        F.θ r Y * (deriv (F.τ r) Y / F.τ r Y + 3 / 2 * (F.b r Y / F.θ r Y)) + F.u r Y * F.a r Y ∧
      deriv (F.pres r) Y = (F.b r Y * F.τ r Y - F.θ r Y * deriv (F.τ r) Y) / F.τ r Y ^ 2 := by
  obtain ⟨hτ, hθ⟩ := ec_ref_pos hc hF hr Y
  obtain ⟨h1, h2, h3, h4, _, _, _⟩ := ec_ref_C1 hc hF hr Y
  obtain ⟨τt, τy⟩ := ec_partial h1
  obtain ⟨u1, uy⟩ := ec_partial h2
  obtain ⟨θt, θy⟩ := ec_partial h3
  obtain ⟨_, py⟩ := ec_partial h4
  rw [hF.mass r hr Y] at τt
  rw [hF.energy r hr Y] at θt
  have hτ' := hτ.ne'
  have hθ' := hθ.ne'
  have hp : F.pres r Y = F.θ r Y / F.τ r Y := rfl
  refine ⟨?_, u1.neg.deriv, uy.neg.deriv, ?_, (py.mul uy).deriv, ?_, (θy.div τy hτ').deriv⟩
  · have hent : HasDerivAt (fun s => F.ent s Y) (F.a r Y / F.τ r Y +
        3 / 2 * (-(2 / 3) * F.pres r Y * F.a r Y / F.θ r Y)) r :=
      (τt.log hτ').add ((θt.log hθ').const_mul (3 / 2))
    have h := (θt.mul ((hent.add_const (3 / 2 * Real.log (2 * Real.pi))).sub_const 1)).add ((u1.pow 2).div_const 2)
    have h' : HasDerivAt (fun s => ecA F s Y) _ r := h
    rw [h'.deriv, hp]
    field_simp
    ring
  · have h' : HasDerivAt (fun s => F.pres s Y) _ r := θt.div τt hτ'
    rw [h'.deriv, hp]
    field_simp
    ring
  · have hent : HasDerivAt (fun y' => F.ent r y') (deriv (F.τ r) Y / F.τ r Y + 3 / 2 * (F.b r Y / F.θ r Y)) Y :=
      (τy.log hτ').add ((θy.log hθ').const_mul (3 / 2))
    have h := (θy.mul ((hent.add_const (3 / 2 * Real.log (2 * Real.pi))).sub_const 1)).add ((uy.pow 2).div_const 2)
    have h' : HasDerivAt (fun y' => ecA F r y') _ Y := h
    have e : deriv (ecA F r) Y = _ := h'.deriv
    rw [e]
    change F.b r Y * _ + _ + _ = _
    simp only [Ref.a]
    ring

theorem ec_mul_le {a b X Y : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ Y) : |a * b| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

set_option maxHeartbeats 1000000 in
/-- Uniform bounds for the coefficients and their derivatives. -/
theorem ec_ref_bounds (hc : c.Good) (ht₀ : 1 ≤ t₀) (hF : IsRef c t₀ T F A R) :
    ∃ K : ℝ, ∀ r ∈ Icc t₀ T, ∀ y', (|ecA F r y'| ≤ K ∧ |ecB F r y'| ≤ K) ∧
      (|deriv (fun s' => ecA F s' y') r| ≤ K ∧ |deriv (fun s' => ecB F s' y') r| ≤ K) ∧
      |deriv (ecA F r) y'| ≤ K ∧ |deriv (ecB F r) y'| ≤ K := by
  have hm := hc.m_pos
  have hB : 0 < c.B := zero_lt_one.trans_le hc.one_le_B
  have hC : 0 < c.C := zero_lt_one.trans_le hc.one_le_C
  set l := |Real.log c.m| + |Real.log c.B| with hl
  set S := l + 3 / 2 * l + 3 / 2 * |Real.log (2 * Real.pi)| + 1 with hS
  set G := c.C * c.C with hG
  set P := c.B * c.m⁻¹ with hP
  set Pd := (G * c.B + c.B * G) * (c.m ^ 2)⁻¹ with hPd
  set U := G + Pd with hU
  have hl0 : 0 ≤ l := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hPd0 : 0 ≤ Pd := by positivity
  have hU0 : 0 ≤ U := by positivity
  refine ⟨(c.B * S + c.B ^ 2) + c.B + ((2 / 3 * P * G) * S + c.B * U) + U +
    (G * S + c.B * (G * c.m⁻¹ + 3 / 2 * (G * c.m⁻¹)) + c.B * G) + G, fun r hr y' => ?_⟩
  obtain ⟨hτ, hθ⟩ := ec_ref_pos hc hF hr y'
  obtain ⟨d1, d2, d3, _, _, d6, d7⟩ := ec_ref_derivs hc hF hr y'
  obtain ⟨τ1, τ2⟩ := hF.box_τ r hr y'
  obtain ⟨θ1, θ2⟩ := hF.box_θ r hr y'
  have hu := hF.box_u r hr y'
  have hlog : ∀ x, c.m ≤ x → x ≤ c.B → |Real.log x| ≤ l := by
    intro x hx1 hx2
    have hx := hm.trans_le hx1
    have e1 := Real.log_le_log hm hx1
    have e2 := Real.log_le_log hx hx2
    have e3 := neg_abs_le (Real.log c.m)
    have e4 := le_abs_self (Real.log c.B)
    have e5 := abs_nonneg (Real.log c.m)
    have e6 := abs_nonneg (Real.log c.B)
    rw [abs_le]; constructor <;> linarith
  have hrt : 0 < r := by linarith [hr.1]
  have hA1 : A r y' ≤ c.C := (hF.A_le r hr y').trans (div_le_self hC.le (by linarith [hr.1]))
  have hCA : c.C * A r y' ≤ G := mul_le_mul_of_nonneg_left hA1 hC.le
  have hsl := hF.slopes r hr y'
  have na := abs_nonneg (F.a r y')
  have nτ := abs_nonneg (deriv (F.τ r) y')
  have nb := abs_nonneg (F.b r y')
  have ha : |F.a r y'| ≤ G := by linarith
  have hτy : |deriv (F.τ r) y'| ≤ G := by linarith
  have hb : |F.b r y'| ≤ G := by linarith
  have hθa : |F.θ r y'| ≤ c.B := by rw [abs_of_pos hθ]; exact θ2
  have hτa : |F.τ r y'| ≤ c.B := by rw [abs_of_pos hτ]; exact τ2
  have hτi : |(F.τ r y')⁻¹| ≤ c.m⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hτ)]; exact inv_anti₀ hm τ1
  have hθi : |(F.θ r y')⁻¹| ≤ c.m⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hθ)]; exact inv_anti₀ hm θ1
  have hp : |F.pres r y'| ≤ P := by
    rw [show F.pres r y' = F.θ r y' * (F.τ r y')⁻¹ from div_eq_mul_inv _ _]; exact ec_mul_le hθa hτi
  have hent : |F.ent r y' + 3 / 2 * Real.log (2 * Real.pi) - 1| ≤ S := by
    have e1 := abs_le.mp (hlog _ τ1 τ2)
    have e2 := abs_le.mp (hlog _ θ1 θ2)
    have e3 := neg_abs_le (Real.log (2 * Real.pi))
    have e4 := le_abs_self (Real.log (2 * Real.pi))
    unfold Ref.ent
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hPy : |deriv (F.pres r) y'| ≤ Pd := by
    rw [d7, div_eq_mul_inv]
    refine ec_mul_le ?_ ?_
    · exact (abs_sub _ _).trans (add_le_add (ec_mul_le hb hτa) (ec_mul_le hθa hτy))
    · rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le τ1 2)
  have hut : |deriv (fun s => F.u s y') r| ≤ U := by
    have e1 : deriv (fun s => F.u s y') r = F.r₀ r y' - deriv (F.pres r) y' := by unfold Ref.r₀; ring
    rw [e1]
    exact (abs_sub _ _).trans (add_le_add ((hF.r₀_le r hr y').trans hCA) hPy)
  -- the six bounds
  have b1 : |ecA F r y'| ≤ c.B * S + c.B ^ 2 := by
    unfold ecA
    refine (abs_add_le _ _).trans (add_le_add (ec_mul_le hθa hent) ?_)
    have e1 : F.u r y' ^ 2 ≤ c.B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (F.u r y')]
  have b2 : |ecB F r y'| ≤ c.B := by unfold ecB; rw [abs_neg]; exact hu
  have b3 : |deriv (fun s' => ecA F s' y') r| ≤ (2 / 3 * P * G) * S + c.B * U := by
    rw [d1]
    refine (abs_add_le _ _).trans (add_le_add (ec_mul_le (ec_mul_le (ec_mul_le ?_ hp) ha) hent) (ec_mul_le hu hut))
    rw [abs_neg, abs_of_pos (by norm_num)]
  have b4 : |deriv (fun s' => ecB F s' y') r| ≤ U := by rw [d2, abs_neg]; exact hut
  have b5 : |deriv (ecA F r) y'| ≤ G * S + c.B * (G * c.m⁻¹ + 3 / 2 * (G * c.m⁻¹)) + c.B * G := by
    rw [d6]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (ec_mul_le hb hent)
      (ec_mul_le hθa ((abs_add_le _ _).trans (add_le_add ?_ ?_))))) (ec_mul_le hu ha))
    · rw [div_eq_mul_inv]; exact ec_mul_le hτy hτi
    · refine ec_mul_le (by rw [abs_of_pos (by norm_num)]) ?_
      rw [div_eq_mul_inv]; exact ec_mul_le hb hθi
  have b6 : |deriv (ecB F r) y'| ≤ G := by rw [d3, abs_neg]; exact ha
  have p1 : 0 ≤ c.B * S + c.B ^ 2 := by positivity
  have p3 : 0 ≤ (2 / 3 * P * G) * S + c.B * U := by positivity
  have p5 : 0 ≤ G * S + c.B * (G * c.m⁻¹ + 3 / 2 * (G * c.m⁻¹)) + c.B * G := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- `θ̄ M̄` is bounded by a multiple of `⟨v⟩⁻⁵`, uniformly in `(t, y)`. -/
theorem ecM_bound (hc : c.Good) (hF : IsRef c t₀ T F A R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc t₀ T, ∀ y' v, |ecM F r y' v| ≤ C * ang v ^ (-5 : ℝ) := by
  have hm := hc.m_pos
  have hB : 0 < c.B := zero_lt_one.trans_le hc.one_le_B
  obtain ⟨K, hK0, hK⟩ := maxwellian_weighted_bound 5 1 (2 * c.B) 0 (by norm_num) one_pos (by positivity)
  set q0 := (2 * Real.pi * (2 * c.B)) ^ (-(3 : ℝ) / 2) with hq0
  have hq0p : 0 < q0 := by positivity
  set C0 := c.B * (c.m⁻¹ * (2 * Real.pi * c.m) ^ (-(3 : ℝ) / 2) * Real.exp (c.B ^ 2 / (2 * c.m))) with hC0
  have hC0p : 0 < C0 := by positivity
  refine ⟨C0 * (q0⁻¹ * K), by positivity, fun r hr y' v => ?_⟩
  obtain ⟨hτ, hθ⟩ := ec_ref_pos hc hF hr y'
  obtain ⟨τ1, τ2⟩ := hF.box_τ r hr y'
  obtain ⟨θ1, θ2⟩ := hF.box_θ r hr y'
  have hu := hF.box_u r hr y'
  have hgauss : Real.exp (-‖v‖ ^ 2 / (4 * c.B)) ≤ q0⁻¹ * K * ang v ^ (-5 : ℝ) := by
    have h1 := hK v
    unfold maxwellian at h1
    rw [sub_zero, one_mul, ← hq0, show 2 * (2 * c.B) = 4 * c.B by ring] at h1
    rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _),
      ← div_eq_inv_mul, le_div_iff₀ hq0p]
    linarith
  have hexp : Real.exp (-‖v - F.u r y' • e1‖ ^ 2 / (2 * F.θ r y')) ≤
      Real.exp (c.B ^ 2 / (2 * c.m)) * Real.exp (-‖v‖ ^ 2 / (4 * c.B)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hne : ‖F.u r y' • e1‖ = |F.u r y'| := by
      rw [norm_smul, Real.norm_eq_abs]; simp [e1, stdBasis]
    have h1 : ‖v‖ ≤ ‖v - F.u r y' • e1‖ + |F.u r y'| := by
      have := norm_add_le (v - F.u r y' • e1) (F.u r y' • e1)
      rwa [sub_add_cancel, hne] at this
    have h2 : ‖v‖ ^ 2 ≤ 2 * ‖v - F.u r y' • e1‖ ^ 2 + 2 * c.B ^ 2 := by
      have h3 : ‖v‖ ^ 2 ≤ (‖v - F.u r y' • e1‖ + |F.u r y'|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 : |F.u r y'| ^ 2 ≤ c.B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      nlinarith [sq_nonneg (‖v - F.u r y' • e1‖ - |F.u r y'|)]
    set X := ‖v - F.u r y' • e1‖ ^ 2 with hX
    have e1 : ‖v‖ ^ 2 / (4 * c.B) ≤ ‖v‖ ^ 2 / (4 * F.θ r y') :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have e2 : c.B ^ 2 / (2 * F.θ r y') ≤ c.B ^ 2 / (2 * c.m) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have e3 : ‖v‖ ^ 2 / (4 * F.θ r y') ≤ (2 * X + 2 * c.B ^ 2) / (4 * F.θ r y') :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have e4 : (2 * X + 2 * c.B ^ 2) / (4 * F.θ r y') = X / (2 * F.θ r y') + c.B ^ 2 / (2 * F.θ r y') := by
      field_simp; ring
    rw [neg_div, neg_div]
    linarith
  have hgas : F.gas r y' v = (F.τ r y')⁻¹ * (2 * Real.pi * F.θ r y') ^ (-(3 : ℝ) / 2) *
      Real.exp (-‖v - F.u r y' • e1‖ ^ 2 / (2 * F.θ r y')) := rfl
  have hpow : (2 * Real.pi * F.θ r y') ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * c.m) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have hτi : (F.τ r y')⁻¹ ≤ c.m⁻¹ := inv_anti₀ hm τ1
  unfold ecM
  rw [hgas, abs_of_pos (by positivity)]
  calc F.θ r y' * ((F.τ r y')⁻¹ * (2 * Real.pi * F.θ r y') ^ (-(3 : ℝ) / 2) *
        Real.exp (-‖v - F.u r y' • e1‖ ^ 2 / (2 * F.θ r y')))
      ≤ c.B * (c.m⁻¹ * (2 * Real.pi * c.m) ^ (-(3 : ℝ) / 2) *
          (Real.exp (c.B ^ 2 / (2 * c.m)) * Real.exp (-‖v‖ ^ 2 / (4 * c.B)))) := by gcongr
    _ = C0 * Real.exp (-‖v‖ ^ 2 / (4 * c.B)) := by rw [hC0]; ring
    _ ≤ C0 * (q0⁻¹ * K * ang v ^ (-5 : ℝ)) := by gcongr
    _ = C0 * (q0⁻¹ * K) * ang v ^ (-5 : ℝ) := by ring

theorem ecM_moments (hc : c.Good) (hF : IsRef c t₀ T F A R) {r : ℝ} (hr : r ∈ Icc t₀ T) (Y : ℝ) :
    ∫ v, ecM F r Y v = F.pres r Y ∧ ∫ v : Vec3, v 0 * ecM F r Y v = ecPu F r Y := by
  obtain ⟨hτ, hθ⟩ := ec_ref_pos hc hF hr Y
  obtain ⟨_, _, _, h1, h2⟩ := ec_max_line (inv_pos.mpr hτ) hθ (F.u r Y)
  constructor
  · unfold ecM; rw [integral_const_mul]
    change F.θ r Y * ∫ v, maxwellian (F.τ r Y)⁻¹ (F.u r Y • e1) (F.θ r Y) v = _
    rw [h1]; rfl
  · have e1 : (fun v : Vec3 => v 0 * ecM F r Y v) =
        fun v => F.θ r Y * (v 0 * maxwellian (F.τ r Y)⁻¹ (F.u r Y • e1) (F.θ r Y) v) := by
      funext v; unfold ecM; change v 0 * (F.θ r Y * maxwellian (F.τ r Y)⁻¹ (F.u r Y • e1) (F.θ r Y) v) = _; ring
    rw [e1, integral_const_mul, h2]; unfold ecPu Ref.pres; ring

/-- The splitting `θ̄ h[f | M̄] = θ̄ f log f + f (α + β v₁ + |v|² / 2) + θ̄ M̄`. -/
theorem ec_wEnt (hc : c.Good) (hF : IsRef c t₀ T F A R) {r : ℝ} (hr : r ∈ Icc t₀ T) (y : ℝ → ℝ → ℝ)
    {f : ℝ → Phase → ℝ} (z : Phase) (hf0 : 0 ≤ f r z) :
    wEnt F y f r z = F.θ r (y r z.1) * ecL 0 f r z +
      f r z * (ecA F r (y r z.1) + ecB F r (y r z.1) * z.2 0 + ‖z.2‖ ^ 2 / 2) + ecM F r (y r z.1) z.2 := by
  set Y := y r z.1 with hY
  obtain ⟨hτ, hθ⟩ := ec_ref_pos hc hF hr Y
  have hgas : refGas F y r z = maxwellian (F.τ r Y)⁻¹ (F.u r Y • e1) (F.θ r Y) z.2 := rfl
  have hgas' : F.gas r Y z.2 = maxwellian (F.τ r Y)⁻¹ (F.u r Y • e1) (F.θ r Y) z.2 := rfl
  have hnorm : ‖z.2 - F.u r Y • e1‖ ^ 2 = ‖z.2‖ ^ 2 - 2 * F.u r Y * z.2 0 + F.u r Y ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul]
    have e1' : inner ℝ z.2 e1 = z.2 0 := by rw [inner_vec3]; simp [e1, stdBasis]
    have e2' : ‖e1‖ = 1 := by simp [e1, stdBasis]
    rw [e1', e2', mul_one, Real.norm_eq_abs, sq_abs]; ring
  unfold wEnt ecM
  rw [← hY, hgas, hgas', ec_relDensity hf0 (maxwellian_pos (inv_pos.mpr hτ) hθ _ _),
    ec_log_max (inv_pos.mpr hτ) hθ, hnorm, Real.log_inv]
  unfold ecL ecA ecB Ref.ent
  rw [zero_mul, add_zero]
  field_simp
  ring

/-- The velocity integral of the terms from the free paths is, up to the pressure terms, `χ balance`. -/
theorem ec_balance_slice (hc : c.Good) (hF : IsRef c t₀ T F A R) {r : ℝ} (hr : r ∈ Icc t₀ T) (Y X : ℝ) {p W : ℝ}
    (hp : 6 < p) (hW : 0 ≤ W) {f : ℝ → Phase → ℝ} {x : ℝ} (hg : VelAdm p W (fun v => f r (x, v))) :
    X * balance F r Y (fun v => f r (x, v)) =
      (∫ v : Vec3, X * (f r (x, v) * ((deriv (fun s' => ecA F s' Y) r + deriv (fun s' => ecB F s' Y) r * v 0) +
        ecV f r (x, v) * (deriv (ecA F r) Y + deriv (ecB F r) Y * v 0)))) +
      (∫ v : Vec3, X * (deriv (fun s' => F.θ s' Y) r * ecL 0 f r (x, v) +
        deriv (F.θ r) Y * (ecV f r (x, v) * ecL 0 f r (x, v)))) +
      X * (deriv (fun s' => F.pres s' Y) r +
        deriv (F.pres r) Y * (0 * dens (fun v => f r (x, v)) - massFlux (fun v => f r (x, v)))) +
      (X * (deriv (fun s' => ecPu F s' Y) r +
        deriv (ecPu F r) Y * (1 * dens (fun v => f r (x, v)) - massFlux (fun v => f r (x, v)))) -
      X * (deriv (fun s' => ecPu F s' Y) r +
        deriv (ecPu F r) Y * (0 * dens (fun v => f r (x, v)) - massFlux (fun v => f r (x, v))))) := by
  obtain ⟨hτ, hθ⟩ := ec_ref_pos hc hF hr Y
  obtain ⟨d1, d2, d3, d4, d5, _, _⟩ := ec_ref_derivs hc hF hr Y
  obtain ⟨i1, i2, i3, i4, i5⟩ := ec_moments hp hW hg
  have hid := ec_balance_id hp hW hg (F := F) (r := r) (Y := Y) hτ hθ (ut := deriv (fun s => F.u s Y) r)
    (Py := deriv (F.pres r) Y) rfl
  set ρ := dens (fun v => f r (x, v)) with hρ
  set m := massFlux (fun v => f r (x, v)) with hm
  have e1 : (∫ v : Vec3, X * (f r (x, v) *
      ((deriv (fun s' => ecA F s' Y) r + deriv (fun s' => ecB F s' Y) r * v 0) +
        ecV f r (x, v) * (deriv (ecA F r) Y + deriv (ecB F r) Y * v 0)))) =
      X * (deriv (fun s' => ecA F s' Y) r * ρ + deriv (fun s' => ecB F s' Y) r * m +
        deriv (ecB F r) Y * (ρ * (∫ v : Vec3, v 0 ^ 2 * f r (x, v)) - m ^ 2)) := by
    set a1 := deriv (fun s' => ecA F s' Y) r
    set a2 := deriv (fun s' => ecB F s' Y) r
    set a3 := deriv (ecA F r) Y
    set a4 := deriv (ecB F r) Y
    have e : (fun v : Vec3 => X * (f r (x, v) * ((a1 + a2 * v 0) + ecV f r (x, v) * (a3 + a4 * v 0)))) =
        fun v => ((X * (a1 - m * a3)) * f r (x, v) + (X * (a2 + ρ * a3 - m * a4)) * (v 0 * f r (x, v))) +
          (X * (ρ * a4)) * (v 0 ^ 2 * f r (x, v)) := by
      funext v; simp only [ecV, ← hρ, ← hm]; ring
    have j1 : Integrable (fun v : Vec3 => (X * (a1 - m * a3)) * f r (x, v) +
        (X * (a2 + ρ * a3 - m * a4)) * (v 0 * f r (x, v))) volume := (i1.const_mul _).add (i2.const_mul _)
    have h1 : ∫ v, f r (x, v) = ρ := rfl
    have h2 : ∫ v : Vec3, v 0 * f r (x, v) = m := rfl
    rw [e, integral_add j1 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, h1, h2]
    ring
  have e2 : (∫ v : Vec3, X * (deriv (fun s' => F.θ s' Y) r * ecL 0 f r (x, v) +
        deriv (F.θ r) Y * (ecV f r (x, v) * ecL 0 f r (x, v)))) =
      X * (deriv (fun s' => F.θ s' Y) r * (∫ v, f r (x, v) * Real.log (f r (x, v))) +
        deriv (F.θ r) Y * (ρ * (∫ v : Vec3, v 0 * (f r (x, v) * Real.log (f r (x, v)))) -
          m * ∫ v, f r (x, v) * Real.log (f r (x, v)))) := by
    set a1 := deriv (fun s' => F.θ s' Y) r
    set a2 := deriv (F.θ r) Y
    have e : (fun v : Vec3 => X * (a1 * ecL 0 f r (x, v) + a2 * (ecV f r (x, v) * ecL 0 f r (x, v)))) =
        fun v => (X * (a1 - a2 * m)) * (f r (x, v) * Real.log (f r (x, v))) +
          (X * (a2 * ρ)) * (v 0 * (f r (x, v) * Real.log (f r (x, v)))) := by
      funext v; simp only [ecV, ecL, ← hρ, ← hm, zero_mul, add_zero]; ring
    rw [e, integral_add (i4.const_mul _) (i5.const_mul _), integral_const_mul, integral_const_mul]
    ring
  rw [e1, e2, hid, d1, d2, d3, d4, d5, hF.energy r hr Y]
  simp only [Ref.b]
  ring

end reference

end GasFollowsEuler

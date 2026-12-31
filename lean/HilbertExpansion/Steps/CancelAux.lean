-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LocalExists

public import HilbertExpansion.Steps.LogMean

import Mathlib.Tactic

@[expose] public section

/-!
# Lemma 3.3: the integrands over the collisions, the data at a point of `𝒢`, and the exchange
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### Notation for the integrands over the collisions -/

/-- `|v - w|`. -/
noncomputable def cnR (q : (Vec3 × Vec3) × Sphere2) : ℝ := ‖q.1.1 - q.1.2‖

/-- `Δψ`. -/
noncomputable def cnD (ψ : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ := collDiff ψ q.1.1 q.1.2 q.2.1

/-- `X = g g_*`. -/
noncomputable def cnX (g : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ := g q.1.1 * g q.1.2

/-- `X' = g' g'_*`. -/
noncomputable def cnY (g : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)

/-- The integrand of `4 𝖶₁`. -/
noncomputable def cnW (ψ g : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  cnR q * (cnD ψ q * (cnY g q - cnX g q - logMean (cnX g q) (cnY g q) * cnD ψ q))

/-- `|v - w| (e^δ - 1) (X - X₀)`. -/
noncomputable def cnA (ψ g h : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  cnR q * ((Real.exp (cnD ψ q) - 1) * (cnX g q - cnX h q))

/-- `|v - w| (e^{-δ} - 1) (X' - X₀')`. -/
noncomputable def cnA' (ψ g h : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  cnR q * ((Real.exp (-(cnD ψ q)) - 1) * (cnY g q - cnY h q))

/-- `F_{b*} G₀ + F_b G_{0*}` with `G₀ = (g - h) 1_S`. -/
noncomputable def cnT (g h : Vec3 → ℝ) (S : Set Vec3) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  h q.1.2 * S.indicator (fun v => g v - h v) q.1.1 + h q.1.1 * S.indicator (fun v => g v - h v) q.1.2

/-- The integrand of `2 𝖶₂`. -/
noncomputable def cnU (ψ g h : Vec3 → ℝ) (S : Set Vec3) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  cnR q * ((Real.exp (cnD ψ q) - 1) * cnT g h S q)

/-- The first integrand in (3.12). -/
noncomputable def cnE (ψ g h : Vec3 → ℝ) (S : Set Vec3) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  cnR q * ((Real.exp (cnD ψ q) - 1) * ((cnX g q - cnX h q) - cnT g h S q))

/-- The second integrand in (3.12). -/
noncomputable def cnJ (ψ g h : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) : ℝ :=
  cnR q * (cnD ψ q ^ 2 * (logMean (cnX g q) (cnY g q) - logMean (cnX h q) (cnY h q)
    - lmOne (cnD ψ q) * (cnX g q - cnX h q) - lmTwo (cnD ψ q) * (cnY g q - cnY h q)))

/-- What the identities need of a function of the velocity. -/
structure CnFine (g : Vec3 → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ v, 0 ≤ g v
  int : Integrable (fun v => ang v * |g v|)

/-- All bounds at a point of `𝒢`, collected from the earlier lemmas. -/
structure CnData (Cb Kn C2 C4 : ℝ) (q : ℕ) (b ε : ℝ) (N : ℕ) (P : Loc) (g : Vec3 → ℝ) (a : ℝ) (V : Vec3) (ϑ : ℝ) :
    Prop where
  one_le_Cb : 1 ≤ Cb
  one_le_Kn : 1 ≤ Kn
  fin : VelFin g
  prod : entProd g ≠ ⊤
  psi : ∀ v, |P.ψ v| ≤ 1 / 2
  half : ∀ (v w : Vec3) (σ : Sphere2), |collDiff P.ψ v w σ.1| ≤ 1 / 2
  a_lo : Cb⁻¹ ≤ a
  a_hi : a ≤ Cb
  V_le : ‖V‖ ≤ Cb
  t_lo : Cb⁻¹ ≤ ϑ
  t_hi : ϑ ≤ Cb
  par : |a - P.S.ρ| + ‖V - P.S.u • e1‖ + |ϑ - P.S.θ| ≤ Cb * Real.sqrt (velEnt g P.gas)
  ent_nonneg : 0 ≤ velEnt g P.gas
  ent_le : velEnt g P.gas ≤ 1
  dens_le : dens g ≤ Kn
  rad_lo : Kn⁻¹ ≤ bulkRadius g
  rad_hi : bulkRadius g ≤ Kn
  cen : ‖bulkCenter g‖ ≤ Kn
  far : ∀ v, 1 / 2 * ε ^ (-b) * bulkRadius g ≤ ‖v - bulkCenter g‖ → P.ψ v = 0
  tt_le : P.tt ε N g ≤ 1
  mom : (∫ v in ballB (ε ^ (-b)) g, ang v ^ (q + 4) * |g v - P.locGas a V ϑ v|) ≤ C2 * Real.sqrt (P.tt ε N g)
  rel : (∫ v in ballB (ε ^ (-b)) g, ang v * relDensity (g v) (P.locGas a V ϑ v)) ≤ C2 * (ε ^ (-b)) ^ 7 * P.tt ε N g
  tail : (∫⁻ v in {v : Vec3 | Kn⁻¹ * ε ^ (-b) ≤ ‖v - bulkCenter g‖},
    ENNReal.ofReal (ang v * ((1 + |Real.log (g v)|) * g v + P.gas v))) ≤ ENNReal.ofReal (C4 * P.tt ε N g)

/-! ### Facts on the definitions -/

/-- The entropy production is finite, by the scaling of `𝔇`. -/
theorem cn_finite {g : Vec3 → ℝ} (hg : VelFin g) (hρ : 0 < dens g) {x : ℝ} (h : entProd (bulkScale g) ≤ ENNReal.ofReal x) :
    entProd g ≠ ⊤ := by
  rw [entProd_bulkScale hg hρ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

/-- A velocity distribution with a finite norm. -/
theorem cn_fine_of_fin {g : Vec3 → ℝ} (hg : VelFin g) : CnFine g := by
  refine ⟨hg.meas, hg.nonneg, ?_⟩
  refine (velFin_int hg (φ := ang) ErrDenseAux.measurable_ang zero_le_one fun v => ?_).congr (Filter.Eventually.of_forall fun v => ?_)
  · have h1 := one_le_ang v
    rw [abs_of_pos (ang_pos v), one_mul]
    exact le_self_pow₀ h1 (by norm_num)
  · show ang v * g v = ang v * |g v|
    rw [abs_of_nonneg (hg.nonneg v)]

/-- The local family has a finite first moment. -/
theorem cn_fine_loc {P : Loc} {a ϑ : ℝ} (V : Vec3) (ha : 0 < a) (hϑ : 0 < ϑ) (hψ : Measurable P.ψ)
    (hb : ∀ v, |P.ψ v| ≤ 1 / 2) : CnFine (P.locGas a V ϑ) := by
  have hm : Measurable (P.locGas a V ϑ) := (ErrDenseAux.measurable_maxwellian a V ϑ).mul (Real.measurable_exp.comp hψ)
  have hp : ∀ v, 0 < maxwellian a V ϑ v := fun v => maxwellian_pos ha hϑ V v
  refine ⟨hm, fun v => (mul_pos (hp v) (Real.exp_pos _)).le, ?_⟩
  refine ((CorrAux.maxwellian_ang_abs ha hϑ V).mul_const (Real.exp (1 / 2))).mono'
    (ErrDenseAux.measurable_ang.mul (continuous_abs.measurable.comp hm)).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have h1 : Real.exp (P.ψ v) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 ((le_abs_self _).trans (hb v))
  have h2 : 0 ≤ ang v * |maxwellian a V ϑ v| := mul_nonneg (ang_pos v).le (abs_nonneg _)
  have h3 : ‖ang v * |P.locGas a V ϑ v|‖ = ang v * |maxwellian a V ϑ v| * Real.exp (P.ψ v) := by
    have h4 : P.locGas a V ϑ v = maxwellian a V ϑ v * Real.exp (P.ψ v) := rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (abs_nonneg _)), h4, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  rw [h3]
  exact mul_le_mul_of_nonneg_left h1 h2

/-- The product of a Maxwellian is conserved in a collision. -/
theorem cn_max_coll (a : ℝ) (V : Vec3) (ϑ : ℝ) (v w : Vec3) (σ : Sphere2) :
    maxwellian a V ϑ (vPost v w σ.1) * maxwellian a V ϑ (wPost v w σ.1) = maxwellian a V ϑ v * maxwellian a V ϑ w :=
  maxwellian_mul_post a ϑ V v w σ

/-- The exchange of the velocities before and after the collision. -/
theorem cn_exchange (H : Vec3 → Vec3 → Vec3 → Vec3 → ℝ)
    (hH : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => H z.1.1 z.1.2 z.2.1 z.2.2)
    (hi : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      cnR q * H q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1)) collMeasure) :
    Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
      cnR q * H (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2) collMeasure ∧
    (∫ q : (Vec3 × Vec3) × Sphere2, cnR q * H (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2 ∂collMeasure) =
      ∫ q : (Vec3 × Vec3) × Sphere2, cnR q * H q.1.1 q.1.2 (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) ∂collMeasure := by
  have h2 := collision_exchange_integral H hH hi
  refine ⟨?_, h2.symm⟩
  have hr : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖ := by fun_prop
  have hm : Measurable fun q : (Vec3 × Vec3) × Sphere2 =>
      ‖q.1.1 - q.1.2‖ * H (vPost q.1.1 q.1.2 q.2.1) (wPost q.1.1 q.1.2 q.2.1) q.1.1 q.1.2 :=
    hr.mul (hH.comp ((measurable_vPost_triple.prodMk measurable_wPost_triple).prodMk measurable_fst))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have h3 := ErrDenseAux.exchange_collMeasure (fun v w v' w' => ENNReal.ofReal |H v w v' w'|)
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH))
  have h4 := hi.2
  have h5 : ∀ r x : ℝ, 0 ≤ r → ENNReal.ofReal ‖r * x‖ = ENNReal.ofReal r * ENNReal.ofReal |x| := fun r x h0 => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, ENNReal.ofReal_mul h0]
  rw [hasFiniteIntegral_iff_norm] at h4 ⊢
  refine lt_of_eq_of_lt ?_ h4
  refine Eq.trans ?_ (h3.symm.trans ?_)
  · exact lintegral_congr fun q => h5 _ _ (norm_nonneg _)
  · exact lintegral_congr fun q => (h5 _ _ (norm_nonneg _)).symm

/-! ### The open estimates -/

/-! ### Pointwise facts -/

theorem cn_diff (ψ : Vec3 → ℝ) (q : (Vec3 × Vec3) × Sphere2) :
    cnD ψ q = ψ (vPost q.1.1 q.1.2 q.2.1) + ψ (wPost q.1.1 q.1.2 q.2.1) - ψ q.1.1 - ψ q.1.2 := by
  first
  | (unfold cnD collDiff; ring)
  | (simp only [cnD, collDiff])

theorem cn_loc_pos (P : Loc) {a ϑ : ℝ} (V : Vec3) (ha : 0 < a) (hϑ : 0 < ϑ) (v : Vec3) : 0 < P.locGas a V ϑ v := by
  have h : 0 < maxwellian a V ϑ v := by
    first
    | (unfold maxwellian; positivity)
  exact mul_pos h (Real.exp_pos _)

theorem cn_loc_coll (P : Loc) (a : ℝ) (V : Vec3) (ϑ : ℝ) (q : (Vec3 × Vec3) × Sphere2) :
    cnY (P.locGas a V ϑ) q = Real.exp (cnD P.ψ q) * cnX (P.locGas a V ϑ) q := by
  have h1 := cn_max_coll a V ϑ q.1.1 q.1.2 q.2
  have h2 : Real.exp (cnD P.ψ q) * (Real.exp (P.ψ q.1.1) * Real.exp (P.ψ q.1.2)) =
      Real.exp (P.ψ (vPost q.1.1 q.1.2 q.2.1)) * Real.exp (P.ψ (wPost q.1.1 q.1.2 q.2.1)) := by
    rw [cn_diff, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  show (maxwellian a V ϑ (vPost q.1.1 q.1.2 q.2.1) * Real.exp (P.ψ (vPost q.1.1 q.1.2 q.2.1))) *
      (maxwellian a V ϑ (wPost q.1.1 q.1.2 q.2.1) * Real.exp (P.ψ (wPost q.1.1 q.1.2 q.2.1))) =
    Real.exp (cnD P.ψ q) * ((maxwellian a V ϑ q.1.1 * Real.exp (P.ψ q.1.1)) * (maxwellian a V ϑ q.1.2 * Real.exp (P.ψ q.1.2)))
  linear_combination
    (Real.exp (P.ψ (vPost q.1.1 q.1.2 q.2.1)) * Real.exp (P.ψ (wPost q.1.1 q.1.2 q.2.1))) * h1
      - (maxwellian a V ϑ q.1.1 * maxwellian a V ϑ q.1.2) * h2

/-- The identity behind the cancellation, for numbers. -/
theorem cn_point (r d x y : ℝ) {x₀ : ℝ} (h0 : 0 < x₀) :
    r * (d ^ 2 * (logMean x y - logMean x₀ (Real.exp d * x₀) - lmOne d * (x - x₀) - lmTwo d * (y - Real.exp d * x₀))) =
      -(r * ((Real.exp d - 1) * (x - x₀))) - r * ((Real.exp (-d) - 1) * (y - Real.exp d * x₀))
        - r * (d * (y - x - logMean x y * d)) := by
  have h1 := lmOne_eq d
  have h2 := lmTwo_eq d
  have h3 := logMean_mul_log h0 (mul_pos (Real.exp_pos d) h0)
  have h4 : Real.log (Real.exp d * x₀) - Real.log x₀ = d := by
    rw [Real.log_mul (Real.exp_pos d).ne' h0.ne', Real.log_exp]
    ring
  rw [h4] at h3
  linear_combination (-(r * (x - x₀))) * h1 - r * (y - Real.exp d * x₀) * h2 - r * d * h3

theorem cn_ring_split (x f p qh qb : ℝ) : (x - p) * qh = (x - f) * qb + (x - f) * (qh - qb) + (f - p) * qh := by ring

theorem cn_ring_first (r e x t : ℝ) : r * (e * (x - t)) = r * (e * x) - r * (e * t) := by ring

/-! ### Integrability and the exchange -/

theorem cn_meas_R : Measurable cnR :=
  ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).norm

theorem cn_meas_X {g : Vec3 → ℝ} (hg : Measurable g) : Measurable (cnX g) :=
  (hg.comp (measurable_fst.comp measurable_fst)).mul (hg.comp (measurable_snd.comp measurable_fst))

theorem cn_int_X {g : Vec3 → ℝ} (hg : CnFine g) : Integrable (fun q => cnR q * cnX g q) collMeasure := by
  have i1 : Integrable (fun v => ang v * (1 : ℝ) * |g v|) := by simpa using hg.int
  have h := (ErrAux.bilin_bound (a := g) (b := g) (μ := fun _ => (1 : ℝ)) (Ψ := fun _ => (1 : ℝ)) (S := 1) zero_le_one
    hg.meas hg.meas measurable_const (fun _ => zero_le_one) (fun _ => by norm_num) hg.int i1 hg.int i1).1
  exact h.congr (Filter.Eventually.of_forall fun q => mul_one (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2)))

theorem cn_int_A {ψ g h : Vec3 → ℝ} (hψ : Measurable ψ) (hd : ∀ q, |cnD ψ q| ≤ 1 / 2) (hg : CnFine g) (hh : CnFine h) :
    Integrable (cnA ψ g h) collMeasure := by
  have i1 := cn_int_X hg
  have i2 := cn_int_X hh
  have hm : Measurable (cnA ψ g h) :=
    cn_meas_R.mul (((Real.measurable_exp.comp (ErrAux.measurable_collDiff hψ)).sub measurable_const).mul
      ((cn_meas_X hg.meas).sub (cn_meas_X hh.meas)))
  refine Integrable.mono' (i1.add i2) hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  have h0 := hd q
  have h1 : |Real.exp (cnD ψ q) - 1| ≤ 1 := by
    have := Real.abs_exp_sub_one_le (x := cnD ψ q) (by linarith)
    linarith
  have hr : 0 ≤ cnR q := norm_nonneg _
  have hx : 0 ≤ cnX g q := mul_nonneg (hg.nonneg _) (hg.nonneg _)
  have hy : 0 ≤ cnX h q := mul_nonneg (hh.nonneg _) (hh.nonneg _)
  have h3 : |cnX g q - cnX h q| ≤ cnX g q + cnX h q := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : |Real.exp (cnD ψ q) - 1| * |cnX g q - cnX h q| ≤ 1 * (cnX g q + cnX h q) :=
    mul_le_mul h1 h3 (abs_nonneg _) zero_le_one
  have h5 := mul_le_mul_of_nonneg_left h4 hr
  have h6 : ‖cnA ψ g h q‖ = cnR q * (|Real.exp (cnD ψ q) - 1| * |cnX g q - cnX h q|) := by
    unfold cnA
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr]
  rw [h6]
  show cnR q * (|Real.exp (cnD ψ q) - 1| * |cnX g q - cnX h q|) ≤ cnR q * cnX g q + cnR q * cnX h q
  linarith only [h5]

theorem cn_swap_A {ψ g h : Vec3 → ℝ} (hψ : Measurable ψ) (hd : ∀ q, |cnD ψ q| ≤ 1 / 2) (hg : CnFine g) (hh : CnFine h) :
    Integrable (cnA' ψ g h) collMeasure ∧ (∫ q, cnA' ψ g h q ∂collMeasure) = ∫ q, cnA ψ g h q ∂collMeasure := by
  have m1 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.1.2 := measurable_snd.comp measurable_fst
  have m3 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.2.1 := measurable_fst.comp measurable_snd
  have m4 : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) => z.2.2 := measurable_snd.comp measurable_snd
  have hH : Measurable fun z : (Vec3 × Vec3) × (Vec3 × Vec3) =>
      (Real.exp (ψ z.2.1 + ψ z.2.2 - ψ z.1.1 - ψ z.1.2) - 1) * (g z.1.1 * g z.1.2 - h z.1.1 * h z.1.2) :=
    ((Real.measurable_exp.comp ((((hψ.comp m3).add (hψ.comp m4)).sub (hψ.comp m1)).sub (hψ.comp m2))).sub
      measurable_const).mul
      (((hg.meas.comp m1).mul (hg.meas.comp m2)).sub ((hh.meas.comp m1).mul (hh.meas.comp m2)))
  have e1 : ∀ q : (Vec3 × Vec3) × Sphere2, cnA ψ g h q =
      cnR q * ((Real.exp (ψ (vPost q.1.1 q.1.2 q.2.1) + ψ (wPost q.1.1 q.1.2 q.2.1) - ψ q.1.1 - ψ q.1.2) - 1) *
        (g q.1.1 * g q.1.2 - h q.1.1 * h q.1.2)) := fun q =>
    congrArg (fun z => cnR q * ((Real.exp z - 1) * (g q.1.1 * g q.1.2 - h q.1.1 * h q.1.2))) (cn_diff ψ q)
  have e2 : ∀ q : (Vec3 × Vec3) × Sphere2,
      cnR q * ((Real.exp (ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1)) - 1) *
        (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) -
          h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1))) = cnA' ψ g h q := by
    intro q
    have hn : ψ q.1.1 + ψ q.1.2 - ψ (vPost q.1.1 q.1.2 q.2.1) - ψ (wPost q.1.1 q.1.2 q.2.1) = -(cnD ψ q) := by
      rw [cn_diff]
      ring
    exact congrArg (fun z => cnR q * ((Real.exp z - 1) *
      (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) -
        h (vPost q.1.1 q.1.2 q.2.1) * h (wPost q.1.1 q.1.2 q.2.1)))) hn
  have hx := cn_exchange
    (fun v w v' w' => (Real.exp (ψ v' + ψ w' - ψ v - ψ w) - 1) * (g v * g w - h v * h w)) hH
    ((cn_int_A hψ hd hg hh).congr (Filter.Eventually.of_forall e1))
  refine ⟨hx.1.congr (Filter.Eventually.of_forall e2), ?_⟩
  refine Eq.trans ?_ (hx.2.trans ?_)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun q => (e2 q).symm)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun q => (e1 q).symm)

/-! ### All linear terms cancel -/

end HilbertExpansion

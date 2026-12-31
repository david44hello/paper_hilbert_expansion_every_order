-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.SphereGeometry

public import BoltzmannRelaxation.Witness

public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

public import Mathlib.Analysis.InnerProductSpace.Dual

public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section

/-!
# Collision invariants that are only measurable

The proof uses neither integrals nor logarithms of complex functions. For almost every pair `(x, y)` the sum
`u(x) + u(y)` does not change under a rotation of the relative velocity. Four shifts of this identity cancel on the
right side, and so `Δ_p Δ_q u(x) + Δ_n Δ_m u(y) = 0` for almost every `(x, y)`, where `n` is a unit vector orthogonal to
`p` and `q`, and `m = -(p · q) n`. Hence each second difference `Δ_p Δ_q u` is constant almost everywhere, and the
constant is a function `β(p · q)`. The function `β` is additive and measurable, thus linear. After subtraction of
`c |v|²` the first differences are constant almost everywhere, additive and measurable in the shift, thus linear.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Linear changes of the variables -/

private lemma qmp_linear (L : (Vec3 × Vec3) →ₗ[ℝ] (Vec3 × Vec3)) (hL : Function.Surjective L) :
    QuasiMeasurePreserving L ((volume : Measure Vec3).prod volume)
      ((volume : Measure Vec3).prod volume) := by
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar
    ((volume : Measure Vec3).prod volume) ((volume : Measure Vec3).prod volume) hL
  exact ⟨L.continuous_of_finiteDimensional.measurable.aemeasurable, by rw [hc]; exact Measure.smul_absolutelyContinuous⟩

/-- The map `(x, y) ↦ ((x + y)/2 + O(x - y)/2, (x + y)/2 - O(x - y)/2)`. -/
private noncomputable def collLin (O : Vec3 ≃ₗᵢ[ℝ] Vec3) : (Vec3 × Vec3) →ₗ[ℝ] (Vec3 × Vec3) :=
  ((1 / 2 : ℝ) • (LinearMap.fst ℝ Vec3 Vec3 + LinearMap.snd ℝ Vec3 Vec3)
      + (1 / 2 : ℝ) • (O.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.fst ℝ Vec3 Vec3 - LinearMap.snd ℝ Vec3 Vec3))).prod
    ((1 / 2 : ℝ) • (LinearMap.fst ℝ Vec3 Vec3 + LinearMap.snd ℝ Vec3 Vec3)
      - (1 / 2 : ℝ) • (O.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.fst ℝ Vec3 Vec3 - LinearMap.snd ℝ Vec3 Vec3)))

private lemma collLin_apply (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (p : Vec3 × Vec3) :
    collLin O p = ((1 / 2 : ℝ) • (p.1 + p.2) + (1 / 2 : ℝ) • O (p.1 - p.2),
      (1 / 2 : ℝ) • (p.1 + p.2) - (1 / 2 : ℝ) • O (p.1 - p.2)) := rfl

private lemma collLin_add (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (p : Vec3 × Vec3) :
    (collLin O p).1 + (collLin O p).2 = p.1 + p.2 := by
  rw [collLin_apply]; module

private lemma collLin_sub (O : Vec3 ≃ₗᵢ[ℝ] Vec3) (p : Vec3 × Vec3) :
    (collLin O p).1 - (collLin O p).2 = O (p.1 - p.2) := by
  rw [collLin_apply]; module

private lemma collLin_surjective (O : Vec3 ≃ₗᵢ[ℝ] Vec3) : Function.Surjective (collLin O) := by
  intro q
  refine ⟨collLin O.symm q, ?_⟩
  rw [collLin_apply O, collLin_add, collLin_sub, O.apply_symm_apply]
  ext1
  · dsimp only; module
  · dsimp only; module

/-- The hypothesis on `u`. -/
private def CollInv (u : Vec3 → ℝ) : Prop :=
  ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂((volume.prod volume).prod sphereProb),
    u (vPost q.1.1 q.1.2 q.2.1) + u (wPost q.1.1 q.1.2 q.2.1) = u q.1.1 + u q.1.2

private lemma inv_isometry {u : Vec3 → ℝ} (hu : CollInv u) (O : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    ∀ᵐ p : Vec3 × Vec3 ∂((volume : Measure Vec3).prod volume),
      u p.1 + u p.2 = u ((1 / 2 : ℝ) • (p.1 + p.2) + (1 / 2 : ℝ) • O (p.1 - p.2))
        + u ((1 / 2 : ℝ) • (p.1 + p.2) - (1 / 2 : ℝ) • O (p.1 - p.2)) := by
  have h1 := Measure.ae_ae_of_ae_prod hu
  have h2 := (qmp_linear (collLin O) (collLin_surjective O)).ae h1
  filter_upwards [h1, h2] with p hp1 hp2
  obtain ⟨σ, h3, h4⟩ := (hp1.and hp2).exists
  have hn : ‖(collLin O p).1 - (collLin O p).2‖ = ‖p.1 - p.2‖ := by rw [collLin_sub, O.norm_map]
  have hv : vPost (collLin O p).1 (collLin O p).2 σ.1 = vPost p.1 p.2 σ.1 := by
    unfold vPost; rw [collLin_add, hn]
  have hw : wPost (collLin O p).1 (collLin O p).2 σ.1 = wPost p.1 p.2 σ.1 := by
    unfold wPost; rw [collLin_add, hn]
  have h5 : u (collLin O p).1 + u (collLin O p).2 = u p.1 + u p.2 := by
    rw [← h4, ← h3]
    simp only [hv, hw]
  rw [← h5, collLin_apply]

/-! ### Isometries with two given values and orthogonal unit vectors -/

private lemma exists_isometry {a b a' b' : Vec3} (ha : ‖a‖ = ‖a'‖) (hb : ‖b‖ = ‖b'‖)
    (hab : inner ℝ a b = inner ℝ a' b') : ∃ O : Vec3 ≃ₗᵢ[ℝ] Vec3, O a = a' ∧ O b = b' := by
  obtain ⟨R, hR⟩ : ∃ R : Vec3 ≃ₗᵢ[ℝ] Vec3, R a = a' :=
    ⟨(Submodule.span ℝ {a - a'})ᗮ.reflection, Submodule.reflection_sub ha⟩
  have hz : ‖R b‖ = ‖b'‖ := by rw [R.norm_map, hb]
  have h3 : (Submodule.span ℝ {R b - b'})ᗮ.reflection a' = a' := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, ← hab]
    nth_rewrite 1 [← hR]
    rw [R.inner_map_map, sub_self]
  refine ⟨R.trans (Submodule.span ℝ {R b - b'})ᗮ.reflection, ?_, ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, hR, h3]
  · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub hz]

private lemma exists_unit_orth (p q : Vec3) : ∃ n : Vec3, ‖n‖ = 1 ∧ inner ℝ p n = 0 ∧ inner ℝ q n = 0 := by
  let f : Vec3 →ₗ[ℝ] ℝ × ℝ := ((innerSL ℝ p).toLinearMap).prod ((innerSL ℝ q).toLinearMap)
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hfx : (inner ℝ p x, inner ℝ q x) = ((0 : ℝ), (0 : ℝ)) := hx
  have hp : inner ℝ p x = 0 := congrArg Prod.fst hfx
  have hq : inner ℝ q x = 0 := congrArg Prod.snd hfx
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  · rw [inner_smul_right, hp, mul_zero]
  · rw [inner_smul_right, hq, mul_zero]

/-! ### Facts on null sets -/

private lemma const_of_sep {f g : Vec3 → ℝ}
    (h : ∀ᵐ p : Vec3 × Vec3 ∂((volume : Measure Vec3).prod volume), f p.1 + g p.2 = 0) :
    ∃ c : ℝ, (∀ᵐ x : Vec3, f x = c) ∧ ∀ᵐ y : Vec3, g y = -c := by
  have h1 := Measure.ae_ae_of_ae_prod h
  obtain ⟨x₀, hx₀⟩ := h1.exists
  have h2 : ∀ᵐ y : Vec3, g y = -f x₀ := by
    filter_upwards [hx₀] with y hy
    linarith
  refine ⟨f x₀, ?_, h2⟩
  filter_upwards [h1] with x hx
  obtain ⟨y, hy1, hy2⟩ := (hx.and h2).exists
  linarith

private lemma const_unique {f : Vec3 → ℝ} {c c' : ℝ} (h : ∀ᵐ x : Vec3, f x = c) (h' : ∀ᵐ x : Vec3, f x = c') :
    c = c' := by
  obtain ⟨x, h1, h2⟩ := (h.and h').exists
  rw [← h1, h2]

private lemma ae_shift {P : Vec3 → Prop} (h : ∀ᵐ x : Vec3, P x) (a : Vec3) : ∀ᵐ x : Vec3, P (x + a) :=
  (measurePreserving_add_right (volume : Measure Vec3) a).quasiMeasurePreserving.ae h

private lemma measurable_const_value {T : Type*} [MeasurableSpace T] {f : T → Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) {l : T → ℝ} (h : ∀ t, ∀ᵐ v : Vec3, f t v = l t) : Measurable l := by
  intro A hA
  have hset : l ⁻¹' A = {t | (volume : Measure Vec3) (Prod.mk t ⁻¹' (Function.uncurry f ⁻¹' A)) ≠ 0} := by
    ext t
    simp only [mem_preimage, mem_ofPred_eq]
    constructor
    · intro ht h0
      have h1 : ∀ᵐ v : Vec3, v ∉ Prod.mk t ⁻¹' (Function.uncurry f ⁻¹' A) := measure_eq_zero_iff_ae_notMem.1 h0
      obtain ⟨v, hv1, hv2⟩ := (h1.and (h t)).exists
      apply hv1
      simp only [mem_preimage, Function.uncurry_apply_pair, hv2]
      exact ht
    · intro h0
      by_contra ht
      apply h0
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h t] with v hv
      simp only [mem_preimage, Function.uncurry_apply_pair, hv]
      exact ht
  rw [hset]
  exact (measurable_measure_prodMk_left (hf hA)) (measurableSet_singleton 0).compl

private lemma const_of_shift_inv {f : Vec3 → ℝ} (hf : Measurable f) (h : ∀ p, ∀ᵐ x : Vec3, f (x + p) = f x) :
    ∃ c : ℝ, ∀ᵐ x : Vec3, f x = c := by
  have hm : MeasurableSet {z : Vec3 × Vec3 | f (z.2 + z.1) = f z.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 : ∀ᵐ p : Vec3, ∀ᵐ x : Vec3, f (x + p) = f x := Eventually.of_forall h
  have h2 : ∀ᵐ x : Vec3, ∀ᵐ p : Vec3, f (x + p) = f x := (Measure.ae_ae_comm hm).1 h1
  obtain ⟨x₀, hx₀⟩ := h2.exists
  refine ⟨f x₀, ?_⟩
  filter_upwards [ae_shift hx₀ (-x₀)] with y hy
  rwa [show x₀ + (y + -x₀) = y by abel] at hy

/-! ### The second differences -/

/-- The second difference `Δ_p Δ_q u(x)`. -/
private def D2 (u : Vec3 → ℝ) (p q x : Vec3) : ℝ := u (x + (p + q)) - u (x + p) - u (x + q) + u x

private lemma D2_add (u : Vec3 → ℝ) (p q r x : Vec3) : D2 u p (q + r) x = D2 u p q x + D2 u p r (x + q) := by
  unfold D2
  rw [show x + q + (p + r) = x + (p + (q + r)) by abel, show x + q + p = x + (p + q) by abel,
    show x + q + r = x + (q + r) by abel]
  ring

private lemma D2_zero (u : Vec3 → ℝ) (p x : Vec3) : D2 u p 0 x = 0 := by
  unfold D2
  simp

private lemma D2_sum_zero {u : Vec3 → ℝ} (hu : CollInv u) {p q n m : Vec3} {O : Vec3 ≃ₗᵢ[ℝ] Vec3}
    (h1 : O (p - n) = p + n) (h2 : O (q - m) = -(q + m)) :
    ∀ᵐ z : Vec3 × Vec3 ∂((volume : Measure Vec3).prod volume), D2 u p q z.1 + D2 u n m z.2 = 0 := by
  have h := inv_isometry hu O
  have hs : ∀ s : Vec3 × Vec3, _ := fun s =>
    (measurePreserving_add_right ((volume : Measure Vec3).prod volume) s).quasiMeasurePreserving.ae h
  filter_upwards [h, hs (p, n), hs (q, m), hs (p + q, n + m)] with z e0 e1 e2 e3
  obtain ⟨x, y⟩ := z
  simp only [Prod.mk_add_mk] at e0 e1 e2 e3
  have o1 : O (x + p - (y + n)) = O (x - y) + (p + n) := by
    rw [← h1, ← map_add]; congr 1; abel
  have o2 : O (x + q - (y + m)) = O (x - y) - (q + m) := by
    rw [sub_eq_add_neg _ (q + m), ← h2, ← map_add]; congr 1; abel
  have o3 : O (x + (p + q) - (y + (n + m))) = O (x - y) + (p + n) - (q + m) := by
    rw [sub_eq_add_neg _ (q + m), ← h2, ← h1, ← map_add, ← map_add]; congr 1; abel
  rw [o1, show (1 / 2 : ℝ) • (x + p + (y + n)) + (1 / 2 : ℝ) • (O (x - y) + (p + n))
      = (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • O (x - y) + (p + n) by module,
    show (1 / 2 : ℝ) • (x + p + (y + n)) - (1 / 2 : ℝ) • (O (x - y) + (p + n))
      = (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • O (x - y) by module] at e1
  rw [o2, show (1 / 2 : ℝ) • (x + q + (y + m)) + (1 / 2 : ℝ) • (O (x - y) - (q + m))
      = (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • O (x - y) by module,
    show (1 / 2 : ℝ) • (x + q + (y + m)) - (1 / 2 : ℝ) • (O (x - y) - (q + m))
      = (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • O (x - y) + (q + m) by module] at e2
  rw [o3, show (1 / 2 : ℝ) • (x + (p + q) + (y + (n + m))) + (1 / 2 : ℝ) • (O (x - y) + (p + n) - (q + m))
      = (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • O (x - y) + (p + n) by module,
    show (1 / 2 : ℝ) • (x + (p + q) + (y + (n + m))) - (1 / 2 : ℝ) • (O (x - y) + (p + n) - (q + m))
      = (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • O (x - y) + (q + m) by module] at e3
  simp only [D2]
  linarith

private lemma D2_transfer {u : Vec3 → ℝ} (hu : CollInv u) (p q : Vec3) {n : Vec3} (hn : ‖n‖ = 1)
    (hp : inner ℝ p n = 0) (hq : inner ℝ q n = 0) :
    ∃ c : ℝ, (∀ᵐ x : Vec3, D2 u p q x = c) ∧ ∀ᵐ x : Vec3, D2 u n ((inner ℝ p q : ℝ) • n) x = c := by
  set t : ℝ := inner ℝ p q with ht
  have hp' : inner ℝ n p = (0 : ℝ) := by rw [real_inner_comm]; exact hp
  have hq' : inner ℝ n q = (0 : ℝ) := by rw [real_inner_comm]; exact hq
  have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  obtain ⟨O, hO1, hO2⟩ : ∃ O : Vec3 ≃ₗᵢ[ℝ] Vec3, O (p - n) = p + n ∧ O (q - (-t) • n) = -(q + (-t) • n) := by
    apply exists_isometry
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real, hp]
      ring
    · rw [norm_neg, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_add_sq_real,
        inner_smul_right, hq]
      ring
    · simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_right,
        inner_smul_right, hp, hq', hnn, ← ht]
      ring
  obtain ⟨c, hc1, hc2⟩ := const_of_sep (D2_sum_zero hu hO1 hO2)
  refine ⟨c, hc1, ?_⟩
  filter_upwards [ae_shift hc2 (t • n)] with x hx
  have h := D2_add u n (t • n) ((-t) • n) x
  rw [hx, show t • n + (-t) • n = (0 : Vec3) by module, D2_zero] at h
  linarith

/-- Each second difference is constant almost everywhere, and the constant is `κ (p · q)`. -/
private lemma D2_const {u : Vec3 → ℝ} (hm : Measurable u) (hu : CollInv u) :
    ∃ κ : ℝ, ∀ p q : Vec3, ∀ᵐ x : Vec3, D2 u p q x = κ * inner ℝ p q := by
  obtain ⟨e, he, -, -⟩ := exists_unit_orth 0 0
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hex : ∀ t : ℝ, ∃ c : ℝ, ∀ᵐ x : Vec3, D2 u e (t • e) x = c := by
    intro t
    obtain ⟨n, hn, h1, h2⟩ := exists_unit_orth e (t • e)
    obtain ⟨c, hc, -⟩ := D2_transfer hu e (t • e) hn h1 h2
    exact ⟨c, hc⟩
  choose β hβ using hex
  have hall : ∀ p q : Vec3, ∀ᵐ x : Vec3, D2 u p q x = β (inner ℝ p q) := by
    intro p q
    obtain ⟨n, hn, h1, h2⟩ := exists_unit_orth p q
    obtain ⟨m, hmu, h3, h4⟩ := exists_unit_orth n e
    set t : ℝ := inner ℝ p q with ht
    have hnn : inner ℝ n n = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    obtain ⟨c₁, ha1, hb1⟩ := D2_transfer hu p q hn h1 h2
    obtain ⟨c₂, ha2, hb2⟩ := D2_transfer hu n (t • n) hmu h3 (by rw [inner_smul_left, h3, mul_zero])
    obtain ⟨c₃, ha3, hb3⟩ := D2_transfer hu e (t • e) hmu h4 (by rw [inner_smul_left, h4, mul_zero])
    rw [inner_smul_right, hnn, mul_one] at hb2
    rw [inner_smul_right, hee, mul_one] at hb3
    have e1 : c₁ = c₂ := const_unique hb1 ha2
    have e2 : c₂ = c₃ := const_unique hb2 hb3
    have e3 : c₃ = β t := const_unique ha3 (hβ t)
    rw [← e3, ← e2, ← e1]
    exact ha1
  have hadd : ∀ s t : ℝ, β (s + t) = β s + β t := by
    intro s t
    refine const_unique (hβ (s + t)) ?_
    filter_upwards [hβ s, ae_shift (hβ t) (s • e)] with x h1 h2
    rw [add_smul, D2_add, h1, h2]
  have hmeas : Measurable β := by
    refine measurable_const_value (f := fun t x => D2 u e (t • e) x) ?_ hβ
    simp only [D2, Function.uncurry_def]
    fun_prop
  let βh : ℝ →+ ℝ := AddMonoidHom.mk' β hadd
  have hcont : Continuous βh := Measure.AddMonoidHom.continuous_of_measurable βh hmeas
  have hlin : ∀ t : ℝ, β t = β 1 * t := by
    intro t
    have h := map_real_smul βh hcont t 1
    rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
    exact h
  refine ⟨β 1, fun p q => ?_⟩
  rw [← hlin]
  exact hall p q

/-- The first differences: a measurable function all of whose second differences vanish is affine. -/
private lemma affine_of_D2_zero {w : Vec3 → ℝ} (hm : Measurable w) (hw : ∀ p q : Vec3, ∀ᵐ x : Vec3, D2 w p q x = 0) :
    ∃ (a : ℝ) (b : Vec3), ∀ᵐ x : Vec3, w x = a + inner ℝ b x := by
  have hex : ∀ q : Vec3, ∃ c : ℝ, ∀ᵐ x : Vec3, w (x + q) - w x = c := by
    intro q
    refine const_of_shift_inv (f := fun x => w (x + q) - w x) (by fun_prop) fun p => ?_
    filter_upwards [hw p q] with x hx
    simp only [D2] at hx
    rw [show x + p + q = x + (p + q) by abel]
    linarith
  choose l hl using hex
  have hadd : ∀ p q : Vec3, l (p + q) = l p + l q := by
    intro p q
    refine const_unique (hl (p + q)) ?_
    filter_upwards [hl p, ae_shift (hl q) p] with x h1 h2
    rw [← h1, ← h2, add_assoc]
    ring
  have hmeas : Measurable l := by
    refine measurable_const_value (f := fun q x => w (x + q) - w x) ?_ hl
    simp only [Function.uncurry_def]
    fun_prop
  let lh : Vec3 →+ ℝ := AddMonoidHom.mk' l hadd
  have hcont : Continuous lh := Measure.AddMonoidHom.continuous_of_measurable lh hmeas
  let L : Vec3 →L[ℝ] ℝ := lh.toRealLinearMap hcont
  have hL : ∀ x, L x = l x := fun x => rfl
  obtain ⟨a, ha⟩ := const_of_shift_inv (f := fun x => w x - L x) (by fun_prop) fun p => by
    filter_upwards [hl p] with x hx
    rw [map_add, hL p, ← hx]
    ring
  refine ⟨a, (InnerProductSpace.toDual ℝ Vec3).symm L, ?_⟩
  filter_upwards [ha] with x hx
  rw [InnerProductSpace.toDual_symm_apply, ← hx]
  ring

private lemma collision_invariant_aux {u : Vec3 → ℝ} (hm : Measurable u) (hu : CollInv u) :
    ∃ (a c : ℝ) (b : Vec3), ∀ᵐ v : Vec3 ∂volume, u v = a + inner ℝ b v + c * ‖v‖ ^ 2 := by
  obtain ⟨κ, hκ⟩ := D2_const hm hu
  obtain ⟨a, b, hab⟩ := affine_of_D2_zero (w := fun v => u v - κ / 2 * ‖v‖ ^ 2) (by fun_prop) fun p q => by
    filter_upwards [hκ p q] with x hx
    simp only [D2] at hx ⊢
    have h1 : ‖x + (p + q)‖ ^ 2 - ‖x + p‖ ^ 2 - ‖x + q‖ ^ 2 + ‖x‖ ^ 2 = 2 * inner ℝ p q := by
      simp only [norm_add_sq_real, inner_add_right]
      ring
    linear_combination hx - κ / 2 * h1
  refine ⟨a, κ / 2, b, ?_⟩
  filter_upwards [hab] with x hx
  linarith

/-! ### Positive solutions with finite mass -/

private lemma halfspace_infinite (b : Vec3) : (volume : Measure Vec3) {v | 0 ≤ (inner ℝ b v : ℝ)} = ⊤ := by
  have hms : MeasurableSet {v : Vec3 | 0 ≤ (inner ℝ b v : ℝ)} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (volume : Measure Vec3) (Neg.neg ⁻¹' {v : Vec3 | 0 ≤ (inner ℝ b v : ℝ)})
      = volume {v : Vec3 | 0 ≤ (inner ℝ b v : ℝ)} :=
    (Measure.measurePreserving_neg (volume : Measure Vec3)).measure_preimage hms.nullMeasurableSet
  have hun : (univ : Set Vec3) ⊆ {v : Vec3 | 0 ≤ (inner ℝ b v : ℝ)} ∪ Neg.neg ⁻¹' {v : Vec3 | 0 ≤ (inner ℝ b v : ℝ)} := by
    intro v _
    rcases le_total 0 (inner ℝ b v : ℝ) with hv | hv
    · exact Or.inl hv
    · right
      simp only [mem_preimage, mem_ofPred_eq, inner_neg_right]
      linarith
  have htop : (volume : Measure Vec3) univ = ⊤ := measure_univ_of_isAddLeftInvariant _
  by_contra hfin
  have h1 := (measure_mono hun).trans (measure_union_le (μ := (volume : Measure Vec3)) _ _)
  rw [htop, hneg, top_le_iff, ENNReal.add_eq_top] at h1
  exact hfin (h1.elim id id)

private lemma coeff_neg {g : Vec3 → ℝ} (hg : Integrable g) {a c : ℝ} {b : Vec3}
    (h : ∀ᵐ v : Vec3, g v = Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2)) : c < 0 := by
  by_contra hc
  push Not at hc
  have hlt := hg.measure_norm_ge_lt_top (Real.exp_pos a)
  have hle : (volume : Measure Vec3) {v | 0 ≤ (inner ℝ b v : ℝ)} ≤ volume {v | Real.exp a ≤ ‖g v‖} := by
    apply measure_mono_ae
    filter_upwards [h] with v hv hv0
    change 0 ≤ (inner ℝ b v : ℝ) at hv0
    rw [hv, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have : 0 ≤ c * ‖v‖ ^ 2 := by positivity
    linarith
  rw [halfspace_infinite, top_le_iff] at hle
  exact hlt.ne hle

private lemma exp_eq_maxwellian (a c : ℝ) (b : Vec3) (hc : c < 0) :
    ∃ (m0 : ℝ) (u : Vec3) (temp : ℝ), 0 < m0 ∧ 0 < temp ∧
      ∀ v, Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2) = maxwellian m0 u temp v := by
  obtain ⟨temp, ht⟩ : ∃ temp : ℝ, temp = -1 / (2 * c) := ⟨_, rfl⟩
  have htpos : 0 < temp := by rw [ht]; exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hct : c = -1 / (2 * temp) := by rw [ht]; field_simp
  have hbase : 0 < 2 * Real.pi * temp := by positivity
  have hpow : 0 < (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  refine ⟨Real.exp (a + ‖temp • b‖ ^ 2 / (2 * temp)) / (2 * Real.pi * temp) ^ (-(3 : ℝ) / 2), temp • b, temp,
    by positivity, htpos, fun v => ?_⟩
  unfold maxwellian
  rw [div_mul_cancel₀ _ hpow.ne', ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, hct]
  field_simp
  ring

/-- **The solutions of Boltzmann's functional equation and the collision invariants** (Cercignani, Illner and Pulvirenti, Chapter 3). -/
theorem boltzmann_equation_solutions : CIPChapter3 := by
  refine ⟨?_, fun u hm hu => collision_invariant_aux hm hu⟩
  intro g hm hpos hint _ hg
  have hu : CollInv fun v => Real.log (g v) := by
    unfold CollInv
    filter_upwards [hg] with q hq
    rw [← Real.log_mul (hpos _).ne' (hpos _).ne', ← Real.log_mul (hpos _).ne' (hpos _).ne', hq]
  obtain ⟨a, c, b, h⟩ := collision_invariant_aux (u := fun v => Real.log (g v)) (Real.measurable_log.comp hm) hu
  have h' : ∀ᵐ v : Vec3, g v = Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2) := by
    filter_upwards [h] with v hv
    rw [← hv, Real.exp_log (hpos v)]
  obtain ⟨m0, u, temp, h1, h2, h3⟩ := exp_eq_maxwellian a c b (coeff_neg hint h')
  refine ⟨m0, u, temp, h1, h2, ?_⟩
  filter_upwards [h'] with v hv
  rw [hv, h3 v]

end GasFollowsEuler

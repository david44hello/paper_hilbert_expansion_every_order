-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

public import Mathlib.Analysis.InnerProductSpace.Calculus

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Tactic

@[expose] public section

/-!
# A flow that solves the free equation in the weak sense is constant along free paths
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

private lemma lff_one_le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

/-- A product with a continuous function that has compact support in the open set `S`. -/
private lemma lff_mul {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsOpen S)
    {m g : X → ℝ} (hm : ContinuousOn m S) (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ S) :
    Continuous (fun q => m q * g q) ∧ HasCompactSupport (fun q => m q * g q) := by
  refine ⟨?_, hc.mul_left (f := m)⟩
  exact (hm.mul hg.continuousOn).continuous_of_tsupport_subset hS
    ((tsupport_mul_subset_right (f := m) (g := g)).trans hs)

/-- Integration by parts in the plane. -/
private lemma lff_parts {S : Set (ℝ × ℝ)} (hS : IsOpen S) {m ζ : ℝ × ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m S) (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ S) (w : ℝ × ℝ) :
    ∫ q, m q * fderiv ℝ ζ q w = -∫ q, fderiv ℝ m q w * ζ q := by
  have h1 : ContinuousOn (fun q => fderiv ℝ m q w) S :=
    (hm.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have h2 : Continuous (fun q => fderiv ℝ ζ q w) :=
    (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have a1 := lff_mul hS h1 hζ.continuous hc hs
  have a2 := lff_mul hS hm.continuousOn h2 (hc.fderiv_apply ℝ w)
    ((tsupport_fderiv_apply_subset ℝ w).trans hs)
  have a3 := lff_mul hS hm.continuousOn hζ.continuous hc hs
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (a1.1.integrable_of_hasCompactSupport a1.2) (a2.1.integrable_of_hasCompactSupport a2.2)
    (a3.1.integrable_of_hasCompactSupport a3.2)
    (fun q hq => (hm.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds (hs hq)))
    (fun q _ => (hζ.differentiable one_ne_zero) q)

/-- The two partial derivatives and the derivative in the direction `(1, c)`. -/
private lemma lff_dir {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (t x c : ℝ) :
    deriv (fun r => ζ (r, x)) t + c * deriv (fun y => ζ (t, y)) x = fderiv ℝ ζ (t, x) (1, c) := by
  have hd := ((hζ.differentiable one_ne_zero) (t, x)).hasFDerivAt
  have h1 : HasDerivAt (fun r => ζ (r, x)) (fderiv ℝ ζ (t, x) (1, 0)) t :=
    hd.comp_hasDerivAt_of_eq t (f := fun r => (r, x))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl
  have h2 : HasDerivAt (fun y => ζ (t, y)) (fderiv ℝ ζ (t, x) (0, 1)) x :=
    hd.comp_hasDerivAt_of_eq x (f := fun y => (t, y))
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)) rfl
  have h3 : ((1, c) : ℝ × ℝ) = (1, 0) + c • (0, 1) := by ext <;> simp
  rw [h1.deriv, h2.deriv, h3, map_add, map_smul, smul_eq_mul]

section Weak

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [IsFiniteMeasureOnCompacts (volume : Measure V)]
  [(volume : Measure V).IsOpenPosMeasure] [SFinite (volume : Measure V)]

/-- The integrand is continuous on the whole space. -/
private lemma lff_cont {S : Set (ℝ × ℝ)} (hS : IsOpen S) {M : ℝ × ℝ → V → ℝ}
    (hM : ContinuousOn (fun p : (ℝ × ℝ) × V => M p.1 p.2) (S ×ˢ (univ : Set V))) {c : V → ℝ}
    (hc : Continuous c) {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hs : tsupport ζ ⊆ S) :
    Continuous (fun p : (ℝ × ℝ) × V => M p.1 p.2 * fderiv ℝ ζ p.1 (1, c p.2)) ∧
      ∀ q, q ∉ tsupport ζ → ∀ v, M q v * fderiv ℝ ζ q (1, c v) = 0 := by
  have h0 : ∀ q, q ∉ tsupport ζ → fderiv ℝ ζ q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport fun h => hq (tsupport_fderiv_subset ℝ h)
  have h0' : ∀ q, q ∉ tsupport ζ → ∀ v, M q v * fderiv ℝ ζ q (1, c v) = 0 := by
    intro q hq v
    rw [h0 q hq]
    simp
  refine ⟨?_, h0'⟩
  have hk : Continuous (fun p : (ℝ × ℝ) × V => fderiv ℝ ζ p.1 (1, c p.2)) :=
    ((hζ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
      (continuous_const.prodMk (hc.comp continuous_snd))
  refine (hM.mul hk.continuousOn).continuous_of_tsupport_subset (hS.prod isOpen_univ) ?_
  have h1 : tsupport (fun p : (ℝ × ℝ) × V => M p.1 p.2 * fderiv ℝ ζ p.1 (1, c p.2)) ⊆
      tsupport ζ ×ˢ (univ : Set V) := by
    refine closure_minimal ?_ ((isClosed_tsupport ζ).prod isClosed_univ)
    intro p hp
    refine ⟨?_, mem_univ _⟩
    by_contra hq
    exact hp (h0' p.1 hq p.2)
  exact h1.trans (prod_mono hs subset_rfl)

/-- The integral over `(t, (x, v))` as an integral over `v` and `(t, x)`. -/
private lemma lff_fubini {T : ℝ} (hT : 0 ≤ T) {J : (ℝ × ℝ) × V → ℝ} (hJ : Continuous J)
    (hJc : HasCompactSupport J) (h0 : ∀ q : ℝ × ℝ, q.1 ∉ Ioo 0 T → ∀ v, J (q, v) = 0) :
    (∫ t in (0 : ℝ)..T, ∫ z : ℝ × V, J ((t, z.1), z.2)) = ∫ v, ∫ q, J (q, v) := by
  have hi : Integrable J ((volume : Measure (ℝ × ℝ)).prod (volume : Measure V)) :=
    hJ.integrable_of_hasCompactSupport hJc
  have mp : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × V ≃ᵐ ℝ × ℝ × V)
      (((volume : Measure ℝ).prod volume).prod volume)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    measurePreserving_prodAssoc volume volume volume
  have hi' : Integrable (fun r : ℝ × ℝ × V => J ((r.1, r.2.1), r.2.2))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure V))) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 hi
  have e1 : (∫ t in (0 : ℝ)..T, ∫ z : ℝ × V, J ((t, z.1), z.2)) =
      ∫ t : ℝ, ∫ z : ℝ × V, J ((t, z.1), z.2) := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have : ∀ z : ℝ × V, J ((t, z.1), z.2) = 0 := fun z =>
      h0 (t, z.1) (fun h => ht ⟨h.1, h.2.le⟩) z.2
    simp [this]
  have e2 : (∫ t : ℝ, ∫ z : ℝ × V, J ((t, z.1), z.2)) =
      ∫ r, J ((r.1, r.2.1), r.2.2)
        ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure V))) :=
    (integral_prod _ hi').symm
  have e3 := mp.integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun r : ℝ × ℝ × V => J ((r.1, r.2.1), r.2.2))
  exact e1.trans (e2.trans (e3.symm.trans (integral_prod_symm J hi)))

/-- The weak equation at each single velocity. -/
private lemma lff_velocity {T : ℝ} (hT : 0 ≤ T) {M : ℝ × ℝ → V → ℝ}
    (hM : ContinuousOn (fun p : (ℝ × ℝ) × V => M p.1 p.2)
      ((Ioo 0 T ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set V))) {c : V → ℝ}
    (hc : Continuous c) {ζ : ℝ × ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hs : tsupport ζ ⊆ Ioo 0 T ×ˢ (univ : Set ℝ))
    (h : ∀ ψ : V → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ t in (0 : ℝ)..T, ∫ z : ℝ × V,
        M (t, z.1) z.2 * fderiv ℝ ζ (t, z.1) (1, c z.2) * ψ z.2) = 0) (v : V) :
    ∫ q, M q v * fderiv ℝ ζ q (1, c v) = 0 := by
  have hS : IsOpen (Ioo 0 T ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨hJ, hJ0⟩ := lff_cont hS hM hc hζ hs
  have hΦ : Continuous (fun v => ∫ q, M q v * fderiv ℝ ζ q (1, c v)) := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support (k := tsupport ζ) hζc.isCompact ?_ ?_
    · exact (hJ.comp continuous_swap).continuousOn
    · intro v q _ hq
      exact hJ0 q hq v
  have hae : ∀ᵐ v : V, (∫ q, M q v * fderiv ℝ ζ q (1, c v)) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hΦ.locallyIntegrable ?_
    intro ψ hψ hψc
    have h1 := h ψ (hψ.of_le lff_one_le) hψc
    have hc' : HasCompactSupport (fun p : (ℝ × ℝ) × V =>
        M p.1 p.2 * fderiv ℝ ζ p.1 (1, c p.2) * ψ p.2) := by
      refine HasCompactSupport.intro (hζc.isCompact.prod hψc.isCompact) ?_
      intro p hp
      by_cases hq : p.1 ∈ tsupport ζ
      · have : ψ p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨hq, h⟩
        rw [this, mul_zero]
      · rw [hJ0 p.1 hq p.2, zero_mul]
    have h2 := lff_fubini hT (J := fun p : (ℝ × ℝ) × V =>
        M p.1 p.2 * fderiv ℝ ζ p.1 (1, c p.2) * ψ p.2)
        (hJ.mul (hψ.continuous.comp continuous_snd)) hc' (by
      intro q hq v
      have : q ∉ tsupport ζ := fun h => hq (hs h).1
      change M q v * fderiv ℝ ζ q (1, c v) * ψ v = 0
      rw [hJ0 q this v, zero_mul])
    have h3 : (∫ v, ∫ q, M q v * fderiv ℝ ζ q (1, c v) * ψ v) = 0 := h2.symm.trans h1
    refine Eq.trans ?_ h3
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    change ψ v * (∫ q, M q v * fderiv ℝ ζ q (1, c v)) = ∫ q, M q v * fderiv ℝ ζ q (1, c v) * ψ v
    rw [integral_mul_const]
    exact mul_comm _ _
  have hz : (fun v => ∫ q, M q v * fderiv ℝ ζ q (1, c v)) = fun _ => (0 : ℝ) :=
    (Continuous.ae_eq_iff_eq (volume : Measure V) hΦ continuous_const).1 hae
  exact congrFun hz v

/-- The weak equation gives the equation at each point of the open strip. -/
private lemma lff_strong {T : ℝ} (hT : 0 ≤ T) {M : ℝ × ℝ → V → ℝ}
    (hM : ContinuousOn (fun p : (ℝ × ℝ) × V => M p.1 p.2)
      ((Ioo 0 T ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set V)))
    (hd : ∀ v, ContDiffOn ℝ 1 (fun q => M q v) (Ioo 0 T ×ˢ (univ : Set ℝ))) {c : V → ℝ}
    (hc : Continuous c)
    (h : ∀ (ζ : ℝ × ℝ → ℝ) (ψ : V → ℝ), ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo 0 T ×ˢ (univ : Set ℝ) → ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ t in (0 : ℝ)..T, ∫ z : ℝ × V,
        M (t, z.1) z.2 * fderiv ℝ ζ (t, z.1) (1, c z.2) * ψ z.2) = 0) (v : V) :
    ∀ q ∈ Ioo 0 T ×ˢ (univ : Set ℝ), fderiv ℝ (fun q => M q v) q (1, c v) = 0 := by
  have hS : IsOpen (Ioo 0 T ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hD : ContinuousOn (fun q => fderiv ℝ (fun q => M q v) q (1, c v))
      (Ioo 0 T ×ˢ (univ : Set ℝ)) :=
    ((hd v).continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hae : ∀ᵐ q : ℝ × ℝ, q ∈ Ioo 0 T ×ˢ (univ : Set ℝ) →
      fderiv ℝ (fun q => M q v) q (1, c v) = 0 := by
    refine hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hD.locallyIntegrableOn hS.measurableSet) ?_
    intro ζ hζ hζc hs
    have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le lff_one_le
    have h1 := lff_velocity hT hM hc hζ1 hζc hs (fun ψ => h ζ ψ hζ1 hζc hs) v
    have h2 := lff_parts hS (hd v) hζ1 hζc hs (1, c v)
    have h3 : -(∫ q, fderiv ℝ (fun q => M q v) q (1, c v) * ζ q) = 0 := h2.symm.trans h1
    refine Eq.trans ?_ (neg_eq_zero.1 h3)
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change ζ q * fderiv ℝ (fun q => M q v) q (1, c v) = fderiv ℝ (fun q => M q v) q (1, c v) * ζ q
    exact mul_comm _ _
  have hr : (fun q => fderiv ℝ (fun q => M q v) q (1, c v))
      =ᵐ[volume.restrict (Ioo 0 T ×ˢ (univ : Set ℝ))] fun _ => (0 : ℝ) :=
    (ae_restrict_iff' hS.measurableSet).2 hae
  exact Measure.eqOn_open_of_ae_eq hr hS hD continuousOn_const

end Weak

/-- A function with `(∂_t + c ∂_x) m = 0` in the open strip is constant along the free path. -/
private lemma lff_path {T c : ℝ} {m : ℝ × ℝ → ℝ}
    (hm : ContinuousOn m (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hd : ContDiffOn ℝ 1 m (Ioo 0 T ×ˢ (univ : Set ℝ)))
    (h : ∀ q ∈ Ioo 0 T ×ˢ (univ : Set ℝ), fderiv ℝ m q (1, c) = 0) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : ℝ) : m (t, x) = m (0, x - t * c) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    simp
  have hS : IsOpen (Ioo 0 T ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hγ : Continuous (fun s : ℝ => (s, x - (t - s) * c)) := by fun_prop
  have hder : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => m (s, x - (t - s) * c)) 0 s := by
    intro s hs
    have hq : (s, x - (t - s) * c) ∈ Ioo 0 T ×ˢ (univ : Set ℝ) :=
      ⟨⟨hs.1, hs.2.trans_le ht.2⟩, mem_univ _⟩
    have h1 := ((hd.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds hq)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x - (t - s) * c) c s := by
      have h3 := (((hasDerivAt_id' s).const_sub t).mul_const c).const_sub x
      exact h3.congr_deriv (by ring)
    have h4 : HasDerivAt (fun s => m (s, x - (t - s) * c))
        (fderiv ℝ m (s, x - (t - s) * c) (1, c)) s :=
      h1.comp_hasDerivAt_of_eq s (f := fun s => (s, x - (t - s) * c))
        ((hasDerivAt_id' s).prodMk h2) rfl
    exact h4.congr_deriv (h _ hq)
  have hcon : ContinuousOn (fun s => m (s, x - (t - s) * c)) (Icc 0 t) :=
    hm.comp hγ.continuousOn fun s hs => ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope _ (fun _ => (0 : ℝ)) h0 hcon hder
  have h5 := (div_eq_zero_iff.1 hs.symm).resolve_right (by linarith)
  simpa [sub_eq_zero] using h5

/-- The Maxwellian with the parameters `p = (ρ, u, θ)`, as a function of the parameters and of `v`. -/
private noncomputable def lffGas (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V)
    (p : (ℝ × ℝ × ℝ) × V) : ℝ :=
  p.1.1 * (2 * Real.pi * p.1.2.2) ^ (-(3 / 2) : ℝ) *
    Real.exp (-‖p.2 - p.1.2.1 • e‖ ^ 2 / (2 * p.1.2.2))

private lemma lffGas_smooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V) :
    ContDiffOn ℝ 1 (lffGas V e) ({p : ℝ × ℝ × ℝ | 0 < p.2.2} ×ˢ (univ : Set V)) := by
  intro p hp
  have hθ : 0 < p.1.2.2 := hp.1
  have hn1 : 2 * Real.pi * p.1.2.2 ≠ 0 := by positivity
  have hn2 : 2 * p.1.2.2 ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V => p.1.2.2) p := by fun_prop
  have h2 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V => p.1.2.1) p := by fun_prop
  have h3 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V => p.1.1) p := by fun_prop
  have h4 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V => p.2) p := by fun_prop
  have h5 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V =>
      (2 * Real.pi * p.1.2.2) ^ (-(3 / 2) : ℝ)) p :=
    (contDiffAt_const.mul h1).rpow_const_of_ne hn1
  have h6 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V => ‖p.2 - p.1.2.1 • e‖ ^ 2) p :=
    (h4.sub (h2.smul contDiffAt_const)).norm_sq ℝ
  have h7 : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ × ℝ) × V =>
      Real.exp (-‖p.2 - p.1.2.1 • e‖ ^ 2 / (2 * p.1.2.2))) p :=
    (h6.neg.div (contDiffAt_const.mul h1) hn2).exp
  have h8 : ContDiffAt ℝ 1 (lffGas V e) p := (h3.mul h5).mul h7
  exact h8.contDiffWithinAt

/-- The density of the local Maxwellian, written out. -/
private lemma lff_gas_eq (S : State) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = lffGas Vec3 e1 ((S.ρ, S.u, S.θ), v) := by
  show S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) =
    S.ρ * (2 * Real.pi * S.θ) ^ (-(3 / 2) : ℝ) * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ))
  rw [neg_div]

/-- The temperature of a smooth flow is positive. -/
private lemma lff_flow_pos {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 < (U t x).θ := fun t ht x => (hU.pos t ht x).2

/-- The parameters of a smooth flow are continuous on the closed strip. -/
private lemma lff_flow_cont {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).ρ) (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
      ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).u) (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
      ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).θ) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
  ⟨hU.smooth_ρ.continuousOn, hU.smooth_u.continuousOn, hU.smooth_θ.continuousOn⟩

/-- The parameters of a smooth flow are continuously differentiable in the open strip. -/
private lemma lff_flow_smooth {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (U q.1 q.2).ρ) (Ioo 0 T ×ˢ (univ : Set ℝ)) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (U q.1 q.2).u) (Ioo 0 T ×ˢ (univ : Set ℝ)) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (U q.1 q.2).θ) (Ioo 0 T ×ˢ (univ : Set ℝ)) := by
  have hs : Ioo 0 T ×ˢ (univ : Set ℝ) ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := prod_mono Ioo_subset_Icc_self Subset.rfl
  exact ⟨(hU.smooth_ρ.of_le one_le_two).mono hs, (hU.smooth_u.of_le one_le_two).mono hs, (hU.smooth_θ.of_le one_le_two).mono hs⟩

/-- The Maxwellian of the flow is continuous on the closed strip, for all velocities together. -/
private lemma lff_gas_cont {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ContinuousOn (fun p : (ℝ × ℝ) × Vec3 => (U p.1.1 p.1.2).gas p.2)
      ((Icc 0 T ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set Vec3)) := by
  obtain ⟨h1, h2, h3⟩ := lff_flow_cont hU
  have hf : MapsTo (Prod.fst : (ℝ × ℝ) × Vec3 → ℝ × ℝ)
      ((Icc 0 T ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set Vec3))
      (Icc 0 T ×ˢ (univ : Set ℝ)) := fun p hp => hp.1
  have h4 : ContinuousOn (fun p : (ℝ × ℝ) × Vec3 =>
      (((U p.1.1 p.1.2).ρ, (U p.1.1 p.1.2).u, (U p.1.1 p.1.2).θ), p.2))
      ((Icc 0 T ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set Vec3)) :=
    ((h1.comp continuousOn_fst hf).prodMk
      ((h2.comp continuousOn_fst hf).prodMk (h3.comp continuousOn_fst hf))).prodMk continuousOn_snd
  refine ((lffGas_smooth (V := Vec3) e1).continuousOn.comp h4 ?_).congr ?_
  · intro p hp
    exact ⟨lff_flow_pos hU _ hp.1.1 _, mem_univ _⟩
  · intro p hp
    exact lff_gas_eq _ (lff_flow_pos hU _ hp.1.1 _) _

/-- The Maxwellian of the flow at one velocity is continuously differentiable in the open strip. -/
private lemma lff_gas_smooth {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (v : Vec3) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (U q.1 q.2).gas v) (Ioo 0 T ×ˢ (univ : Set ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := lff_flow_smooth hU
  have h4 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ =>
      (((U q.1 q.2).ρ, (U q.1 q.2).u, (U q.1 q.2).θ), v)) (Ioo 0 T ×ˢ (univ : Set ℝ)) :=
    (h1.prodMk (h2.prodMk h3)).prodMk contDiffOn_const
  refine ((lffGas_smooth (V := Vec3) e1).comp h4 ?_).congr ?_
  · intro q hq
    exact ⟨lff_flow_pos hU _ (Ioo_subset_Icc_self hq.1) _, mem_univ _⟩
  · intro q hq
    exact lff_gas_eq _ (lff_flow_pos hU _ (Ioo_subset_Icc_self hq.1) _) _

/-- If the local Maxwellian of the flow solves the free equation in the weak sense, then it is constant along the free paths. -/
theorem lower_free_paths {T L₀ : ℝ} {U : ℝ → ℝ → State}
    (hU : IsSmoothFlow T L₀ U)
    (h : ∀ (ζ : ℝ × ℝ → ℝ) (ψ : Vec3 → ℝ), IsTimeTest T ζ →
      ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ t in (0 : ℝ)..T, ∫ z : Phase, flowGas U t z * freeTest ζ ψ t z) = 0) :
    ∀ t ∈ Icc 0 T, ∀ (x : ℝ) (v : Vec3),
      (U t x).gas v = (U 0 (x - t * v 0)).gas v := by
  intro t ht x v
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hcont := lff_gas_cont hU
  have hw := lff_strong (V := Vec3) hT (M := fun q w => (U q.1 q.2).gas w)
    (c := fun w : Vec3 => w 0)
    (hcont.mono (prod_mono (prod_mono Ioo_subset_Icc_self subset_rfl) subset_rfl))
    (fun w => lff_gas_smooth hU w) (by
      first
        | exact (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous
        | fun_prop) (by
      intro ζ ψ hζ hζc hs hψ hψc
      refine Eq.trans ?_ (h ζ ψ ⟨hζ, hζc, hs⟩ hψ hψc)
      refine intervalIntegral.integral_congr fun s _ => ?_
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change (U s z.1).gas z.2 * fderiv ℝ ζ (s, z.1) (1, z.2 0) * ψ z.2 = (U s z.1).gas z.2 *
        ((deriv (fun r => ζ (r, z.1)) s + z.2 0 * deriv (fun x => ζ (s, x)) z.1) * ψ z.2)
      rw [lff_dir hζ s z.1 (z.2 0)]
      ring) v
  have hc : ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).gas v) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
    hcont.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ⟨hq, mem_univ _⟩
  exact lff_path hc (lff_gas_smooth hU v) hw ht x

end HilbertExpansion

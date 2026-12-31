-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import HilbertExpansion.Steps.LowerDefs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Tactic

@[expose] public section

/-!
# Slices of the solution, and what is measurable
-/

namespace HilbertExpansion

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler

open scoped ENNReal Topology

/-! ### The definitions as integrals -/

private lemma ls_velEnt (g h : Vec3 → ℝ) :
    velEnt g h = ∫ v : Vec3, relDensity (g v) (h v) := by
  first
    | rfl
    | (unfold velEnt; rfl)
    | simp only [velEnt]

private lemma ls_dens (g : Vec3 → ℝ) : dens g = ∫ v : Vec3, g v := by
  first
    | rfl
    | (unfold dens; rfl)
    | simp [dens]

private lemma ls_relEnt (g k : Phase → ℝ) :
    relEnt g k = ∫⁻ z : Phase, ENNReal.ofReal (relDensity (g z) (k z)) := by
  first
    | rfl
    | (unfold relEnt; rfl)
    | simp only [relEnt]

private lemma ls_rel {α : Type*} [MeasurableSpace α] {a b : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun q => relDensity (a q) (b q)) := by
  first
    | (unfold relDensity; fun_prop)
    | (simp only [relDensity]; fun_prop)
    | (unfold relDensity; measurability)
    | (unfold relDensity
       refine Measurable.ite (by measurability) ?_ ?_ <;> fun_prop)

/-! ### What the definition of a solution contains -/

private lemma ls_sol_meas {p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) : Measurable (Function.uncurry f) := by
  first
    | exact hf.measurable
    | exact hf.meas
    | exact hf.1
    | exact hf.2.1
    | (cases hf; assumption)
    | (cases hf; casesm* _ ∧ _, Exists _; assumption)

private lemma ls_sol_nonneg {p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    0 ≤ f t z := by
  first
    | exact hf.nonneg t ht z
    | exact hf.nonneg ht z
    | exact hf.nonneg t z
    | exact hf.2.1 t ht z
    | (cases hf; solve_by_elim)
    | (cases hf; casesm* _ ∧ _, Exists _; solve_by_elim)

/-! ### Joint measurability -/

private lemma ls_slice {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    {F : ℝ × X → β} (hF : Measurable F) (t : ℝ) : Measurable (fun x => F (t, x)) :=
  hF.comp (measurable_const.prodMk measurable_id)

private lemma ls_assoc :
    Measurable (fun r : (ℝ × ℝ) × Vec3 => ((r.1.1, (r.1.2, r.2)) : ℝ × Phase)) := by
  first
    | fun_prop
    | exact (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private lemma ls_f_assoc {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun r : (ℝ × ℝ) × Vec3 => f r.1.1 (r.1.2, r.2)) :=
  hf.comp ls_assoc

/-! ### The radius of the bulk

`f` can have both signs at the times outside of `[0, T]`, so the measurability of `bulkRadius` for nonnegative functions is not enough. For an integrable function the
integral over a ball is continuous in the center and in the radius, and a countable dense set of balls is enough. Where the function
is not integrable its density is zero, and the weight is zero. -/

/-- A family of sets that contains all or nothing of each open ball, and all or nothing of the outside. -/
private def LsFam (A : Vec3 → ℝ → Set Vec3) : Prop :=
  (∀ U r, MeasurableSet (A U r)) ∧ ∃ a b : Prop,
    (∀ (U : Vec3) (r : ℝ) (v : Vec3), ‖v - U‖ < r → (v ∈ A U r ↔ a)) ∧
    (∀ (U : Vec3) (r : ℝ) (v : Vec3), r < ‖v - U‖ → (v ∈ A U r ↔ b))

private lemma ls_fam_closed : LsFam (fun U r => Metric.closedBall U r) :=
  ⟨fun _ _ => Metric.isClosed_closedBall.measurableSet, True, False,
    fun _ _ _ h => iff_of_true (mem_closedBall_iff_norm.mpr h.le) trivial,
    fun _ _ _ h => iff_of_false (fun k => absurd (mem_closedBall_iff_norm.mp k) (not_le.mpr h)) id⟩

private lemma ls_fam_ball : LsFam (fun U r => Metric.ball U r) :=
  ⟨fun _ _ => Metric.isOpen_ball.measurableSet, True, False,
    fun _ _ _ h => iff_of_true (mem_ball_iff_norm.mpr h) trivial,
    fun _ _ _ h => iff_of_false (fun k => absurd (mem_ball_iff_norm.mp k) (not_lt.mpr h.le)) id⟩

private lemma ls_norm_sub_meas (U : Vec3) : Measurable (fun v : Vec3 => ‖v - U‖) :=
  (continuous_id.sub continuous_const).norm.measurable

private lemma ls_fam_le : LsFam (fun U r => {v : Vec3 | ‖v - U‖ ≤ r}) :=
  ⟨fun U _ => measurableSet_le (ls_norm_sub_meas U) measurable_const, True, False,
    fun _ _ _ h => iff_of_true h.le trivial,
    fun _ _ _ h => iff_of_false (fun k => absurd k (not_le.mpr h)) id⟩

private lemma ls_fam_lt : LsFam (fun U r => {v : Vec3 | ‖v - U‖ < r}) :=
  ⟨fun U _ => measurableSet_lt (ls_norm_sub_meas U) measurable_const, True, False,
    fun _ _ _ h => iff_of_true h trivial,
    fun _ _ _ h => iff_of_false (fun k => absurd k (not_lt.mpr h.le)) id⟩

private lemma ls_fam_gt : LsFam (fun U r => {v : Vec3 | r < ‖v - U‖}) :=
  ⟨fun U _ => measurableSet_lt measurable_const (ls_norm_sub_meas U), False, True,
    fun _ _ _ h => iff_of_false (fun k => absurd k (not_lt.mpr h.le)) id,
    fun _ _ _ h => iff_of_true h trivial⟩

private lemma ls_fam_ge : LsFam (fun U r => {v : Vec3 | r ≤ ‖v - U‖}) :=
  ⟨fun U _ => measurableSet_le measurable_const (ls_norm_sub_meas U), False, True,
    fun _ _ _ h => iff_of_false (fun k => absurd k (not_le.mpr h)) id,
    fun _ _ _ h => iff_of_true h.le trivial⟩

private lemma ls_fam_compl {A : Vec3 → ℝ → Set Vec3} (hA : LsFam A) : LsFam (fun U r => (A U r)ᶜ) := by
  obtain ⟨hm, a, b, hin, hout⟩ := hA
  exact ⟨fun U r => (hm U r).compl, ¬a, ¬b, fun U r v h => not_congr (hin U r v h),
    fun U r v h => not_congr (hout U r v h)⟩

private lemma ls_ind {s t : Set Vec3} (g : Vec3 → ℝ) {v : Vec3} (h : v ∈ s ↔ v ∈ t) :
    s.indicator g v = t.indicator g v := by
  by_cases hs : v ∈ s
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (h.mp hs)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun k => hs (h.mpr k))]

private lemma ls_sphere_null (U : Vec3) (r : ℝ) : ∀ᵐ v : Vec3, ‖v - U‖ ≠ r := by
  haveI hnt : Nontrivial Vec3 := by
    first
      | infer_instance
      | exact inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 3)))
  have h0 : (volume : Measure Vec3) (Metric.sphere U r) = 0 :=
    Measure.addHaar_sphere (volume : Measure Vec3) U r
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with v hv h
  exact hv (mem_sphere_iff_norm.mpr h)

/-- The integral over a ball is continuous in the center and in the radius. -/
private lemma ls_ball_cont {A : Vec3 → ℝ → Set Vec3} (hA : LsFam A) {g : Vec3 → ℝ} (hg : Integrable g) :
    Continuous (fun p : Vec3 × ℝ => ∫ v in A p.1 p.2, g v) := by
  obtain ⟨hm, a, b, hin, hout⟩ := hA
  have e : (fun p : Vec3 × ℝ => ∫ v in A p.1 p.2, g v) =
      fun p : Vec3 × ℝ => ∫ v, (A p.1 p.2).indicator g v :=
    funext fun p => (integral_indicator (hm p.1 p.2)).symm
  rw [e, continuous_iff_continuousAt]
  intro p
  show Tendsto (fun q : Vec3 × ℝ => ∫ v, (A q.1 q.2).indicator g v) (𝓝 p)
    (𝓝 (∫ v, (A p.1 p.2).indicator g v))
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖g v‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun q => hg.aestronglyMeasurable.indicator (hm q.1 q.2)
  · exact Eventually.of_forall fun q => Eventually.of_forall fun v => norm_indicator_le_norm_self g v
  · filter_upwards [ls_sphere_null p.1 p.2] with v hv
    have hc : Continuous fun q : Vec3 × ℝ => ‖v - q.1‖ - q.2 :=
      (continuous_const.sub continuous_fst).norm.sub continuous_snd
    refine Filter.Tendsto.congr' (f₁ := fun _ => (A p.1 p.2).indicator g v) ?_ tendsto_const_nhds
    rcases lt_trichotomy ‖v - p.1‖ p.2 with h | h | h
    · have hp : ‖v - p.1‖ - p.2 < 0 := sub_neg.mpr h
      have hev : ∀ᶠ q : Vec3 × ℝ in 𝓝 p, ‖v - q.1‖ - q.2 < 0 :=
        (isOpen_lt hc continuous_const).mem_nhds hp
      filter_upwards [hev] with q hq
      exact ls_ind g ((hin p.1 p.2 v h).trans (hin q.1 q.2 v (sub_neg.mp hq)).symm)
    · exact absurd h hv
    · have hp : 0 < ‖v - p.1‖ - p.2 := sub_pos.mpr h
      have hev : ∀ᶠ q : Vec3 × ℝ in 𝓝 p, 0 < ‖v - q.1‖ - q.2 :=
        (isOpen_lt continuous_const hc).mem_nhds hp
      filter_upwards [hev] with q hq
      exact ls_ind g ((hout p.1 p.2 v h).trans (hout q.1 q.2 v (sub_pos.mp hq)).symm)

/-- What is needed of the definition of `IsFull`: for integrable functions it is an inequality `0 ≤ H`, where `H` is continuous
in the center and in the radius and measurable in a parameter. -/
private def LsFull : Prop :=
  ∃ H : (Vec3 → ℝ) → Vec3 × ℝ → ℝ,
    (∀ g : Vec3 → ℝ, Integrable g → ∀ (U : Vec3) (r : ℝ), IsFull g U r ↔ 0 ≤ H g (U, r)) ∧
    (∀ g : Vec3 → ℝ, Integrable g → Continuous (H g)) ∧
    (∀ F : ℝ × ℝ → Vec3 → ℝ, Measurable (Function.uncurry F) → ∀ p, Measurable (fun q => H (F q) p))

private lemma ls_dens_param {F : ℝ × ℝ → Vec3 → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun q => dens (F q)) := by
  have h : Measurable (fun q : ℝ × ℝ => ∫ v : Vec3, F q v) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have e : (fun q => dens (F q)) = fun q : ℝ × ℝ => ∫ v : Vec3, F q v := funext fun q => ls_dens (F q)
  rw [e]
  exact h

private lemma ls_shape {A : Vec3 → ℝ → Set Vec3} (hA : LsFam A) (c d : ℝ)
    (h : ∀ (g : Vec3 → ℝ) (U : Vec3) (r : ℝ),
      IsFull g U r ↔ c * dens g ≤ d * ∫ v in A U r, g v) : LsFull := by
  refine ⟨fun g p => d * (∫ v in A p.1 p.2, g v) - c * dens g, ?_, ?_, ?_⟩
  · intro g _ U r
    exact (h g U r).trans sub_nonneg.symm
  · intro g hg
    exact (continuous_const.mul (ls_ball_cont hA hg)).sub continuous_const
  · intro F hF p
    have h1 : Measurable (fun q : ℝ × ℝ => ∫ v in A p.1 p.2, F q v) :=
      hF.stronglyMeasurable.integral_prod_right'.measurable
    exact (h1.const_mul d).sub ((ls_dens_param hF).const_mul c)

private lemma ls_shape_in {A : Vec3 → ℝ → Set Vec3} (hA : LsFam A) (c : ℝ)
    (h : ∀ (g : Vec3 → ℝ) (U : Vec3) (r : ℝ), IsFull g U r ↔ c * dens g ≤ ∫ v in A U r, g v) : LsFull :=
  ls_shape hA c 1 fun g U r => (h g U r).trans
    ⟨fun k => by linarith only [k], fun k => by linarith only [k]⟩

private lemma ls_shape_out {A : Vec3 → ℝ → Set Vec3} (hA : LsFam A) (c : ℝ)
    (h : ∀ (g : Vec3 → ℝ) (U : Vec3) (r : ℝ), IsFull g U r ↔ (∫ v in A U r, g v) ≤ c * dens g) : LsFull :=
  ls_shape hA (-c) (-1) fun g U r => (h g U r).trans
    ⟨fun k => by linarith only [k], fun k => by linarith only [k]⟩

/-- The only place where the definition of `IsFull` in TwoBulk.lean is used. -/
private lemma ls_full : LsFull := by
  first
    | exact ls_shape_in ls_fam_closed _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_in ls_fam_ball _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_in ls_fam_le _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_in ls_fam_lt _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_out (ls_fam_compl ls_fam_closed) _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_out (ls_fam_compl ls_fam_ball) _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_out ls_fam_gt _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_out ls_fam_ge _ (fun _ _ _ => Iff.rfl)
    | exact ls_shape_in ls_fam_closed (3 / 4) (fun g U r => by
        simp only [IsFull, dens]; constructor <;> intro h <;> linarith only [h])
    | exact ls_shape_in ls_fam_closed (7 / 8) (fun g U r => by
        simp only [IsFull, dens]; constructor <;> intro h <;> linarith only [h])
    | exact ls_shape_out (ls_fam_compl ls_fam_closed) (1 / 4) (fun g U r => by
        simp only [IsFull, dens]; constructor <;> intro h <;> linarith only [h])
    | exact ls_shape_out (ls_fam_compl ls_fam_closed) (1 / 8) (fun g U r => by
        simp only [IsFull, dens]; constructor <;> intro h <;> linarith only [h])

/-- The parameters for which a closed condition holds at some point of a compact set. -/
private lemma ls_exists_meas {h : ℝ × ℝ → Vec3 × ℝ → ℝ} (hc : ∀ q, Continuous (h q))
    (hm : ∀ p, Measurable (fun q => h q p)) {K : Set (Vec3 × ℝ)} (hK : IsCompact K) :
    MeasurableSet {q : ℝ × ℝ | ∃ p ∈ K, 0 ≤ h q p} := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (↥K)
  have key : ∀ q : ℝ × ℝ, (∃ p ∈ K, 0 ≤ h q p) ↔
      ∀ n : ℕ, ∃ x ∈ D, -(1 / ((n : ℝ) + 1)) < h q (x : Vec3 × ℝ) := by
    intro q
    constructor
    · rintro ⟨p, hp, h0⟩ n
      have ho : IsOpen {x : ↥K | -(1 / ((n : ℝ) + 1)) < h q (x : Vec3 × ℝ)} :=
        isOpen_lt continuous_const ((hc q).comp continuous_subtype_val)
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hp' : -(1 / ((n : ℝ) + 1)) < h q p := by linarith only [hn, h0]
      have hne : {x : ↥K | -(1 / ((n : ℝ) + 1)) < h q (x : Vec3 × ℝ)}.Nonempty := ⟨⟨p, hp⟩, hp'⟩
      obtain ⟨x, hx, hx'⟩ := hDd.exists_mem_open ho hne
      exact ⟨x, hx, hx'⟩
    · intro H
      obtain ⟨x₀, _, _⟩ := H 0
      obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨(x₀ : Vec3 × ℝ), x₀.2⟩ (hc q).continuousOn
      refine ⟨p, hp, ?_⟩
      by_contra hneg
      have hneg' : 0 < -(h q p) := by linarith only [not_le.mp hneg]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hneg'
      obtain ⟨x, _, hx⟩ := H n
      have h1 : h q (x : Vec3 × ℝ) ≤ h q p := isMaxOn_iff.mp hmax _ x.2
      linarith only [hn, hx, h1]
  have e : {q : ℝ × ℝ | ∃ p ∈ K, 0 ≤ h q p} =
      ⋂ n : ℕ, ⋃ x ∈ D, {q : ℝ × ℝ | -(1 / ((n : ℝ) + 1)) < h q (x : Vec3 × ℝ)} := by
    refine Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · refine Set.mem_iInter.mpr fun n => ?_
      obtain ⟨x, hx, hx'⟩ := (key q).mp hq n
      exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hx'⟩⟩
    · refine (key q).mpr fun n => ?_
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hq n)
      obtain ⟨hx1, hx2⟩ := Set.mem_iUnion.mp hx
      exact ⟨x, hx1, hx2⟩
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hD fun x _ =>
    measurableSet_lt measurable_const (hm (x : Vec3 × ℝ))

/-- There is a full ball with a radius less than `a`. -/
private lemma ls_small_ball {F : ℝ × ℝ → Vec3 → ℝ} (hF : Measurable (Function.uncurry F))
    (hi : ∀ q, Integrable (F q)) (a : ℝ) :
    MeasurableSet {q : ℝ × ℝ | ∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < a} := by
  obtain ⟨H, h1, h2, h3⟩ := ls_full
  have e : {q : ℝ × ℝ | ∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < a} =
      ⋃ n : ℕ, {q : ℝ × ℝ | ∃ p ∈ Metric.closedBall (0 : Vec3) (n : ℝ) ×ˢ Icc (0 : ℝ) (a - 1 / ((n : ℝ) + 1)),
        0 ≤ H (F q) p} := by
    refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨r, ⟨hr, U, hU⟩, hra⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hra)
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge ‖U‖
      obtain ⟨n, a₁, a₂⟩ : ∃ n : ℕ, n₁ ≤ n ∧ n₂ ≤ n := ⟨max n₁ n₂, le_max_left _ _, le_max_right _ _⟩
      have b₁ : (n₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr a₁
      have b₂ : (n₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr a₂
      have b₃ : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [b₁])
      have c₁ : U ∈ Metric.closedBall (0 : Vec3) (n : ℝ) := mem_closedBall_zero_iff.mpr (hn₂.trans b₂)
      have c₂ : r ∈ Icc (0 : ℝ) (a - 1 / ((n : ℝ) + 1)) :=
        Set.mem_Icc.mpr ⟨hr, by linarith only [b₃, hn₁]⟩
      have c₃ : ∃ p ∈ Metric.closedBall (0 : Vec3) (n : ℝ) ×ˢ Icc (0 : ℝ) (a - 1 / ((n : ℝ) + 1)),
          0 ≤ H (F q) p := ⟨(U, r), Set.mk_mem_prod c₁ c₂, (h1 _ (hi q) U r).mp hU⟩
      exact Set.mem_iUnion.mpr ⟨n, c₃⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hq
      obtain ⟨⟨U, r⟩, hp, h0⟩ := hn
      have hr : r ∈ Icc (0 : ℝ) (a - 1 / ((n : ℝ) + 1)) := (Set.mem_prod.mp hp).2
      have hr' := Set.mem_Icc.mp hr
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have c : ∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < a :=
        ⟨r, ⟨hr'.1, U, (h1 _ (hi q) U r).mpr h0⟩, by linarith only [hr'.2, hpos]⟩
      exact c
  rw [e]
  exact MeasurableSet.iUnion fun n => ls_exists_meas (h := fun q => H (F q)) (fun q => h2 _ (hi q))
    (fun p => h3 F hF p) ((isCompact_closedBall (0 : Vec3) (n : ℝ)).prod isCompact_Icc)

private lemma ls_radius_def (g : Vec3 → ℝ) :
    bulkRadius g = sInf {r : ℝ | 0 ≤ r ∧ ∃ U : Vec3, IsFull g U r} := by
  first
    | rfl
    | (unfold bulkRadius; rfl)

/-- The radius of the bulk of integrable functions is a measurable function of the parameters. -/
private lemma ls_radius_int {F : ℝ × ℝ → Vec3 → ℝ} (hF : Measurable (Function.uncurry F))
    (hi : ∀ q, Integrable (F q)) : Measurable (fun q => bulkRadius (F q)) := by
  refine measurable_of_Iio fun a => ?_
  have key : ∀ q : ℝ × ℝ, bulkRadius (F q) < a ↔
      (∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < a) ∨
      (0 < a ∧ ¬ ∃ n : ℕ, ∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < (n : ℝ)) := by
    intro q
    have hb : BddBelow {r : ℝ | 0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r} := ⟨0, fun r hr => hr.1⟩
    rw [ls_radius_def (F q)]
    by_cases hne : {r : ℝ | 0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r}.Nonempty
    · rw [csInf_lt_iff hb hne]
      constructor
      · rintro ⟨r, hr, hra⟩
        exact Or.inl ⟨r, hr, hra⟩
      · rintro (⟨r, hr, hra⟩ | ⟨_, hn⟩)
        · exact ⟨r, hr, hra⟩
        · obtain ⟨r, hr⟩ := hne
          obtain ⟨n, hrn⟩ := exists_nat_gt r
          exact (hn ⟨n, r, hr, hrn⟩).elim
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      constructor
      · intro ha
        refine Or.inr ⟨ha, ?_⟩
        rintro ⟨n, r, hr, _⟩
        exact hne ⟨r, hr⟩
      · rintro (⟨r, hr, _⟩ | ⟨ha, _⟩)
        · exact (hne ⟨r, hr⟩).elim
        · exact ha
  have e : (fun q => bulkRadius (F q)) ⁻¹' Iio a =
      {q : ℝ × ℝ | ∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < a} ∪
      ({_q : ℝ × ℝ | 0 < a} ∩
        (⋃ n : ℕ, {q : ℝ × ℝ | ∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < (n : ℝ)})ᶜ) := by
    refine Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · rcases (key q).mp hq with h | ⟨ha, hn⟩
      · exact Or.inl h
      · refine Or.inr ⟨ha, fun hk => hn ?_⟩
        obtain ⟨n, hk'⟩ := Set.mem_iUnion.mp hk
        exact ⟨n, hk'⟩
    · refine (key q).mpr ?_
      rcases hq with h | ⟨ha, hn⟩
      · exact Or.inl h
      · refine Or.inr ⟨ha, ?_⟩
        rintro ⟨n, hk⟩
        exact hn (Set.mem_iUnion.mpr ⟨n, hk⟩)
  rw [e]
  have hU : MeasurableSet
      (⋃ n : ℕ, {q : ℝ × ℝ | ∃ r : ℝ, (0 ≤ r ∧ ∃ U : Vec3, IsFull (F q) U r) ∧ r < (n : ℝ)}) :=
    MeasurableSet.iUnion fun n => ls_small_ball hF hi (n : ℝ)
  exact (ls_small_ball hF hi a).union ((MeasurableSet.const (0 < a)).inter hU.compl)

/-- `ρ² r_b` is a measurable function of the parameters, also for functions with both signs. -/
private lemma ls_weight_real {F : ℝ × ℝ → Vec3 → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun q => dens (F q) ^ 2 * bulkRadius (F q)) := by
  have hs : ∀ q, Measurable (F q) := fun q => hF.comp (measurable_const.prodMk measurable_id)
  have hN : Measurable (fun q : ℝ × ℝ => ∫⁻ v : Vec3, ENNReal.ofReal ‖F q v‖) := by
    have h : Measurable (fun r : (ℝ × ℝ) × Vec3 => ENNReal.ofReal ‖Function.uncurry F r‖) :=
      hF.norm.ennreal_ofReal
    exact h.lintegral_prod_right'
  obtain ⟨J, hJm, hJ⟩ : ∃ J : Set (ℝ × ℝ), MeasurableSet J ∧ ∀ q, q ∈ J ↔ Integrable (F q) :=
    ⟨{q : ℝ × ℝ | (∫⁻ v : Vec3, ENNReal.ofReal ‖F q v‖) < ⊤}, measurableSet_lt hN measurable_const,
      fun q => ⟨fun h => ⟨(hs q).aestronglyMeasurable, (hasFiniteIntegral_iff_norm (F q)).mpr h⟩,
        fun h => (hasFiniteIntegral_iff_norm (F q)).mp h.2⟩⟩
  obtain ⟨G, hGm, hG1, hG0⟩ : ∃ G : (ℝ × ℝ) × Vec3 → ℝ, Measurable G ∧
      (∀ q v, q ∈ J → G (q, v) = F q v) ∧ (∀ q v, q ∉ J → G (q, v) = 0) :=
    ⟨(Prod.fst ⁻¹' J).indicator (Function.uncurry F), hF.indicator (measurable_fst hJm),
      fun q v h => Set.indicator_of_mem (s := Prod.fst ⁻¹' J) (a := (q, v)) h (Function.uncurry F),
      fun q v h => Set.indicator_of_notMem (s := Prod.fst ⁻¹' J) (a := (q, v)) h (Function.uncurry F)⟩
  have e1 : ∀ q, q ∈ J → (fun v => G (q, v)) = F q := fun q hq => funext fun v => hG1 q v hq
  have hi : ∀ q, Integrable (fun v => G (q, v)) := by
    intro q
    by_cases hq : q ∈ J
    · rw [e1 q hq]
      exact (hJ q).mp hq
    · have e0 : (fun v => G (q, v)) = fun _ => (0 : ℝ) := funext fun v => hG0 q v hq
      rw [e0]
      first
        | exact integrable_zero _ _ _
        | simp
  have hG' : Measurable (Function.uncurry (fun (q : ℝ × ℝ) (v : Vec3) => G (q, v))) := hGm
  have hR : Measurable (fun q : ℝ × ℝ => bulkRadius (fun v => G (q, v))) :=
    ls_radius_int (F := fun q v => G (q, v)) hG' hi
  have e : (fun q => dens (F q) ^ 2 * bulkRadius (F q)) =
      fun q : ℝ × ℝ => dens (F q) ^ 2 * bulkRadius (fun v => G (q, v)) := by
    refine funext fun q => ?_
    by_cases hq : q ∈ J
    · show dens (F q) ^ 2 * bulkRadius (F q) = dens (F q) ^ 2 * bulkRadius (fun v => G (q, v))
      rw [e1 q hq]
    · have hd : dens (F q) = 0 := (ls_dens (F q)).trans (integral_undef fun h => hq ((hJ q).mpr h))
      show dens (F q) ^ 2 * bulkRadius (F q) = dens (F q) ^ 2 * bulkRadius (fun v => G (q, v))
      rw [hd]
      ring
  rw [e]
  exact ((ls_dens_param hF).pow_const 2).mul hR

private lemma ls_weight_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => lowerWeight (f q.1) q.2) := by
  have hg : Measurable
      (Function.uncurry (fun (q : ℝ × ℝ) (v : Vec3) => f q.1 (q.2, v))) := ls_f_assoc hf
  have h : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal
      (dens (fun v => f q.1 (q.2, v)) ^ 2 * bulkRadius (fun v => f q.1 (q.2, v)))) :=
    (ls_weight_real hg).ennreal_ofReal
  exact h

private lemma ls_ent_meas {S : ℝ → ℝ → State} {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hSm : Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2)) :
    Measurable (fun q : ℝ × ℝ => lowerEnt (S q.1) (f q.1) q.2) := by
  have hS : Measurable (fun r : (ℝ × ℝ) × Vec3 => (S r.1.1 r.1.2).gas r.2) :=
    hSm.comp ls_assoc
  have hr : Measurable (fun r : (ℝ × ℝ) × Vec3 =>
      relDensity (f r.1.1 (r.1.2, r.2)) ((S r.1.1 r.1.2).gas r.2)) :=
    ls_rel (ls_f_assoc hf) hS
  have h : Measurable (fun q : ℝ × ℝ =>
      ∫ v : Vec3, relDensity (f q.1 (q.2, v)) ((S q.1 q.2).gas v)) :=
    hr.stronglyMeasurable.integral_prod_right'.measurable
  have e : (fun q : ℝ × ℝ => lowerEnt (S q.1) (f q.1) q.2) =
      fun q : ℝ × ℝ => ∫ v : Vec3, relDensity (f q.1 (q.2, v)) ((S q.1 q.2).gas v) :=
    funext fun q => ls_velEnt (fun v => f q.1 (q.2, v)) (S q.1 q.2).gas
  rw [e]
  exact h

/-- An integral over the set `{x | 1 ≤ E t x}` is measurable in `t`. -/
private lemma ls_far {E : ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ≥0∞}
    (hE : Measurable (fun q : ℝ × ℝ => E q.1 q.2))
    (hW : Measurable (fun q : ℝ × ℝ => W q.1 q.2)) :
    Measurable (fun t => ∫⁻ x in {x : ℝ | 1 ≤ E t x}, W t x) := by
  have hset : MeasurableSet {q : ℝ × ℝ | 1 ≤ E q.1 q.2} :=
    measurableSet_le measurable_const hE
  have h1 : ∀ t, MeasurableSet {x : ℝ | 1 ≤ E t x} := fun t =>
    measurableSet_le measurable_const (ls_slice hE t)
  have h : ∀ t, (∫⁻ x in {x : ℝ | 1 ≤ E t x}, W t x) =
      ∫⁻ x : ℝ, ({q : ℝ × ℝ | 1 ≤ E q.1 q.2}.indicator (fun q => W q.1 q.2)) (t, x) := by
    intro t
    rw [← lintegral_indicator (h1 t)]
    refine lintegral_congr fun x => ?_
    first
      | rfl
      | simp [Set.indicator]
  have e := funext h
  rw [e]
  exact (hW.indicator hset).lintegral_prod_right'

/-! ### The inequality for the entropy -/

private lemma ls_ent_le {m B : ℝ} (hm : 0 < m) {R : ℝ → State} {g : Phase → ℝ}
    (hg : Measurable g) (hR : Measurable (fun z : Phase => (R z.1).gas z.2))
    (hRb : ∀ x, (R x).InBox m B) (hv : ∀ᵐ x : ℝ, VelFin (fun v => g (x, v))) :
    (∫⁻ x, ENNReal.ofReal (lowerEnt R g x)) ≤ relEnt g (fun z => (R z.1).gas z.2) := by
  have hj : Measurable (fun z : Phase =>
      ENNReal.ofReal (relDensity (g z) ((R z.1).gas z.2))) :=
    (ls_rel hg hR).ennreal_ofReal
  have hprod : (∫⁻ z : Phase, ENNReal.ofReal (relDensity (g z) ((R z.1).gas z.2))) =
      ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((R x).gas v)) := by
    first
      | exact lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))
          _ hj.aemeasurable
      | (rw [Measure.volume_eq_prod]
         exact lintegral_prod _ hj.aemeasurable)
  have e : relEnt g (fun z => (R z.1).gas z.2) =
      ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((R x).gas v)) :=
    (ls_relEnt g (fun z => (R z.1).gas z.2)).trans hprod
  rw [e]
  refine lintegral_mono_ae ?_
  filter_upwards [hv] with x hx
  exact (integrable_velEnt hm (hRb x) hx).2.2.le

/-- Slices of the solution at almost every point, and the measurable functions in the estimate of the far gas. -/
theorem lower_slices {m B p T : ℝ} (hm : 0 < m) (hp : 6 < p)
    {S : ℝ → ℝ → State} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Icc 0 T) f f₀)
    (hSm : Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2))
    (hSb : ∀ t ∈ Icc 0 T, ∀ x, (S t x).InBox m B) :
    Measurable (fun t => lowerFar (S t) (f t)) ∧
    ∀ t ∈ Icc 0 T,
      Measurable (f t) ∧ (∀ z, 0 ≤ f t z) ∧
      (∀ᵐ x : ℝ, VelFin (fun v => f t (x, v))) ∧
      Measurable (lowerEnt (S t) (f t)) ∧ Measurable (lowerWeight (f t)) ∧
      (∫⁻ x, ENNReal.ofReal (lowerEnt (S t) (f t) x)) ≤
        relEnt (f t) (fun z => (S t z.1).gas z.2) := by
  have hfm : Measurable (Function.uncurry f) := ls_sol_meas hf
  have hE : Measurable (fun q : ℝ × ℝ => lowerEnt (S q.1) (f q.1) q.2) :=
    ls_ent_meas hfm hSm
  have hW : Measurable (fun q : ℝ × ℝ => lowerWeight (f q.1) q.2) := ls_weight_meas hfm
  refine ⟨?_, fun t ht => ?_⟩
  · have h := ls_far (E := fun t x => lowerEnt (S t) (f t) x)
      (W := fun t x => lowerWeight (f t) x) hE hW
    exact h
  · have hft : Measurable (f t) := ls_slice hfm t
    have hSt : Measurable (fun z : Phase => (S t z.1).gas z.2) := ls_slice hSm t
    have hv : ∀ᵐ x : ℝ, VelFin (fun v => f t (x, v)) :=
      (sol_dens hp (ht.1.trans ht.2) hf ht).2.2.2
    have hEt : Measurable (lowerEnt (S t) (f t)) := ls_slice hE t
    have hWt : Measurable (lowerWeight (f t)) := ls_slice hW t
    exact ⟨hft, fun z => ls_sol_nonneg hf ht z, hv, hEt, hWt,
      ls_ent_le hm hft hSt (hSb t ht) hv⟩

end HilbertExpansion

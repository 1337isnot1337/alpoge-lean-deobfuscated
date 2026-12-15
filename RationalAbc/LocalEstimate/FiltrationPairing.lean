import RationalAbc.LocalEstimate.FiltrationMeasures
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Sublattice

/-!
# The mixed moment of two filtrations

P.M02502 computes the masses of unions of upper quadrants and obtains
the law of the sum by pushing forward the joint measure under addition.
P.M16301 integrates the product of the coordinates. Pairing a fixed z
with the indicator of S gives a supermodular function of S.

For finite-range x and y, form a grid of their ordered levels. An upper
set of grid points determines a join of meets of steps. By assigning
weights on the grid one can compare integrated degrees for x, y and
their sum. In P.M16301, the indicator pairing supplies the degree and
gives the inequality

    pairing z x + pairing z y ≤ pairing z (sumFiltration x y).

Only x and y require finite range. The earlier joint measure formulas
for addition, monotone transformations of at most linear growth and
nonnegative rescaling apply without a finite range assumption.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M64343
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.Pairing

def signedStep (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signedStep_eq_indicator_sub (s : ℝ) : signedStep s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_signedStep (s a : ℝ) : |signedStep s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [signedStep, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_Ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_Ioc (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_signedStep (s : ℝ) : Integrable (signedStep s) := by
  rw [signedStep_eq_indicator_sub]; exact (integrable_indicator_Ioc _ _).sub (integrable_indicator_Ioc _ _)

theorem integral_signedStep (s : ℝ) : ∫ a, signedStep s a = s := by
  rw [signedStep_eq_indicator_sub, integral_sub (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc, integral_indicator_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signedStep (s : ℝ) : ∫ a, |signedStep s a| = |s| := by
  simp only [abs_signedStep]
  rw [integral_add (integrable_indicator_Ioc _ _) (integrable_indicator_Ioc _ _), integral_indicator_Ioc, integral_indicator_Ioc, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_mul_signed_tail_prod (hf : Measurable f) (hg : Measurable g) (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ => g q.1 * signedStep (f q.1) q.2) (μ.prod volume) := by
  have hMeasurable : Measurable fun q : Ω × ℝ => g q.1 * signedStep (f q.1) q.2 := by
    refine Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hMeasurable.aestronglyMeasurable).2
    ⟨.of_forall fun ω => (integrable_signedStep (f ω)).const_mul (g ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, integral_abs_signedStep]
  simpa only [abs_mul] using int.abs

omit [SFinite μ] in
private theorem integral_mul_indicator_sub (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * signedStep (f ω) a ∂μ := by
  have int : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (f := fun _ => a) measurable_const hf)).congr
      (.of_forall fun p => by simp [indicator])
  split_ifs with h
  · rw [← integral_sub int hg]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h, mul_sub])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [signedStep, h])

theorem integrable_centered_inner_step (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable fun a => (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp only [integral_mul_indicator_sub hf hg']
  exact (integrable_mul_signed_tail_prod hf hg int).integral_prod_right

theorem integral_centered_inner_step (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * f ω ∂μ := by
  simp only [integral_mul_indicator_sub hf hg']
  rw [← integral_integral_swap (integrable_mul_signed_tail_prod hf hg int)]
  simp only [integral_const_mul, integral_signedStep]
end Weighted

theorem integral_split_centered_at_zero {u : ℝ → ℝ} {t : ℝ} (int : Integrable fun a => u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) = ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

end LinearSystems.LatticeFiltration.Pairing
end

-- Project 11 · P.M20270
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.Pairing
variable {ι : Type*} [DecidableEq ι]

def RepresentsUpperLevels (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem RepresentsUpperLevels.total_weight {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : RepresentsUpperLevels g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e : (P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c

theorem RepresentsUpperLevels.insert_least {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : RepresentsUpperLevels g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    RepresentsUpperLevels g f (insert a P) (Function.update m a (g (insert a P) - g P)) := fun c => by
  have hUnchanged : ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (Insert.insert a P) - g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, hUnchanged P subset_rfl,
      Function.update_self, ← h.total_weight, sub_add_cancel]
  · rw [hUnchanged _ (Finset.filter_subset _ _), h c]

theorem exists_upper_level_weights {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) : ∃ m, RepresentsUpperLevels g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.insert_least ha least⟩

theorem exists_dominating_upper_level_weights [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, RepresentsUpperLevels g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up : IsUpperSet (P : Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.insert_least ha least, fun D hD hD' => ?_⟩
    have hUnchanged : ∑ i ∈ D ∩ P, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases haMemD : a ∈ D
    · have union : D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P haMemD) Finset.subset_union_right)
      have inter : insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem haMemD, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P) - g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, hUnchanged, Function.update_self] at sum
      linarith
    · have inter : D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem haMemD).1 hD)
      rwa [← hUnchanged, inter] at low

variable [Fintype ι]

def centeredThreshold (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem centered_threshold_sum_eq_signed_tails (m f : ι → ℝ) : centeredThreshold (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * signedStep (f i) a := by
  funext a
  simp only [centeredThreshold, signedStep, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem integrable_centered_threshold_sum (m f : ι → ℝ) : Integrable (centeredThreshold (fun D => ∑ i ∈ D, m i) f) := by
  rw [centered_threshold_sum_eq_signed_tails]
  exact integrable_finsetSum _ fun i _ => (integrable_signedStep _).const_mul _

omit [DecidableEq ι] in
theorem integral_centered_threshold_sum (m f : ι → ℝ) : ∫ a, centeredThreshold (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  rw [centered_threshold_sum_eq_signed_tails, integral_finsetSum _ fun i _ => (integrable_signedStep _).const_mul _]
  simp only [integral_const_mul, integral_signedStep]

omit [DecidableEq ι] in
theorem RepresentsUpperLevels.centered_threshold_eq_weighted {g : Finset ι → ℝ} {f m : ι → ℝ} (h : RepresentsUpperLevels g f Finset.univ m) :
    centeredThreshold g f = centeredThreshold (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [centeredThreshold, centeredThreshold, h a, h.total_weight]

theorem integrable_centered_threshold {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (centeredThreshold g f) := by
  obtain ⟨m, hm⟩ := exists_upper_level_weights h0 f Finset.univ
  rw [hm.centered_threshold_eq_weighted]
  exact integrable_centered_threshold_sum m f

theorem integral_centered_threshold_add_le [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f') (strict : StrictMono fun i => f i + f' i) :
    (∫ a, centeredThreshold g f a) + ∫ a, centeredThreshold g f' a ≤ ∫ a, centeredThreshold g (fun i => f i + f' i) a := by
  obtain ⟨m, hm, le⟩ := exists_dominating_upper_level_weights h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound : ∀ u : ι → ℝ, Monotone u → ∫ a, centeredThreshold g u a ≤ ∑ i, m i * u i := fun u hu => by
    rw [← integral_centered_threshold_sum]
    refine integral_mono (integrable_centered_threshold h0 u) (integrable_centered_threshold_sum m u) fun a => ?_
    rw [centeredThreshold, centeredThreshold, hm.total_weight]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.centered_threshold_eq_weighted, integral_centered_threshold_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')

end LinearSystems.LatticeFiltration.Pairing
end

-- Project 11 · P.M87619
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.Pairing
variable {L : Type*} [CompleteValuedLattice L]

theorem iInf_sup_le_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (hAnti : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [CompleteValuedLattice.sup_iInf_directed hAnti.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, CompleteValuedLattice.sup_iInf_directed hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (hAnti (le_max_left c d)) (hu (le_max_right c d))

theorem iInf_finset_sup_le_of_antitone {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (iInf_sup_le_of_antitone (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure OrderedLevels (x : LatticeFiltration L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_ordered_levels {x : LatticeFiltration L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), OrderedLevels x β := by
  obtain ⟨n, β, strict, top, step⟩ := exists_finite_step_representation hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem OrderedLevels.exists_step_eq_bot {x : LatticeFiltration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : OrderedLevels x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem OrderedLevels.iSup_inf_step_eq_finset_sup {x : LatticeFiltration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : OrderedLevels x β) (y : LatticeFiltration L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem iInf_step_sub_le (y : LatticeFiltration L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, mem_Iio.mpr (lt_sub_iff_add_lt.mp (mem_Iio.mp ha))⟩ (by simp)

theorem sum_step_of_finite_range {x : LatticeFiltration L} (hx : (range x.step).Finite) (y : LatticeFiltration L) (c : ℝ) :
    (sumFiltration x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_ordered_levels hx
  rw [step_sum]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.iSup_inf_step_eq_finset_sup]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (iInf_finset_sup_le_of_antitone (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (iInf_step_sub_le y c (β i))

theorem sum_step_mem_sublattice {S : Sublattice L} {x y : LatticeFiltration L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (sumFiltration x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_ordered_levels hx
  obtain ⟨a, ha⟩ := h.exists_step_eq_bot
  rw [sum_step_of_finite_range hx, h.iSup_inf_step_eq_finset_sup]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem sumFiltration_comm (x y : LatticeFiltration L) : sumFiltration x y = sumFiltration y x := by
  have hSwap : ∀ (x y : LatticeFiltration L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [step_sum, (hSwap x y _).antisymm (hSwap y x _)]

end LinearSystems.LatticeFiltration.Pairing
end

-- Project 11 · P.M02502
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.Pairing
variable {L : Type*} [CompleteValuedLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_iUnion_eq_val_iSup (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (CompleteValuedLattice.tendsto_val_iSup hu)

theorem measure_iInter_eq_val_iInf (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (CompleteValuedLattice.tendsto_val_iInf hu)
end Limits

def jointStep (x y : LatticeFiltration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : LatticeFiltration L)

theorem joint_step_antitone : Antitone (jointStep x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem jointMeasure_Ici (p : ℝ × ℝ) : (jointMeasure x y).real (Ici p) = val (jointStep x y p) := by
  rw [jointStep, ← jointMeasure_Ici_prod_Ici, Ici_prod_Ici]

theorem joint_step_inf_finset_sup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    jointStep x y p ⊓ s.sup (fun i => jointStep x y (f i)) = s.sup fun i => jointStep x y (p ⊔ f i) := by
  classical
  have h := sup_inf_sup_antitone_prod x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem measure_biUnion_Ici_eq_val_sup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => jointStep x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteValuedLattice.val_bot]
  | insert j s _ ih =>
    have hUnionAddInter := measureReal_union_add_inter (μ := jointMeasure x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have hValuation := ValuedLattice.valuation_sup_add_inf (jointStep x y (f j)) (s.sup fun i => jointStep x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at hUnionAddInter
    rw [joint_step_inf_finset_sup] at hValuation
    rw [ih, ih, jointMeasure_Ici] at hUnionAddInter
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem measure_iUnion_Ici_eq_val_iSup {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, jointStep x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine measure_iUnion_eq_val_iSup (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [measure_biUnion_Ici_eq_val_sup, Finset.sup_eq_iSup]

theorem measure_inter_iUnion_Ici {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (jointMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, jointStep x y (f i)) ⊓ ⨆ k, jointStep x y (g k)) := by
  have hUnionAddInter := measureReal_union_add_inter (μ := jointMeasure x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have hValuation := ValuedLattice.valuation_sup_add_inf (⨆ i, jointStep x y (f i)) (⨆ k, jointStep x y (g k))
  have both := measure_iUnion_Ici_eq_val_iSup x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, measure_iUnion_Ici_eq_val_iSup, measure_iUnion_Ici_eq_val_iSup] at hUnionAddInter
  linarith

theorem iSup_joint_step_neg_nat (a : ℝ) : ⨆ n : ℕ, jointStep x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [jointStep]
  rw [← CompleteValuedLattice.inf_iSup_directed mono.directed_le, top, inf_top_eq]

theorem iUnion_quadrants_neg_nat (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def RationalPairAbove (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance instCountableRationalPair (c : ℝ) : Countable (RationalPairAbove c) := Subtype.countable

def RationalPairAbove.toRealPair {c : ℝ} (q : RationalPairAbove c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rational_pair_above_le {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : RationalPairAbove c, q.toRealPair ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem iUnion_rational_Ici_eq_sum_gt (c : ℝ) : ⋃ q : RationalPairAbove c, Ici q.toRealPair = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), exists_rational_pair_above_le⟩

def openSumStep (c : ℝ) : L := ⨆ q : RationalPairAbove c, jointStep x y q.toRealPair

theorem joint_step_le_open_sum_step {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : jointStep x y p ≤ openSumStep x y c :=
  (exists_rational_pair_above_le h).elim fun q hq => le_iSup_of_le q (joint_step_antitone x y hq)

theorem open_sum_step_antitone : Antitone (openSumStep x y) := fun _ _ h => iSup_le fun q => joint_step_le_open_sum_step x y (h.trans_lt q.2)

theorem measure_fst_ge_inter_sum_gt (a c : ℝ) :
    (jointMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ openSumStep x y c) := by
  rw [← iUnion_quadrants_neg_nat, ← iUnion_rational_Ici_eq_sum_gt, measure_inter_iUnion_Ici, iSup_joint_step_neg_nat, openSumStep]

theorem sum_step_eq_iInf_open_sum_step (c : ℝ) : (sumFiltration x y).step c = ⨅ c' : Iio c, openSumStep x y c' := by
  rw [step_sum, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => joint_step_le_open_sum_step x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.toRealPair.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem jointMeasure_sum_right : jointMeasure x (sumFiltration x y) = (jointMeasure x y).map fun p => (p.1, p.1 + p.2) :=
  jointMeasure_unique _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), sum_step_eq_iInf_open_sum_step, inf_iInf,
      ← measure_iInter_eq_val_iInf (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (open_sum_step_antitone x y (Subtype.coe_le_coe.2 l))) fun c' => measure_fst_ge_inter_sum_gt x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem distribution_sum : (sumFiltration x y).distribution = (jointMeasure x y).map fun p => p.1 + p.2 := by
  rw [← map_snd_jointMeasure x (sumFiltration x y), jointMeasure_sum_right, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end LinearSystems.LatticeFiltration.Pairing
end

-- Project 11 · P.M48127
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.Pairing
variable {L : Type*} [CompleteValuedLattice L]

theorem measure_biUnion_ordConnected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : LatticeFiltration L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [CompleteValuedLattice.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', CompleteValuedLattice.inf_iSup_directed anti.directed_le]
  exact measure_iUnion_eq_val_iSup (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem biUnion_Ici_eq_upper_set {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem joint_measure_prod_upper_sets (x y : LatticeFiltration L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (jointMeasure x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← measure_biUnion_ordConnected (μ := jointMeasure x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [jointMeasure_Ici_prod_Ici, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, biUnion_Ici_eq_upper_set hU]
  rw [← measure_biUnion_ordConnected y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, biUnion_Ici_eq_upper_set hV]

theorem jointMeasure_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (x y : LatticeFiltration L) :
    jointMeasure (comp φ hφ x) (comp ψ hψ y) = (jointMeasure x y).map fun p => (φ p.1, ψ p.2) :=
  jointMeasure_unique _ _ fun a b => by
    have hMeasurable : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply hMeasurable (measurableSet_Ici.prod measurableSet_Ici), step_comp, step_comp,
      ← joint_measure_prod_upper_sets x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem jointMeasure_self (x : LatticeFiltration L) : jointMeasure x x = x.distribution.map fun a => (a, a) :=
  jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← distribution_Ici,
      ← Ici_inter_Ici]
    rfl

theorem iSup_step_Ici (x : LatticeFiltration L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem linearGrowth_smul (t : ℝ≥0) : MonotoneLinearGrowth fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  linearGrowth := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem scale_eq_comp (t : ℝ≥0) (x : LatticeFiltration L) : scale t x = comp _ (linearGrowth_smul t) x := by
  ext a
  rw [step_comp]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [step_scale, ite_eq_left rfl, step_const]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [step_scale_of_ne_zero ht, ← iSup_step_Ici]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem jointMeasure_scale (s t : ℝ≥0) (x y : LatticeFiltration L) :
    jointMeasure (scale s x) (scale t y) = (jointMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_eq_comp, scale_eq_comp, jointMeasure_comp]

theorem linearGrowth_id : MonotoneLinearGrowth id := ⟨monotone_id, 1, fun a => by simp⟩

theorem comp_id (x : LatticeFiltration L) : comp id linearGrowth_id x = x := LatticeFiltration.ext (funext fun a => iSup_step_Ici x a)

theorem linearGrowth_indicator_upper_set {U : Set ℝ} (hU : IsUpperSet U) : MonotoneLinearGrowth (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  linearGrowth := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem indicator_eq_comp_upper (x : LatticeFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    indicatorFiltration (⨆ b ∈ U, x.step b) = comp _ (linearGrowth_indicator_upper_set hU) x := by
  ext a
  rw [step_comp]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [step_indicator_of_nonpos _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [step_indicator_of_pos_le_one _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [step_indicator_of_one_lt _ h₁, none]

end LinearSystems.LatticeFiltration.Pairing
end

-- Project 11 · P.M16947
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.Pairing
variable {L : Type*} [CompleteValuedLattice L]

theorem integrated_degree_eq_threshold_integral {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : LatticeFiltration L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedDegree deg z = ∫ a, centeredThreshold (fun D => deg (F D)) f a := by
  have e : centeredThreshold (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [centeredThreshold, step, top]
  have int := integrable_centered_threshold (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact integral_split_centered_at_zero int

section FiniteGrid
variable {x y : LatticeFiltration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def gradedFamily (x y : LatticeFiltration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem step_inf_step_le_graded_family {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ gradedFamily x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem graded_family_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    gradedFamily x y β γ (D ∪ E) = gradedFamily x y β γ D ⊔ gradedFamily x y β γ E := Finset.sup_union

theorem graded_family_inter_of_upper (hx : OrderedLevels x β) (hy : OrderedLevels y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    gradedFamily x y β γ (D ∩ E) = gradedFamily x y β γ D ⊓ gradedFamily x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((sup_inf_sup_antitone_prod (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => step_inf_step_le_graded_family (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem graded_family_univ (hx : OrderedLevels x β) (hy : OrderedLevels y γ) : gradedFamily x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using step_inf_step_le_graded_family (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem left_step_eq_graded_family (hx : OrderedLevels x β) (hy : OrderedLevels y γ) (a : ℝ) :
    x.step a = gradedFamily x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (step_inf_step_le_graded_family (p := (i, 0)) (by simpa using hi))

theorem right_step_eq_graded_family (hx : OrderedLevels x β) (hy : OrderedLevels y γ) (a : ℝ) :
    y.step a = gradedFamily x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (step_inf_step_le_graded_family (p := (0, j)) (by simpa using hj))

theorem sum_step_eq_graded_family (fin : (range x.step).Finite) (hx : OrderedLevels x β) (hy : OrderedLevels y γ) (c : ℝ) :
    (sumFiltration x y).step c = gradedFamily x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [sum_step_of_finite_range fin, hx.iSup_inf_step_eq_finset_sup]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ step_inf_step_le_graded_family (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem graded_family_mem_sublattice {S : Sublattice L} (hx : OrderedLevels x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : gradedFamily x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.exists_step_eq_bot
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end FiniteGrid

theorem integratedDegree_add_le_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : LatticeFiltration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (sumFiltration x y) := by
  obtain ⟨n, β, hβ⟩ := exists_ordered_levels hx
  obtain ⟨m, γ, hγ⟩ := exists_ordered_levels hy
  have bot : deg (gradedFamily x y β γ ∅) = 0 := h0
  rw [integrated_degree_eq_threshold_integral bot (graded_family_univ hβ hγ) (left_step_eq_graded_family hβ hγ), integrated_degree_eq_threshold_integral bot (graded_family_univ hβ hγ) (right_step_eq_graded_family hβ hγ),
    integrated_degree_eq_threshold_integral bot (graded_family_univ hβ hγ) (sum_step_eq_graded_family hx hβ hγ)]
  refine integral_centered_threshold_add_le bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [graded_family_union, graded_family_inter_of_upper hβ hγ hD hE]
    exact sup _ (graded_family_mem_sublattice hβ hxS hyS D) _ (graded_family_mem_sublattice hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end LinearSystems.LatticeFiltration.Pairing
end

-- Project 11 · P.M16301
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.LatticeFiltration.Pairing
variable {L : Type*} [CompleteValuedLattice L]

def pairing (x y : LatticeFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂jointMeasure x y

private theorem integrable_fst (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable one_le_two

private theorem integrable_product (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem pairing_indicator_iSup_upper (z x : LatticeFiltration L) {U : Set ℝ} (hU : IsUpperSet U) :
    pairing z (indicatorFiltration (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointMeasure z x := by
  have law := jointMeasure_comp _ _ linearGrowth_id (linearGrowth_indicator_upper_set hU) z x
  rw [comp_id] at law
  have hMeasurable : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((linearGrowth_indicator_upper_set hU).mono.measurable.comp measurable_snd)
  rw [pairing, indicator_eq_comp_upper x hU, law, integral_map hMeasurable.aemeasurable (by fun_prop)]
  rfl

theorem pairing_indicator_step (z x : LatticeFiltration L) (a : ℝ) :
    pairing z (indicatorFiltration (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointMeasure z x := by
  rw [← iSup_step_Ici, pairing_indicator_iSup_upper z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem pairing_indicator_top (z x : LatticeFiltration L) : pairing z (indicatorFiltration ⊤) = ∫ p, p.1 ∂jointMeasure z x := by
  simpa [x.top] using pairing_indicator_iSup_upper z x isUpperSet_univ

theorem pairing_eq_integrated_degree (z x : LatticeFiltration L) : pairing z x = integratedDegree (fun S => pairing z (indicatorFiltration S)) x := by
  simp only [integratedDegree, pairing_indicator_step, pairing_indicator_top z x]
  rw [integral_split_centered_at_zero (integrable_centered_inner_step measurable_snd measurable_fst (integrable_fst z x) (integrable_product z x)),
    integral_centered_inner_step measurable_snd measurable_fst (integrable_fst z x) (integrable_product z x), pairing]

private theorem centered_indicator_integral_eq_val (z : LatticeFiltration L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂jointMeasure z (indicatorFiltration S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂jointMeasure z (indicatorFiltration S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (indicatorFiltration S).step 1 = S := step_indicator_of_pos_le_one S one_pos le_rfl
  congr 1
  · rw [← one, ← jointMeasure_Ici_prod_Ici, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← jointMeasure_univ_prod_Ici z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem pairing_indicator_integral_formula (z : LatticeFiltration L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      pairing z (indicatorFiltration S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have hMeasurable : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (jointMeasure z (indicatorFiltration S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hSwappedIntegrable : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (jointMeasure z (indicatorFiltration S)) :=
    ((integrable_fst z (indicatorFiltration S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← centered_indicator_integral_eq_val]
  refine ⟨integrable_centered_inner_step measurable_fst hMeasurable int hSwappedIntegrable, ?_⟩
  rw [integral_centered_inner_step measurable_fst hMeasurable int hSwappedIntegrable]
  simpa only [step_indicator_of_pos_le_one S one_pos le_rfl, mul_comm] using pairing_indicator_step z (indicatorFiltration S) 1

theorem pairing_indicator_bot (z : LatticeFiltration L) : pairing z (indicatorFiltration ⊥) = 0 := by
  simp [(pairing_indicator_integral_formula z ⊥).2, CompleteValuedLattice.val_bot]

theorem pairing_indicator_supermodular (z : LatticeFiltration L) (S T : L) :
    pairing z (indicatorFiltration S) + pairing z (indicatorFiltration T) ≤ pairing z (indicatorFiltration (S ⊔ T)) + pairing z (indicatorFiltration (S ⊓ T)) := by
  simp only [(pairing_indicator_integral_formula z _).2]
  rw [← integral_add (pairing_indicator_integral_formula z _).1 (pairing_indicator_integral_formula z _).1,
    ← integral_add (pairing_indicator_integral_formula z _).1 (pairing_indicator_integral_formula z _).1]
  refine integral_mono ((pairing_indicator_integral_formula z _).1.add (pairing_indicator_integral_formula z _).1)
    ((pairing_indicator_integral_formula z _).1.add (pairing_indicator_integral_formula z _).1) fun a => ?_
  have h₁ := ValuedLattice.val_inf_add_le_val_inf_sup (z.step a) S T
  have h₂ := ValuedLattice.valuation_sup_add_inf S T
  dsimp only
  split_ifs <;> linarith

theorem pairing_add_le_pairing_sum (z : LatticeFiltration L) {x y : LatticeFiltration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    pairing z x + pairing z y ≤ pairing z (sumFiltration x y) := by
  rw [pairing_eq_integrated_degree z x, pairing_eq_integrated_degree z y, pairing_eq_integrated_degree z (sumFiltration x y)]
  exact integratedDegree_add_le_sum _ ⊤ (pairing_indicator_bot z) (fun S _ T _ => pairing_indicator_supermodular z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end LinearSystems.LatticeFiltration.Pairing
end

end RationalAbcReading.LocalGeometry

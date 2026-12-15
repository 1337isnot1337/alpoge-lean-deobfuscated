/- Reading edition
Defines lattices of cells indexed by measurable sets, proves countable additivity
properties, and turns square-integrable functions into filtrations via superlevel sets,
giving an additive isometry preserving inner products and characterizing split cells.
-/

module

public import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Auxiliary.C.ConeIsometryPreservesGroupLaw
import P.Auxiliary.F.FiltrationsFromMeasureFamilies
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.M.MomentIntegrabilityAndEvenMomentBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure MeasureLattice (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CompleteValuedLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  cellUniv : cell Set.univ = ⊤
  cellInter : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  cellUnion : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  valCell : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasureLattice.fin
namespace MeasureLattice
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteValuedLattice L] (C : MeasureLattice Ω L)
open MetricCone Filtration2
private theorem eq_of_le_of_val_le2 {a b : L} (h : a ≤ b) (hWitness : val b ≤ val a) : a = b :=
  (lt_or_eq_of_le h).resolve_left fun hl => absurd hWitness (not_le.2 (ValuedLattice.strict hl))

theorem cell_empty : C.cell ∅ = ⊥ :=
  (eq_of_le_of_val_le2 bot_le (by rw [C.valCell _ .empty, measureReal_empty, CompleteValuedLattice.val_bot])).symm

private theorem cell_mono {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : C.cell E ≤ C.cell F :=
  inf_eq_left.1 (by rw [← C.cellInter E F hE hF, Set.inter_eq_left.2 h])

theorem cell_mono_ae {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  rw [← inf_eq_left, ← C.cellInter E F hE hF]
  exact eq_of_le_of_val_le2 (C.cell_mono (hE.inter hF) hE Set.inter_subset_left) (by
    rw [C.valCell _ hE, C.valCell _ (hE.inter hF)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (h.mono fun _ h1 h2 => ⟨h2, h1 h2⟩)))

private theorem cell_congr_ae {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E =ᵐ[C.ν] F) : C.cell E = C.cell F :=
  le_antisymm (C.cell_mono_ae hE hF h.le) (C.cell_mono_ae hF hE h.symm.le)

private theorem mass_eq_measure_real_univ : mass2 L = C.ν.real Set.univ := by
  rw [mass2, ← C.cellUniv, C.valCell _ MeasurableSet.univ]

private theorem cell_disjoint {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.cellInter E F hE hF, Set.disjoint_iff_inter_eq_empty.1 h, C.cell_empty]

theorem cell_isCompl {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.cell_disjoint hE hE.compl disjoint_compl_right, codisjoint_iff.2 (by
    rw [← C.cellUnion _ _ hE hE.compl, Set.union_compl_self, C.cellUniv])⟩

private theorem measurableSet_accumulate {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (k : ℕ) : MeasurableSet (Set.accumulate E k) :=
  .biUnion (Set.to_countable _) fun i _ => hE i

theorem cell_iUnion {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have hU := MeasurableSet.iUnion hE
  have step : ∀ k, C.cell (Set.accumulate E k) ≤ ⨆ n, C.cell (E n) := by
    intro k
    induction k with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ k ih =>
      rw [Set.accumulate_succ, C.cellUnion _ _ (measurableSet_accumulate hE k) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (eq_of_le_of_val_le2 (iSup_le fun n => C.cell_mono (hE n) hU (Set.subset_iUnion E n)) ?_).symm
  rw [C.valCell _ hU]
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iUnion_accumulate (μ := C.ν) (s := E))
  exact le_of_tendsto' t fun k => (C.valCell _ (measurableSet_accumulate hE k)).symm.trans_le
    (ValuedLattice.strict.monotone (step k))

theorem cell_iInter {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have hI := MeasurableSet.iInter hE
  have hD : ∀ k, MeasurableSet (Set.dissipate E k) := fun k =>
    .biInter (Set.to_countable _) fun i _ => hE i
  have step : ∀ k, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E k) := by
    intro k
    induction k with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le _ 0
    | succ k ih =>
      rw [Set.dissipate_succ, C.cellInter _ _ (hD k) (hE _)]
      exact le_inf ih (iInf_le _ _)
  refine eq_of_le_of_val_le2 (le_iInf fun n => C.cell_mono hI (hE n) (Set.iInter_subset E n)) ?_
  have t := (ENNReal.tendsto_toReal (measure_ne_top C.ν _)).comp
    (tendsto_measure_iInter_atTop (μ := C.ν) (fun k => (hD k).nullMeasurableSet)
      Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)
  rw [Set.iInter_dissipate] at t
  rw [C.valCell _ hI]
  exact ge_of_tendsto' t fun k => (ValuedLattice.strict.monotone (step k)).trans_eq (C.valCell _ (hD k))

private theorem measurable_set_le {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} :=
  measurableSet_le measurable_const hg

private theorem integrableOn_mul_measure_superlevel {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IntegrableOn (fun a => a * C.ν.real {ω | a ≤ g ω}) (Set.Ioi 0) := by
  have hmeas : Measurable fun a : ℝ => a * C.ν.real {ω | a ≤ g ω} :=
    measurable_id.mul (Antitone.measurable fun a b hab =>
      measureReal_mono (fun ω hω => le_trans hab hω))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul C.ν (f := fun ω => max (g ω) 0)
    (Filter.Eventually.of_forall fun ω => le_max_right _ _) (hg.max measurable_const).aemeasurable
    two_pos
  have fin : ∫⁻ ω, ENNReal.ofReal (max (g ω) 0 ^ (2 : ℝ)) ∂C.ν < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h.integrable_sq.hasFiniteIntegral
    rw [Real.rpow_two, Real.enorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      rcases le_total (g ω) 0 with hω | hω <;> simp [hω, sq_nonneg])
  rw [lc] at fin
  have e : ∫⁻ t in Set.Ioi 0, C.ν {a | t ≤ max (g a) 0} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
      ∫⁻ t in Set.Ioi 0, C.ν {ω | t ≤ g ω} * ENNReal.ofReal t := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    norm_num [le_max_iff, not_le.2 (Set.mem_Ioi.1 ht)]
  have hLtTop := ENNReal.lt_top_of_mul_ne_top_right fin.ne (ENNReal.ofReal_pos.2 two_pos).ne'
  rw [e] at hLtTop
  refine (le_of_eq ?_).trans_lt hLtTop
  refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : 0 ≤ t := (Set.mem_Ioi.1 ht).le
  rw [Real.enorm_of_nonneg (mul_nonneg ht' measureReal_nonneg), ENNReal.ofReal_mul ht',
    ofReal_measureReal (measure_ne_top _ _), mul_comm]

private theorem levelSets_bounded {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsFiltration fun a => C.cell {ω | a ≤ g ω} := by
  have lv := measurable_set_le hg
  refine ⟨fun a b hab => C.cell_mono (lv b) (lv a) fun ω hω => le_trans hab hω, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a
    refine le_antisymm
      (le_iInf₂ fun b hb => C.cell_mono (lv a) (lv b) fun ω hω => le_trans (le_of_lt hb) hω) ?_
    have e : {ω | a ≤ g ω} = ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) ≤ g ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => (sub_le_self _ Nat.one_div_pos_of_nat.le).trans h, le_of_tendsto' (by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat)⟩
    rw [e, C.cell_iInter fun n => lv _]
    exact le_iInf fun n => iInf₂_le _
      (by simp only [Set.mem_Iio]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · refine top_unique ?_
    rw [← C.cellUniv,
      ← (Set.iUnion_eq_univ_iff (f := fun n : ℕ => {ω | -(n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_ge (-g ω)).imp fun _ hn => neg_le.1 hn, C.cell_iUnion fun n => lv _]
    exact iSup_le fun n => le_iSup (fun a => C.cell {ω | a ≤ g ω}) _
  · refine bot_unique ?_
    rw [← C.cell_empty,
      ← (Set.iInter_eq_empty_iff (f := fun n : ℕ => {ω | (n : ℝ) ≤ g ω})).2 fun ω =>
      (exists_nat_gt (g ω)).imp fun _ hn => not_le.2 hn, C.cell_iInter fun n => lv _]
    exact le_iInf fun n => iInf_le (fun a => C.cell {ω | a ≤ g ω}) _
  · exact (C.integrableOn_mul_measure_superlevel hg h).congr_fun (fun a _ => by rw [C.valCell _ (lv a)])
      measurableSet_Ioi
  · have hG := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2
        (C.integrableOn_mul_measure_superlevel (g := fun ω => -g ω) hg.neg h.neg)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at hG
    have hWitness : Antitone fun a => val (C.cell {ω | a ≤ g ω}) := fun a b hab =>
      ValuedLattice.strict.monotone (C.cell_mono (lv b) (lv a) fun ω hω => le_trans hab hω)
    refine Integrable.mono hG
      (measurable_id.mul (measurable_const.sub hWitness.measurable)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2 (Filter.Eventually.of_forall fun a _ => ?_))
    have e : mass2 L - val (C.cell {ω | a ≤ g ω}) = C.ν.real {ω | a ≤ g ω}ᶜ := by
      rw [C.mass_eq_measure_real_univ, C.valCell _ (lv a), measureReal_compl (lv a)]
    simp only [Function.comp_apply, e, norm_mul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω (hω : ¬ a ≤ g ω) =>
      show -a ≤ -g ω from neg_le_neg (not_le.1 hω).le) (abs_nonneg a)

theorem levelSets_lp (f : Lp ℝ 2 C.ν) :
    IsFiltration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.levelSets_bounded (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)

def level2 (f : Lp ℝ 2 C.ν) : Filtration2 L :=
  Filtration2.of_dist_le2 (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.levelSets_lp f)

theorem step_level_relation (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.level2 f).step a = C.cell {ω | a ≤ g ω} :=
  C.cell_congr_ae (measurable_set_le (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable a) (measurable_set_le hg a)
    (((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans h).mono fun _ hω => congrArg (a ≤ ·) hω)

private theorem exists_measurable_rep (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable,
    (Lp.aestronglyMeasurable f).ae_eq_mk⟩

theorem joint_law (f g : Lp ℝ 2 C.ν) : jointMeasure (C.level2 f) (C.level2 g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf', hAeEq2⟩ := C.exists_measurable_rep f
  obtain ⟨g', hg', eg⟩ := C.exists_measurable_rep g
  rw [Measure.map_congr (hAeEq2.prodMk eg)]
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (hf'.prodMk hg') (measurableSet_Ici.prod measurableSet_Ici),
    C.step_level_relation f hf' hAeEq2, C.step_level_relation g hg' eg, ← C.cellInter _ _ (measurable_set_le hf' a) (measurable_set_le hg' b),
    C.valCell _ ((measurable_set_le hf' a).inter (measurable_set_le hg' b))]
  rfl

theorem law_eq_map (f : Lp ℝ 2 C.ν) : (C.level2 f).extendedGroupLaw = C.ν.map f := by
  obtain ⟨f', hf', hAeEq2⟩ := C.exists_measurable_rep f
  rw [Measure.map_congr hAeEq2]
  refine extendedGroupLaw_eq_of_tail _ fun a => ?_
  rw [map_measureReal_apply hf' measurableSet_Ici, C.step_level_relation f hf' hAeEq2, C.valCell _ (measurable_set_le hf' a)]
  rfl

theorem isometry_filtration : Isometry C.level2 := by
  refine Isometry.of_dist_eq fun f g => ?_
  obtain ⟨f', hf', hAeEq2⟩ := C.exists_measurable_rep f
  obtain ⟨g', hg', eg⟩ := C.exists_measurable_rep g
  have h1 : dist (C.level2 f) (C.level2 g) ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_sq_eq_integral_shiftOverlap, joint_law, Measure.map_congr (hAeEq2.prodMk eg),
      integral_map (hf'.prodMk hg').aemeasurable
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).aestronglyMeasurable]
  have h2 : dist f g ^ 2 = ∫ ω, (f' ω - g' ω) ^ 2 ∂C.ν := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g, hAeEq2, eg] with ω h hf hg
    rw [h, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)

theorem apply_zero : C.level2 0 = 0 := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [C.step_level_relation 0 (measurable_zero) (Lp.coeFn_zero ℝ 2 C.ν) a, Filtration2.zero_step]
  split_ifs with h <;> simp [h, C.cellUniv, C.cell_empty]

private theorem filtration_linear_aux (f g : Lp ℝ 2 C.ν) : C.level2 (f + g) = C.level2 f ⊞₂ C.level2 g ∧
    pairing2 (C.level2 f) (C.level2 g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.level2 ((a : ℝ) • f) = a • C.level2 f :=
  MetricCone.isometry_cone_preserves_ops (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_filtration.dist_eq v w) C.apply_zero trivial trivial

theorem filtration_add (f g : Lp ℝ 2 C.ν) : C.level2 (f + g) = C.level2 f ⊞₂ C.level2 g := (C.filtration_linear_aux f g).1

theorem filtration_smul (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.level2 ((c : ℝ) • f) = c • C.level2 f :=
  (C.filtration_linear_aux f f).2.2 c

theorem inner_filtration (f g : Lp ℝ 2 C.ν) : pairing2 (C.level2 f) (C.level2 g) = inner ℝ f g := (C.filtration_linear_aux f g).2.1

theorem filtration_neg_pair (f : Lp ℝ 2 C.ν) : IsOpposite (C.level2 f) (C.level2 (-f)) := by
  change C.level2 f ⊞₂ C.level2 (-f) = 0
  rw [← C.filtration_add, add_neg_cancel, C.apply_zero]

def IsCellSplit (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_isCellSplit {E : Set Ω} (hE : MeasurableSet E) : C.IsCellSplit (C.cell E) := fun F hF => by
  rw [← C.cellInter _ _ hE hF, ← C.cellInter _ _ hE hF.compl,
    ← C.cellUnion _ _ (hE.inter hF) (hE.inter hF.compl), Set.inter_union_compl]

private theorem val_inf_cell_union {S : L} (h : C.IsCellSplit S) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (hd : Disjoint E F) :
    val (S ⊓ C.cell (E ∪ F)) = val (S ⊓ C.cell E) + val (S ⊓ C.cell F) := by
  have hU := hE.union hF
  have hComplInterUnion : Eᶜ ∩ (E ∪ F) = F := by
    rw [Set.inter_union_distrib_left, Set.compl_inter_self, Set.empty_union,
      Set.inter_eq_right.2 hd.subset_compl_left]
  have e1 : S ⊓ C.cell (E ∪ F) = S ⊓ C.cell E ⊔ S ⊓ C.cell F := by
    conv_lhs => rw [h E hE]
    rw [sup_inf_assoc_of_le _ (inf_le_right.trans (C.cell_mono hE hU Set.subset_union_left)),
      inf_assoc,
      ← C.cellInter _ _ hE.compl hU, hComplInterUnion]
  have m := ValuedLattice.val_sup_add_val_inf2 (S ⊓ C.cell E) (S ⊓ C.cell F)
  have hb : S ⊓ C.cell E ⊓ (S ⊓ C.cell F) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans
      (disjoint_iff.1 (C.cell_disjoint hE hF hd)).le)
  rw [hb, CompleteValuedLattice.val_bot] at m
  rw [e1]
  linarith

private theorem measure_le_of_measureReal_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {μ' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {E : Set α} {F : Set β}
    (h : μ.real E ≤ μ'.real F) : μ E ≤ μ' F :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 h

private theorem exists_restricted_measure {S : L} (h : C.IsCellSplit S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  obtain ⟨μ, hfin, hμ⟩ := exists_measure_of_dominated_additive C.ν (fun E => val (S ⊓ C.cell E))
    (fun I _ => val_nonneg _)
    (fun I hI => by rw [← C.valCell _ hI]; exact ValuedLattice.strict.monotone inf_le_right)
    (fun E F hE hF hd => C.val_inf_cell_union h hE hF hd)
  refine ⟨μ, Measure.le_iff.2 fun E hE => measure_le_of_measureReal_le ?_, hμ⟩
  rw [hμ E hE, ← C.valCell _ hE]
  exact ValuedLattice.strict.monotone inf_le_right

theorem isCellSplit_iff (S : L) : C.IsCellSplit S ↔ ∀ f, Filtration2.IsCellSplit (C.level2 f) (C.level2 (-f)) S := by
  constructor
  · intro h f
    obtain ⟨f', hf', hAeEq2⟩ := C.exists_measurable_rep f
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -f' ω :=
      (Lp.coeFn_neg f).trans (hAeEq2.mono fun ω hω => by simp [hω])
    refine ((C.filtration_neg_pair f).isCellSplit_iff S).2 fun a ha => ?_
    have hE := measurable_set_le hf' a
    have h0 : C.ν (f' ⁻¹' {a}) = 0 := by
      rwa [C.law_eq_map, Measure.map_congr hAeEq2, Measure.map_apply hf' (measurableSet_singleton a)] at ha
    have e : C.cell {ω | -a ≤ -f' ω} = C.cell {ω | a ≤ f' ω}ᶜ :=
      C.cell_congr_ae (measurable_set_le hf'.neg _) hE.compl ((measure_eq_zero_iff_ae_notMem.1 h0).mono
        fun ω hω => propext (by simp at hω ⊢; grind))
    rw [C.step_level_relation f hf' hAeEq2, C.step_level_relation (-f) (g := fun ω => -f' ω) hf'.neg en, e]
    exact h _ hE
  · intro h E hE
    let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top C.ν E) (1 : ℝ)
    have hAeEq2 : f =ᵐ[C.ν] E.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
    have hm : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have en : (-f : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -E.indicator (fun _ => (1 : ℝ)) ω :=
      (Lp.coeFn_neg f).trans (hAeEq2.mono fun ω hω => by simp [hω])
    have k := ((C.filtration_neg_pair f).isCellSplit_iff S).1 (h f) (1 / 2) (by
      rw [C.law_eq_map, Measure.map_congr hAeEq2, Measure.map_apply hm (measurableSet_singleton _)]
      convert measure_empty (μ := C.ν)
      ext ω
      by_cases hω : ω ∈ E <;> norm_num [hω])
    rw [C.step_level_relation f hm hAeEq2,
      C.step_level_relation (-f) (g := fun ω => -E.indicator (fun _ => (1 : ℝ)) ω) hm.neg en] at k
    convert k using 4 <;> ext ω <;> by_cases hω : ω ∈ E <;> norm_num [hω]

theorem filtration_relation (f g : Lp ℝ 2 C.ν) : CancelsOnSteps (C.level2 f) (C.level2 (-f)) (C.level2 g) := fun a => by
  obtain ⟨g', hg', eg⟩ := C.exists_measurable_rep g
  rw [C.step_level_relation g hg' eg]
  exact (C.isCellSplit_iff _).1 (C.cell_isCellSplit (measurable_set_le hg' a)) f
private theorem isCellSplit_add_step {z : Filtration2 L} (h : ∀ a, C.IsCellSplit (z.step a)) (f : Lp ℝ 2 C.ν)
    (a : ℝ) : C.IsCellSplit ((z ⊞₂ C.level2 f).step a) :=
  (C.isCellSplit_iff _).2 fun k =>
    (C.filtration_neg_pair k).compatible_box (fun b => (C.isCellSplit_iff _).1 (h b) k) (C.filtration_relation k f) a

section JointlyUniformIndependent
variable {z : Filtration2 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (hMeasureRect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include hMeasureRect hg eg

private theorem jointMeasure_eq_map_coupling : jointMeasure z (C.level2 g) = μ.map fun p => (p.2, g' p.1) := by
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  have e : (fun p : Ω × ℝ => (p.2, g' p.1)) ⁻¹' (Set.Ici a ×ˢ Set.Ici b) =
      {ω | b ≤ g' ω} ×ˢ Set.Ici a := by
    ext; simp [and_comm]
  rw [e, hMeasureRect _ _ (measurable_set_le hg b), C.step_level_relation g hg eg, inf_comm]

private theorem law_add : (z ⊞₂ C.level2 g).extendedGroupLaw = μ.map fun p => p.2 + g' p.1 := by
  rw [distribution_eq_map_add (fun a b => inf_step_le_box_step_add z (C.level2 g) a b) (degree_box _ _).le,
    C.jointMeasure_eq_map_coupling hMeasureRect g hg eg,
    Measure.map_map measurable_add (by fun_prop)]
  rfl

private theorem measure_le_val (h : ∀ a, C.IsCellSplit (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.level2 g).step b) := by
  set w := z ⊞₂ C.level2 g
  have key : ∀ b' δ, 0 < δ →
      μ.real {p | p.1 ∈ E ∧ b' + δ ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ w.step b') := by
    intro b' δ hδ
    obtain ⟨m, hMeasureLeNu, hm⟩ := C.exists_restricted_measure (C.isCellSplit_add_step h g b')
    have : IsFiniteMeasure m := isFiniteMeasure_of_le C.ν hMeasureLeNu
    have hs := MeasureFiltrations.measure_add_tail_le_of_rectangles (ν := m) (μ := μ) hg hδ (b := b')
      (fun s E' hEPrime hsg => by
        refine measure_le_of_measureReal_le ?_
        rw [hMeasureRect _ _ hEPrime, hm _ hEPrime]
        refine ValuedLattice.strict.monotone (le_inf ((le_inf inf_le_right (inf_le_left.trans ?_)).trans
          (by simpa using inf_step_le_box_step_add z (C.level2 g) (b' - s) s)) inf_le_left)
        rw [C.step_level_relation g hg eg]; exact C.cell_mono hEPrime (measurable_set_le hg s) hsg) hE
    have := ENNReal.toReal_mono (measure_ne_top m E) hs
    rwa [← measureReal_def, ← measureReal_def, hm _ hE, inf_comm] at this
  have hanti : Antitone fun n : ℕ => C.cell E ⊓ w.step (b - 2 * (1 / ((n : ℝ) + 1))) :=
    fun n k hnk => inf_le_inf_left _ (w.anti (by gcongr))
  obtain ⟨B, hB, hlim⟩ := ValuedLattice.down _ hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact val_nonneg _⟩
  have hBLeCellInf : B ≤ C.cell E ⊓ w.step b := by
    refine le_inf ((hB 0).trans inf_le_left) ?_
    rw [w.left b]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (b - c) / 2 by linarith [Set.mem_Iio.1 hc])
    exact (hB n).trans (inf_le_right.trans (w.anti (by linarith)))
  refine le_trans (ge_of_tendsto' hlim fun n => ?_) (ValuedLattice.strict.monotone hBLeCellInf)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (key (b - 2 * (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat)
  rintro p ⟨h1, h2⟩
  exact ⟨h1, le_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h2⟩

private theorem measure_eq_val (h : ∀ a, C.IsCellSplit (z.step a)) {E : Set Ω}
    (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.level2 g).step b) := by
  have l1 := C.measure_le_val hMeasureRect g hg eg h hE b
  have hComplStep := C.measure_le_val hMeasureRect g hg eg h hE.compl b
  have hm : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have tot : μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} + μ.real {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} =
      val ((z ⊞₂ C.level2 g).step b) := by
    have hd : Disjoint {p : Ω × ℝ | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} {p | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      Set.disjoint_left.2 fun p h1 h2 => h2.1 h1.1
    have hB : MeasurableSet {p : Ω × ℝ | p.1 ∈ Eᶜ ∧ b ≤ p.2 + g' p.1} :=
      (measurable_fst hE.compl).inter (measurableSet_le measurable_const hm)
    rw [← measureReal_union hd hB, ← distribution_Ici,
      C.law_add hMeasureRect g hg eg, map_measureReal_apply hm measurableSet_Ici]
    congr 1
    ext p
    by_cases hp : p.1 ∈ E <;> simp [hp]
  have split := C.val_inf_cell_union (C.isCellSplit_add_step h g b) hE hE.compl disjoint_compl_right
  rw [Set.union_compl_self, C.cellUniv, inf_top_eq] at split
  rw [inf_comm] at l1 hComplStep ⊢
  linarith
end JointlyUniformIndependent

theorem exists_coupling {z : Filtration2 L} (h : ∀ a, C.IsCellSplit (z.step a)) :
    ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.extendedGroupLaw ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, jointMeasure (C.level2 f) (z ⊞₂ C.level2 g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m hMeasureLeNu hm using fun a => C.exists_restricted_measure (h a)
  have (a : ℝ) : IsFiniteMeasure (m a) := isFiniteMeasure_of_le C.ν (hMeasureLeNu a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE => measure_le_of_measureReal_le (by
    rw [hm b E hE, hm a E hE]; exact ValuedLattice.strict.monotone (inf_le_inf_right _ (z.anti hab)))
  have hρ : ∀ a, (m a).real Set.univ = z.extendedGroupLaw.real (Set.Ici a) := fun a => by
    rw [hm a _ MeasurableSet.univ, C.cellUniv, inf_top_eq, distribution_Ici]
  have hu : C.ν.real Set.univ = z.extendedGroupLaw.real Set.univ := by rw [distribution_univ, C.mass_eq_measure_real_univ]
  obtain ⟨μ, hfst, hsnd2⟩ := MeasureFiltrations.exists_joint_measure_of_tails hMeasureLeNu anti hρ hu
  have hfin : IsFiniteMeasure μ := by
    rw [← Measure.isFiniteMeasure_map_iff measurable_fst.aemeasurable, hfst]; infer_instance
  have hMeasureRect : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) :=
    fun E a hE => by rw [measureReal_def, hsnd2 E a hE, ← measureReal_def, hm a E hE, inf_comm]
  have hsnd : μ.map Prod.snd = z.extendedGroupLaw := by
    refine (extendedGroupLaw_eq_of_tail z fun a => ?_).symm
    rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod,
      hMeasureRect _ _ MeasurableSet.univ, C.cellUniv, top_inf_eq]
  refine ⟨μ, hfin, hfst, hsnd, hMeasureRect, fun f g => ?_⟩
  obtain ⟨f', hf', hAeEq2⟩ := C.exists_measurable_rep f
  obtain ⟨g', hg', eg⟩ := C.exists_measurable_rep g
  have lift : ∀ {u v : Ω → ℝ}, u =ᵐ[C.ν] v → ∀ᵐ p ∂μ, u p.1 = v p.1 := fun huv =>
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst])
  rw [Measure.map_congr (g := fun p => (f' p.1, p.2 + g' p.1)) (by
    filter_upwards [lift hAeEq2, lift eg] with p h1 h2 using by rw [h1, h2])]
  refine jointMeasure_unique _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.step_level_relation f hf' hAeEq2, ← C.measure_eq_val hMeasureRect g hg' eg h (measurable_set_le hf' a) b]
  rfl

theorem add_assoc_split {z : Filtration2 L} (h : ∀ a, C.IsCellSplit (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.level2 f ⊞₂ C.level2 g = z ⊞₂ C.level2 (f + g) ∧ ∀ a, C.IsCellSplit ((z ⊞₂ C.level2 f).step a) := by
  refine ⟨?_, C.isCellSplit_add_step h f⟩
  rw [C.filtration_add]
  exact (C.filtration_neg_pair g).box_add_assoc (fun b => (C.isCellSplit_iff _).1 (h b) g) (C.filtration_relation g f)

def mapLattice {L' : Type*} [CompleteValuedLattice L'] (φ : BoundedLatticeHom L L') (hWitness : ∀ a, val (φ a) = val a) :
    MeasureLattice Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  cellUniv := by rw [C.cellUniv]; exact φ.map_top'
  cellInter E F hE hF := by rw [C.cellInter E F hE hF]; exact φ.map_inf' _ _
  cellUnion E F hE hF := by rw [C.cellUnion E F hE hF]; exact φ.map_sup' _ _
  valCell E hE := by simp only [hWitness, C.valCell E hE]
def comap2 {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasureLattice Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  cellUniv := by simp only [Set.preimage_univ, C.cellUniv]
  cellInter E F hE hF := by rw [Set.preimage_inter]; exact C.cellInter _ _ (hπ hE) (hπ hF)
  cellUnion E F hE hF := by rw [Set.preimage_union]; exact C.cellUnion _ _ (hπ hE) (hπ hF)
  valCell E hE := by rw [C.valCell _ (hπ hE), map_measureReal_apply hπ hE]
end MeasureLattice

end AuxiliaryTheory

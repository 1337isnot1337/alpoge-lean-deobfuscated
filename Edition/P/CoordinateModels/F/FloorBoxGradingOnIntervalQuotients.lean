/- Reading edition
Projects measurable regions onto the interval quotient between the base kernel and main
subspace, grades it by floor-box indices of coordinates, and combines these to produce
auxiliary estimates for approximate Witt actions.
-/

module

public import P.CoordinateModels.B.BoundedWittIndexCounting
public import P.CoordinateModels.G.GaussianStripMeasurabilityAndScaling
import P.CoordinateModels.I.IntervalArithmeticAction
import P.Auxiliary.E.EndomorphismImagesAndDimension
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}

namespace GeometricPoint2
omit [DecidableEq B] in
private theorem hSetMeasurable (P : AuxiliaryEstimateParameters) : MeasurableSet (P.admissibleRegion : Set (logT B)) := by
  unfold AuxiliaryEstimateParameters.admissibleRegion lowerUnit; measurability

omit [DecidableEq B] in
private theorem hMeasSet2 (P : AuxiliaryEstimateParameters) : MeasurableSet (P.boundedStrip : Set (logT B)) := by
  unfold AuxiliaryEstimateParameters.boundedStrip AuxiliaryEstimateParameters.sumStrip lowerUnit; measurability

variable (X : GeometricPoint2 p Ω j κ)
theorem cell_projection_spec : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.mapEnd (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.IsCellSplit S ↔ ∀ E, MeasurableSet E → Sub.mapEnd (X.e E) S ≤ S :=
  (exists_cell_projections X.C).choose_spec
theorem baseKernel_le_main (P : AuxiliaryEstimateParameters) : X.baseKernel P ≤ X.M P :=
  X.C.cell_mono_ae ((hSetMeasurable P).diff (hMeasSet2 P)) (hSetMeasurable P) Set.diff_subset.eventuallyLE
abbrev SquareMatrix (P : AuxiliaryEstimateParameters) : FiniteRankModel.{0} (PrimeFieldClosure2 p) := Ω.interval (X.baseKernel P) (X.M P) (X.baseKernel_le_main P)
abbrev translateWitt (P : AuxiliaryEstimateParameters) (S : Ω.Sub Unit) : (X.SquareMatrix P).Sub Unit := intervalMap (X.baseKernel_le_main P) Unit S
def dependsOn (P : AuxiliaryEstimateParameters) (D : ℕ) (ω : logT B) (β : B) : ℤ :=
  ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem cell_mono2 {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.cell_mono_ae hE hF h.eventuallyLE

private theorem map_cell_projection_eq_inter {E F : Set (logT B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).mapEnd (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.cell_projection_spec.2.2.2.1 F hF, ← Sub.mapEnd_mul, ← X.cell_projection_spec.2.1 E F hE hF,
    X.cell_projection_spec.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toSubmoduleModel.endomorphismAlgebra) (E : Set (logT B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).mapEnd f ≤ X.C.cell E

variable {X} in
private theorem Stab.inter2 {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E F : Set (logT B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∩ F) :=
  ⟨hE.1.inter hF.1, by
    rw [X.C.cellInter _ _ hE.1 hF.1]
    exact le_inf (((Sub.gc_mapEnd_comapEnd f).monotone_l inf_le_left).trans hE.2)
      (((Sub.gc_mapEnd_comapEnd f).monotone_l inf_le_right).trans hF.2)⟩

variable {X} in
private theorem Stab.union2 {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E F : Set (logT B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∪ F) :=
  ⟨hE.1.union hF.1, by
    rw [X.C.cellUnion _ _ hE.1 hF.1, (Sub.gc_mapEnd_comapEnd f).l_sup]; exact sup_le_sup hE.2 hF.2⟩

private theorem stab_finset_iInter {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : B → Set (logT B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.cellUniv]⟩
  | insert b s _ ih => rw [Finset.set_biInter_insert]; exact (hE b).inter2 ih

private theorem stab_finset_iUnion {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : B → Set (logT B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.cell_empty, (Sub.gc_mapEnd_comapEnd f).l_bot]⟩
  | insert b s _ ih => rw [Finset.set_biUnion_insert]; exact (hE b).union2 ih

private theorem stab_of_commute_projection {f : Ω.toSubmoduleModel.endomorphismAlgebra} {E : Set (logT B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E :=
  ⟨hE, by
    rw [← X.cell_projection_spec.2.2.2.1 E hE, ← Sub.mapEnd_mul, h.eq]; exact EndomorphismTheory.endoMap_mul_top_le _ _⟩

private theorem mem_stabilizer_of_coord_stability (P : AuxiliaryEstimateParameters) {f : Ω.toSubmoduleModel.endomorphismAlgebra}
    (hWitness : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (lowerUnit ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).mapEnd f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ intervalStabilizer (X.baseKernel P) (X.M P) := by
  have v : ∀ β (a : ℝ), X.Stab f {ω | a ≤ lowerUnit ω β} := fun β a =>
    X.stab_of_commute_projection (by unfold lowerUnit; measurability)
      (hWitness {x | a ≤ x β} (measurableSet_le measurable_const (measurable_pi_apply β)))
  have x : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (by fun_prop), hx β a⟩
  have hM : X.Stab f P.admissibleRegion := by
    convert X.stab_finset_iInter (fun β => (v β P.A).inter2 (x β 0)) Finset.univ using 1
    ext; simp [AuxiliaryEstimateParameters.admissibleRegion]
  have hK : X.Stab f (P.admissibleRegion \ P.boundedStrip) := by
    convert hM.inter2 (X.stab_finset_iUnion (fun β => (v β (P.A + P.Δ)).union2 (x β P.R)) Finset.univ)
      using 1
    ext ω; simp only [AuxiliaryEstimateParameters.admissibleRegion, AuxiliaryEstimateParameters.boundedStrip, AuxiliaryEstimateParameters.sumStrip, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, exists_const]; grind
  exact show _ ∧ _ from ⟨hM.2, hK.2⟩

private theorem cell_projection_mem_stabilizer (P : AuxiliaryEstimateParameters) {E : Set (logT B)} (hE : MeasurableSet E) :
    X.e E ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
  show _ ∧ _ from ⟨(X.cell_projection_spec.2.2.2.2 _).1 (X.C.cell_isCellSplit (hSetMeasurable P)) E hE,
    (X.cell_projection_spec.2.2.2.2 _).1 (X.C.cell_isCellSplit ((hSetMeasurable P).diff (hMeasSet2 P))) E hE⟩

private theorem interval_cell_le_of_strip_subset (P : AuxiliaryEstimateParameters) {E F : Set (logT B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.boundedStrip ⊆ F) : X.translateWitt P (X.C.cell E) ≤ X.translateWitt P (X.C.cell F) := by
  refine (IntervalAction.quotient_image_le_iff _).2 ?_
  rw [GeometricPoint2.M, GeometricPoint2.baseKernel, ← X.C.cellInter _ _ hE (hSetMeasurable P), ← X.C.cellInter _ _ hF (hSetMeasurable P),
    ← X.C.cellUnion _ _ (hF.inter (hSetMeasurable P)) ((hSetMeasurable P).diff (hMeasSet2 P))]
  refine X.cell_mono2 (hE.inter (hSetMeasurable P)) ((hF.inter (hSetMeasurable P)).union ((hSetMeasurable P).diff (hMeasSet2 P)))
    fun ω ⟨e, m⟩ => ?_
  by_cases g : ω ∈ P.boundedStrip
  exacts [.inl ⟨h ⟨e, g⟩, m⟩, .inr ⟨m, g⟩]

private def intervalProjection2 (P : AuxiliaryEstimateParameters) (E : Set (logT B)) : (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebra :=
  IntervalAction.act2 (X.baseKernel_le_main P) (X.e E)

private theorem intervalProjection_map_top (P : AuxiliaryEstimateParameters) {E : Set (logT B)} (hE : MeasurableSet E) :
    Sub.mapEnd (X.intervalProjection2 P E) ⊤ = X.translateWitt P (X.C.cell E) := by
  rw [intervalProjection2, ← IntervalAction.quotient_image_top (X.baseKernel_le_main P), IntervalAction.interval_map_map_action (X.cell_projection_mem_stabilizer P hE) le_rfl,
    show (X.M P).mapEnd (X.e E) = _ from X.map_cell_projection_eq_inter hE (hSetMeasurable P)]
  exact le_antisymm (X.interval_cell_le_of_strip_subset P (hE.inter (hSetMeasurable P)) hE fun _ h => h.1.1)
    (X.interval_cell_le_of_strip_subset P hE (hE.inter (hSetMeasurable P)) fun _ h => ⟨h.1, fun β => ⟨(h.2.1 β).1, (h.2.2 β).1⟩⟩)

private theorem intervalProjection_eq_zero_of_empty (P : AuxiliaryEstimateParameters) {E : Set (logT B)} (hE : MeasurableSet E)
    (h : E ∩ P.boundedStrip ⊆ ∅) : X.intervalProjection2 P E = 0 :=
  EndomorphismTheory.endoMap_top_eq_bot_iff.1 <| by
    rw [X.intervalProjection_map_top P hE]
    exact le_bot_iff.1 ((X.interval_cell_le_of_strip_subset P hE .empty h).trans_eq
      (by rw [X.C.cell_empty]; exact interval_map_bot _ _))

private theorem intervalProjection_inter (P : AuxiliaryEstimateParameters) {E F : Set (logT B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) : X.intervalProjection2 P (E ∩ F) = X.intervalProjection2 P E * X.intervalProjection2 P F := by
  rw [intervalProjection2, intervalProjection2, intervalProjection2, X.cell_projection_spec.2.1 E F hE hF, IntervalAction.arithmeticAction_mul_apply (X.cell_projection_mem_stabilizer P hE) (X.cell_projection_mem_stabilizer P hF)]

private theorem intervalProjection_disjoint_union (P : AuxiliaryEstimateParameters) {E F : Set (logT B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : Disjoint E F) : X.intervalProjection2 P (E ∪ F) = X.intervalProjection2 P E + X.intervalProjection2 P F := by
  rw [intervalProjection2, intervalProjection2, intervalProjection2, X.cell_projection_spec.2.2.1 E F hE hF h, IntervalAction.arithmeticAction_add_apply (X.cell_projection_mem_stabilizer P hE) (X.cell_projection_mem_stabilizer P hF)]

private theorem intervalProjection_eq_of_strip_eq (P : AuxiliaryEstimateParameters) {E F : Set (logT B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.boundedStrip = F ∩ P.boundedStrip) : X.intervalProjection2 P E = X.intervalProjection2 P F := by
  have k : ∀ G, MeasurableSet G → X.intervalProjection2 P G = X.intervalProjection2 P (G ∩ P.boundedStrip) := fun G hG => by
    rw [← add_zero (X.intervalProjection2 P (G ∩ P.boundedStrip)), ← X.intervalProjection_eq_zero_of_empty P (hG.diff (hMeasSet2 P)) fun _ h => h.1.2 h.2,
      ← X.intervalProjection_disjoint_union P (hG.inter (hMeasSet2 P)) (hG.diff (hMeasSet2 P))
        (Set.disjoint_left.2 fun _ a b => b.2 a.2), Set.inter_union_diff]
  rw [k E hE, k F hF, h]

variable (p) in
private def eval2 (P : AuxiliaryEstimateParameters) (D : ℕ) (H : Set (B → ℕ)) : Set (logT B) :=
  {ω | ∃ h ∈ H, ∀ β, dependsOn (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_floor_scaled_coords (D : ℕ) : Measurable fun (ω : logT B) (β : B) => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
  measurable_pi_iff.2 fun _ => Measurable.floor (by fun_prop)

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_weight (D : ℕ) (k : B → ℤ) : MeasurableSet (grading_rep (p := p) D k) :=
  measurable_floor_scaled_coords (p := p) D (MeasurableSet.of_discrete (s := {k' : B → ℤ | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_degree_fiber (P : AuxiliaryEstimateParameters) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet (eval2 p P D H) :=
  measurable_floor_scaled_coords (p := p) D (MeasurableSet.of_discrete
    (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - k β = h β}))

variable (p) in
private def level2 (P : AuxiliaryEstimateParameters) (D : ℕ) (h : B → ℕ) : B → ℤ :=
  fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem degree_fiber_singleton_eq_weight (P : AuxiliaryEstimateParameters) (D : ℕ) (h : B → ℕ) :
    eval2 p P D {h} = grading_rep (p := p) D (level2 p P D h) := by
  ext; simp only [eval2, grading_rep, level2, dependsOn, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  exact forall_congr' fun _ => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem degree_fiber_disjoint (P : AuxiliaryEstimateParameters) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (eval2 p P D H) (eval2 p P D H') :=
  Set.disjoint_left.2 fun _ ⟨a, ha, haEq⟩ ⟨b, hb, hbEq⟩ => Set.disjoint_left.1 h ha
    ((funext fun β => Nat.cast_injective ((haEq β).symm.trans (hbEq β)) : a = b) ▸ hb)

variable (p B) in
private def box (P : AuxiliaryEstimateParameters) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem mem_box_fiber_of_mem_boundedStrip (P : AuxiliaryEstimateParameters) (D : ℕ) {ω : logT B} (hω : ω ∈ P.boundedStrip) :
    ω ∈ eval2 p P D (box B p P D) := by
  have b : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have := hω.1 β; have := hω.2 β; unfold lowerUnit at *
    exact ⟨Int.floor_mono (by gcongr; linarith), Int.floor_mono (by gcongr; linarith)⟩
  refine ⟨fun β => (dependsOn (p := p) P D ω β).toNat,
    Fintype.mem_piFinset.2 fun β => Finset.mem_range.2 ?_, fun β => ?_⟩ <;>
    have := b β <;> (try dsimp only) <;> unfold dependsOn <;> omega

omit [Fact p.Prime] in
private theorem fiber_inter_box_on_boundedStrip (P : AuxiliaryEstimateParameters) (D : ℕ) (H : Set (B → ℕ)) :
    eval2 p P D (H ∩ box B p P D) ∩ P.boundedStrip = eval2 p P D H ∩ P.boundedStrip := by
  ext ω
  refine ⟨fun ⟨⟨h, hh, e⟩, r⟩ => ⟨⟨h, hh.1, e⟩, r⟩, fun ⟨⟨h, hh, e⟩, r⟩ => ⟨?_, r⟩⟩
  obtain ⟨h', hb, e'⟩ := mem_box_fiber_of_mem_boundedStrip P D r
  exact ⟨h, ⟨hh, (funext fun β => Nat.cast_injective ((e β).symm.trans (e' β)) : h = h') ▸ hb⟩, e⟩

private theorem sum_singleton_intervalProjections (P : AuxiliaryEstimateParameters) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.intervalProjection2 P (eval2 p P D {h}) = X.intervalProjection2 P (eval2 p P D s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (X.intervalProjection_eq_zero_of_empty P (measurableSet_degree_fiber P D _) fun _ ⟨⟨_, h, _⟩, _⟩ => by simp at h).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← X.intervalProjection_disjoint_union P (measurableSet_degree_fiber P D _)
      (measurableSet_degree_fiber P D _) (degree_fiber_disjoint P D (Set.disjoint_singleton_left.2 ha))]
    congr 1; ext; simp [eval2, or_and_right, exists_or]

private theorem mem_box_of_projection_ne_zero (P : AuxiliaryEstimateParameters) (D : ℕ) (h : B → ℕ) (ne : X.intervalProjection2 P (eval2 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hb
  refine ne (X.intervalProjection_eq_zero_of_empty P (measurableSet_degree_fiber P D _) ?_)
  rw [← fiber_inter_box_on_boundedStrip, Set.singleton_inter_eq_empty.2 hb]
  exact fun _ ⟨⟨_, h, _⟩, _⟩ => h

private def boxProjections (P : AuxiliaryEstimateParameters) (D : ℕ) : (B → ℕ) →₀ (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebra :=
  Finsupp.onFinset (box B p P D) (fun h => X.intervalProjection2 P (eval2 p P D {h})) (X.mem_box_of_projection_ne_zero P D)

private theorem sum_graded_projections_eq_one (P : AuxiliaryEstimateParameters) (D : ℕ) : (X.boxProjections P D).sum (fun _ f => f) = 1 := by
  rw [boxProjections, Finsupp.onFinset_sum _ fun _ => rfl, X.sum_singleton_intervalProjections,
    X.intervalProjection_eq_of_strip_eq P (measurableSet_degree_fiber P D _) .univ (by
      ext ω; exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨mem_box_fiber_of_mem_boundedStrip P D h.2, h.2⟩⟩),
    intervalProjection2, X.cell_projection_spec.1, IntervalAction.arithmeticAction_one_apply]

private def intervalGrading (P : AuxiliaryEstimateParameters) (D : ℕ) : respectsWeights (X.SquareMatrix P) (B → ℕ) where
  π := X.boxProjections P D
  idem h := (X.intervalProjection_inter P (measurableSet_degree_fiber P D _) (measurableSet_degree_fiber P D _)).symm.trans
    (by rw [Set.inter_self]; rfl)
  trace_zero_on_real_span h h' ne := (X.intervalProjection_inter P (measurableSet_degree_fiber P D _) (measurableSet_degree_fiber P D _)).symm.trans (by
    rw [(degree_fiber_disjoint P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.intervalProjection_eq_zero_of_empty P .empty Set.inter_subset_left)
  total := X.sum_graded_projections_eq_one P D

private theorem intervalGrading_proj_eq (P : AuxiliaryEstimateParameters) (D : ℕ) (h : B → ℕ) :
    (X.intervalGrading P D).π h = IntervalAction.act2 (X.baseKernel_le_main P) (X.e (grading_rep (p := p) D (level2 p P D h))) :=
  congrArg (IntervalAction.act2 (X.baseKernel_le_main P) ∘ X.e) (degree_fiber_singleton_eq_weight P D h)

private theorem intervalGrading_sub_eq (P : AuxiliaryEstimateParameters) (D : ℕ) (H : Set (B → ℕ)) :
    (X.intervalGrading P D).sub2 H = X.translateWitt P (X.C.cell (eval2 p P D H)) := by
  classical
  have e : (X.intervalGrading P D).prob H = ∑ h ∈ box B p P D, if h ∈ H then X.intervalProjection2 P (eval2 p P D {h}) else 0 :=
    Finsupp.onFinset_sum (X.mem_box_of_projection_ne_zero P D) fun _ => ite_self _
  rw [respectsWeights.sub2, e, ← Finset.sum_filter, X.sum_singleton_intervalProjections,
    X.intervalProjection_eq_of_strip_eq P (measurableSet_degree_fiber P D _) (measurableSet_degree_fiber P D H) (by
      rw [← fiber_inter_box_on_boundedStrip P D H]; congr 2; ext; simp [and_comm]),
    X.intervalProjection_map_top P (measurableSet_degree_fiber P D H)]

private theorem exists_graded_interval_action_coeffs (P : AuxiliaryEstimateParameters) {D : ℕ} {F : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → Ω.toSubmoduleModel.endomorphismAlgebra}
    (hF : X.HasGradedPolynomialBlocks D F) (keep : ∀ ξ, F ξ ∈ intervalStabilizer (X.baseKernel P) (X.M P)) :
    ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebra,
      (∀ ξ, IntervalAction.act2 (X.baseKernel_le_main P) (F ξ) = evaluate2 co ξ) ∧
      ∀ I h h', (X.intervalGrading P D).π h' * co I * (X.intervalGrading P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittPolynomials.slotDegree p I β := by
  refine IntervalAction.exists_coeffs_of_block_expansions (X.intervalGrading P D) _ _ fun h h' => ?_
  obtain ⟨co, hw, hWitness⟩ := hF (level2 p P D h) (level2 p P D h')
  have hFamily := fun k => X.cell_projection_mem_stabilizer P (measurableSet_weight (p := p) D k)
  have m : ∀ I, co I ∈ intervalStabilizer (X.baseKernel P) (X.M P) := IntervalAction.map_coeff_mem_of_eval_mem co
    (intervalStabilizer _ _).toSubmodule fun ξ => by
      rw [← hWitness, Subalgebra.mem_toSubmodule]; exact mul_mem (mul_mem (hFamily _) (keep ξ)) (hFamily _)
  refine ⟨co.mapRange (IntervalAction.act2 (X.baseKernel_le_main P)) IntervalAction.arithmeticAction_zero_apply,
    fun I hI β => ?_, fun ξ => ?_⟩
  · have := hw I (Finsupp.support_mapRange hI) β; simp only [level2] at this
    zify; linear_combination (-1 : ℤ) * this
  · rw [X.intervalGrading_proj_eq, X.intervalGrading_proj_eq, ← IntervalAction.arithmeticAction_mul_apply (hFamily _) (keep ξ),
      ← IntervalAction.arithmeticAction_mul_apply (mul_mem (hFamily _) (keep ξ)) (hFamily _), hWitness, IntervalAction.curve_param_map_range_action _ _ m]

private theorem block_eq_zero_of_first_coord_gap {D c : ℕ} {f : Ω.toSubmoduleModel.endomorphismAlgebra} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).mapEnd f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) :
    X.e (grading_rep (p := p) D k') * f * X.e (grading_rep (p := p) D k) = 0 := by
  have hMeasSet3 : ∀ a : ℝ, MeasurableSet {ω : logT B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (by fun_prop)
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  refine EndomorphismTheory.endoMap_top_eq_bot_iff.1 (le_bot_iff.1 ?_)
  rw [Sub.mapEnd_mul, Sub.mapEnd_mul, X.cell_projection_spec.2.2.2.1 _ (measurableSet_weight D k)]
  refine ((Sub.gc_mapEnd_comapEnd _).monotone_l (((Sub.gc_mapEnd_comapEnd f).monotone_l
    (X.cell_mono2 (measurableSet_weight D k) (hMeasSet3 (k β / (p : ℝ) ^ D)) fun ω hω => ?_)).trans
      (hf _))).trans ?_
  · rw [Set.mem_setOf_eq, div_le_iff₀ q, ← hω β]; exact Int.floor_le _
  rw [X.map_cell_projection_eq_inter (measurableSet_weight D k') (hMeasSet3 _), ← X.C.cell_empty]
  refine X.cell_mono2 ((measurableSet_weight D k').inter (hMeasSet3 _)) .empty fun ω ⟨e, l⟩ => ?_
  rw [Set.mem_setOf_eq, ← sub_div, div_le_iff₀ q] at l
  have := Int.le_floor.2 (show ((k β - c : ℤ) : ℝ) ≤ (ω β).1 * (p : ℝ) ^ D by push_cast; exact l)
  rw [e β] at this; omega
end GeometricPoint2

namespace ApproximateWittAction
variable {X : GeometricPoint2 p Ω j κ} {D c : ℕ} (u : ApproximateWittAction X D c) (P : AuxiliaryEstimateParameters)
private theorem mem_interval_stabilizer (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    (u.U ξ).1 ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
  X.mem_stabilizer_of_coord_stability P (u.over2 ξ) fun β a => (u.compat4 ξ β a).le

private theorem inv_mem_interval_stabilizer (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    (u.U ξ)⁻¹.1 ∈ intervalStabilizer (X.baseKernel P) (X.M P) :=
  X.mem_stabilizer_of_coord_stability P (fun F hF => (u.over2 ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.compat4 ξ β a]
    rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]

private def intervalUnit (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : (X.SquareMatrix P).toSubmoduleModel.endomorphismAlgebraˣ :=
  IntervalAction.intervalUnit2 (u.U ξ) (u.mem_interval_stabilizer P ξ) (u.inv_mem_interval_stabilizer P ξ)

private theorem interval_defect_block_eq_zero (ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (h h' : B → ℕ) (β : B)
    (hh : h β + (c + 1) < h' β) :
    (X.intervalGrading P D).π h' * ((u.intervalUnit P ε)⁻¹ * (u.intervalUnit P ξ)⁻¹ * u.intervalUnit P (ξ + ε)).1 * (X.intervalGrading P D).π h = 0 := by
  have w : ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 ∈ intervalStabilizer (X.baseKernel P) (X.M P) := by
    simpa only [Units.val_mul] using mul_mem (mul_mem (u.inv_mem_interval_stabilizer P ε) (u.inv_mem_interval_stabilizer P ξ)) (u.mem_interval_stabilizer P _)
  have : ((u.intervalUnit P ε)⁻¹ * (u.intervalUnit P ξ)⁻¹ * u.intervalUnit P (ξ + ε)).1 =
      IntervalAction.act2 (X.baseKernel_le_main P) ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 := by
    simp only [Units.val_mul]
    rw [IntervalAction.arithmeticAction_mul_apply (mul_mem (u.inv_mem_interval_stabilizer P ε) (u.inv_mem_interval_stabilizer P ξ)) (u.mem_interval_stabilizer P _),
      IntervalAction.arithmeticAction_mul_apply (u.inv_mem_interval_stabilizer P ε) (u.inv_mem_interval_stabilizer P ξ)]; rfl
  rw [X.intervalGrading_proj_eq, X.intervalGrading_proj_eq, this, ← IntervalAction.arithmeticAction_mul_apply (X.cell_projection_mem_stabilizer P (GeometricPoint2.measurableSet_weight D _)) w,
    ← IntervalAction.arithmeticAction_mul_apply (mul_mem (X.cell_projection_mem_stabilizer P (GeometricPoint2.measurableSet_weight D _)) w)
      (X.cell_projection_mem_stabilizer P (GeometricPoint2.measurableSet_weight D _)),
    X.block_eq_zero_of_first_coord_gap (u.valBound2 ξ ε β) (by simp only [GeometricPoint2.level2]; omega), IntervalAction.arithmeticAction_zero_apply]
end ApproximateWittAction

theorem nonempty_interval_dimension_model {X : GeometricPoint2 p Ω j κ} {D c : ℕ} (u : ApproximateWittAction X D c) (P : AuxiliaryEstimateParameters) :
    ∃ w : IntervalDimensionModel (X.SquareMatrix P) j (c + 1),
      (∀ H : Set (B → ℕ),
        w.G.sub2 H = X.translateWitt P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.translateWitt P S).mapEnd (w.U ξ).1 = X.translateWitt P (S.mapEnd (u.U ξ).1) := by
  obtain ⟨co, hcoSpec, hh⟩ := X.exists_graded_interval_action_coeffs P u.poly (u.mem_interval_stabilizer P)
  obtain ⟨coInv, hcoInvSpec, hh'⟩ := X.exists_graded_interval_action_coeffs P u.inv3 (u.inv_mem_interval_stabilizer P)
  exact ⟨⟨X.intervalGrading P D, u.intervalUnit P, Units.ext ((congrArg (fun v : Ω.toSubmoduleModel.endomorphismAlgebraˣ =>
      IntervalAction.act2 (X.baseKernel_le_main P) v.1) u.zero).trans IntervalAction.arithmeticAction_one_apply), co, coInv, hcoSpec, hcoInvSpec,
    fun I h h' ne => ne.elim (hh I h h') (hh' I h h'), u.interval_defect_block_eq_zero P⟩,
    X.intervalGrading_sub_eq P D, fun ξ S hS => IntervalAction.interval_map_map_action (u.mem_interval_stabilizer P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem scaled_reflected_coord_error_lt_one (P : AuxiliaryEstimateParameters) (D : ℕ) {ω : logT B} {β : B} {h : ℕ}
    (e : GeometricPoint2.dependsOn (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) e; push_cast [GeometricPoint2.dependsOn] at this
  have := Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.floor_le ((ω β).1 * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)
  rw [abs_lt, AuxiliaryEstimateParameters.y, sub_mul]; constructor <;> linarith

omit [Fintype B] [DecidableEq B] in
private theorem relativeDimensionGain_mul_pow_eq (D : ℕ) (d : B → ℕ) (β : B) :
    relativeDimensionGain p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold relativeDimensionGain; rw [pow_add]; field_simp

omit [Fintype B] [DecidableEq B] in
private theorem index_le_scaledDegree_mul_add (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) : (h : ℝ) ≤ relativeDimensionGain p j D d β * (p : ℝ) ^ D + c :=
  le_of_mul_le_mul_right (by rw [add_mul, relativeDimensionGain_mul_pow_eq]; exact_mod_cast l)
    (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)

omit [Fintype B] [DecidableEq B] in
private theorem reflected_coord_scaledDegree_bound (P : AuxiliaryEstimateParameters) {D s : ℕ} (hs : s ≤ p ^ D) {ω : logT B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : GeometricPoint2.dependsOn (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - relativeDimensionGain p j D d β| ≤ 2 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  have hOneLePowD : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ p1
  have hOneLePowJ : (1 : ℝ) ≤ (p : ℝ) ^ j β := one_le_pow₀ p1
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hdLe : (d β : ℝ) ≤ h * (p : ℝ) ^ j β + s := by exact_mod_cast l.2
  have a := abs_lt.1 (scaled_reflected_coord_error_lt_one P D e)
  have b1 : (h : ℝ) ≤ relativeDimensionGain p j D d β * (p : ℝ) ^ D := by
    simpa using index_le_scaledDegree_mul_add (c := 0) D (by simpa using l.1)
  have hUpper35 : relativeDimensionGain p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := le_of_mul_le_mul_right
    (by rw [relativeDimensionGain_mul_pow_eq, add_mul]; nlinarith) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

namespace GradedRepresentationLift
variable {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c s : ℕ} {w : IntervalDimensionModel M j c} {η : ℝ} (g : GradedRepresentationLift w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S T h => by
  rw [← inf_eq_left.2 h, g.lift_inf]; exact inf_le_right

omit [Fintype B] in
private theorem lift_bot2 : g.lift ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos ((g.upperBound5 ⊥).trans (by rw [dim_bot, mul_zero]))
end GradedRepresentationLift

private theorem GeometricPoint2.translateWitt_top_eq_top (X : GeometricPoint2 p Ω j κ) (P : AuxiliaryEstimateParameters) : X.translateWitt P ⊤ = ⊤ :=
  top_unique ((IntervalAction.quotient_image_top _).symm.trans_le ((intervalMap _ Unit).mono le_top))

private theorem GeometricPoint2.interval_dim_le_one (X : GeometricPoint2 p Ω j κ) (P : AuxiliaryEstimateParameters) (S : Ω.Sub Unit) : size2 (X.translateWitt P S) ≤ 1 := by
  have t : size2 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.cellUniv, ← val_eq_dim, X.C.valCell _ .univ, X.law, coordinateFamily]; simp
  refine (IntervalAction.val_subquotientMap _ S).trans_le ?_
  linarith [dim_strictMono.monotone (le_top : S ⊓ X.M P ≤ ⊤),
    dim_strictMono.monotone (bot_le : ⊥ ≤ S ⊓ X.baseKernel P), dim_bot (M := Ω) (ι := Unit)]

private theorem indicator_pairing_eq_sum_first (T : Finset B) (ω : logT B) : ratio_scalar_descends (ratIndicator T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [ratio_scalar_descends, ratIndicator, apply_ite, ite_mul, Finset.sum_ite_mem]

section Mod
variable {X : GeometricPoint2 p Ω j κ} {P : AuxiliaryEstimateParameters} {D c s : ℕ} {η : ℝ} {w : IntervalDimensionModel (X.SquareMatrix P) j (c + 1)}
  (g : GradedRepresentationLift w s η) (hw : ∀ H : Set (B → ℕ),
    w.G.sub2 H = X.translateWitt P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_scaledDegree_window (d : B → ℕ) :
    MeasurableSet (P.boundedStrip ∩ {ω : logT B | ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2}) :=
  (GeometricPoint2.hMeasSet2 P).inter (by unfold AuxiliaryEstimateParameters.y; measurability)

include hw
private theorem graded_sub_le_interval_cell {H : Set (B → ℕ)} {F : Set (logT B)} (hF : MeasurableSet F)
    (h : GeometricPoint2.eval2 p P D H ∩ P.boundedStrip ⊆ F) : w.G.sub2 H ≤ X.translateWitt P (X.C.cell F) :=
  (hw H).trans_le (X.interval_cell_le_of_strip_subset P (GeometricPoint2.measurableSet_degree_fiber P D H) hF h)

private theorem grade_le_lift_degree_window (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.sub2 {d} ≤
      g.lift (X.translateWitt P (X.C.cell (P.boundedStrip ∩ {ω | ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2}))) :=
  (g.graded_piece_le_lift d).trans (g.mono (graded_sub_le_interval_cell hw (measurableSet_scaledDegree_window d)
    fun _ ⟨⟨_, l, e⟩, r⟩ => ⟨r, fun β => reflected_coord_scaledDegree_bound P hs (e β) (l β)⟩))

private theorem lift_cell_le_nearby_grades (hs : s ≤ p ^ D) (E : Set (logT B)) (hE : MeasurableSet E) :
    g.lift (X.translateWitt P (X.C.cell E)) ≤
      g.a.G.sub2 {d | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2} := by
  refine (g.mono ?_).trans
    ((g.lift_graded_le {h | ∃ ω ∈ E ∩ P.boundedStrip, ∀ β, GeometricPoint2.dependsOn (p := p) P D ω β = h β}).trans
      (g.a.G.sub_mono_on_support fun d ⟨h, ⟨ω, m, e⟩, l⟩ _ =>
        ⟨ω, m, fun β => reflected_coord_scaledDegree_bound P hs (e β) (l β)⟩))
  rw [hw]
  refine X.interval_cell_le_of_strip_subset P hE (GeometricPoint2.measurableSet_degree_fiber P D _) fun ω m => ?_
  obtain ⟨h, -, e⟩ := GeometricPoint2.mem_box_fiber_of_mem_boundedStrip P D m.2
  exact ⟨h, ⟨ω, m, e⟩, e⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    relativeDimensionGain p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra hlt
  have : P.boundedStrip ∩ {ω : logT B | ∀ β, |P.y ω β - relativeDimensionGain p j D d β| ≤ 2} = ∅ :=
    Set.subset_empty_iff.1 fun ω ⟨r, n⟩ => hlt <| by
      obtain ⟨⟨a1, a2⟩, b1, hUpper35⟩ := And.intro (r.1 β) (r.2 β)
      obtain ⟨c1, c2⟩ := abs_le.1 (n β)
      unfold AuxiliaryEstimateParameters.y lowerUnit at *; linarith
  refine hd (EndomorphismTheory.endoMap_top_eq_bot_iff.1 (le_bot_iff.1 ?_))
  rw [← g.a.G.setProj_singleton, ← respectsWeights.sub2]
  refine (grade_le_lift_degree_window g hw hs d).trans_eq ?_
  rw [this, X.C.cell_empty, show X.translateWitt P ⊥ = ⊥ from interval_map_bot _ _, g.lift_bot2]

private theorem move (u : ApproximateWittAction X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.translateWitt P S).mapEnd (w.U ξ).1 = X.translateWitt P (S.mapEnd (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - relativeDimensionGain p j D d β)) :
    (g.a.G.sub2 {d}).mapEnd (evaluate2 g.a.T (WittPolynomials.integerWittPoint p (PrimeFieldClosure2 p) z)) ≤
      g.lift (X.translateWitt P (X.Y z (ratIndicator T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [X.fix _ _ _ _ fun β => by simp [ratIndicator], X.zero_eq_cell,
      Set.eq_univ_of_forall (s := {ω : logT B | a ≤ ratio_scalar_descends (ratIndicator ∅) 0 ω}) fun ω => by
        simpa [ratio_scalar_descends, ratIndicator] using ha, X.C.cellUniv, X.translateWitt_top_eq_top,
      g.lift_top]
    exact le_top
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hMeasSet : MeasurableSet {ω : logT B | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω} :=
    measurableSet_le measurable_const (by unfold ratio_scalar_descends; fun_prop)
  have incl : GeometricPoint2.eval2 p P D {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ∩ P.boundedStrip ⊆
      P.admissibleRegion ∩ {ω | a + c / (p : ℝ) ^ D ≤ ratio_scalar_descends (ratIndicator T) 0 ω} := fun ω ⟨⟨h, l, e⟩, r⟩ => by
    refine ⟨fun β => ⟨(r.1 β).1, (r.2 β).1⟩, ?_⟩
    have hb : ∀ β, P.A + P.Δ - 3 - relativeDimensionGain p j D d β + 2 ≤ (ω β).1 := fun β => by
      have h1 := (abs_lt.1 (scaled_reflected_coord_error_lt_one P D (e β))).2
      have h2 := index_le_scaledDegree_mul_add D (l β)
      unfold AuxiliaryEstimateParameters.y at h1; push_cast at h2; nlinarith
    have s := Finset.sum_le_sum fun β (_ : β ∈ T) => hb β
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one q).2 (by linarith)
    rw [Set.mem_setOf_eq, indicator_pairing_eq_sum_first]; linarith
  refine (g.move _ d).trans (g.mono (((Sub.gc_mapEnd_comapEnd _).monotone_l
    (graded_sub_le_interval_cell hw ((GeometricPoint2.hSetMeasurable P).inter hMeasSet) incl)).trans ?_))
  rw [hU _ _ (X.cell_mono2 ((GeometricPoint2.hSetMeasurable P).inter hMeasSet) (GeometricPoint2.hSetMeasurable P) Set.inter_subset_left)]
  refine (intervalMap _ Unit).mono (((Sub.gc_mapEnd_comapEnd _).monotone_l ?_).trans
    ((u.pt z T _).trans_eq (by rw [add_sub_cancel_right])))
  rw [X.zero_eq_cell]; exact X.cell_mono2 ((GeometricPoint2.hSetMeasurable P).inter hMeasSet) hMeasSet Set.inter_subset_right
end Mod

theorem eventually_nonempty_geometric_lift (X : GeometricPoint2 p Ω j κ) {P : AuxiliaryEstimateParameters} (hP : P.withinBounds j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (ApproximateWittAction X D c) → Nonempty (AsympMonotone X P D) := by
  have hDeltaPos : 0 < P.Δ := pos_of_mul_pos_right (by linarith [hP.hundred_le_lam]) hP.ε_pos.le
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) :=
    mul_pos (pow_pos hP.ε_pos 2) (mul_pos hP.r_pos (pow_pos hDeltaPos _))
  obtain ⟨s, hs⟩ := exists_uniform_interval_model_bound (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop (max s (c + 2))] with D hD ⟨u⟩
  have hq : D < p ^ D := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs' : s ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := nonempty_interval_dimension_model u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift := fun S => g.lift (X.translateWitt P S)
    mono := g.mono.comp (intervalMap _ Unit).mono
    lift_inf := fun S S' h => by
      rw [show X.translateWitt P (S ⊓ S') = X.translateWitt P S ⊓ X.translateWitt P S' from
        quotient_inf_of_le (X.baseKernel_le_main P) (by rw [Sub.pow_unit]; exact h), g.lift_inf]
    liftEq := fun S => congrArg g.lift (IntervalAction.interval_map_inf_sup_eq _ S)
    lift_top := by simp only [X.translateWitt_top_eq_top, g.lift_top]
    lowerBound5 := fun S => (IntervalAction.val_subquotientMap _ S).symm.trans_le (g.lowerBound5 _)
    upperBound5 := fun S => (g.upperBound5 _).trans (by
      rw [← IntervalAction.val_subquotientMap (X.baseKernel_le_main P) S]; nlinarith [X.interval_dim_le_one P S])
    top := top g hw hs'
    singleton_le_lift_cell := grade_le_lift_degree_window g hw hs'
    lift_cell_le_sub := lift_cell_le_nearby_grades g hw hs'
    move := move g hw u (by omega) hU }⟩

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate

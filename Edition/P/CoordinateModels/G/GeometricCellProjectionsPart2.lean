/- Reading edition
Shows projections attached to measurable cells are idempotent and complementary, commute
with maps stabilizing both cells, arise from indicator functional calculus, multiply over
intersections, and relate coordinate half-line cells to filtration steps.
-/

module

public import P.CoordinateModels.F.FloorBoxGradingOnIntervalQuotients
public import P.CoordinateModels.C.CommutingOverGradedReps

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open AuxiliaryTheory.PrimeCoordinates

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}

namespace GeometricPoint2
variable (X : GeometricPoint2 p Ω j κ) {E : Set (logT B)}

theorem cell_proj_idempotent (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.cell_projection_spec.2.1 E E hE hE, Set.inter_self]

theorem endoRange_cell_proj (hE : MeasurableSet E) : endoRange (X.e E) = X.C.cell E := X.cell_projection_spec.2.2.2.1 E hE

private theorem one_sub_proj_eq_proj_compl (hE : MeasurableSet E) : 1 - X.e E = X.e Eᶜ := by
  rw [sub_eq_iff_eq_add', ← X.cell_projection_spec.2.2.1 E Eᶜ hE hE.compl disjoint_compl_right,
    Set.union_compl_self, X.cell_projection_spec.1]

theorem endoRange_one_sub_cell_proj (hE : MeasurableSet E) : endoRange (1 - X.e E) = X.C.cell Eᶜ := by
  rw [X.one_sub_proj_eq_proj_compl hE, X.endoRange_cell_proj hE.compl]

theorem commute_cell_proj_of_stab (hE : MeasurableSet E) {φ : Compatibility Ω} (h : Stab φ (X.C.cell E))
    (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commute_of_stab_compl_ranges (X.cell_proj_idempotent hE) (by rwa [X.endoRange_cell_proj hE]) (by rwa [X.endoRange_one_sub_cell_proj hE])

theorem cell_proj_eq_indicator_operator (hE : MeasurableSet E) : X.e E = funCalc X.C (E.indicator 1) := by
  have im : ∀ F, MeasurableSet F → endoRange (funCalc X.C (F.indicator 1)) = X.C.cell F :=
    fun F hF => (endoRange_funCalc (.indicator3 hF)).trans (congrArg _ (Set.ext fun ω => by
      simp [Set.indicator_apply]))
  refine SubmoduleModel.projector_eq_of_ranges_eq (X.cell_proj_idempotent hE) ?_ ((X.endoRange_cell_proj hE).trans (im E hE).symm) ?_
  · rw [← funCalc_mul (.indicator3 hE) (.indicator3 hE), ← Set.inter_indicator_one, Set.inter_self]
  · have : funCalc X.C (E.indicator 1) + funCalc X.C (Eᶜ.indicator 1) = 1 := by
      rw [← funCalc_add (.indicator3 hE) (.indicator3 hE.compl), Set.indicator_self_add_compl, funCalc_one]
    rw [sub_eq_of_eq_add' this.symm]
    exact (X.endoRange_one_sub_cell_proj hE).trans (im _ hE.compl).symm

theorem cell_proj_list_inter {σ : Type} {F : σ → Set (logT B)} (hF : ∀ β, MeasurableSet (F β))
    (l : List σ) : X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.cell_projection_spec.1
  | cons β l ih =>
    have hm : MeasurableSet {ω | ∀ γ ∈ l, ω ∈ F γ} := by
      convert MeasurableSet.biInter l.finite_toSet.countable fun γ _ => hF γ using 1
      ext; simp
    simp only [List.forall_mem_cons, Set.setOf_and, Set.setOf_mem_eq, X.cell_projection_spec.2.1 _ _ (hF β) hm,
      ih, List.map_cons, List.prod_cons]

theorem gaussian_coordinate_mem_L2 (β : B) : IsL2Measurable X.C fun ω => (ω β).1 := by
  refine ⟨(measurable_pi_apply β).fst, ?_⟩
  rw [X.law]
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst)
    |>.comp_measurePreserving (measurePreserving_eval _ β)

theorem weight_cell_proj_of_coord_steps {N : B → GradingRep Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (down2 : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).down2.step a) (D : ℕ) (k : B → ℤ) :
    X.e (grading_rep (p := p) D k) = orderedProd fun β => (N β).prob p D (k β) := by
  have hf : Measurable (scaledFloor p D) := (measurable_id.mul_const _).floor
  have hF : ∀ β, MeasurableSet {ω : logT B | scaledFloor p D (ω β).1 = k β} :=
    fun β => (hf.comp (measurable_pi_apply β).fst) (measurableSet_singleton _)
  have pr : ∀ β, (N β).prob p D (k β) = X.e {ω | scaledFloor p D (ω β).1 = k β} := fun β => by
    rw [← ofL2_eq (X.gaussian_coordinate_mem_L2 β) (up β) (down2 β), GradingRep.prob,
      ofL2_calc _ (.indicator3 (measurableSet_eq_fun hf measurable_const)), X.cell_proj_eq_indicator_operator (hF β)]
    rfl
  simp only [orderedProd, pr, ← X.cell_proj_list_inter hF]
  congr 1
  ext
  simp [grading_rep, scaledFloor]
end GeometricPoint2

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate

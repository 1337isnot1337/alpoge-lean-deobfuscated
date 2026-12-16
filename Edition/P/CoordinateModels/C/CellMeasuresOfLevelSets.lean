/- Reading edition
Use stability under finite unions and intersections to shift the level sets
while fixing the ambient and exceptional cells. Gaussian measures give the
dimensions of the shifted levels and a simplex estimate bounds the gap.
-/

module

public import P.CoordinateModels.P.PolynomialsMappingLeadingSpaces

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison
open FiniteRankModel SubmoduleModel

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] {C : MeasureLattice Ω L} {g : L ≃o L}
variable (C g) in
def isFixedCell (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem isFixedCell.inter2 {E F : Set Ω} (hE : isFixedCell C g E) (hF : isFixedCell C g F) : isFixedCell C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cellInter E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem isFixedCell.union2 {E F : Set Ω} (hE : isFixedCell C g E) (hF : isFixedCell C g F) : isFixedCell C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cellUnion E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem isFixedCell.iInter2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, isFixedCell C g (E β)) : isFixedCell C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.cellUniv, g.map_top]⟩ (fun _ a _ b => a.inter2 b)
    fun β _ => h β
theorem isFixedCell.finite_iUnion {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, isFixedCell C g (E β)) :
    isFixedCell C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.cell_empty, g.map_bot]⟩ (fun _ a _ b => a.union2 b)
    fun β _ => h β
end Fixed

section OrthogonalSetup
variable {B : Type} [Fintype B] [DecidableEq B]
theorem weightedSum_single_single_eq_coordSum (β : B) (ω : SampleSpace B) : weightedGaussianCoordSum (Pi.single β 1) (Pi.single β 1) ω =
    coordSum ω β := by
  rw [weightedGaussianCoordSum, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [coordSum]
theorem weightedSum_zero_single_eq_snd (β : B) (ω : SampleSpace B) : weightedGaussianCoordSum 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [weightedGaussianCoordSum, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem weightedSum_zero_left_eq_sum (t : B → ℝ≥0) (ω : SampleSpace B) : weightedGaussianCoordSum 0 t ω = ∑ β,
    t β * (ω β).2 := by simp [weightedGaussianCoordSum]
omit [DecidableEq B] in
theorem weightedSum_zero_right_eq_sum (s : B → ℝ≥0) (ω : SampleSpace B) : weightedGaussianCoordSum s 0 ω = ∑ β,
    s β * (ω β).1 := by simp [weightedGaussianCoordSum]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} (X :
    GeometricPoint2 p Ω j κ) (P : StripData)

theorem exists_dim_preserving_shift (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, relativeDimension (g S) = relativeDimension S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.exceptionalCell P) = X.exceptionalCell P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → isFixedCell X.C g {ω | c ≤ weightedGaussianCoordSum s t ω} := fun s t c h =>
    ⟨measurableSet_weightedSum_ge s t c, by rw [← X.zero_eq_cell, hg, X.fix z s t c h]⟩
  have v : ∀ β c, isFixedCell X.C g {ω | c ≤ coordSum ω β} := fun β c => by
    simpa only [weightedSum_single_single_eq_coordSum] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, isFixedCell X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [weightedSum_zero_single_eq_snd] using level 0 (Pi.single β 1) 0 zero_le
  have sum : isFixedCell X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [weightedSum_zero_left_eq_sum] using level 0 1 P.N zero_le
  have M : isFixedCell X.C g P.admissibleRegion := by
    rw [StripData.admissibleRegion, Set.ofPred_forall]
    exact .iInter2 fun β => (v β P.A).inter2 (x β)
  have out : isFixedCell X.C g {ω | ∃ β, P.A + P.Δ ≤ coordSum ω β} := by
    rw [Set.ofPred_exists]
    exact .finite_iUnion fun β => v β _
  exact ⟨g, len, hg, M.2, (M.inter2 (out.union2 sum)).2⟩

theorem dim_cell_eq_measure {E : Set (SampleSpace B)} (hE : MeasurableSet E) : relativeDimension (X.C.cell E) =
    (gaussianProductMeasure j κ).real E := by
  rw [← X.law]
  exact X.C.valCell E hE

theorem dim_level_set_eq_measure (s t : B → ℝ≥0) (c : ℝ) :
    relativeDimension (X.M P ⊓ X.Y 0 s t c ⊔ X.exceptionalCell P) = (gaussianProductMeasure j κ).real (P.admissibleRegion ∩
        {ω | c ≤ weightedGaussianCoordSum s t ω} ∪ P.exceptionalRegion) := by
  have inter := P.measurableSet_lower_region.inter (measurableSet_weightedSum_ge s t c)
  rw [← dim_cell_eq_measure X (inter.union P.measurableSet_boundary_region),
      X.C.cellUnion _ _ inter P.measurableSet_boundary_region,
    X.C.cellInter _ _ P.measurableSet_lower_region (measurableSet_weightedSum_ge s t c), X.zero_eq_cell]
  rfl

theorem dim_shifted_level_set_eq_measure (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    relativeDimension (X.M P ⊓ X.Y z s t c ⊔ X.exceptionalCell P) = (gaussianProductMeasure j κ).real (P.admissibleRegion ∩
        {ω | c ≤ weightedGaussianCoordSum s t ω} ∪ P.exceptionalRegion) := by
  obtain ⟨g, len, hg, hM, hO⟩ := exists_dim_preserving_shift X P z
  rw [← dim_level_set_eq_measure X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.exceptionalCell P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem mem_good_of_not_bad {ω : SampleSpace B} (h : ω ∈ P.admissibleRegion) (h' : ω ∉ P.exceptionalRegion) :
    ω ∈ P.sumStrip ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem dim_indicator_level_gap_le (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    relativeDimension (X.M P ⊓ X.Y z (finsetIndicator T) 0 (T.card * P.A - θ) ⊔ X.exceptionalCell P) - relativeDimension (X.exceptionalCell P) ≤
      (gaussianProductMeasure j κ).real (P.secondCoordSlice (weightedSimplex (fun β => finsetIndicator T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [dim_shifted_level_set_eq_measure, GeometricPoint2.exceptionalCell,
      dim_cell_eq_measure X P.measurableSet_boundary_region, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.exceptionalRegion
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := mem_good_of_not_bad P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, weightedSum_zero_right_eq_sum, sum_indicator_mul_eq] at hω
  have hSumBound := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [coordSum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSumBound
  rw [sum_indicator_mul_eq]
  linarith

theorem dim_second_level_gap_le (t : B → ℝ≥0) (γ : ℝ) : relativeDimension (X.M P ⊓ X.Y 0 0 t γ ⊔ X.exceptionalCell P) - relativeDimension (X.exceptionalCell P) ≤
    X.relativeMass P - (gaussianProductMeasure j κ).real (P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N)) := by
  have le : X.exceptionalCell P ≤ X.M P :=
    X.C.cell_mono_ae P.measurableSet_boundary_region P.measurableSet_lower_region Set.inter_subset_left.eventuallyLE
  have hDisjoint : Disjoint (P.admissibleRegion ∩ {ω | γ ≤ weightedGaussianCoordSum 0 t ω} ∪ P.exceptionalRegion)
      (P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, weightedSum_zero_left_eq_sum] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.admissibleRegion ∩ {ω | γ ≤ weightedGaussianCoordSum 0 t ω} ∪ P.exceptionalRegion ∪
      P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N) ⊆ P.admissibleRegion :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := gaussianProductMeasure j κ) sub
  rw [measureReal_union hDisjoint (P.measurableSet_second_slice (measurableSet_weightedSimplex _ _ _))] at add
  rw [dim_shifted_level_set_eq_measure, GeometricPoint2.relativeMass, ValuedLattice.rel, inf_eq_right.2 le,
      val_eq_dim, val_eq_dim, GeometricPoint2.M, dim_cell_eq_measure X P.measurableSet_lower_region]
  linarith
end OrthogonalSetup

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison

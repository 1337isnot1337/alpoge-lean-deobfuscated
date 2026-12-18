/- Reading edition
Shows fixed measurable cells are closed under finite intersections and unions, evaluates
linear coordinate sums, and identifies dimensions of threshold subspaces with Gaussian
measures of admissible regions, bounding their gains by slice masses.
-/

module

public import P.CoordinateModels.P.PolynomialsMappingIntoSubspace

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
theorem isFixedCell.inter2 {E F : Set Ω} (hE : isFixedCell C g E) (hF : isFixedCell C g F) :
    isFixedCell C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.cellInter _ _ hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem isFixedCell.union2 {E F : Set Ω} (hE : isFixedCell C g E) (hF : isFixedCell C g F) :
    isFixedCell C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.cellUnion _ _ hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem isFixedCell.iInter2 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, isFixedCell C g (E β)) :
    isFixedCell C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by simp [C.cellUniv]⟩ (fun _ ha _ hb => ha.inter2 hb)
    fun β _ => h β
theorem isFixedCell.indicator_iUnion {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, isFixedCell C g (E β)) :
    isFixedCell C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by simp [C.cell_empty]⟩ (fun _ ha _ hb => ha.union2 hb)
    fun β _ => h β
end Fixed

section FiniteIndex3
variable {B : Type} [Fintype B] [DecidableEq B]
theorem ratio_single_single_eq_lower_unit (β : B) (ω : logT B) :
    ratio_scalar_descends (Pi.single β 1) (Pi.single β 1) ω = lowerUnit ω β := by
  rw [ratio_scalar_descends, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [lowerUnit]
theorem ratio_zero_single_eq_snd (β : B) (ω : logT B) : ratio_scalar_descends 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [ratio_scalar_descends, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
omit [DecidableEq B] in
theorem ratio_zero_left_eq_sum (t : B → ℝ≥0) (ω : logT B) : ratio_scalar_descends 0 t ω = ∑ β, t β * (ω β).2 := by
  simp [ratio_scalar_descends]
omit [DecidableEq B] in
theorem ratio_zero_right_eq_sum (s : B → ℝ≥0) (ω : logT B) : ratio_scalar_descends s 0 ω = ∑ β, s β * (ω β).1 := by
  simp [ratio_scalar_descends]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ} (X : GeometricPoint2 p Ω j κ)
  (P : AuxiliaryEstimateParameters)

theorem exists_dim_preserving_shift (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, size2 (g S) = size2 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.CoordPolynomial P) = X.CoordPolynomial P := by
  obtain ⟨g, hlg, hY⟩ := X.move z
  have hfix : ∀ s t c, s ≤ t → isFixedCell X.C g {ω | c ≤ ratio_scalar_descends s t ω} := fun s t c hst =>
    ⟨measurable_set_ratio_ge s t c, by rw [← X.zero_eq_cell, hY, X.fix z s t c hst]⟩
  have hLevelSet : ∀ c β, isFixedCell X.C g {ω | c ≤ lowerUnit ω β} := fun c β => by
    simpa only [ratio_single_single_eq_lower_unit] using hfix (Pi.single β 1) (Pi.single β 1) c le_rfl
  have hx : ∀ β, isFixedCell X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [ratio_zero_single_eq_snd] using hfix 0 (Pi.single β 1) 0 zero_le
  have hn : isFixedCell X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [ratio_zero_left_eq_sum] using hfix 0 1 P.N zero_le
  have hFixed61 : isFixedCell X.C g P.admissibleRegion := by
    convert isFixedCell.iInter2 fun β => (hLevelSet P.A β).inter2 (hx β) using 1
    ext ω
    simp [AuxiliaryEstimateParameters.admissibleRegion]
  have hFixedShift : isFixedCell X.C g P.exceptionalRegion := by
    convert hFixed61.inter2 ((isFixedCell.indicator_iUnion fun β => hLevelSet (P.A + P.Δ) β).union2 hn) using 1
    ext ω
    simp [AuxiliaryEstimateParameters.exceptionalRegion]
  exact ⟨g, hlg, hY, hFixed61.2, hFixedShift.2⟩

theorem measure_interval_projection_sub_low {E : Set (logT B)} (hE : MeasurableSet E) : size2 (X.C.cell E) = (coordinateFamily j κ).real E := by
  rw [← val_eq_dim, X.C.valCell E hE, X.law]

theorem dim_shifted_level_set_eq_measure (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    size2 (X.M P ⊓ X.Y z s t c ⊔ X.CoordPolynomial P) =
      (coordinateFamily j κ).real (P.admissibleRegion ∩ {ω | c ≤ ratio_scalar_descends s t ω} ∪ P.exceptionalRegion) := by
  obtain ⟨g, hlg, hY, hM, hO⟩ := exists_dim_preserving_shift X P z
  have hFixed61 := P.measurableSet_lower_region (B := B)
  have hL := measurable_set_ratio_ge s t c
  rw [← hY, ← hM, ← hO, ← g.map_inf, ← g.map_sup, hlg, X.zero_eq_cell, GeometricPoint2.M, GeometricPoint2.CoordPolynomial,
    ← X.C.cellInter _ _ hFixed61 hL,
    ← X.C.cellUnion _ _ (hFixed61.inter hL) P.measurableSet_boundary_region,
    measure_interval_projection_sub_low X ((hFixed61.inter hL).union P.measurableSet_boundary_region)]

omit [DecidableEq B] in
theorem mem_good_of_not_bad {ω : logT B} (h : ω ∈ P.admissibleRegion) (h' : ω ∉ P.exceptionalRegion) :
    ω ∈ P.sumStrip ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  simp only [AuxiliaryEstimateParameters.exceptionalRegion, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, not_and, not_or,
    not_exists, not_le] at h'
  obtain ⟨h1, h2⟩ := h' h
  exact ⟨fun β => ⟨(h β).1, h1 β⟩, fun β => (h β).2, h2⟩

theorem dim_indicator_level_gap_le (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    size2 (X.M P ⊓ X.Y z (ratIndicator T) 0 (T.card * P.A - θ) ⊔ X.CoordPolynomial P) - size2 (X.CoordPolynomial P) ≤
      (coordinateFamily j κ).real (P.secondCoordSlice (weightedSimplex (fun β => ratIndicator T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [dim_shifted_level_set_eq_measure, GeometricPoint2.CoordPolynomial, measure_interval_projection_sub_low X P.measurableSet_boundary_region, sub_le_iff_le_add]
  refine (measureReal_mono fun ω hω => or_iff_not_imp_right.2 fun hO => ?_).trans
    (measureReal_union_le _ _)
  obtain ⟨hM, hc⟩ := hω.resolve_right hO
  obtain ⟨hMeasurable2, hx, hN⟩ := mem_good_of_not_bad P hM hO
  refine ⟨hMeasurable2, hx, hN, ?_⟩
  have hz := ratio_zero_right_eq_sum (ratIndicator T) ω
  show ∑ β, (ratIndicator T β : ℝ) * (ω β).2 ≤ _
  rw [sum_indicator_mul_eq] at hz ⊢
  have hs := T.sum_le_card_nsmul (fun β => (ω β).1 + (ω β).2) _
    fun β _ => (hMeasurable2 β).2.le
  rw [Finset.sum_add_distrib, nsmul_eq_mul, mul_add] at hs
  have hT : (T.card : ℝ) ≤ Fintype.card B := by exact_mod_cast T.card_le_univ
  linarith [mul_le_mul_of_nonneg_right hT hΔ, hc.out]

theorem dim_second_level_gap_le (t : B → ℝ≥0) (γ : ℝ) :
    size2 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.CoordPolynomial P) - size2 (X.CoordPolynomial P) ≤
      X.relativeMass P - (coordinateFamily j κ).real (P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N)) := by
  have hFixed61 := P.measurableSet_lower_region (B := B)
  have hFixedShift := P.measurableSet_boundary_region (B := B)
  rw [dim_shifted_level_set_eq_measure, GeometricPoint2.relativeMass, ValuedLattice.rel, GeometricPoint2.M, GeometricPoint2.CoordPolynomial, ← X.C.cellInter _ _ hFixed61 hFixedShift,
    Set.inter_eq_right.2 (fun _ h => h.1 : P.exceptionalRegion ⊆ _), val_eq_dim, val_eq_dim, measure_interval_projection_sub_low X hFixedShift,
    measure_interval_projection_sub_low X hFixed61]
  set R := P.admissibleRegion ∩ {ω | γ ≤ ratio_scalar_descends 0 t ω} ∪ P.exceptionalRegion
  set K := P.secondCoordSlice (weightedSimplex (fun β => t β) (γ - 1) P.N)
  have hdisj : Disjoint R K := Set.disjoint_left.2 fun ω h1 h2 => by
    obtain ⟨hMeasurable2, -, hN, hs⟩ := h2
    rcases h1 with ⟨-, hγ⟩ | ⟨-, ⟨β, hβ⟩ | hβ⟩
    · linarith [ratio_zero_left_eq_sum t ω, hγ.out]
    · linarith [(hMeasurable2 β).2, hβ]
    · linarith [hβ.out]
  have hsub : R ∪ K ⊆ P.admissibleRegion := Set.union_subset
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    fun ω h β => ⟨(h.1 β).1, h.2.1 β⟩
  have hK := P.measurableSet_second_slice (measurableSet_weightedSimplex (fun β => (t β : ℝ)) (γ - 1) P.N)
  have h1 := measureReal_union (μ := coordinateFamily j κ) hdisj hK
  have h2 := measureReal_mono (μ := coordinateFamily j κ) hsub
  linarith
end FiniteIndex3

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison

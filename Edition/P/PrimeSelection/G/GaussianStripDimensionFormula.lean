/- Reading edition
Compute dimension differences as Gaussian measures of translated cells.
Injectivity of the unit action and a bound on a slab give pointBoundReduction.
-/

import P.PrimeSelection.U.UniformLengthBoundAssembly
import P.Auxiliary.E.EndomorphismGraphsAndRankCompleteness
import P.CoordinateModels.C.CellMeasuresOfLevelSets

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 SampleSpace GeometricPoint2 StripData weightedGaussianCoordSum finsetIndicator gaussianProductMeasure coordSum coordLevel coordinatesOverSlots)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.WeightedRegionComparison (isFixedCell measurableSet_weightedSum_ge weightedSum_zero_right_eq_sum
  weightedSum_zero_single_eq_snd weightedSum_single_single_eq_coordSum dim_cell_eq_measure sum_indicator_mul_eq)

section Sets
variable {B : Type}

private theorem admissible_diff_strip_eq (P : StripData) : P.admissibleRegion \ P.boundedStrip = P.admissibleRegion ∩
    ((⋃ β : B, {ω : SampleSpace B | P.A + P.Δ ≤ coordSum ω β}) ∪ ⋃ β : B, {ω : SampleSpace B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [StripData.admissibleRegion, StripData.boundedStrip, StripData.sumStrip, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨hLowerStrip, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (hLowerStrip β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem bounded_strip_subset_admissible (P : StripData) : (P.boundedStrip : Set (SampleSpace B)) ⊆ P.admissibleRegion :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section OrthogonalSetup
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : ℝ}

private theorem exists_translation_order_iso (X : GeometricPoint2 p Ω j κ) (P : StripData) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, relativeDimension (g S) = relativeDimension S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.baseKernel P) = X.baseKernel P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → isFixedCell X.C g {ω | c ≤ weightedGaussianCoordSum s t ω} := fun s t c h =>
    ⟨measurableSet_weightedSum_ge s t c, by rw [← X.zero_eq_cell, hg, X.fix z s t c h]⟩
  have v : ∀ β c, isFixedCell X.C g {ω | c ≤ coordSum ω β} := fun β c => by
    simpa only [weightedSum_single_single_eq_coordSum] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, isFixedCell X.C g {ω : SampleSpace B | c ≤ (ω β).2} := fun β c => by
    simpa only [weightedSum_zero_single_eq_snd] using level 0 (Pi.single β 1) c zero_le
  have M : isFixedCell X.C g P.admissibleRegion := by
    have : P.admissibleRegion = ⋂ β : B, ({ω : SampleSpace B | P.A ≤ coordSum ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [StripData.admissibleRegion]
    rw [this]
    exact .iInter2 fun β => (v β P.A).inter2 (x β 0)
  have K : isFixedCell X.C g (P.admissibleRegion \ P.boundedStrip) := by
    rw [admissible_diff_strip_eq]
    exact M.inter2 ((isFixedCell.finite_iUnion fun β => v β _).union2 (isFixedCell.finite_iUnion fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem cell_dim_diff_eq_strip_measure (X : GeometricPoint2 p Ω j κ) (P : StripData) {E : Set (SampleSpace B)}
    (hE : MeasurableSet E) :
    relativeDimension (X.C.cell E ⊓ X.M P) - relativeDimension (X.C.cell E ⊓ X.baseKernel P) = (gaussianProductMeasure j κ).real (E ∩ P.boundedStrip) := by
  have hM := P.measurableSet_lower_region (B := B)
  have hK := hM.diff (P.measurableSet_truncated_strip (B := B))
  rw [GeometricPoint2.M, GeometricPoint2.baseKernel, ← X.C.cellInter _ _ hE hM, ← X.C.cellInter _ _ hE hK,
    dim_cell_eq_measure X (hE.inter hM), dim_cell_eq_measure X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (bounded_strip_subset_admissible P))
      (hE.inter P.measurableSet_truncated_strip)]
  ring

private theorem translated_dim_diff_eq_strip_measure (X : GeometricPoint2 p Ω j κ) (P : StripData) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    relativeDimension (X.Y z s t c ⊓ X.M P) - relativeDimension (X.Y z s t c ⊓ X.baseKernel P) =
      (gaussianProductMeasure j κ).real ({ω | c ≤ weightedGaussianCoordSum s t ω} ∩ P.boundedStrip) := by
  obtain ⟨g, len, hg, hM, hK⟩ := exists_translation_order_iso X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.zero_eq_cell]
  exact cell_dim_diff_eq_strip_measure X P (measurableSet_weightedSum_ge s t c)
end OrthogonalSetup

private theorem injective_of_isUnit {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)}
    {f : M.toSubmoduleModel.endomorphismAlgebra} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.toSubmoduleModel.endomorphismAlgebra).1) fun x => ?_
  calc (↑u⁻¹ : M.toSubmoduleModel.endomorphismAlgebra).1 ((u : M.toSubmoduleModel.endomorphismAlgebra).1 x)
      = ((↑u⁻¹ * ↑u : M.toSubmoduleModel.endomorphismAlgebra)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem liftThresholdBounds : pointBoundReduction := by
  intro _ shift len slabMeasureBound hPolyBounds p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (CoordinateModels.WittPolynomials.CoordIndex dep)
  set P := scaledStripData b n a e σ
  obtain ⟨hKernelLePoly, hPolyLeM, -⟩ := hPolyBounds p ι dep n a e σ S
  have hKM : S.X.baseKernel P ≤ S.X.M P := hKernelLePoly.trans hPolyLeM
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    injective_of_isUnit ((shift p ι dep S.Z.toGradedWittAction).2 _ (hd.constantCoeff_e_eq_one z))
  set U := coordinatesOverSlots dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (CoordinateModels.WittPolynomials.CoordIndex dep → ℕ) :=
    {t | ∑ β ∈ U, (scaledCoord2 p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (finsetIndicator U) 0 c
  have hQ : (S.Z.G.sub2 H).mapEnd f ≤ S.Z.L.lift Y := by
    refine (Sub.gc_mapEnd_comapEnd f).l_le (S.Z.G.sub_le_of_singleton_le fun t ht => (Sub.gc_mapEnd_comapEnd f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - scaledCoord2 p t β) +
        ∑ β ∈ U, (scaledCoord2 p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (scaledCoord2 p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have hLiftYLe : S.Z.L.lift Y ≤ S.Z.L.lift (constraintSubmodule S.X.toGeometricPoint2 P (.t z T θ)) := by
    rw [← S.Z.L.liftEq Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le hKernelLePoly)
  simp only [PointedWittLift.transportModel, constraintSubmodule]
  refine ⟨sup_le (hQ.trans hLiftYLe) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (coordLevel dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toGeometricPoint2 P S.Z.G (scaledCoord2 p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.baseKernel P) (S.X.exceptionalCell P) (sup_le inf_le_right hKM)).1 le_sup_right hKernelLePoly hPolyLeM).2
  have join : Y ⊓ S.X.M P ⊔ S.X.baseKernel P ⊔ S.X.exceptionalCell P = S.X.M P ⊓ Y ⊔ S.X.exceptionalCell P := by
    rw [sup_assoc, sup_eq_right.2 hKernelLePoly, inf_comm]
  rw [join, S.Z.L.liftEq] at two
  have hLengthYUpper := (S.Z.L.length Y).2
  have hIndicatorEstimate := translated_dim_diff_eq_strip_measure S.X.toGeometricPoint2 P (fun β => z β.1.1) (finsetIndicator U) 0 c
  set E' := {ω : SampleSpace (CoordinateModels.WittPolynomials.CoordIndex dep) | c + 9 * U.card ≤ weightedGaussianCoordSum (finsetIndicator U) 0 ω}
  have mE' : MeasurableSet E' := measurableSet_weightedSum_ge _ _ _
  have hCellLengthLower := (S.Z.L.length (S.X.C.cell E')).1
  have hCellEstimate := cell_dim_diff_eq_strip_measure S.X.toGeometricPoint2 P mE'
  have hIndicatorRatioEqSum : ∀ ω : SampleSpace (CoordinateModels.WittPolynomials.CoordIndex dep), weightedGaussianCoordSum (finsetIndicator U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [weightedSum_zero_right_eq_sum, sum_indicator_mul_eq]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.sub2 H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.sub_mono_on_support fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, hOmegaCondition⟩ := ht
    have hCAddNineCardLeSum : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← hIndicatorRatioEqSum]; exact hω
    have hCoordUpperBound : ∀ β ∈ U, scaledCoord2 p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (hOmegaCondition β)).1
      simp only [StripData.y] at this
      linarith
    have total := Finset.sum_le_sum hCoordUpperBound
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (scaledCoord2 p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have hSubInvariant : relativeDimension ((S.Z.G.sub2 H).mapEnd f) = relativeDimension (S.Z.G.sub2 H) :=
    EndomorphismTheory.dim_endo_map_of_injective inj _
  have hSubConsequence := dim_mono hsub
  have hSlabMeasure := slabMeasureBound _ (coordLevel dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ weightedGaussianCoordSum (finsetIndicator U) 0 ω} ∩ P.boundedStrip ⊆ (E' ∩ P.boundedStrip) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ weightedGaussianCoordSum (finsetIndicator U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have hCLeRatio : c ≤ weightedGaussianCoordSum (finsetIndicator U) 0 ω := hω
      rw [hIndicatorRatioEqSum] at hCLeRatio deep
      exact .inr ⟨hCLeRatio, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := gaussianProductMeasure (coordLevel dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hLiftProperty := ValuedLattice.rel_triangle (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.exceptionalCell P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.exceptionalCell P)) ((S.Z.G.sub2 H).mapEnd f ⊔ S.Z.L.lift (S.X.exceptionalCell P))
  have sup := ValuedLattice.rel_sup_le (S.Z.L.lift Y) ((S.Z.G.sub2 H).mapEnd f) (S.Z.L.lift (S.X.exceptionalCell P))
  have hLiftRelEq : ValuedLattice.rel (S.Z.L.lift Y) ((S.Z.G.sub2 H).mapEnd f) =
      relativeDimension (S.Z.L.lift Y) - relativeDimension ((S.Z.G.sub2 H).mapEnd f) := by
    rw [ValuedLattice.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end ArithmeticCore.PrimeBounds

/- Reading edition
Builds a frame from an invertible matrix over ZMod p acting on finitely supported
sequences, and shows tangent cone sums are unchanged when digit coordinates are
transformed by such a matrix.
-/

module
public import P.Zeta.S.StandardDigitCoordinatesAndPoints
public import P.ZeroEstimates.S.StepProfileSubtractionAndDistanceIdentities
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.CoordinateModels.F.FiniteBlockFiltrationDiagonals

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints.FrameFromInvertibleMatrix
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

section Frame
variable {R : Type} [CommRing R]

private def matrixFinsuppMap (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if h : l < r + 1 then ∑ k, M ⟨l, h⟩ k • Finsupp.single (k : ℕ) (1 : R) else Finsupp.single l 1

private theorem matrix_finsupp_map_single (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (l : Fin (r + 1)) :
    matrixFinsuppMap M (Finsupp.single (l : ℕ) 1) = ∑ k, M l k • Finsupp.single (k : ℕ) (1 : R) := by
  simp only [matrixFinsuppMap, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · exact absurd l.isLt h

private theorem matrix_finsupp_map_single_high (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : ℕ} (hl : r + 1 ≤ l) :
    matrixFinsuppMap M (Finsupp.single l 1) = Finsupp.single l (1 : R) := by
  simp only [matrixFinsuppMap, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · exact absurd hl (not_le.2 h)
  · rfl

private theorem matrix_finsupp_map_comp (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    matrixFinsuppMap A ∘ₗ matrixFinsuppMap B = matrixFinsuppMap (B * A) := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [matrix_finsupp_map_single, matrix_finsupp_map_single, map_sum]
    simp only [map_smul, matrix_finsupp_map_single, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · rw [matrix_finsupp_map_single_high _ (not_lt.1 hl), matrix_finsupp_map_single_high _ (not_lt.1 hl), matrix_finsupp_map_single_high _ (not_lt.1 hl)]

private theorem matrix_finsupp_map_one : matrixFinsuppMap (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [matrix_finsupp_map_single]
    simp [Matrix.one_apply]
  · exact matrix_finsupp_map_single_high _ (not_lt.1 hl)

end Frame

private def generatorOfInvertibleMatrix (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) : LinearGroup p 0 :=
  ⟨LinearEquiv.ofLinearMap (matrixFinsuppMap C) (matrixFinsuppMap C⁻¹)
      (by rw [matrix_finsupp_map_comp, Matrix.nonsing_inv_mul _ hC, matrix_finsupp_map_one])
      (by rw [matrix_finsupp_map_comp, Matrix.mul_nonsing_inv _ hC, matrix_finsupp_map_one]),
    Filter.eventually_atTop.2 ⟨r + 1, fun _ hn => matrix_finsupp_map_single_high C hn⟩⟩

omit [Fact p.Prime] in
private theorem frame_of_matrix_survives (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) : PrimeCoordinates.survives (generatorOfInvertibleMatrix C hC) l = ∑ k, C l k • (basisVector (k : ℕ) : LevelVector p 0) :=
  matrix_finsupp_map_single C l

omit [Fact p.Prime] in
private theorem coord_form_sum_apply {κ : Type} (s : Finset κ) (f : κ → LevelVector p 0) (ω : SampleDomain) :
    coordForm ι (∑ k ∈ s, f k) ω = ∑ k ∈ s, coordForm ι (f k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordForm, tripleForm]
  | insert a s ha ih =>
    simp only [coordForm] at ih ⊢
    simp only [Finset.sum_insert ha, linear_form_add, ih]

omit [Fact p.Prime] in
private theorem coord_form_frame_of_matrix (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) (ω : SampleDomain) : coordForm ι (PrimeCoordinates.survives (generatorOfInvertibleMatrix C hC) l) ω = (C *ᵥ digitIndex (p := p) ι r ω) l := by
  rw [frame_of_matrix_survives, coord_form_sum_apply]
  simp only [Matrix.mulVec, dotProduct, StandardDigitPoints.digitIndex]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coordForm, linear_form_smul]

omit [Fact p.Prime] in
private theorem diagonal_frame_of_matrix_eq_low (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) :
    CoordinateModels.diagonal2 (generatorOfInvertibleMatrix C hC) (fun _ : Fin (r + 1) => 1) = low p 0 (r + 1) := by
  have hln : ∀ a : LevelVector p 0, linearCombo a 1 = Submodule.span _ {a} := fun a => by simp [linearCombo]
  simp only [CoordinateModels.diagonal2, hln]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, low, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [frame_of_matrix_survives]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℕ), k.isLt, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have e : Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)) = ∑ l, C⁻¹ i l • PrimeCoordinates.survives (generatorOfInvertibleMatrix C hC) l := by
      have h := congrArg (fun f => f (Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)))) (matrix_finsupp_map_comp C C⁻¹)
      simp only [LinearMap.comp_apply, Matrix.nonsing_inv_mul _ hC, matrix_finsupp_map_one, LinearMap.id_apply] at h
      rw [← h, matrix_finsupp_map_single, map_sum]
      simp only [map_smul]
      rfl
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem shift_conjugate_cone_eq (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))} (hC : IsUnit C.det) :
    ZeroEstimates.Cone.coneSum2 S 1 (constantProfileFamily r 1 (indicatorWeight U)) (fun ω => C *ᵥ digitIndex (p := p) ι r ω) =
      (r : ℝ≥0) • S.finiteBlockFiltration (indicatorWeight U) ι (low p 0 (r + 1)) := by
  have hF : (fun ω => C *ᵥ digitIndex (p := p) ι r ω) =
      fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (generatorOfInvertibleMatrix C hC) l) ω := by
    funext ω l
    exact (coord_form_frame_of_matrix C hC l ω).symm
  have hU : Uniform2 fun ω (l : Fin (r + 1)) => coordForm ι (PrimeCoordinates.survives (generatorOfInvertibleMatrix C hC) l) ω :=
    coord_forms_nondegenerate (generatorOfInvertibleMatrix C hC) (r + 1)
  have hV : constantProfileFamily r 1 (indicatorWeight U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U) := by
    funext i k μ
    simp [constantProfileFamily, nsmul_eq_mul]
  have hst : ∀ _ : Fin (r + 1), ZeroEstimates.IsDecreasingProfile 1 (ZeroEstimates.Cone.prefixProfile 1 (indicatorWeight U)) := fun _ =>
    ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [hF, hV, ZeroEstimates.Cone.cone_sum_smul S hst _ hU, ← diagonal_frame_of_matrix_eq_low C hC, S.finiteBlockFiltration_diagonal hWithin4.pf (fun _ => le_rfl)]
  congr 1
  simp only [ZeroEstimates.Cone.coneSum2, Scheme2.diagonalGeneratorSum]
  refine finsetBoxSum_congr fun α _ => ?_
  have hc : ZeroEstimates.cut2 p (indicatorWeight U) = indicatorWeight U := by simpa using ZeroEstimates.Cone.InterlacingWeights.cut_smul_conj_eq (p := p) hUI 1
  simp [ZeroEstimates.layeredDigitSum, ZeroEstimates.Cone.prefixProfile, hc]

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints.FrameFromInvertibleMatrix

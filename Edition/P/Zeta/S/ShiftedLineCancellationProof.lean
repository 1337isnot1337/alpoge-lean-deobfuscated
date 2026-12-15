/- Reading edition
Shows a controlled approximation with zero error forces equality in a complete valued
lattice, then proves cancellation of shifted line summands for extended representations.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.D.DigitSplitOutsideOutputs
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem)

namespace BasisLineShiftCancellation

theorem eq_of_controlled_approx_zero2 {L : Type} [CompleteValuedLattice L] {x y : Filtration2 L} (h : ControlledApprox x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end BasisLineShiftCancellation

theorem shifted_line_cancellation : BasisLineShiftCancellation := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk hXYCond h
  obtain ⟨o₁, opposite, -, hOrthOn, hSupported⟩ := S.exists_supported_basis_opposite (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, oppositeAtK, -, hOrthOnAtK, -⟩ := S.exists_supported_basis_opposite (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) j) = S.G (indicatorWeight U) (m + 1) j (coordForm ι (basisVector i : LevelVector p m)) :=
    fun j hj => (S.extendedRep_of_fg (linePoint_fg _ _)).trans (S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image hj)
  have hAllLevels : ∀ j ≤ m + 1, PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.G (indicatorWeight U) (m + 1) j (coordForm ι (basisVector i : LevelVector p m))) := by
    intro j hj
    have := ((S.up_symmetric ok.pf hj).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_basis (ι := ι) (l := i))).on copySupport_singleton_is_basis_form.ge
    simpa [PrimeCoordinates.SignedDigitExpansion.On2, PrimeCoordinates.SignedDigitExpansion.copySupport] using this
  have top : S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector i : LevelVector p m)) = S.G (indicatorWeight U) (m + 1) (m + 1) (coordForm ι (basisVector i : LevelVector p m)) :=
    (congrArg _ (linePoint_full _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : GradingRep W.M := ⟨_, o₁, opposite⟩
  let n₂ : GradingRep W.M := ⟨_, o₂, oppositeAtK⟩
  obtain ⟨x₁, y₁⟩ := hXYCond n₁ (hAllLevels _ le_rfl) hOrthOn
  obtain ⟨x₂, y₂⟩ := hXYCond n₂ (hAllLevels _ hk) hOrthOnAtK
  have base : ControlledApprox (x ⊞₂ S.G (indicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) ⊞₂ S.G (indicatorWeight U) (m + 1) (m + 1) (coordForm ι (basisVector i)))
      (y ⊞₂ S.G (indicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) ⊞₂ S.G (indicatorWeight U) (m + 1) (m + 1) (coordForm ι (basisVector i))) 0 := by
    rw [h]
    exact ControlledApprox.refl2 _ le_rfl
  have hCompatiblePair := ControlledApprox.field_point_ext_of_base_change opposite (opposite.compatible_box x₁ (hSupported k hk)) (opposite.compatible_box y₁ (hSupported k hk)) base
  exact BasisLineShiftCancellation.eq_of_controlled_approx_zero2 (hCompatiblePair.field_point_ext_of_base_change oppositeAtK x₂ y₂)

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex

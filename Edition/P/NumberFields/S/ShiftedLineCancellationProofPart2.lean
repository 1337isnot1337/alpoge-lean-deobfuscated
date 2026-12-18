/- Reading edition
Proves that zero controlled distance forces equality in a complete valued lattice, and
uses supported opposite bases to cancel shifted basis lines and deduce equality of
supported elements.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem)

namespace ShiftedLineCancellation

theorem eq_of_eventual_prime_pow_approx {L : Type} [CompleteValuedLattice L] {x y : Filtration2 L} (h : ControlledApprox x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end ShiftedLineCancellation

theorem shifted_line_cancellation : ShiftedLineCancellation := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk hXYCond h
  obtain ⟨o₁, opposite, -, hOrthOn, hSupported⟩ := S.exists_supported_basis_opposite (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, oppositeAtK, -, hOrthOnAtK, -⟩ := S.exists_supported_basis_opposite (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) j) = S.G (identityIndicatorWeight U) (m + 1) j (coordForm ι (basisVector i : LevelVector p m)) :=
    fun j hj => (S.extendedRep_of_fg (linePoint_fg _ _)).trans (S.finiteBlockFiltration_linePoint ok.pf basisVector_isPrimitive hj)
  have hAllLevels : ∀ j ≤ m + 1, PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.G (identityIndicatorWeight U) (m + 1) j (coordForm ι (basisVector i : LevelVector p m))) := by
    intro j hj
    have := ((S.up_symmetric ok.pf hj).eqv.invariant_of_uniform (nondegenerate_basis (ι := ι) (l := i))).on copySupport_singleton_is_basis_form.ge
    simpa [PrimeCoordinates.CoordBlock.On2, PrimeCoordinates.CoordBlock.ofFinset] using this
  have top : S.extendedRep (identityIndicatorWeight U) lam ι (spanSingleton (basisVector i : LevelVector p m)) = S.G (identityIndicatorWeight U) (m + 1) (m + 1) (coordForm ι (basisVector i : LevelVector p m)) :=
    (congrArg _ (linePoint_full _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : GradingRep W.M := ⟨_, o₁, opposite⟩
  let n₂ : GradingRep W.M := ⟨_, o₂, oppositeAtK⟩
  obtain ⟨x₁, y₁⟩ := hXYCond n₁ (hAllLevels _ le_rfl) hOrthOn
  obtain ⟨x₂, y₂⟩ := hXYCond n₂ (hAllLevels _ hk) hOrthOnAtK
  have base : ControlledApprox (x ⊞₂ S.G (identityIndicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) ⊞₂ S.G (identityIndicatorWeight U) (m + 1) (m + 1) (coordForm ι (basisVector i)))
      (y ⊞₂ S.G (identityIndicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) ⊞₂ S.G (identityIndicatorWeight U) (m + 1) (m + 1) (coordForm ι (basisVector i))) 0 := by
    rw [h]
    exact ControlledApprox.refl2 _ le_rfl
  have hCompatiblePair := ControlledApprox.cancel_box_right opposite (opposite.compatible_box x₁ (hSupported k hk)) (opposite.compatible_box y₁ (hSupported k hk)) base
  exact ShiftedLineCancellation.eq_of_eventual_prime_pow_approx (hCompatiblePair.cancel_box_right oppositeAtK x₂ y₂)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

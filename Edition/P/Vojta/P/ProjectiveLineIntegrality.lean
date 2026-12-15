/- Reading edition
Proves integrality of the projective line by exhibiting the zero homogeneous ideal as a
dense point and showing that every stalk is reduced.
-/

module
public import P.Vojta.P.ProjectiveLineStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem irrelevant_not_le_bot :
    ¬HomogeneousIdeal.irrelevant gradedPieces ≤ ⊥ := by
  intro h
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant gradedPieces := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne gradedPieces (X_mem_degree_one 0) one_ne_zero]
  have hbot : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal gradedPieces).toIdeal :=
    h hX
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hbot
  exact X_ne_zero 0 hbot

private noncomputable def zeroHomogeneousPoint : ProjectiveSpectrum gradedPieces where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := irrelevant_not_le_bot

private theorem closure_zeroHomogeneousPoint :
    closure ({zeroHomogeneousPoint} : Set (ProjectiveSpectrum gradedPieces)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure, ← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

private theorem projective_line_irreducible : IrreducibleSpace projectiveLine := by
  rw [irreducibleSpace_def]
  have h := (isIrreducible_singleton (x := zeroHomogeneousPoint)).closure
  rw [closure_zeroHomogeneousPoint] at h
  exact h

private theorem projective_line_stalk_reduced (x : projectiveLine) :
    _root_.IsReduced (projectiveLine.presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : _root_.IsReduced
      (HomogeneousLocalization.AtPrime gradedPieces x.asHomogeneousIdeal.toIdeal) :=
    isReduced_of_injective (algebraMap _ (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso gradedPieces x).hom.hom
    (Proj.stalkIso gradedPieces x).commRingCatIsoToRingEquiv.injective

theorem projective_line_integral : lineIsIntegral := by
  have := projective_line_irreducible
  have : AlgebraicGeometry.IsReduced projectiveLine :=
    @isReduced_of_isReduced_stalk _ projective_line_stalk_reduced
  exact isIntegral_of_irreducibleSpace_of_isReduced projectiveLine

end ArithmeticCore.V.SchemeSetting2

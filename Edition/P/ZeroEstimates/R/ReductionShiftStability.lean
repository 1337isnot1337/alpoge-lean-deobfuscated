/- Reading edition
Proves that the reduced family associated to a saturated family is shift-stable by
establishing compatibility with shift matrices induced from ring elements.
-/

module
public import P.ZeroEstimates.R.ReducedGradedFamilyDefinition
public import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
public import P.Auxiliary.T.TwistedRelativeRankIdentities
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem reduced_graded_family_shift_closed (𝔟 : SaturatedFamily M) : (Z.reducedGradedFamily 𝔟).IsShiftStable := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (shiftMatrix (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.red_shift_bounds (shiftMatrix a b e) (𝔟.b e)
    rw [map_shiftMatrix] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp only [toF]
    rw [map_shiftMatrix]
    exact 𝔟.sat.mul _ _ e
  have hsplit : shiftMatrix α β e = α • shiftMatrix (1 : algClosureZMod P) 0 e + β • shiftMatrix (0 : algClosureZMod P) 1 e := by
    ext i j
    simp only [shiftMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (Z.red (𝔟.b e)).map (shiftMatrix α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (EvaluationDefects.map_add_le_sup _ _ _).trans (sup_le ?_ ?_)
  · refine (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans ?_
    simpa using key 1 0
  · refine (SubmoduleModel.Sub.map_smul_matrix_le _ _ _).trans ?_
    simpa using key 0 1

end ReductionData6

end ZeroEstimates.Field

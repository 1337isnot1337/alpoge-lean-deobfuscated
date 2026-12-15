/- Reading edition
Proves the Teichmüller expansion modulo pⁿ by treating n equal to zero directly and
otherwise applying the Witt vector divisibility lemma for Teichmüller digit sums.
-/

module

public import P.Zeta.T.TeichmullerExpansionStatement
public import Mathlib.RingTheory.WittVector.TeichmullerSeries
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem exists_teichmuller_expansion_mod_pow : teichmullerExpansionModPow := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end ZetaTheory.WittFrameConstruction.WittCoordinates2

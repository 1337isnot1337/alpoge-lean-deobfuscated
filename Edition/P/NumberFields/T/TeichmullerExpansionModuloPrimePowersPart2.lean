/- Reading edition
Proves that every Witt vector is congruent modulo pⁿ to a sum of n Teichmüller
representatives weighted by successive powers of p.
-/

import P.NumberFields.T.TruncatedTeichmullerExpansionPart2
import Mathlib.RingTheory.WittVector.TeichmullerSeries

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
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

end ArithmeticCore.NumberFields.AuxiliaryEstimates

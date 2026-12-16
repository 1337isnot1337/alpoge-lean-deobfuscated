/- Reading edition
Defines a parameter class bundling a carrier type with instances providing its field
structure and finiteness.
-/

module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Q.AdditionalResults.B.BitIndicatorsAndBinaryEncoding
public import Q.AdditionalResults.T.TranslationCentralizersAndBinaryLifts
public import Q.AdditionalResults.M.MarginalSumsAndGeodesicInequalities
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Q.AdditionalResults.B.BinaryDecodingAndResidueCounts

@[expose] public section
set_option linter.unusedSectionVars false
namespace Wiring2
class Val where
  K : Type
  [fieldK : Field K]
  [fintypeK : Fintype K]
attribute [instance] Val.fieldK Val.fintypeK
open Finset TensorRestrictions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryEncode_eq_sum binaryEncode_lt_two_pow)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end Wiring2

/- Reading edition
Shows that the field-valued indicator of a proposition equals zero whenever the
proposition is false.
-/

module
public import Q.Analytic.R.RealCastOfNaturalPowersOfTwo
public import Q.AdditionalResults.T.TensorRestrictionsAndBinaryCharacters
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : FiniteTensor K V → ℝ} {u v w : V}

lemma boolIndicator_of_false {p : Prop} (h : ¬ p) : (indicator2 p : K) = 0 := by
  simp [indicator2, h]

variable [DecidableEq ι]

end TensorRestrictions

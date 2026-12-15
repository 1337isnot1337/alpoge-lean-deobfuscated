/- Reading edition
Defines hypotheses for a differentiable projective representation of an additive quotient
with compact representatives and formulates isolation of zero in the kernel.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.N.NonzeroScalarProportionality

namespace ThetaFunctions.Coordinates5

open Hypotheses Matrix Complex Filter Topology Polynomial
open Model4 (IsProportional)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure CoordinateRankEmbedding (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  jet_block_map_eq_top : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, IsProportional (f z) (f w) ↔ π z = π w
  hFderivInj : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  hCompact2 : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def HasDiscreteKernel (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end ThetaFunctions.Coordinates5

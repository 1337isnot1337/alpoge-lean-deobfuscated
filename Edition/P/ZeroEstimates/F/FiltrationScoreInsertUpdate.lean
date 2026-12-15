/- Reading edition
Proves that inserting a fresh projective point into a finite support set with an updated
value adds the corresponding local pairing term to the projective filtration score.
-/

module
public import P.ZeroEstimates.F.FibreInterpolationGramEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ConeLemmas
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

theorem filtration_score_insert {N' : Finset (OnePoint (PrimeFieldClosure p))} {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ N')
    (z : OnePoint (PrimeFieldClosure p) → M.F) (x : M.F) (ξ : FrobeniusProjectiveFiltration p M) [DecidableEq (OnePoint (PrimeFieldClosure p))] :
    ProjectiveFiltration.filtrationScore (insert s N') (Function.update z s x) ξ = ProjectiveFiltration.filtrationScore N' z ξ + ProjectiveFiltration.localPairing s x ξ := by
  unfold ProjectiveFiltration.filtrationScore
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', ProjectiveFiltration.localPairing w (Function.update z s x w) ξ = ∑ w ∈ N', ProjectiveFiltration.localPairing w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end ZeroEstimates.Cone.ConeLemmas

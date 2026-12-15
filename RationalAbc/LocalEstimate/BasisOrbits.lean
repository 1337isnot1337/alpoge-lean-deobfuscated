import RationalAbc.LocalEstimate.BasisTori

/-!
# Two basis estimates from the normalized-line bound

Archive P.M30984. The original word orbit, its specialization at an index,
and the basis-word constructor are shared with WordPermutation. For a list
of distinct nonzero basis coordinates the comparison is by induction.
Inserting a new letter changes the error by a uniform amount. Permutation
preserves the comparison orbit exactly, since all active factors commute
and addition of the active vectors is commutative.

The only extra estimate is NormalizedLines (P.M28054:103). The frame
assumptions include normality and equivariance. Here we take the estimate
as a separate hypothesis. The final theorems supply the inputs to
the general projection argument of P.M99968.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule ValuedSpace BlockLaws

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
  {κ : ℝ} {ops : FrameOperations Ω} {ι : Type}

namespace FrameSystem
variable (X : FrameSystem m Ω κ)

-- P.M30984:20–26
def familyAction (w : BlockWord p m ι) (D : ℕ) (i : ι) : valuePreservingAutos (Ω.Sub Unit) :=
  X.wordAction D (atIndex w i)

theorem familyAction_append (w w' : BlockWord p m ι) (D : ℕ) (i : ι) :
    X.familyAction (w ++ w') D i = X.familyAction w D i * X.familyAction w' D i := by
  simp [familyAction, wordAction, atIndex]

theorem familyOrbit_append (w w' : BlockWord p m ι) (D : ℕ) (i : ι) :
    X.familyOrbit (w ++ w') D i = X.familyAction w D i • X.familyOrbit w' D i := by
  change X.familyAction (w ++ w') D i • X.assign (vectorSpan (basisVector 0)) = _
  rw [familyAction_append, mul_smul] <;> rfl

theorem familyOrbit_nil (D : ℕ) (i : ι) :
    X.familyOrbit ([] : BlockWord p m ι) D i = X.assign (vectorSpan (basisVector 0)) :=
  one_smul _ _

end FrameSystem

namespace WeightedFrame
open FrameSystem BasisTori

variable (X : WeightedFrame m Ω κ ops) (bound : X.NormalizedLines)
include bound

-- P.M30984:33–44
theorem compare_basis {a : List (ℕ × (ι → PrimeFieldClosure p))}
    (nd : (a.map Prod.fst).Nodup) (h0 : ∀ l ∈ a, l.1 ≠ 0) :
    UniformStepError p (X.project.familyOrbit (basisWord p m a)) (comparisonOrbit X a) := by
  induction a with
  | nil =>
    exact UniformStepError.of_eq fun D i => by
      simp [basisWord, familyOrbit_nil, comparisonOrbit, torusProduct, activeVector, project]
  | cons l a ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := (ih nd.2 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul
      fun D i => X.project.letterAt 0 (basisVector l.1) D (l.2 i)
    have ha : ∀ l' ∈ a, l'.1 ≠ l.1 := fun l' hl' e => nd.1 (List.mem_map.2 ⟨l', hl', e⟩)
    refine (UniformStepError.of_eq fun D i => ?_).trans (ih.trans (insert_letter X bound h0 ha))
    simp [familyOrbit, wordOrbit, wordAction, basisWord, atIndex, mul_smul]

-- P.M30984:45–47
theorem permute_basis : X.project.BasisPermutation ι := by
  intro a b nd h0 h
  exact (X.compare_basis bound nd h0).trans ((UniformStepError.of_eq (comparisonOrbit_perm X h)).trans
    (X.compare_basis bound ((h.map _).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)

-- P.M30984:48
theorem periodic_basis : X.project.BasisPeriodic ι := by
  intro a nd h0
  change UniformPeriodicBound (X.project.coordinatePair 0) p (X.project.familyOrbit (basisWord p m a))
  rw [← X.singlePair_eq_project]
  exact (comparisonOrbit_periodic X bound h0).of_uniformStepError (X.compare_basis bound nd h0).symm

theorem permutationLaw : X.project.shears.PermutationLaw ι :=
  X.project.permutationLaw (X.permute_basis bound)

theorem periodic (w : BlockWord p m ι) :
    UniformPeriodicBound (X.singlePair 0) p (X.project.familyOrbit w) := by
  rw [X.singlePair_eq_project]
  exact X.project.periodic_of_basis (X.periodic_basis bound) w

end WeightedFrame
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end

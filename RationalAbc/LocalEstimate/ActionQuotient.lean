import RationalAbc.LocalEstimate.WeightQuotient
import RationalAbc.LocalEstimate.OppositeDirections

/-!
# Putting the same action on a quotient

Every group element preserves an admissible O by WeightAction.stable.
Restrict to the algebra of operators preserving O and apply the
quotient homomorphism. All the block identities descend. Each
quotient direction equals the trace of its upstairs direction, and
the trace of an admissible subspace is again admissible.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace InducedOperators Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

open GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {P : IntegerResolution M}
  {ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ}
  (A : WeightAction P ρ) {O : M.Sub Unit} (h : A.Admissible O)

-- Project 11 · P.M01694 · lines 89–98
def preserving : SpecialLinearGroup (Fin 2) K →* stabilizerPair O ⊤ :=
  ((Units.coeHom _).comp ρ).codRestrict (stabilizerPair O ⊤) fun g => ⟨le_top, A.stable O h g⟩

def quotientRepresentation :
    SpecialLinearGroup (Fin 2) K →* (M.subquotient O ⊤ le_top).toSubmoduleModel.endomorphismAlgebraˣ :=
  ((quotientAction (le_top : O ≤ ⊤)).toRingHom.toMonoidHom.comp (A.preserving h)).toHomUnits

theorem quotientRepresentation_val (g : SpecialLinearGroup (Fin 2) K) :
    (A.quotientRepresentation h g).1 = quotientAction le_top (A.preserving h g) := rfl

-- Project 11 · P.M01694 · lines 50–80 and 92–98
def quotient : WeightAction (P.quotient h.1) (A.quotientRepresentation h) where
  down l := quotientAction (le_top : O ≤ ⊤) ⟨A.down l, le_top, (h.2 l).1⟩
  up l := quotientAction (le_top : O ≤ ⊤) ⟨A.up l, le_top, (h.2 l).2⟩
  lowerBlock x i l := by
    simp only [IntegerResolution.quotient_projection, quotientRepresentation_val, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (A.lowerBlock x i l))
  lowerZero x i j hij := by
    simp only [IntegerResolution.quotient_projection, quotientRepresentation_val, ← map_mul]
    rw [← map_zero (quotientAction (le_top : O ≤ ⊤))]
    exact congrArg _ (Subtype.ext (A.lowerZero x i j hij))
  upperBlock x i l := by
    simp only [IntegerResolution.quotient_projection, quotientRepresentation_val, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (A.upperBlock x i l))
  upperZero x i j hij := by
    simp only [IntegerResolution.quotient_projection, quotientRepresentation_val, ← map_mul]
    rw [← map_zero (quotientAction (le_top : O ≤ ⊤))]
    exact congrArg _ (Subtype.ext (A.upperZero x i j hij))
  scale t := by
    have stable : Stabilizes (P.diagonal (fun i => (t : K) ^ (-2 * i - 1))) O := by
      rw [← A.scale]
      exact A.stable O h _
    rw [quotientRepresentation_val, ← P.quotient_diagonal h.1 _ stable]
    exact congrArg _ (Subtype.ext (A.scale t))

-- Project 11 · P.M01694 · lines 82–83
theorem quotient_admissible {T : M.Sub Unit} (hT : A.Admissible T) :
    (A.quotient h).Admissible (traceTo (le_top : O ≤ ⊤) Unit T) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [IntegerResolution.quotient_projection]
    exact quotient_stable (hT.1 i)
  · exact quotient_stable (f := ⟨A.down l, le_top, (h.2 l).1⟩) (hT.2 l).1
  exact quotient_stable (f := ⟨A.up l, le_top, (h.2 l).2⟩) (hT.2 l).2

-- Project 11 · P.M01694 · lines 100–103
theorem quotient_direction (s : OnePoint K) :
    weightDirection (P.quotient h.1) (A.quotientRepresentation h) s =
      traceFiltration (le_top : O ≤ ⊤) (weightDirection P ρ s) := by
  apply LatticeFiltration.ext
  funext a
  change _ = traceTo (le_top : O ≤ ⊤) Unit ((weightDirection P ρ s).step a)
  rw [weightDirection_step, weightDirection_step, P.quotient_atLeast, quotientRepresentation_val, quotient_image]
  rfl

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.WeightAction

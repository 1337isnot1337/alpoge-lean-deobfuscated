/- Reading edition
gram_nonneg_of_fixed_positive proves one nonnegativity statement. Let p be prime, let W be a
dense ResidueClosureModel p, let Y : SampleDomain → Γ satisfy Loc Y, and let ξ and ζ both have
type FrobeniusProjectiveFiltration p W.M. Assume Invariant2 Y (ξ.eval2 s) for every s. Assume
also that for every u : W.M.F with FixedByFiniteCoordStabilizer u, the pairing
pairing2 (ProjectiveFiltration.constantLift _ u) ζ is nonnegative. Then pairing2 ξ ζ is
nonnegative. Fixedness of the fibres of ξ is not assumed directly; it is derived from Loc Y and
the Invariant2 hypothesis in the proof. The variables S, n, r, and Z declared above the theorem
do not occur in its statement and are not hypotheses of the result.
-/

module
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem gram_nonneg_of_fixed_positive {Γ : Type} {Y : SampleDomain → Γ} (hY : Loc Y) {ξ ζ : FrobeniusProjectiveFiltration p W.M}
    (hξ : ∀ s, Invariant2 Y (ξ.eval2 s)) (hζ : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) ζ) : 0 ≤ pairing2 ξ ζ := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hlim := ProjectiveFiltration.tendsto_gram_genericFiber (ξ := ξ) (η := ζ)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  have h1 := ProjectiveFiltration.gram_le_gram_genericFiber (ξ := ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (ξ.eval2 s)) (η := ζ) (s := s)
  rw [ProjectiveFiltration.genericFiber_constantLift] at h1
  exact (hζ _ ((hξ s).fixed_by_finite_coord_stabilizer hY)).trans h1

end ZetaTheory.ProjectiveLineShells.RenamingEquivariance

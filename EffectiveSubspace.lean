import EffectiveSubspace.Basic
import EffectiveSubspace.SeriesBounds
import EffectiveSubspace.WittAuxiliary
import EffectiveSubspace.Reduction
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SubspaceBranchB
import EffectiveSubspace.SpineA
import EffectiveSubspace.SpineB
import EffectiveSubspace.EliminationWittLift
import EffectiveSubspace.MultivariateSpecialization
import EffectiveSubspace.LinearFormReduction
import EffectiveSubspace.SubspaceFiltrationCore
import EffectiveSubspace.SubspaceSeparation
import EffectiveSubspace.BranchB1Helpers
import EffectiveSubspace.BranchB1
import EffectiveSubspace.DirectEstimates
import EffectiveSubspace.BranchA1Helpers
import EffectiveSubspace.BranchA1
import EffectiveSubspace.BranchA2Helpers
import EffectiveSubspace.BranchA2
import EffectiveSubspace.BranchB2Helpers
import EffectiveSubspace.BranchB2
import EffectiveSubspace.SpineC
import EffectiveSubspace.BranchC1
import EffectiveSubspace.CrossSpineHelpers
import EffectiveSubspace.CrossSpineReductions
import EffectiveSubspace.BranchC2Helpers
import EffectiveSubspace.BranchC2Unit
import EffectiveSubspace.BranchC2MultiHelpers
import EffectiveSubspace.BranchC2Multi
import EffectiveSubspace.FinalBranches
import EffectiveSubspace.Assembly
import RationalAbc.Elimination.Assembly

/-!
# Standalone Reading Edition of the Effective Subspace Theorem

Complete translation of all 191 subspace-specific project-11 modules for
`Statements.EffectiveSubspaceProved` (`P.M50883`, `P.M21481`, `P.M12257`, and all supporting
branches), discharging:
- the entire auxiliary-polynomial, power-series, and Witt-certificate machinery,
- the number-field bridge via `MordellPlaneCurvesReading.Arith.number_field_bridge` (`P.M78569`),
- the elimination input via `RationalAbcReading.Elimination.elimination`,

and reducing the verbatim public statement `Statements.EffectiveSubspace.Statement`
(`EffectiveSubspaceStatement`) strictly to the single shared `RationalAbc` uniform prime-selection
hypothesis (`effective_subspace_of_uniform_selection`, mirroring
`EffectiveRothReading.effective_roth_of_uniform_selection`).

## Reading order and source modules
- `EffectiveSubspace.Basic`: `Statements.EffectiveSubspace`, `P.M47247`, `P.M55144`, `P.M51821`,
  `P.M45749`, `P.M86354`, `P.M78864`, `P.M42929`, and `P.M76977`
- `EffectiveSubspace.SeriesBounds`, `WittAuxiliary`, `Reduction`: `P.M17711`, `P.M56745`,
  `P.M44981`, `P.M51462`, `P.M23324`, `P.M55077`, and `P.M50883` (`effective_subspace_of_core`)
- `EffectiveSubspace.SubspaceWittSetup`, `SubspaceBranchA`, `SubspaceBranchB`: early volume-filtered
  and unit-form branches (`P.M17137`..`P.M82554`)
- `EffectiveSubspace.SpineA`, `SpineB`, `SpineC`: shared adelic/frame/minima/number-field/Witt spines
- `EffectiveSubspace.EliminationWittLift`, `MultivariateSpecialization`, `LinearFormReduction`:
  Witt elimination ideal, multivariate specialization, and linear-form derivative bounds
- `EffectiveSubspace.SubspaceFiltrationCore`, `SubspaceSeparation`: general-position proximity
  and unit-sum reductions
- `EffectiveSubspace.BranchA1Helpers`, `BranchA1`, `BranchA2Helpers`, `BranchA2`: Spine A
  archimedean/finite-place witness existence, slack bounds, and explicit cutoff upper bounds
- `EffectiveSubspace.BranchB1Helpers`, `BranchB1`, `BranchB2Helpers`, `BranchB2`,
  `DirectEstimates`: successive-minima, compound matrix, Plücker dual basis, and descent bounds
- `EffectiveSubspace.BranchC1`, `BranchC2Helpers`, `BranchC2Unit`, `BranchC2MultiHelpers`,
  `BranchC2Multi`: Spine C single-unit and multi-unit Witt certificate assemblies
- `EffectiveSubspace.CrossSpineHelpers`, `CrossSpineReductions`, `FinalBranches`: cross-spine
  computability, minor existence, log-gap height, and unit-sum reductions
- `EffectiveSubspace.Assembly`: `P.M12257` and `P.M21481` final assembly
-/

namespace EffectiveSubspaceReading

/-- Use the same proved elimination theorem and the same uniform prime selector as in
rational abc and Effective Roth to derive the published Effective Subspace statement
(`Statements.EffectiveSubspace.Statement`, equal to `EffectiveSubspaceStatement` by `rfl`). -/
theorem effective_subspace_of_uniform_selection
    (uniform : RationalAbcReading.UniformFiniteBound
      (RationalAbcReading.PrimeSelection RationalAbcReading.WeightedPoint.terminalVanishing)
      (RationalAbcReading.heightEnvelope RationalAbcReading.explicitGrowth)) :
    EffectiveSubspaceStatement :=
  effective_subspace_of_elimination_and_uniform_selection
    RationalAbcReading.Elimination.elimination uniform

end EffectiveSubspaceReading

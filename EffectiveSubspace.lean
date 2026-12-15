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

/-!
# Standalone Reading Edition of Effective Subspace Theorem (Part 1)

This library translates the first 89 subspace-specific modules of project 11
(`Statements.EffectiveSubspaceProved` / `P.M50883`) into standalone Lean 4.34.1:
- `EffectiveSubspace.Basic`: `Statements.EffectiveSubspace`, `P.M47247`, `P.M55144`, `P.M51821`,
  `P.M45749`, `P.M86354`, `P.M78864`, `P.M42929`, and `P.M76977`
- `EffectiveSubspace.SeriesBounds`, `WittAuxiliary`, `Reduction`: `P.M17711`, `P.M56745`,
  `P.M44981`, `P.M51462`, `P.M23324`, `P.M55077`, and `P.M50883` (`effective_subspace_of_core`)
- `EffectiveSubspace.SubspaceWittSetup`, `SubspaceBranchA`, `SubspaceBranchB`: early volume-filtered
  and unit-form branches (`P.M17137`..`P.M82554`)
- `EffectiveSubspace.SpineA`, `SpineB`: shared adelic/frame/minima/number-field spines
  (`P.M54084`..`P.M46933` and `P.M77914`..`P.M05519`)
- `EffectiveSubspace.EliminationWittLift`, `MultivariateSpecialization`, `LinearFormReduction`:
  Witt elimination ideal, multivariate specialization, and linear-form derivative bounds
  (`P.M71628`, `P.M20152`, `P.M89810`, `P.M44472` subtrees)
- `EffectiveSubspace.SubspaceFiltrationCore`, `SubspaceSeparation`: general-position proximity
  and unit-sum reductions (`P.M41196`..`P.M64674`/`P.M24328`/`P.M08104`/`P.M43398`/`P.M56208`/
  `P.M10590`/`P.M03347`/`P.M53338`)
- `EffectiveSubspace.BranchB1Helpers`, `BranchB1`: successive-minima product, exceptional gap,
  perturbed basis, and Galois closure bounds (`P.M52152`, `P.M19507`, `P.M71222`, `P.M63685`
  subtrees)

The top-level theorem `EffectiveSubspaceReading.effective_subspace_of_core` derives the verbatim
public statement `EffectiveSubspaceStatement` (equal to `Statements.EffectiveSubspace.Statement`
by `rfl`) from the remaining `P.M21481` core implication
`AuxiliarySpec → PowerSeriesSpec → SubspaceCoreBound`.
-/

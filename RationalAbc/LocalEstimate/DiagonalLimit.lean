import RationalAbc.LocalEstimate.ValuedUltraproduct
import RationalAbc.LocalEstimate.FiltrationUltralimit
import RationalAbc.LocalEstimate.ValuedActions

/-!
# Putting the comparison filtration in the same limit space

Each perturbation lives in a different space. To compare their limit
with the starting point, first take all the images of a fixed subspace
and then pass to their common class. Length is unchanged since a
constant family of lengths has that length as its ultralimit.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration FiltrationLimits

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace.Ultraproduct
universe u
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M : I → ValuedSpace.{u} R}
  {N M₀ : ValuedSpace.{u} R} (U : Ultraproduct 𝒰 M N)
  (φ : ∀ i, M₀.toSubmoduleModel.Hom (M i).toSubmoduleModel)

-- Project 11 · P.M17972 · lines 89–94
def diagonalHom : M₀.toSubmoduleModel.Hom N.toSubmoduleModel :=
  U.hom.comp (SubmoduleModel.Hom.piLift φ)

theorem diagonalHom_app (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.diagonalHom φ).app ι A = U.subspaceClass fun i => (φ i).app ι A := rfl

/-- The argument applies separately to each coordinate space. This lets
us compare filtrations using just the length hypothesis at Unit. -/
theorem length_diagonalHom (ι : Type) [Fintype ι]
    (h : ∀ᶠ i in (𝒰 : Filter I), ∀ A : M₀.Sub ι,
      subspaceLength (M := M i) ((φ i).app ι A) = subspaceLength A) (A : M₀.Sub ι) :
    subspaceLength (M := N) ((U.diagonalHom φ).app ι A) = subspaceLength A := by
  rw [diagonalHom_app, length_class, realUltralimit_congr
    (g := fun _ => subspaceLength A) (h.mono fun _ e => e A), realUltralimit_const]

theorem diagonalHom_preserves (h : ∀ᶠ i in (𝒰 : Filter I), PreservesLength (φ i)) :
    PreservesLength (U.diagonalHom φ) :=
  fun ι _ => U.length_diagonalHom φ ι (h.mono fun _ e => e ι)

-- Project 11 · P.M68785 · lines 69–73
variable (h : ∀ i, ∀ A : M₀.Sub Unit,
  subspaceLength (M := M i) ((φ i).app Unit A) = subspaceLength A)

theorem tails_diagonal (x : M₀.UnitFiltration) :
    UniformTails 𝒰 (fun i => mapUnitFiltration (φ i) (h i) x) :=
  .of_constant_law (.of_forall fun i => distribution_mapUnitFiltration (φ i) (h i) x)

theorem diagonal_filtration (x : M₀.UnitFiltration) :
    mapUnitFiltration (U.diagonalHom φ) (U.length_diagonalHom φ Unit (.of_forall h)) x =
      (U.lattice Unit).ultralimit (fun i => mapUnitFiltration (φ i) (h i) x) :=
  (U.lattice Unit).ultralimit_diagonal _ _ _ _ _ _ (fun _ => rfl) x

end RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace.Ultraproduct

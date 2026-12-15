/- Reading edition
Constructs projective roots of matrix rows over rings of integers and proves their
injectivity over the number field using the determinant criterion.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.I.IntegerRowRootsAndHeightBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MappedRowRoots

open Classical in
def firstRowRoot {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) : OnePoint K :=
  if f (g 0 0) = 0 then OnePoint.infty else ((-(f (g 0 1)) / f (g 0 0) : K) : OnePoint K)

theorem mapped_first_row_vanishes_at_root {K : Type} [Field K] (f : 𝓞 L →+* K) (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    f (g 0 0) * (LocalModels.point2 (firstRowRoot f g)).1 + f (g 0 1) * (LocalModels.point2 (firstRowRoot f g)).2 = 0 := by
  unfold firstRowRoot
  split_ifs with h
  · simp [LocalModels.point2, h]
  · simp only [LocalModels.point2, OnePoint.elim_some]
    field_simp
    ring

theorem mapped_row_det_eq_zero_of_common_zero {K : Type} [Field K] (f : 𝓞 L →+* K) {g h : Matrix (Fin 2) (Fin 2) (𝓞 L)} {x : K × K}
    (hx : x ≠ 0) (hg : f (g 0 0) * x.1 + f (g 0 1) * x.2 = 0) (hh : f (h 0 0) * x.1 + f (h 0 1) * x.2 = 0) :
    f (g 0 0 * h 0 1 - g 0 1 * h 0 0) = 0 := by
  rw [map_sub, map_mul, map_mul]
  have h1 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.1 = 0 := by
    linear_combination f (h 0 1) * hg - f (g 0 1) * hh
  have h2 : (f (g 0 0) * f (h 0 1) - f (g 0 1) * f (h 0 0)) * x.2 = 0 := by
    linear_combination f (g 0 0) * hh - f (h 0 0) * hg
  by_contra hNonzero
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left hNonzero
  · exact (mul_eq_zero.1 h2).resolve_left hNonzero

theorem first_row_root_injective {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)}
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) :
    Function.Injective fun v => firstRowRoot (algebraMap (𝓞 L) L) (mappedLift v) := by
  intro v v' hPair
  by_contra hNonzero
  apply hap hNonzero
  have hw := mapped_first_row_vanishes_at_root (algebraMap (𝓞 L) L) (mappedLift v')
  rw [← show firstRowRoot (algebraMap (𝓞 L) L) (mappedLift v) = firstRowRoot (algebraMap (𝓞 L) L) (mappedLift v') from hPair] at hw
  have := mapped_row_det_eq_zero_of_common_zero (algebraMap (𝓞 L) L) (LocalModels.pointToModel_ne_zero _) (mapped_first_row_vanishes_at_root _ (mappedLift v)) hw
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) L)).1 this

end MappedRowRoots

end ZeroEstimates.Field.Quantitative2

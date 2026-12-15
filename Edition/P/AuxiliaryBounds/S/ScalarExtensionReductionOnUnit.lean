/- Reading edition
Uses invariance of one-coordinate submodules under nonzero scaling and a basis element
with nonzero image to show that scalar extension followed by reduction recovers the
original reduction.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.S.SubmoduleSystemDimensionFormulas
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace DegreeBounds9
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem image_le_of_bound (V : M.Sub Unit) (v : Unit → K) : V.mapVector v ≤ V := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem le_mapVector_of_ne_zero (V : M.Sub Unit) {v : Unit → K} (hWitness : v () ≠ 0) : V ≤ V.mapVector v := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  refine SubmoduleModel.Sub.mem_vectorImage.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ hWitness, one_smul]

end DegreeBounds9

theorem exists_basis_ne_zero_image {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algClosureZMod P)

theorem reduceSub_ext_eq_red (U : A.M.Sub Unit) : DimensionMeasure.reduceSub2 ω ι (DimensionMeasure.ext Unit U) = A.red P U := by
  unfold ScalarExtensionData2.reduceSub2
  rw [DimensionMeasure.cellMap, ArithmeticModel.red_stack, FiniteRankModel.map_stack_eq_iSup_map_vector]
  obtain ⟨j, hj⟩ := exists_basis_ne_zero_image ω ι
  apply le_antisymm
  · exact iSup_le fun d => DegreeBounds9.image_le_of_bound _ _
  · refine (DegreeBounds9.le_mapVector_of_ne_zero _ (v := fun k => blockDiagonalMatrix ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [blockDiagonalMatrix] using hj

end ScalarExtensionData2

end ZeroEstimates.Field

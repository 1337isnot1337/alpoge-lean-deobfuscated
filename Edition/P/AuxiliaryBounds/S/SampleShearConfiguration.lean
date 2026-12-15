/- Reading edition
Defines integer shear matrices, verifies determinant, independence, size, and coprimality
properties for three sample shifts, and matches interpolation over sample points with a
direct formula.
-/

module
public import P.AuxiliaryBounds.S.ShearResidueApproximationChains
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.T.TwoProfileWeightedSupportSplit
public import P.AuxiliaryBounds.D.DigitFiltrationSplittingAtPrimes
public import P.AuxiliaryBounds.I.IntegerFibreInterpolationEstimates
public import P.AuxiliaryBounds.R.ReducedFiltrationInterpolationBound
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
public import P.AuxiliaryBounds.P.PrimeShiftInvarianceAndBranchPoints
public import P.AuxiliaryBounds.S.SupportFiberLimitAlgebra
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace ShearApproximation2

def shearMatrix5 (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem sample_shears_properties :
    (∀ v : Fin 3, (shearMatrix5 (interpolationNodes v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => shearMatrix5 (interpolationNodes v) 0 0 * shearMatrix5 (interpolationNodes v') 0 1 -
        shearMatrix5 (interpolationNodes v) 0 1 * shearMatrix5 (interpolationNodes v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, matrixHeight (shearMatrix5 (interpolationNodes v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, shearMatrix5 (interpolationNodes v) 0 0 * ((6, 1) : ℤ × ℤ).1 + shearMatrix5 (interpolationNodes v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [shearMatrix5, interpolationNodes, Matrix.det_fin_two]
  · intro v v' hVertexRelation
    fin_cases v <;> fin_cases v' <;> simp_all [shearMatrix5, interpolationNodes]
  · intro v
    unfold matrixHeight
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [shearMatrix5, interpolationNodes]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [shearMatrix5, interpolationNodes]
  · unfold ht
    norm_num

theorem nondegenerate_add_mul2 {R : Type} [CommRing R] [Fintype R] {A B : SampleDomain → R} (h : Uniform2 (pair2 A B))
    (c : R) : Uniform2 fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : Uniform2 fun ω => e (pair2 A B ω) := h.comp (uniform_fibers_equiv e)
  exact Uniform2.of_pair_left (E' := B) (by simpa [e, pair2] using h2)

open Classical in
theorem interpolation_sample_eq {A : ArithmeticModel} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (algClosureZMod P) → (A.res P).M.F)
    (hz : ∀ v, z ((((interpolationNodes v : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = y v) :
    supportFiberLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((interpolationNodes v : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z
        (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      hDataZ (P : ℕ) (fun i => ((interpolationNodes i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [WeightedStepFiberCompatibility.fibre_interp_int_eq_fibre_interp (w := fun x => z (embed2 (P : ℕ) x)) (fun i => by rw [WeightedStepFiberCompatibility.projective_embedding_branch_eq_int_cast]; exact hz i) 6,
    ← AuxiliaryTheory.CoordinateModels.WindowEstimates.support_fiber_limit_map_eq_fibre_interp, WeightedStepFiberCompatibility.projective_embedding_branch_eq_int_cast]
  congr 1
  ext x
  simp [WeightedStepFiberCompatibility.threeBranchMatrices, WeightedStepFiberCompatibility.projective_embedding_branch_eq_int_cast]

end ShearApproximation2

end ZeroEstimates

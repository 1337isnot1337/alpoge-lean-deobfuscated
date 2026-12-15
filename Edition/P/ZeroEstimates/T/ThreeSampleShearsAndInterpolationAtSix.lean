/- Reading edition
Verifies determinant, separation, and height bounds for three integer shear matrices and
identifies the corresponding support fiber limit at six with integer interpolation.
-/

module
public import P.ZeroEstimates.S.ShiftedPairIndependenceTools
public import P.ZeroEstimates.R.ResidueApproximationDefinitions
public import P.ZeroEstimates.W.WeightedSupportFibreDecomposition
public import P.ZeroEstimates.T.ThreePointWeightedSupportDecomposition
public import P.PrimeCoordinates.I.IntegerLabelFibreInterpolation
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.ZeroEstimates.C.ConeCombinationMomentAndDistanceLaws
public import P.ZeroEstimates.S.SingleLayerAndSmallIndexCones
public import P.PrimeCoordinates.P.PrimeShiftInvariantBranchPoints
public import P.CoordinateModels.S.SupportFiberLimitInvariance
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace SamplePolynomial

def shearMatrix5 (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem sample_shears_properties :
    (∀ v : Fin 3, (shearMatrix5 (sampleDegrees v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => shearMatrix5 (sampleDegrees v) 0 0 * shearMatrix5 (sampleDegrees v') 0 1 -
        shearMatrix5 (sampleDegrees v) 0 1 * shearMatrix5 (sampleDegrees v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, matrixHeight (shearMatrix5 (sampleDegrees v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, shearMatrix5 (sampleDegrees v) 0 0 * ((6, 1) : ℤ × ℤ).1 + shearMatrix5 (sampleDegrees v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [shearMatrix5, sampleDegrees, Matrix.det_fin_two]
  · intro v v' hVertexRelation
    fin_cases v <;> fin_cases v' <;> simp_all [shearMatrix5, sampleDegrees]
  · intro v
    unfold matrixHeight
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [shearMatrix5, sampleDegrees]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [shearMatrix5, sampleDegrees]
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
  exact Uniform2.toPaired (E' := B) (by simpa [e, pair2] using h2)

open Classical in
theorem interpolation_sample_eq {A : ArithmeticModel} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (algClosureZMod P) → (A.res P).M.F)
    (hz : ∀ v, z ((((sampleDegrees v : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = y v) :
    supportFiberLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((sampleDegrees v : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z
        (((6 : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      hDataZ (P : ℕ) (fun i => ((sampleDegrees i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [WeightedStepFiberCompatibility.integer_interp_eq_fibre_interp (w := fun x => z (embed2 (P : ℕ) x)) (fun i => by rw [WeightedStepFiberCompatibility.prime_embedding_integer_node]; exact hz i) 6,
    ← AuxiliaryTheory.CoordinateModels.WindowEstimates.supportFiberLimit_primeField, WeightedStepFiberCompatibility.prime_embedding_integer_node]
  congr 1
  ext x
  simp [WeightedStepFiberCompatibility.threeBranchMatrices, WeightedStepFiberCompatibility.prime_embedding_integer_node]

end SamplePolynomial

end ZeroEstimates

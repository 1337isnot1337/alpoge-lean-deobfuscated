/- Reading edition
Constructs an invertible binomial transformation with coordinate-dependent parameters and
proves preservation of nondegeneracy, compatibility with profile scaling, and vanishing
first moment.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.ZeroEstimates.R.ResidueConeCombinationLaws
public import P.ZeroEstimates.C.ConeCombinationMomentAndDistanceLaws
public import P.Zeta.P.PascalShiftMatrixAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem binomial_matrix_neg_apply_cancel2 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix (-a) (ProjectiveLineShells.binomialMatrix a v) = v := by
  simp only [ProjectiveLineShells.binomialMatrix, Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, neg_add_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem binomial_matrix_apply_neg_cancel {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix a (ProjectiveLineShells.binomialMatrix (-a) v) = v := by
  simp only [ProjectiveLineShells.binomialMatrix, Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, add_neg_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

def indexedBinomialEquiv {R : Type} [CommRing R] {ι G : Type} {r : ℕ} (s : G → R) :
    ((ι × Fin (r + 1)) × G → R) ≃ ((ι × Fin (r + 1)) × G → R) where
  toFun V ν := ProjectiveLineShells.binomialMatrix (s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  invFun V ν := ProjectiveLineShells.binomialMatrix (-s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  left_inv V := by
    funext ν
    exact congrFun (binomial_matrix_neg_apply_cancel2 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  right_inv V := by
    funext ν
    exact congrFun (binomial_matrix_apply_neg_cancel (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2

open Classical in
theorem nondegenerate_indexed_binomial {P : Nat.Primes} {n : ℕ} {κ : Type} [Fintype κ] {r : ℕ}
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 (fun o i => E i o)) :
    Uniform2 (fun o (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      ProjectiveLineShells.binomialMatrix (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) :=
  Locality.nondegenerate_comp_equiv hE (indexedBinomialEquiv s)

set_option maxHeartbeats 800000 in
open Classical in
theorem binomial_cone_point_smul (w : Setup2 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, IsDecreasingProfile n (A β i)) (t : ℝ≥0)
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 (fun o i => E i o)) :
    binomialConePoint w P n (fun β i => t • A β i) s E = t • binomialConePoint w P n A s E := by
  have h := w.toBase5.cone_sum_smul P h7 (a := fun ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A ν.1.1 ν.1.2)
    (fun ν => hA ν.1.1 ν.1.2) t (nondegenerate_indexed_binomial s E hE)
  unfold binomialConePoint
  exact h

set_option maxHeartbeats 800000 in
open Classical in
theorem binomial_cone_first_moment_zero (w : Setup2 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, IsDecreasingProfile n (A β i))
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 (fun o i => E i o)) :
    (binomialConePoint w P n A s E).mean2 = 0 := by
  have h := w.toBase5.cone_sum_first_moment_zero P h7 (fun ν => hA ν.1.1 ν.1.2) (nondegenerate_indexed_binomial s E hE)
  unfold binomialConePoint
  exact h

theorem dist_smul_smul3 {K : Type} [Field K] {M : FiniteRankModel.{0} K} (x y : M.F) (t : ℝ≥0) :
    dist (t • x) (t • y) = t * dist x y :=
  AuxiliaryTheory.MetricCone.dist_smul_smul t x y

end ZetaTheory.GridApproximation.RenamingEquivariance

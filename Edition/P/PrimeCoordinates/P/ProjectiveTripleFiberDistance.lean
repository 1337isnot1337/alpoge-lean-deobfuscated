/- Reading edition
Shows that projective triple extensions recover the scaled filtration at one and bounds
the generic fiber distance by the sum of three filtration distances.
-/

module
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs
public import P.PrimeCoordinates.E.ExactAffineBinomialShift

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_zero : embed2 (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [embed2]
omit [CharP K p] [IsAlgClosed K] in
theorem primeFieldProjectiveEmbedding_one : embed2 (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [embed2]
omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_infty : embed2 (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [embed2]

variable {L : OnePoint K → TriBits M}

open Classical in
theorem supportFiberLimit_smul_pow_one (hL : IsProjectiveTripleExtension p L) (e : ℕ) :
    supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (embed2 p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, projective_embedding_zero, primeFieldProjectiveEmbedding_one, projective_embedding_infty]
  have h := supportFiberLimit_prime_smul p L (embed2 p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(frobenius_fixes_prime_points p e _).1, hN, hL.hPreservesExtremal2, primeFieldProjectiveEmbedding_one] at h
  exact h

theorem dist_genericFiber_le (hL : IsProjectiveTripleExtension p L) (e : ℕ) (T : ThreePointData M) : dist (T.exists_geometric_base_change.supportFiltration.eval2 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → TriBits M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have hThreePointEq : supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.exists_geometric_base_change.supportFiltration.eval2 (1, 1) := by
    refine supportFiberLimit_eq_filtration p _ z _ T.exists_geometric_base_change ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [ThreePointData.exists_geometric_base_change, ThreePointData.threeBranchMatrices, Data2.ratio_scalar_descends, point2]
    · intro v
      fin_cases v <;> simp [ThreePointData.exists_geometric_base_change, z]
  rw [← hThreePointEq, ← supportFiberLimit_smul_pow_one p hL e]
  refine (dist_supportFiberLimit_le p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    supportFiberLimit_smul_pow_one p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps

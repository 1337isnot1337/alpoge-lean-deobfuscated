/- Reading edition
For a projective triple extension L, supportFiberLimit of p^e • L on {0, 1, ∞} at 1
is p^e • L 1, bounding dist to supportFiltration at (1, 1) by distances at 0, 1, ∞.
-/

module

public import P.PrimeCoordinates.P.PrimeProjectiveTripleConditions
public import P.PrimeCoordinates.A.AffineWeightedFiltrationShift

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_zero : embed2 (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem primeFieldProjectiveEmbedding_one : embed2 (K := K) p (1 : ZMod p) = (1 : K) :=
    congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_infty : embed2 (K := K) p OnePoint.infty = OnePoint.infty := rfl

variable {L : OnePoint K → UnitFiltration M}

open Classical in
theorem supportFiberLimit_smul_pow_one (hL : IsProjectiveTripleExtension p L) (e : ℕ) :
    supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (embed2 p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, projective_embedding_zero,
        primeFieldProjectiveEmbedding_one, projective_embedding_infty]
  have h := supportFiberLimit_prime_smul p L (embed2 p (1 : ZMod p))
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(frobenius_fixes_prime_points p e _).1, nodes, hL.supportFiberLimit_eq, primeFieldProjectiveEmbedding_one] at h

theorem dist_fiber_at_one_le (hL : IsProjectiveTripleExtension p L) (e : ℕ) (T : FiltrationConfiguration M) :
    dist (T.threeBranchData.supportFiltration.eval2 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → UnitFiltration M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib : supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.threeBranchData.supportFiltration.eval2 (1, 1) := by
    refine supportFiberLimit_eq_filtration p _ z _ T.threeBranchData ![(0 : K), OnePoint.infty,
        (1 : K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [Data2.formValue, FiltrationConfiguration.threeBranchData,
        FiltrationConfiguration.threeBranchMatrices, point2]
    · fin_cases v <;> simp [FiltrationConfiguration.threeBranchData, z]
  rw [← fib]
  conv_lhs => rw [← supportFiberLimit_smul_pow_one p hL e]
  refine (dist_supportFiberLimit_le p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]

end AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds

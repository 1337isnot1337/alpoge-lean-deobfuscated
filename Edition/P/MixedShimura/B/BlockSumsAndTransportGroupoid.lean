/- Reading edition
Expresses theta values as convergent sums, builds block direct sums of matrices with index
equivalences, and shows Galois transports combine on block sums to form a groupoid.
-/

import P.MixedShimura.M.MatrixCastsAndBlockTransportLemmas
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.G
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints (complexEquality L tripleNormLimit AffineThetaData integralSymplecticBlock hInitialBound3 ValuationFieldModels extendedForm BlockMatrix matrixCentralizer realPeriodCoords hMem8 intToComplex3 integerLattice4 congr_iff_limMatrix_eq congruent_iff_map_eq theta_datum compatibleLift_iff_transport IsAsymptoticallyDivisible HasBoundedDenominator4 topRightBlock bottomRightBlock standard_J_symplecticForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)} {u : ℕ → MatrixFamily (g + r) ℤ}
variable {g₁ r₁ : ℕ}

def extendIntByZero (r : ℕ) (n : Fin g → ℤ) : Fin (g + r) → ℤ := Fin.addCases n fun _ => 0
theorem rankStructure_eq_tsum (T : CoordinateFamily (g + r)) (y : SymplecticIndex (g + r) → ℚ) : rankStructure T y = ∑' n, GaloisActionOnDomainPoints.term T (fun i => (y i : ℂ)) (extendIntByZero r n) := by
  refine tsum_congr fun n => ?_
  have : (fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      matrixCentralizer (extendIntByZero r n) - (fun i => (y i : ℂ)) ∘ .inr := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [extendIntByZero, GaloisActionOnDomainPoints.intVecToComplex_apply, sub_eq_add_neg]
  simp only [this, GaloisActionOnDomainPoints.term]
  congr 1
  generalize matrixCentralizer (extendIntByZero r n) - _ = w
  simp [dotProduct, sub_eq_add_neg, neg_div]
theorem summable_norm_term3 (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℂ) : Summable fun n => ‖GaloisActionOnDomainPoints.term T y (extendIntByZero r n)‖ := by
  have : ∀ z n, GaloisActionOnDomainPoints.thetaTerm3 T z (extendIntByZero r n) = GaloisActionOnDomainPoints.thetaTerm3 (tau2 T) (z ∘ Fin.castAdd r) n := fun z n => by
    simp [GaloisActionOnDomainPoints.thetaTerm3, dotProduct, mulVec, Fin.sum_univ_add, extendIntByZero, tau2, GaloisActionOnDomainPoints.intVecToComplex_apply]
  simp only [GaloisActionOnDomainPoints.theta_term_eq hT.1, norm_mul, this]; exact (GaloisActionOnDomainPoints.summable_norm_thetaTerm2 hT.2 _).mul_left _
def exTraceFactor (g₁ r₁ g r : ℕ) : SymplecticIndex (g₁ + r₁) ⊕ SymplecticIndex (g + r) ≃ SymplecticIndex ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((blockIndexEquiv g₁ r₁ g r).sumCongr (blockIndexEquiv g₁ r₁ g r))
theorem blockSum_apply {R : Type} [Zero R] (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) (p q) :
    left_auxiliary_condition_proof A B (exTraceFactor g₁ r₁ g r p) (exTraceFactor g₁ r₁ g r q) = fromBlocks A 0 0 B p q := by
  change fromBlocks A 0 0 B ((exTraceFactor g₁ r₁ g r).symm _) ((exTraceFactor g₁ r₁ g r).symm _) = _
  simp
theorem blockSumIndex_inl_inl (i) : exTraceFactor g₁ r₁ g r (.inl (.inl i)) = .inl (blockIndexEquiv g₁ r₁ g r (.inl i)) := rfl
theorem blockSumIndex_inl_inr (i) : exTraceFactor g₁ r₁ g r (.inl (.inr i)) = .inr (blockIndexEquiv g₁ r₁ g r (.inl i)) := rfl
theorem blockSumIndex_inr_inl (i) : exTraceFactor g₁ r₁ g r (.inr (.inl i)) = .inl (blockIndexEquiv g₁ r₁ g r (.inr i)) := rfl
theorem blockSumIndex_inr_inr (i) : exTraceFactor g₁ r₁ g r (.inr (.inr i)) = .inr (blockIndexEquiv g₁ r₁ g r (.inr i)) := rfl
theorem theta_block_diagonal_eq_mul {s : CoordinateFamily (g₁ + r₁)} (hs : s ∈ siegelBlockMatrices g₁ r₁) (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex ((g₁ + g) + (r₁ + r)) → ℚ) :
    rankStructure (reindexedBlockDiagonal s T) y = rankStructure s (fun i => y (exTraceFactor g₁ r₁ g r (.inl i))) * rankStructure T fun i => y (exTraceFactor g₁ r₁ g r (.inr i)) := by
  rw [rankStructure_eq_tsum, rankStructure_eq_tsum, rankStructure_eq_tsum, tsum_mul_tsum_of_summable_norm (summable_norm_term3 hs _) (summable_norm_term3 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have e1 : ∀ i, extendIntByZero (r₁ + r) (Fin.appendEquiv g₁ g n) (blockIndexEquiv g₁ r₁ g r (.inl i)) = extendIntByZero r₁ n.1 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [extendIntByZero, blockIndexEquiv]
  have e2 : ∀ i, extendIntByZero (r₁ + r) (Fin.appendEquiv g₁ g n) (blockIndexEquiv g₁ r₁ g r (.inr i)) = extendIntByZero r n.2 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [extendIntByZero, blockIndexEquiv]
  simp only [GaloisActionOnDomainPoints.term, ← GaloisActionOnDomainPoints.ex_add, dotProduct, mulVec, ← (blockIndexEquiv g₁ r₁ g r).sum_comp, Fintype.sum_sum_type, reindexedBlockDiagonal,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.sub_apply, GaloisActionOnDomainPoints.intVecToComplex_apply,
    Function.comp, e1, e2, blockSumIndex_inl_inl, blockSumIndex_inl_inr, blockSumIndex_inr_inl, blockSumIndex_inr_inr]
  congr 1; ring
theorem rel_blockSum2 {N : ℕ} {A A' : MatrixFamily (g₁ + r₁) ℤ} {B B' : MatrixFamily (g + r) ℤ} (h : CongruentMod N A A') (h' : CongruentMod N B B') :
    CongruentMod N (left_auxiliary_condition_proof A B) (left_auxiliary_condition_proof A' B') := fun p q => by
  obtain ⟨p | p, rfl⟩ := (exTraceFactor g₁ r₁ g r).surjective p <;> obtain ⟨q | q, rfl⟩ := (exTraceFactor g₁ r₁ g r).surjective q <;>
    rw [Matrix.sub_apply, blockSum_apply, blockSum_apply]
  exacts [h p q, by simp, by simp, h' p q]
theorem blockSum_eq_submatrix (A : MatrixFamily (g₁ + r₁) ℤ) (B : MatrixFamily (g + r) ℤ) :
    left_auxiliary_condition_proof A B = (fromBlocks A 0 0 B).submatrix (exTraceFactor g₁ r₁ g r).symm (exTraceFactor g₁ r₁ g r).symm := rfl
theorem blockSum_mul (A A' : MatrixFamily (g₁ + r₁) ℤ) (B B' : MatrixFamily (g + r) ℤ) : left_auxiliary_condition_proof A B * left_auxiliary_condition_proof A' B' = left_auxiliary_condition_proof (A * A') (B * B') := by
  rw [blockSum_eq_submatrix, blockSum_eq_submatrix, blockSum_eq_submatrix, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem blockSum_transpose2 (A : MatrixFamily (g₁ + r₁) ℤ) (B : MatrixFamily (g + r) ℤ) : (left_auxiliary_condition_proof A B)ᵀ = left_auxiliary_condition_proof Aᵀ Bᵀ := by simp [left_auxiliary_condition_proof, fromBlocks_transpose]
theorem smul_J_eq_blockSum (k : ℤ) : k • J (Fin ((g₁ + g) + (r₁ + r))) ℤ = left_auxiliary_condition_proof (k • J (Fin (g₁ + r₁)) ℤ) (k • J (Fin (g + r)) ℤ) := by
  ext p q
  obtain ⟨p, rfl⟩ := (exTraceFactor g₁ r₁ g r).surjective p
  obtain ⟨q, rfl⟩ := (exTraceFactor g₁ r₁ g r).surjective q
  rw [blockSum_apply]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [J, blockSumIndex_inl_inl, blockSumIndex_inl_inr, blockSumIndex_inr_inl, blockSumIndex_inr_inr, one_apply, -zsmul_eq_mul]
theorem transport_blockSum (l1 : coefficientNorm2) (hAuxInput18 : ProductCompatibilityStatement) (b1 : hBOne) (m : GaloisThetaTransport2 σ T T' u) {s s' : CoordinateFamily (g₁ + r₁)} {u₁ : ℕ → MatrixFamily (g₁ + r₁) ℤ}
    (m₁ : GaloisThetaTransport2 σ s s' u₁) : GaloisThetaTransport2 σ (reindexedBlockDiagonal s T) (reindexedBlockDiagonal s' T') fun N => left_auxiliary_condition_proof (u₁ N) (u N) := by
  have a := ((hAuxInput18 g₁ r₁ g r).1 s T).1.2 ⟨m₁.src, m.src⟩
  have b := ((hAuxInput18 g₁ r₁ g r).1 s' T').1.2 ⟨m₁.tgt, m.tgt⟩
  obtain ⟨κ, hκ, V⟩ := m.val
  obtain ⟨κ₁, hκ₁, V₁⟩ := m₁.val
  refine transport_of_matchesOnTorsion l1 b1 a b (matches_on_torsion_of_theta_transform b1 a b (fun N N' p q => rel_blockSum2 (m₁.action_entry_compatible N N' p q) (m.action_entry_compatible N N' p q)) (fun N j => ?_)
    (fun N hN => ?_) ⟨κ₁ * κ, mul_ne_zero hκ₁ hκ, fun N N' p q y => ?_⟩)
  · have e1 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = exTraceFactor g₁ r₁ g r (.inl (.inr (Fin.natAdd g₁ j))) :=
      fun j => by simp [blockSumIndex_inl_inr, blockIndexEquiv]
    have e2 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = exTraceFactor g₁ r₁ g r (.inr (.inr (Fin.natAdd g j))) :=
      fun j => by simp [blockSumIndex_inr_inr, blockIndexEquiv]
    ext x
    obtain ⟨x, rfl⟩ := (exTraceFactor g₁ r₁ g r).surjective x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [e1, blockSum_apply]; rcases x with x | x <;> simp [m₁.row, Pi.single_apply]
    · rw [e2, blockSum_apply]; rcases x with x | x <;> simp [m.row, Pi.single_apply]
  · obtain ⟨k, h1, h2⟩ := m.mul N hN
    obtain ⟨k₁, h3, h4⟩ := m₁.mul N hN
    refine ⟨k, h1, ?_⟩
    rw [smul_J_eq_blockSum k, ← one_smul ℤ (J (Fin ((g₁ + g) + (r₁ + r))) ℤ), smul_J_eq_blockSum, one_smul, one_smul, blockSum_transpose2, blockSum_mul, blockSum_mul]
    exact rel_blockSum2 (congr_iff_limMatrix_eq.2 ((congr_iff_limMatrix_eq.1 h4).trans (by
      rw [GaloisActionOnDomainPoints.reduceMod_smul, GaloisActionOnDomainPoints.reduceMod_smul, GaloisActionOnDomainPoints.intCast_eq_of_exp_div_eq hN (h3.symm.trans h1)]))) h2
  · rw [theta_block_diagonal_eq_mul m₁.src m.src, theta_block_diagonal_eq_mul m₁.tgt m.tgt, map_mul, V₁ N N' p q fun i => y (exTraceFactor g₁ r₁ g r (.inl i)),
      V N N' p q fun i => y (exTraceFactor g₁ r₁ g r (.inr i)), mul_mul_mul_comm]
    congr 3 <;> ext i <;>
      simp only [mulVec, dotProduct, ← (exTraceFactor g₁ r₁ g r).sum_comp, blockSum_apply, Fintype.sum_sum_type (α₁ := SymplecticIndex (g₁ + r₁)),
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
theorem transport_groupoid_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hRouting4 : JacobiGroupLiftStatement) (hHeightBound41 : MixedCoordinateStatement) (hAuxInput18 : ProductCompatibilityStatement) (b1 : hBOne) : GaloisTransportGroupoid := by
  refine fun g r => ⟨fun σ T T' u m => ⟨?_, fun σ' T'' u' m' => transport_of_matchesOnTorsion l1 b1 m.src m'.tgt ?_,
    fun _ _ _ _ _ m₁ => transport_blockSum l1 hAuxInput18 b1 m m₁, fun _ D => exists_pullback_transport l1 hHeightBound41 b1 m D⟩,
    fun γ a b _ hT => transport_refl_of_symplectic l1 routing_lower_bound hRouting4 hHeightBound41 b1 γ a b hT⟩
  · obtain ⟨W, a, b⟩ := (matches_on_torsion_of_matrix_compatibility b1 m).inv2 (theta_datum l1 m.pure.tgt)
    refine ⟨_, transport_of_reindexed l1 b1 m.tgt m.src a, fun N hN => rel_blockRestrict_iff.1 (congr_iff_limMatrix_eq.2 ?_)⟩
    rw [blockRestrict_mul, blockRestrict_reindex, map_mul, (b N hN).1, reindexedSubmatrix, submatrix_one_equiv, map_one]
  · simp only [blockRestrict_mul]
    exact ⟨(matches_on_torsion_of_matrix_compatibility b1 m).am.trans (matches_on_torsion_of_matrix_compatibility b1 m').am, fun N j => (((matches_on_torsion_of_matrix_compatibility b1 m').row N).mul _ j).trans ((matches_on_torsion_of_matrix_compatibility b1 m).row N j)⟩

end MixedShimura2.G

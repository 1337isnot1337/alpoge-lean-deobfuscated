/- Reading edition
Bounds the index count and joint box entropies by T and T², then combines a distance
hypothesis on sheared outputs to give a gram lower bound for the opposite cell.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.V.VanishingWeightGramEstimates
public import P.Zeta.L.LevelInductionHypotheses

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GramLowerAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem entropy_box_eq_sum_log {σ : Type} [Fintype σ] [DecidableEq σ] {M : σ → ℕ} [∀ α, NeZero (M α)] {X : SampleDomain → ZetaTheory.WeightedStepFiberCompatibility.Box M}
    (hX : Uniform2 X) : H X = ∑ α, Real.log (M α) := by
  rw [hX.H]
  simp only [ZetaTheory.WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  exact Real.log_prod fun α _ => by exact_mod_cast NeZero.ne (M α)

theorem card_index_le_T {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Pl Rest σ : Type} [Fintype σ] {e : PairDecomposition Pl Rest σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H₀ : ℝ} (hC : LevelInductionData c sc g e st m l L q₀ N Q H₀) :
    (Fintype.card σ : ℝ) ≤ sc.T := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  refine hC.card_le.trans ?_
  calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem entropy_add_le_T_sq {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ]
    {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] {H₀ : ℝ} (hC : LevelInductionData c sc g e st m l L q₀ N Q H₀) {Z : SampleDomain → ZetaTheory.WeightedStepFiberCompatibility.Box N} (hDataZ : Uniform2 Z)
    {X : SampleDomain → ZetaTheory.WeightedStepFiberCompatibility.Box Q} (hX : Uniform2 X) : H Z + H X ≤ sc.T ^ 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT5
  have hLogNLeLogQ : ∀ α, Real.log (N α) ≤ Real.log (Q α) := fun α => by
    have hNPos : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h1 := hC.alphaProductBound α
    have h2 : (N α : ℝ) * 1 ≤ N α * sc.T ^ c := mul_le_mul_of_nonneg_left hOneLeTPow hNPos.le
    exact Real.log_le_log hNPos (by linarith)
  have hQ : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : ∑ α, Real.log (N α) ≤ ∑ α, Real.log (Q α) := Finset.sum_le_sum fun α _ => hLogNLeLogQ α
  have hc := card_index_le_T hC
  have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : sc.T * (sc.T / 100) * 2 ≤ sc.T ^ 2 := by nlinarith
  rw [entropy_box_eq_sum_log hDataZ, entropy_box_eq_sum_log hX]
  linarith

theorem opposite_cell_gram_lower_of_dist {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ]
    (e : PairDecomposition Pl Rest σ) (st : σ → ℕ → ℝ → ℝ≥0) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ) (Z : SampleDomain → ZetaTheory.WeightedStepFiberCompatibility.Box N) (hDataZ : Uniform2 Z) (B : SignedDigitExpansion) (hNondegPair11 : B.Is Z) {o : ℝ}
    (hDist14 : ∀ B' : SampleDomain → ZetaTheory.WeightedStepFiberCompatibility.Box Q, Uniform2 (pair2 B' Z) →
      dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
          partitionValue w.A.toEquivariantModel B')
        ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') ≤ o)
    (htop : ∀ B' : SampleDomain → ZetaTheory.WeightedStepFiberCompatibility.Box Q, Uniform2 B' → H Z + H B' ≤ sc.T ^ 2) :
    -(∑ α, totalWeight5 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) - sc.T * o ≤
      pairing2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (B.neg2 w.A.toEquivariantModel) := by
  have hKerZEqCoord : Setoid.ker Z = B.coord3 := hNondegPair11
  obtain ⟨E, I', hd, hE, hCopy⟩ := exists_disjoint_uniform_copy (ZetaTheory.WeightedStepFiberCompatibility.Box Q) B.I
  have hRenamedNondeg : Uniform2 (rename2 B.g E) := hE.rename2 B.g
  have hRenamedExpansion : (⟨B.g, I'⟩ : SignedDigitExpansion).Is (rename2 B.g E) := by
    have := is_move hCopy B.g
    simpa [SignedDigitExpansion.move, SignedDigitExpansion.copySupport] using this
  have hRenamedKerEqCoord : Setoid.ker (rename2 B.g E) = (⟨B.g, I'⟩ : SignedDigitExpansion).coord3 := hRenamedExpansion
  have hInverseExpansion : (SignedDigitExpansion.copySupport B.I).Is (rename2 B.g⁻¹ Z) := by
    have := is_move hNondegPair11 B.g⁻¹
    rwa [move_inv_eq_copySupport] at this
  have hind : Indep (rename2 B.g E) Z := by
    have h1 := (indep_of_disjoint_supports (dependsOn_of_copySupport_is hCopy) (dependsOn_of_copySupport_is hInverseExpansion) hd.symm).rename2 B.g
    rwa [rename_rename_inv] at h1
  have hP : Uniform2 (pair2 (rename2 B.g E) Z) := nondegenerate_pair_iff.2 ⟨hRenamedNondeg, hDataZ, hind⟩
  have hsplit : (SignedDigitExpansion.mk B.g (B.I ∪ I')).Split2 B ⟨B.g, I'⟩ := DigitPartitions.expansion_union_split B.g hd
  set B' := rename2 B.g E with hB'
  set W := w.A.toEquivariantModel with hW
  set B₀ : SignedDigitExpansion := SignedDigitExpansion.mk B.g (B.I ∪ I') with hB₀
  set B₂ : SignedDigitExpansion := ⟨B.g, I'⟩ with hB₂
  set F := partitionValue W B' with hF
  set x := (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z with hx
  set y := (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) with hy
  have hSplit := hsplit.top_and_neg_decomposition (W := W)
  have hTopEq3 : B.top W = partitionValue W Z := by
    show W.F (PartitionPath.F B.coord3) = W.F (PartitionPath.F (Setoid.ker Z))
    rw [hKerZEqCoord]
  have hTopEqF : B₂.top W = F := by
    show W.F (PartitionPath.F B₂.coord3) = W.F (PartitionPath.F (Setoid.ker B'))
    rw [hRenamedKerEqCoord]
  have hNegEq2 : B.neg2 W = F ⊞₂ B₀.neg2 W := by rw [hSplit.2.2, hTopEqF]
  have hTopEqPair : B₀.top W = partitionValue W (pair2 B' Z) := by rw [hSplit.1, hTopEq3, hTopEqF, box_comm, (partitionElement_pair_of_indep hind).1]
  have hTopNorm : norm2 (B₀.top W) ^ 2 ≤ sc.T ^ 2 := by
    rw [hTopEqPair, normFromZero_partitionElement_sq hP.1]
    have h1 := joint_entropy_le_add hRenamedNondeg.1 hDataZ.1
    have h2 := htop B' hRenamedNondeg
    linarith
  have hFixZX : Invariant2 Z x := (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).fix Z hDataZ
  have hxB : B.On2 x := Invariant2.on hFixZX (Eq.symm hKerZEqCoord).le
  have hx0 : B₀.On2 x := hsplit.on hxB
  have hFCondition : B₂.On2 F := by
    have := (SignedDigitExpansion.on_top (W := W) B₂).1
    rwa [hTopEqF] at this
  have hF0 : B₀.On2 F := hsplit.symm.on hFCondition
  have hNegBoxTopZero : B₀.neg2 W ⊞₂ B₀.top W = 0 := DigitPartitions.neg_box_top2 B₀
  have hGramBoxAdd : pairing2 (B₀.neg2 W) (x ⊞₂ F) = pairing2 (B₀.neg2 W) x + pairing2 (B₀.neg2 W) F :=
    Orthogonal2.inner_box_of_compatible hNegBoxTopZero (DigitPartitions.orthogonal_top_neg hx0).symm (DigitPartitions.orthogonal_top_neg hF0).symm
  have hNegNormLeT : norm2 (B₀.neg2 W) ≤ sc.T := by
    have h1 := (norm_inner_dist_of_box_eq_zero hNegBoxTopZero).1
    have h2 := normOf_nonneg (B₀.neg2 W)
    have hT : (0 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
    rw [h1] at hTopNorm
    nlinarith
  have hxF : pairing2 x F = 0 := by
    rw [inner_comm]
    have := DigitPartitions.gram_box_indep hind (polar_partitionElement hRenamedNondeg.1) (partitionElement_fixedByStabilizer hRenamedNondeg.1) (stabilizer_fixed_closed_subcone Z).1.zero hFixZX
    simpa using this
  have h1 : pairing2 x F + pairing2 x (B₀.neg2 W) ≤ pairing2 x (B.neg2 W) := by
    rw [hNegEq2]
    exact inner_box_left_of_compatible x F _
  have hd' := hDist14 B' hP
  have hlip := abs_inner_sub_le_norm_mul_dist (B₀.neg2 W) (y ⊞₂ F) (x ⊞₂ F)
  have hnd : norm2 (B₀.neg2 W) * dist (y ⊞₂ F) (x ⊞₂ F) ≤ sc.T * o :=
    mul_le_mul hNegNormLeT hd' dist_nonneg (by linarith [sc.hundred_le_T])
  have h2 : pairing2 (B₀.neg2 W) y + pairing2 (B₀.neg2 W) F ≤ pairing2 (B₀.neg2 W) (y ⊞₂ F) := inner_box_left_of_compatible _ _ _
  have hV : Uniform2 fun o => liftAdd (B' o) (Z o) := TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced _ hP
  have hS : Uniform2 fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) :=
    TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) _ hV
  have hCombinedNondeg : ∀ α, Uniform2 fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) α :=
    ((nondegenerate_family_iff (E := fun α o => e.shearMatrix u (liftAdd (B' o) (Z o)) α)).1 hS).1
  set f : σ → w.A.M.F := fun α => (J α).toRationalApproximantFamily.toStructuralData.Y fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) α with hf
  have hyf : y = coneSum Finset.univ f := rfl
  have h4 : ∑ α, pairing2 (B₀.neg2 W) (f α) ≤ pairing2 (B₀.neg2 W) y := by
    rw [hyf]
    exact sum_inner_le_inner_finset_box_sum _ Finset.univ f
  have h5 : ∀ α, -totalWeight5 sc.n (st α) - 100 * sc.e * sc.T ^ 2 ≤ pairing2 (B₀.neg2 W) (f α) := fun α => by
    rw [inner_comm]
    exact Setup2.VanishingWeights.gram_signedDigit_lower_bound w (J α) (hCombinedNondeg α) B₀ hTopNorm
  have hGramSumLower : ∑ α, (-totalWeight5 sc.n (st α) - 100 * sc.e * sc.T ^ 2) ≤ ∑ α, pairing2 (B₀.neg2 W) (f α) :=
    Finset.sum_le_sum fun α _ => h5 α
  have h7 : ∑ α, (-totalWeight5 sc.n (st α) - 100 * sc.e * sc.T ^ 2) =
      -(∑ α, totalWeight5 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGramSymm : pairing2 x (B₀.neg2 W) = pairing2 (B₀.neg2 W) x := inner_comm _ _
  have hLipUpper := (abs_le.1 hlip).2
  linarith

end ZetaTheory.IsAdmissibleZeta.GramLowerAssembly

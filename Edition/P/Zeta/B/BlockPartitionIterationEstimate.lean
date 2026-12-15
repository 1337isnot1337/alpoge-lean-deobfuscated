/- Reading edition
Combines independence and determination assumptions on block coordinates to bound the
distance after adding a common partition, with explicit entropy contributions.
-/

module

public import P.Zeta.I.IndependentPartitionBoxDistance
public import P.Zeta.M.MeanZeroPartitionBracketLemmas
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.PartitionIteration

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace

variable (A : ArithmeticModel) {BlockData4 InputCoords InputData OutputData BlockDataPrime OutputCoords AuxData AuxCoords : Type} [Fintype BlockData4] [Fintype InputCoords] [Fintype InputData] [Fintype OutputData]

set_option maxHeartbeats 800000 in
theorem dist_box_block_partition_le {r : SampleDomain → BlockData4} {B'' : SampleDomain → InputCoords} {X' : SampleDomain → InputData} {c : SampleDomain → OutputData} {B' : SampleDomain → BlockDataPrime}
    {X : SampleDomain → OutputCoords} {V : SampleDomain → AuxData} {W : SampleDomain → AuxCoords}
    (hU : Uniform2 (fun o => (r o, B'' o, X' o, c o)))
    (hBPrimeDetermined : determinedBy B' (pair2 r (pair2 B'' c))) (hRDetermined : determinedBy (pair2 r (pair2 B'' c)) (pair2 B' c))
    (hBPrimeIndep : Indep B' (pair2 X' c)) (hXDetermined4 : determinedBy X (pair2 X' c)) (hVDetermined4 : determinedBy V (pair2 B'' X'))
    (hIndepWC : Indep W c)
    {f x y z : A.M.F} (hErrorNonneg19 : f.mean2 = 0) (hx0 : x.mean2 = 0) (hy0 : y.mean2 = 0) (hZNonneg3 : z.mean2 = 0)
    (hff : Invariant2 W f) (hxf : Invariant2 V x) (hyf : Invariant2 X y) (hzf : Invariant2 X' z)
    {ε o δ ℓ Λ T : ℝ} (hε : 0 ≤ ε) (ho : 0 ≤ o) (hΛ : 1 ≤ Λ) (hHeightCLe : H c ≤ T) (hHeightBPrime : H B' ≤ T)
    (h1 : dist (f ⊞₂ partitionValue A.toEquivariantModel B') (y ⊞₂ partitionValue A.toEquivariantModel B') ≤ ε)
    (h2 : dist (f ⊞₂ partitionValue A.toEquivariantModel r) (x ⊞₂ partitionValue A.toEquivariantModel r) ≤ ε)
    (h3 : pairing2 x (partitionValue A.toEquivariantModel B'') ≤ o)
    (hC : dist (x ⊞₂ partitionValue A.toEquivariantModel B'') (z ⊞₂ partitionValue A.toEquivariantModel B'') ≤ δ)
    (affine_height_le_projection_add_const : -ℓ ≤ pairing2 f (partitionValue A.toEquivariantModel (pair2 B'' c))) :
    dist (y ⊞₂ partitionValue A.toEquivariantModel c) (z ⊞₂ partitionValue A.toEquivariantModel c) ≤
      δ + 2 * ε +
        √(2 * (2 * Λ * (o + ε * √(H (pair2 r (pair2 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T +
          ε * √(H c))) +
        √(2 * (o + ε * √(H (pair2 B'' c))) + 2 * ℓ) := by
  classical
  let eA : BlockData4 × InputCoords × InputData × OutputData ≃ OutputData × ((InputCoords × InputData) × BlockData4) :=
    { toFun := fun t => (t.2.2.2, ((t.2.1, t.2.2.1), t.1))
      invFun := fun s => (s.2.2, s.2.1.1, s.2.1.2, s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : BlockData4 × InputCoords × InputData × OutputData ≃ ((InputCoords × InputData) × OutputData) × BlockData4 :=
    { toFun := fun t => (((t.2.1, t.2.2.1), t.2.2.2), t.1)
      invFun := fun s => (s.2, s.1.1.1, s.1.1.2, s.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let reorderEquiv : BlockData4 × InputCoords × InputData × OutputData ≃ (InputCoords × InputData) × (BlockData4 × OutputData) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let regroupEquiv : BlockData4 × InputCoords × InputData × OutputData ≃ InputCoords × ((BlockData4 × InputData) × OutputData) :=
    { toFun := fun t => (t.2.1, ((t.1, t.2.2.1), t.2.2.2))
      invFun := fun s => (s.2.1.1, s.1, s.2.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hNondegA : Uniform2 (pair2 c (pair2 (pair2 B'' X') r)) := nondegenerate_comp_equiv hU eA
  have hNondegB : Uniform2 (pair2 (pair2 (pair2 B'' X') c) r) := nondegenerate_comp_equiv hU eB
  have hNondegC : Uniform2 (pair2 (pair2 B'' X') (pair2 r c)) := nondegenerate_comp_equiv hU reorderEquiv
  have hNondegD : Uniform2 (pair2 B'' (pair2 (pair2 r X') c)) := nondegenerate_comp_equiv hU regroupEquiv
  have hIndepCRest : Indep c (pair2 (pair2 B'' X') r) := (nondegenerate_pair_iff.1 hNondegA).2.2
  have hIndepRestR : Indep (pair2 (pair2 B'' X') c) r := (nondegenerate_pair_iff.1 hNondegB).2.2
  have hIndepBXRC : Indep (pair2 B'' X') (pair2 r c) := (nondegenerate_pair_iff.1 hNondegC).2.2
  have hIndepBRest : Indep B'' (pair2 (pair2 r X') c) := (nondegenerate_pair_iff.1 hNondegD).2.2
  have hDetBC : determinedBy (pair2 B'' c) (pair2 (pair2 B'' X') c) := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have hIndepRBC : Indep r (pair2 B'' c) := hIndepRestR.symm.mono (factors_through_self _) hDetBC
  have hIndepCBX : Indep c (pair2 B'' X') := hIndepCRest.mono (factors_through_self _) (fst_factors_through_pair _ _)
  have hIndepBC : Indep B'' c := hIndepBRest.mono (factors_through_self _) (snd_factors_through_pair _ _)
  have hRCDetermined : determinedBy (pair2 r c) (pair2 (pair2 r X') c) := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have hIndepBRC : Indep B'' (pair2 r c) := hIndepBRest.mono (factors_through_self _) hRCDetermined
  have hIndepXCB : Indep (pair2 X' c) B' := hBPrimeIndep.symm
  have TensorIndex2 : Indep B' c := hBPrimeIndep.mono (factors_through_self _) (snd_factors_through_pair _ _)
  have hRCIndep : Indep r c := hIndepRBC.mono (factors_through_self _) (snd_factors_through_pair _ _)
  have hLr : Loc r := hIndepRestR.2.1
  have hLc : Loc c := hIndepCRest.1
  have hLocBDouble : Loc B'' := hIndepBRest.1
  have hLocB : Loc B' := hBPrimeIndep.1
  have hLocXC : Loc (pair2 X' c) := hBPrimeIndep.2.1
  have hLocBXC : Loc (pair2 (pair2 B'' X') c) := hIndepRestR.1
  have hLocBX : Loc (pair2 B'' X') := hIndepBXRC.1
  have hLocRC : Loc (pair2 r c) := hIndepBXRC.2.1
  have hLocBC : Loc (pair2 B'' c) := FiniteProbability.loc_comp_binary hLocBDouble hLc Prod.mk
  have hLocRBC : Loc (pair2 r (pair2 B'' c)) := FiniteProbability.loc_comp_binary hLr hLocBC Prod.mk
  have hPolarR : InFixedPolar (partitionValue A.toEquivariantModel r) := polar_partitionElement hLr
  have hPolarC : InFixedPolar (partitionValue A.toEquivariantModel c) := polar_partitionElement hLc
  have hPolarBDoublePrime : InFixedPolar (partitionValue A.toEquivariantModel B'') := polar_partitionElement hLocBDouble
  have hPolarBPrime : InFixedPolar (partitionValue A.toEquivariantModel B') := polar_partitionElement hLocB
  have hPolarBC : InFixedPolar (partitionValue A.toEquivariantModel (pair2 B'' c)) := polar_partitionElement hLocBC
  have hPolarRC : InFixedPolar (partitionValue A.toEquivariantModel (pair2 r c)) := polar_partitionElement hLocRC
  have hFixedR2 : Invariant2 r (partitionValue A.toEquivariantModel r) := partitionElement_fixedByStabilizer hLr
  have hFixedC : Invariant2 c (partitionValue A.toEquivariantModel c) := partitionElement_fixedByStabilizer hLc
  have hFixedBPrime : Invariant2 B' (partitionValue A.toEquivariantModel B') := partitionElement_fixedByStabilizer hLocB
  have hPolarRelRC : Invariant2 (pair2 r c) (partitionValue A.toEquivariantModel (pair2 r c)) := partitionElement_fixedByStabilizer hLocRC
  have hFixedCByXC : Invariant2 (pair2 X' c) (partitionValue A.toEquivariantModel c) := hFixedC.mono (snd_factors_through_pair _ _)
  have hFixedBByBX : Invariant2 (pair2 B'' X') (partitionValue A.toEquivariantModel B'') := (partitionElement_fixedByStabilizer hLocBDouble).mono (fst_factors_through_pair _ _)
  have hFixedBCByBXC : Invariant2 (pair2 (pair2 B'' X') c) (partitionValue A.toEquivariantModel (pair2 B'' c)) := (partitionElement_fixedByStabilizer hLocBC).mono hDetBC
  have hVDeterminedByBXC : determinedBy V (pair2 (pair2 B'' X') c) := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h; exact hVDetermined4 ω ω' (by simp only [pair2, Prod.mk.injEq]; exact h.1)
  have hFixedXByBXC : Invariant2 (pair2 (pair2 B'' X') c) x := hxf.mono hVDeterminedByBXC
  have hFixedXByBX : Invariant2 (pair2 B'' X') x := hxf.mono hVDetermined4
  have hFixedZByBX : Invariant2 (pair2 B'' X') z := hzf.mono (snd_factors_through_pair _ _)
  have hFixedYByXC : Invariant2 (pair2 X' c) y := hyf.mono hXDetermined4
  have hFixedZByXC : Invariant2 (pair2 X' c) z := hzf.mono (fst_factors_through_pair _ _)
  have hPolarF : InFixedPolar f := polar_of_firstMoment_eq_zero hErrorNonneg19
  have hPolarX : InFixedPolar x := polar_of_firstMoment_eq_zero hx0
  have ny : InFixedPolar y := polar_of_firstMoment_eq_zero hy0
  have nz : InFixedPolar z := polar_of_firstMoment_eq_zero hZNonneg3
  have hPolarXBoxBC : InFixedPolar (x ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c)) :=
    polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hx0, hPolarBC.mean2, add_zero])
  have hPolarXBoxB : InFixedPolar (x ⊞₂ partitionValue A.toEquivariantModel B'') := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hx0, hPolarBDoublePrime.mean2, add_zero])
  have hPolarZBoxB : InFixedPolar (z ⊞₂ partitionValue A.toEquivariantModel B'') := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hZNonneg3, hPolarBDoublePrime.mean2, add_zero])
  have hPolarYBoxC : InFixedPolar (y ⊞₂ partitionValue A.toEquivariantModel c) := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hy0, hPolarC.mean2, add_zero])
  have exists_compatible_nonzero_coeff : InFixedPolar (z ⊞₂ partitionValue A.toEquivariantModel c) := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hZNonneg3, hPolarC.mean2, add_zero])
  have hG := partitionElement_pair_of_indep (W := A.toEquivariantModel) hIndepBC
  have hFs := partitionElement_pair_of_indep (W := A.toEquivariantModel) hIndepRBC
  have hPartitionPair2 := partitionElement_pair_of_indep (W := A.toEquivariantModel) TensorIndex2
  have hAux := partitionElement_pair_of_indep (W := A.toEquivariantModel) hRCIndep
  have h1s : determinedBy (pair2 B' c) (pair2 r (pair2 B'' c)) := by
    intro ω ω' h
    have hc : c ω = c ω' := by simp only [pair2, Prod.mk.injEq] at h; exact h.2.2
    simp only [pair2, Prod.mk.injEq]; exact ⟨hBPrimeDetermined ω ω' h, hc⟩
  have hbc : partitionValue A.toEquivariantModel (pair2 B' c) = partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)) := partitionElement_eq_of_refines h1s hRDetermined
  have hCBDeterminedByBC : determinedBy (pair2 c B') (pair2 B' c) := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have hBCDeterminedByCB : determinedBy (pair2 B' c) (pair2 c B') := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have hPartitionSwap : partitionValue A.toEquivariantModel (pair2 c B') = partitionValue A.toEquivariantModel (pair2 B' c) := partitionElement_eq_of_refines hCBDeterminedByBC hBCDeterminedByCB
  have hs1 : determinedBy (pair2 r (pair2 B'' c)) (pair2 B'' (pair2 r c)) := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have hDetPerm : determinedBy (pair2 B'' (pair2 r c)) (pair2 r (pair2 B'' c)) := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have hPartitionRBC : partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)) =
      partitionValue A.toEquivariantModel B'' ⊞₂ partitionValue A.toEquivariantModel (pair2 r c) := by
    rw [partitionElement_eq_of_refines hs1 hDetPerm]; exact (partitionElement_pair_of_indep (W := A.toEquivariantModel) hIndepBRC).1
  have hNormEqSqrt : ∀ {Γ : Type} {Z : SampleDomain → Γ}, Loc Z → norm2 (partitionValue A.toEquivariantModel Z) = √(H Z) := by
    intro Γ Z hLocZ
    rw [← normFromZero_partitionElement_sq (W := A.toEquivariantModel) hLocZ, Real.sqrt_sq (normOf_nonneg _)]
  have hGramPairR : pairing2 (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) (partitionValue A.toEquivariantModel r) = H r :=
    gram_partitionElement_of_coarser hLocRBC (fst_factors_through_pair _ _)
  have hGramTriangle := inner_box_left_of_compatible (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) f (partitionValue A.toEquivariantModel r)
  have hGramAbsBound := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)))
    (f ⊞₂ partitionValue A.toEquivariantModel r) (x ⊞₂ partitionValue A.toEquivariantModel r))).2
  have hFixedPair := (indep_product_formulas (W := A.toEquivariantModel) hIndepRestR hPolarX hPolarBC hPolarXBoxBC hFixedXByBXC hFixedBCByBXC hFixedR2 hFixedR2).2.1
  have hGramRREq : pairing2 (partitionValue A.toEquivariantModel r) (partitionValue A.toEquivariantModel r) = H r := gram_partitionElement_of_coarser hLr (factors_through_self _)
  have hGramXBCEq : pairing2 x (partitionValue A.toEquivariantModel (pair2 B'' c)) = pairing2 x (partitionValue A.toEquivariantModel B'') := by
    rw [hG.1, inner_comm, box_comm, DigitPartitionGeometry.gram_box_of_indep hIndepCBX hPolarC hFixedC hFixedBByBX hFixedXByBX, inner_comm]
  have hGramRBCBoxXR : pairing2 (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) (x ⊞₂ partitionValue A.toEquivariantModel r) =
      pairing2 x (partitionValue A.toEquivariantModel B'') + H r := by
    rw [hFs.1, box_comm, inner_comm, hFixedPair, hGramRREq, hGramXBCEq]
  have hNormRBCMulDistLe : norm2 (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) * dist (f ⊞₂ partitionValue A.toEquivariantModel r)
      (x ⊞₂ partitionValue A.toEquivariantModel r) ≤ √(H (pair2 r (pair2 B'' c))) * ε := by
    rw [hNormEqSqrt hLocRBC]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have hGramFPairLe : pairing2 f (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) ≤ o + ε * √(H (pair2 r (pair2 B'' c))) := by
    have c1 := inner_comm f (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)))
    have c2 := inner_comm (partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) (partitionValue A.toEquivariantModel r)
    linarith
  have hGramFCZero : pairing2 f (partitionValue A.toEquivariantModel c) = 0 := by
    have := DigitPartitionGeometry.gram_box_of_indep hIndepWC.symm hPolarC hFixedC (PrimeCoordinates.ImportedChain.fixedByStabilizer_zero W) hff
    rw [box_zero, gram_zero_left4] at this
    rw [inner_comm]; exact this
  have hGramBoundNonneg : 0 ≤ o + ε * √(H (pair2 r (pair2 B'' c))) := by positivity
  have hGramFCBLe : pairing2 f (partitionValue A.toEquivariantModel (pair2 c B')) ≤ o + ε * √(H (pair2 r (pair2 B'' c))) := by
    rw [hPartitionSwap, hbc]; exact hGramFPairLe
  have hXCCDetermined : determinedBy (pair2 (pair2 X' c) c) (pair2 X' c) := by
    intro ω ω' h; simp only [pair2, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2⟩, h.2⟩
  have hPairCBSpec := HasUniformPathApproximation.gram_le_of_close_partition_sums A (U := c) (V := B') (Z := pair2 X' c) hLc hLocB hLocXC
    (TensorIndex2.symm) (hIndepXCB.mono hXCCDetermined (factors_through_self _)) hErrorNonneg19 hy0 hFixedYByXC hΛ hGramBoundNonneg hHeightCLe hHeightBPrime h1 hGramFCBLe
    (by rw [hGramFCZero]; linarith)
  have hTranslateY := dist_sq_box_pair_le_gram_increase A TensorIndex2 f
  have hGramYBoxBCEq : pairing2 (y ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel c) = pairing2 y (partitionValue A.toEquivariantModel c) := by
    rw [box_comm]; exact DigitPartitionGeometry.gram_box_of_indep hBPrimeIndep hPolarBPrime hFixedBPrime hFixedYByXC hFixedCByXC
  have hInnerCSubBound := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (partitionValue A.toEquivariantModel c)
    (f ⊞₂ partitionValue A.toEquivariantModel B') (y ⊞₂ partitionValue A.toEquivariantModel B'))).2
  have hNormCMulDistLe : norm2 (partitionValue A.toEquivariantModel c) * dist (f ⊞₂ partitionValue A.toEquivariantModel B') (y ⊞₂ partitionValue A.toEquivariantModel B') ≤
      √(H c) * ε := by
    rw [hNormEqSqrt hLc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have hDistBoxBCSqLe : dist ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel c) (f ⊞₂ partitionValue A.toEquivariantModel (pair2 B' c)) ^ 2 ≤
      2 * (2 * Λ * (o + ε * √(H (pair2 r (pair2 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T + ε * √(H c)) := by
    have c1 := inner_comm (partitionValue A.toEquivariantModel c) (f ⊞₂ partitionValue A.toEquivariantModel B')
    have c2 := inner_comm (partitionValue A.toEquivariantModel c) (y ⊞₂ partitionValue A.toEquivariantModel B')
    rw [hGramFCZero] at hTranslateY
    linarith
  have hYLeSqrt := le_trans (le_abs_self _) (Real.abs_le_sqrt hDistBoxBCSqLe)
  have hProductYCB := (indep_product_formulas (W := A.toEquivariantModel) hIndepXCB ny hPolarC hPolarYBoxC hFixedYByXC hFixedCByXC hFixedBPrime (PrimeCoordinates.ImportedChain.fixedByStabilizer_zero B')).2.2
  simp only [box_zero] at hProductYCB
  have hDistYBC : dist ((y ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel c)
      ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel c) ≤ ε := by
    have := dist_box_eq_of_compatible (y ⊞₂ partitionValue A.toEquivariantModel B') (partitionValue A.toEquivariantModel c) (f ⊞₂ partitionValue A.toEquivariantModel B')
      (partitionValue A.toEquivariantModel c)
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact h1)
  have hTranslateX := dist_sq_box_pair_le_gram_increase A hIndepRBC f
  have hGramXBoxRBCEq : pairing2 (x ⊞₂ partitionValue A.toEquivariantModel r) (partitionValue A.toEquivariantModel (pair2 B'' c)) =
      pairing2 x (partitionValue A.toEquivariantModel (pair2 B'' c)) := by
    rw [box_comm]; exact DigitPartitionGeometry.gram_box_of_indep hIndepRestR.symm hPolarR hFixedR2 hFixedXByBXC hFixedBCByBXC
  have hInnerBCSubBound := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (partitionValue A.toEquivariantModel (pair2 B'' c))
    (f ⊞₂ partitionValue A.toEquivariantModel r) (x ⊞₂ partitionValue A.toEquivariantModel r))).2
  have hNormBCMulDistLe : norm2 (partitionValue A.toEquivariantModel (pair2 B'' c)) * dist (f ⊞₂ partitionValue A.toEquivariantModel r) (x ⊞₂ partitionValue A.toEquivariantModel r) ≤
      √(H (pair2 B'' c)) * ε := by
    rw [hNormEqSqrt hLocBC]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have hDistFRPair : dist ((f ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c))
      (f ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) ^ 2 ≤ 2 * (o + ε * √(H (pair2 B'' c))) + 2 * ℓ := by
    have c1 := inner_comm (partitionValue A.toEquivariantModel (pair2 B'' c)) (f ⊞₂ partitionValue A.toEquivariantModel r)
    have c2 := inner_comm (partitionValue A.toEquivariantModel (pair2 B'' c)) (x ⊞₂ partitionValue A.toEquivariantModel r)
    linarith
  have hXLeSqrt := le_trans (le_abs_self _) (Real.abs_le_sqrt hDistFRPair)
  have hDistFRPair2 : dist ((f ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c))
      ((x ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c)) ≤ ε := by
    have := dist_box_eq_of_compatible (f ⊞₂ partitionValue A.toEquivariantModel r) (partitionValue A.toEquivariantModel (pair2 B'' c)) (x ⊞₂ partitionValue A.toEquivariantModel r)
      (partitionValue A.toEquivariantModel (pair2 B'' c))
    rw [dist_self, add_zero] at this
    exact this.trans h2
  have hGramDiffBound := dist_sq_box_pair_le_gram_increase A hIndepRBC x
  rw [hGramXBoxRBCEq, sub_self] at hGramDiffBound
  have hDistXRPair : dist ((x ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c))
      (x ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) = 0 := by
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hGramDiffBound (sq_nonneg _))
  have hProductXBRC := (indep_product_formulas (W := A.toEquivariantModel) hIndepBXRC hPolarX hPolarBDoublePrime hPolarXBoxB hFixedXByBX hFixedBByBX (PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _) hPolarRelRC).2.2
  have hProductZBRC := (indep_product_formulas (W := A.toEquivariantModel) hIndepBXRC nz hPolarBDoublePrime hPolarZBoxB hFixedZByBX hFixedBByBX (PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _) hPolarRelRC).2.2
  simp only [box_zero, zero_box] at hProductXBRC hProductZBRC
  have hDistXZBoxRBC : dist (x ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) (z ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) ≤ δ := by
    rw [hPartitionRBC, hProductXBRC, hProductZBRC]
    have := dist_box_eq_of_compatible (x ⊞₂ partitionValue A.toEquivariantModel B'') (partitionValue A.toEquivariantModel (pair2 r c)) (z ⊞₂ partitionValue A.toEquivariantModel B'')
      (partitionValue A.toEquivariantModel (pair2 r c))
    rw [dist_self, add_zero] at this
    exact this.trans hC
  have hProductZCB := (indep_product_formulas (W := A.toEquivariantModel) hIndepXCB nz hPolarC exists_compatible_nonzero_coeff hFixedZByXC hFixedCByXC (PrimeCoordinates.ImportedChain.fixedByStabilizer_zero B') hFixedBPrime).2.2
  simp only [box_zero, zero_box] at hProductZCB
  have hTranslatePairEq : z ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)) = (z ⊞₂ partitionValue A.toEquivariantModel c) ⊞₂ partitionValue A.toEquivariantModel B' := by
    rw [← hbc, hPartitionPair2.1, box_comm (partitionValue A.toEquivariantModel B'), hProductZCB]
  have hPairXCB := HasUniformPathApproximation.dist_add_smul_partition_eq A (X := pair2 X' c) (c := B') hLocXC hLocB hIndepXCB
    (by rw [Filtration2.degree_box, hy0, hPolarC.mean2, add_zero]) (by rw [Filtration2.degree_box, hZNonneg3, hPolarC.mean2, add_zero])
    (TowerApproximation.fixed_box hFixedYByXC hFixedCByXC) (TowerApproximation.fixed_box hFixedZByXC hFixedCByXC) 1
  simp only [one_smul] at hPairXCB
  rw [← hPairXCB, ← hProductYCB, ← hTranslatePairEq]
  rw [hbc] at hYLeSqrt
  have t1 := dist_triangle ((y ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel c)
    ((f ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel c) (f ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)))
  have t2 := dist_triangle (f ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)))
    ((f ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c))
    ((x ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c))
  have hDistTriangleX := dist_triangle ((x ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c))
    (x ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) (z ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)))
  have hDistTriangleY := dist_triangle ((y ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel c)
    (f ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c))) ((x ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c))
  have hDistTriangleY2 := dist_triangle ((y ⊞₂ partitionValue A.toEquivariantModel B') ⊞₂ partitionValue A.toEquivariantModel c)
    ((x ⊞₂ partitionValue A.toEquivariantModel r) ⊞₂ partitionValue A.toEquivariantModel (pair2 B'' c)) (z ⊞₂ partitionValue A.toEquivariantModel (pair2 r (pair2 B'' c)))
  rw [dist_comm] at hXLeSqrt
  linarith

end ZetaTheory.SelectedCoordinatePairs.PartitionIteration

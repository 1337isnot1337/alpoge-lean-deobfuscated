/- Reading edition
Compares two cell families on different moduli, each boxed with a common partition
term. Under uniformity and independence hypotheses, a shift equality, and a
discrepancy bound `δ` between the two boxed partition terms, the distance between
the boxed outputs is at most `2 / T + 2 * δ` plus an explicit square root term in
`T` and `δ`. Warnings: the `nondegenerate` hypothesis names bind `Uniform2`
uniformity, and shared names such as `gram_zero_left4` keep their suffixes.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.Zeta.B.BoxAssociativityGramBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ThreeTermComparison2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem dist_box_partition_element_le {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {q' : ℕ} [NeZero q'] {δ : ℝ}
    (hHundredLeT : (100 : ℝ) ≤ sc.T) (he : 100 * sc.e * sc.T ≤ 1 / sc.T) (hLogAux7 : Real.log Q ≤ sc.T / 2)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogCardLeT : Real.log (Fintype.card (ZMod Q × Γ)) ≤ sc.T)
    (J : w.VanishingWeights sc Q a) {ζ : CellStableFamily w sc q a} {ζ' : CellStableFamily w sc q' a} (hζ : CellApproximationBounds ζ) (hζ' : CellApproximationBounds ζ')
    {P : SampleDomain → Γ} {X : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} {B₁ B' : SampleDomain → ZMod Q}
    (hPXData : Uniform2 (pair2 P X')) (hXUniform : Uniform2 X) (hXDeterminedByPair : determinedBy X (pair2 P X'))
    (hNondegBOne : Uniform2 B₁) (hIndepBOneC : Indep B₁ (pair2 P X')) (hNondegBPrime : Uniform2 B') (hBPrime : Indep B' (pair2 P X'))
    (hU : shift2 B₁ (lift2 X) = shift2 B' (lift2 X'))
    (hδ : dist (partitionValue w.A.toEquivariantModel B₁ ⊞₂ partitionValue w.A.toEquivariantModel P)
      (partitionValue w.A.toEquivariantModel B' ⊞₂ partitionValue w.A.toEquivariantModel P) ≤ δ) :
    dist (ζ.Y X ⊞₂ partitionValue w.A.toEquivariantModel P) (ζ'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel P) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
  classical
  set W := w.A.toEquivariantModel with hW
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hDeltaNonneg : 0 ≤ δ := le_trans dist_nonneg hδ
  have hP : Uniform2 P := Locality.nondegenerate_fst_of_pair hPXData
  have hX' : Uniform2 X' := Locality.nondegenerate_snd_of_pair hPXData
  have hIndepPX : Indep P X' := ((nondegenerate_pair_iff).1 hPXData).2.2
  have hNondegB1X : Uniform2 fun o => (B₁ o, X o) :=
    (nondegenerate_pair_iff).2 ⟨hNondegBOne, hXUniform, Indep.mono hIndepBOneC (Locality.factors_through_self _) hXDeterminedByPair⟩
  have hNondegBX : Uniform2 fun o => (B' o, X' o) :=
    (nondegenerate_pair_iff).2 ⟨hNondegBPrime, hX', Indep.mono hBPrime (Locality.factors_through_self _) (Locality.snd_factors_through_pair P X')⟩
  have h1 := ζ.cell Q hQ hLogAux7 J B₁ X hNondegB1X
  have h2 := ζ'.cell Q hQ' hLogAux7 J B' X' hNondegBX
  rw [hU] at h1
  set U : SampleDomain → ZMod Q := shift2 B' (lift2 X') with hUDef3
  have hDetermined4 : determinedBy U (pair2 B' X') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [U, shift2, lift2, h1, h2]
  have hIndepBX : Indep B' X' := ((nondegenerate_pair_iff).1 hNondegBX).2.2
  have hUNondegenerate : Uniform2 U :=
    (Indep.shearMatrix hNondegBPrime hIndepBX fun x : ZMod q' => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hIndepPairP : Indep (pair2 B' X') P := by
    have h0 : Indep B' (pair2 X' P) := Indep.mono hBPrime (Locality.factors_through_self _) (by
      intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      simp only [pair2, h1, h2])
    exact (Indep.box_assoc2 h0 hIndepPX.symm).1
  have hIndepUP : Indep U P := Indep.mono hIndepPairP hDetermined4 (Locality.factors_through_self _)
  have hIndepBOneP : Indep B₁ P := Indep.mono hIndepBOneC (Locality.factors_through_self _) (Locality.fst_factors_through_pair P X')
  have hIndepBPrimeP : Indep B' P := Indep.mono hBPrime (Locality.factors_through_self _) (Locality.fst_factors_through_pair P X')
  have hIndepXB1 : Indep X B₁ := Indep.mono hIndepBOneC.symm hXDeterminedByPair (Locality.factors_through_self _)
  have hIndepXB : Indep X' B' := hIndepBX.symm
  have hFixY : Invariant2 (pair2 P X') (ζ.Y X) := fixed_by_stabilizer_of_determined_by hXDeterminedByPair (ζ.fix X hXUniform)
  have hFixP : Invariant2 P (partitionValue W P) := partitionElement_fixedByStabilizer hP.1
  have hFixPartP : Invariant2 (pair2 P X') (partitionValue W P) := fixed_by_stabilizer_of_determined_by (Locality.fst_factors_through_pair P X') hFixP
  have hFixYPrime : Invariant2 (pair2 P X') (ζ'.Y X') := fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair P X') (ζ'.fix X' hX')
  have hFixBOne : Invariant2 B₁ (partitionValue W B₁) := partitionElement_fixedByStabilizer hNondegBOne.1
  have hFixBPrime : Invariant2 B' (partitionValue W B') := partitionElement_fixedByStabilizer hNondegBPrime.1
  have hFixPair : Invariant2 (pair2 B' X') (J.Y U) := fixed_by_stabilizer_of_determined_by hDetermined4 (J.fix U hUNondegenerate)
  have hFixPartB : Invariant2 (pair2 B' X') (partitionValue W B') := fixed_by_stabilizer_of_determined_by (Locality.fst_factors_through_pair B' X') hFixBPrime
  have hMeanZero : (ζ.Y X).mean2 = 0 := ζ.mean X hXUniform
  have hMeanZeroPrime : (ζ'.Y X').mean2 = 0 := ζ'.mean X' hX'
  have hMeanZeroU : (J.Y U).mean2 = 0 := J.mean U hUNondegenerate
  have mZ : (partitionValue W P).mean2 = 0 := partitionElement_firstMoment_zero P hP.1
  have hMeanPartZero : (partitionValue W B').mean2 = 0 := partitionElement_firstMoment_zero B' hNondegBPrime.1
  have nN : ∀ y : w.A.M.F, y.mean2 = 0 → InFixedPolar y := fun y h => polar_of_firstMoment_eq_zero h
  have hMomentAdd : ∀ x y : w.A.M.F, (x ⊞₂ y).mean2 = x.mean2 + y.mean2 := fun x y => Filtration2.degree_box x y
  have hPolarY := nN _ hMeanZero
  have hPolarYPrime := nN _ hMeanZeroPrime
  have hPolarU := nN _ hMeanZeroU
  have iZ := nN _ mZ
  have iB' := nN _ hMeanPartZero
  have hPolarSum : InFixedPolar (ζ.Y X ⊞₂ partitionValue W P) := nN _ (by rw [hMomentAdd, hMeanZero, mZ]; ring)
  have hPolarSumPrime : InFixedPolar (ζ'.Y X' ⊞₂ partitionValue W P) := nN _ (by rw [hMomentAdd, hMeanZeroPrime, mZ]; ring)
  have hPolarDoubleSum : InFixedPolar ((ζ.Y X ⊞₂ partitionValue W P) ⊞₂ (ζ'.Y X' ⊞₂ partitionValue W P)) :=
    nN _ (by rw [hMomentAdd, hMomentAdd, hMomentAdd, hMeanZero, hMeanZeroPrime, mZ]; ring)
  have hPolarSum3 : InFixedPolar (J.Y U ⊞₂ partitionValue W B') := nN _ (by rw [hMomentAdd, hMeanZeroU, hMeanPartZero]; ring)
  have hPolarZero : InFixedPolar (J.Y U ⊞₂ 0) := by rw [box_zero]; exact hPolarU
  have i0 : InFixedPolar (0 : w.A.M.F) := nN _ (by rw [Filtration2.first_moment_eq_zero2])
  have hIndepPairB1 : Indep (pair2 P X') B₁ := hIndepBOneC.symm
  have hIndepPairBPrime : Indep (pair2 P X') B' := hBPrime.symm
  have hIndepFormulas := indep_product_formulas (W := W) hIndepPairB1 hPolarSum hPolarSumPrime hPolarDoubleSum (EquivariantPartitions.fixed_box hFixY hFixPartP) (EquivariantPartitions.fixed_box hFixYPrime hFixPartP) hFixBOne hFixBOne
  have N2 := (indep_product_formulas (W := W) hIndepPairB1 hPolarY iZ hPolarSum hFixY hFixPartP hFixBOne (ImportedChain.fixedByStabilizer_zero B₁)).2.2
  have hFormulasU := indep_product_formulas (W := W) hIndepPairP hPolarU iB' hPolarSum3 hFixPair hFixPartB (ImportedChain.fixedByStabilizer_zero P) hFixP
  have hFormulaB := (indep_product_formulas (W := W) hIndepPairBPrime hPolarYPrime iZ hPolarSumPrime hFixYPrime hFixPartP hFixBPrime (ImportedChain.fixedByStabilizer_zero B')).2.2
  have hFormulaSwap := (indep_product_formulas (W := W) hIndepPairBPrime hPolarYPrime iZ hPolarSumPrime hFixYPrime hFixPartP (ImportedChain.fixedByStabilizer_zero B') hFixBPrime).2.2
  have hFormulaBOne := (indep_product_formulas (W := W) hIndepPairB1 hPolarYPrime iZ hPolarSumPrime hFixYPrime hFixPartP (ImportedChain.fixedByStabilizer_zero B₁) hFixBOne).2.2
  have hFormulaU := (indep_product_formulas (W := W) hIndepUP hPolarU i0 hPolarZero (J.fix U hUNondegenerate) (ImportedChain.fixedByStabilizer_zero U) (ImportedChain.fixedByStabilizer_zero P) hFixP).2.1
  simp only [box_zero, zero_box] at N2 hFormulasU hFormulaB hFormulaSwap hFormulaBOne hFormulaU
  rw [dist_self] at hIndepFormulas
  have hGramZero : pairing2 (J.Y U) (partitionValue W P) = 0 := by rw [hFormulaU, gram_zero_left4, inner_zero_right2]; ring
  have hGramAdd : pairing2 (J.Y U) (partitionValue W B' ⊞₂ partitionValue W P) = pairing2 (J.Y U) (partitionValue W B') := by
    rw [hFormulasU.2.1, gram_zero_left4]; ring
  have hNormAux := J.normSq_sub_crossEnergy_le w hUNondegenerate
  have hUpper := J.norm_le_of_boundedBy w hUNondegenerate
  have hNormSqSum := hζ.norm_sq_eq_weighted_step_sum X hXUniform
  have hNormSqEq3 := hζ'.norm_sq_eq_weighted_step_sum X' hX'
  have hInvTLe : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
  have hSqrtMono2 : 2 * √sc.T ≤ 2 * √(2 * sc.T) := by gcongr; linarith
  have hSqrtSq : (2 * √(2 * sc.T)) ^ 2 = 8 * sc.T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hJ2 : norm2 (J.Y U) ^ 2 ≤ 4 * sc.T := by
    have := pow_le_pow_left₀ (normOf_nonneg _) hUpper 2
    rw [mul_pow, Real.sq_sqrt hTPos.le] at this
    linarith
  have hNormULe : norm2 (J.Y U) ≤ 2 * √(2 * sc.T) := hUpper.trans hSqrtMono2
  have hNormYLe : norm2 (ζ.Y X) ≤ 2 * √(2 * sc.T) := by
    have : norm2 (ζ.Y X) ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [hSqrtSq]
      have a1 := abs_le.1 hNormAux
      have a2 := abs_le.1 hNormSqSum
      linarith
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 this
  have hNormYLe2 : norm2 (ζ'.Y X') ≤ 2 * √(2 * sc.T) := by
    have : norm2 (ζ'.Y X') ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [hSqrtSq]
      have a1 := abs_le.1 hNormAux
      have a2 := abs_le.1 hNormSqEq3
      linarith
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 this
  have hn1 : |norm2 (J.Y U) ^ 2 - norm2 (ζ.Y X) ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 hNormAux
    have a2 := abs_le.1 hNormSqSum
    have hTwoDivEq : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, hTwoDivEq]
    constructor <;> linarith
  have hn2 : |norm2 (J.Y U) ^ 2 - norm2 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 hNormAux
    have a2 := abs_le.1 hNormSqEq3
    have hTwoDivEq : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, hTwoDivEq]
    constructor <;> linarith
  have hEntropyBound : ∀ V : SampleDomain → ZMod Q, Loc V → H V ≤ 2 * sc.T := fun V hV =>
    (AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.entropy_le_log_card2 hV).trans (by rw [ZMod.card]; linarith)
  have hEstimate := ZetaTheory.SelectedCoordinatePairs.abs_gram_partition_le W hNondegBOne.1 hXUniform.1 hIndepXB1 hMeanZeroU hMeanZero hPolarY (ζ.fix X hXUniform) (hEntropyBound B₁ hNondegBOne.1) hNormULe hNormYLe h1 hn1
  have hEstimatePrime := ZetaTheory.SelectedCoordinatePairs.abs_gram_partition_le W hNondegBPrime.1 hX'.1 hIndepXB hMeanZeroU hMeanZeroPrime hPolarYPrime (ζ'.fix X' hX') (hEntropyBound B' hNondegBPrime.1) hNormULe hNormYLe2
    h2 hn2
  have hPairPart := (partitionElement_pair_of_indep (W := W) hIndepBOneP).1
  have hPairPartBP := (partitionElement_pair_of_indep (W := W) hIndepBPrimeP).1
  have hPairUniform : Uniform2 (pair2 B' P) := (nondegenerate_pair_iff).2 ⟨hNondegBPrime, hP, hIndepBPrimeP⟩
  have hNondegB1P : Uniform2 (pair2 B₁ P) := (nondegenerate_pair_iff).2 ⟨hNondegBOne, hP, hIndepBOneP⟩
  have hPartNormLe : ∀ V : SampleDomain → ZMod Q, Loc (pair2 V P) → norm2 (partitionValue W (pair2 V P)) ≤ √sc.T := by
    intro V hV
    rw [Real.le_sqrt (normOf_nonneg _) hTPos.le, normFromZero_partitionElement_sq hV]
    exact (AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.entropy_le_log_card2 hV).trans hLogCardLeT
  have hNormPartLe : norm2 (partitionValue W B₁ ⊞₂ partitionValue W P) ≤ √sc.T := by rw [← hPairPart]; exact hPartNormLe B₁ hNondegB1P.1
  have hSumNormLe : norm2 (partitionValue W B' ⊞₂ partitionValue W P) ≤ √sc.T := by rw [← hPairPartBP]; exact hPartNormLe B' hPairUniform.1
  have hGramSub := gram_sub_gram_le (J.Y U) (partitionValue W B₁ ⊞₂ partitionValue W P) (partitionValue W B' ⊞₂ partitionValue W P)
  have hΔ : pairing2 (J.Y U) (partitionValue W B₁ ⊞₂ partitionValue W P) - pairing2 (J.Y U) (partitionValue W B' ⊞₂ partitionValue W P) ≤ δ * (6 * √sc.T) := by
    have hfac : 2 * norm2 (J.Y U) + norm2 (partitionValue W B₁ ⊞₂ partitionValue W P) + norm2 (partitionValue W B' ⊞₂ partitionValue W P) ≤ 6 * √sc.T := by
      linarith
    have hNormSumNonneg : 0 ≤ 2 * norm2 (J.Y U) + norm2 (partitionValue W B₁ ⊞₂ partitionValue W P) + norm2 (partitionValue W B' ⊞₂ partitionValue W P) := by
      have := normOf_nonneg (J.Y U)
      have := normOf_nonneg (partitionValue W B₁ ⊞₂ partitionValue W P)
      have := normOf_nonneg (partitionValue W B' ⊞₂ partitionValue W P)
      linarith
    exact hGramSub.trans (mul_le_mul hδ hfac hNormSumNonneg hDeltaNonneg)
  have hreg := dist_box_assoc_sq_le_gram (J.Y U) (partitionValue W B₁) (partitionValue W P)
  have hAbsLeFirst := abs_le.1 hEstimate
  have hAbsLeSecond := abs_le.1 hEstimatePrime
  have hAssocDist : dist ((J.Y U ⊞₂ partitionValue W B₁) ⊞₂ partitionValue W P) (J.Y U ⊞₂ (partitionValue W B₁ ⊞₂ partitionValue W P)) ^ 2 ≤
      2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T)) := by
    rw [hGramAdd] at hΔ
    linarith [hAbsLeFirst.1, hAbsLeSecond.2, hGramZero]
  have hr : dist ((J.Y U ⊞₂ partitionValue W B₁) ⊞₂ partitionValue W P) (J.Y U ⊞₂ (partitionValue W B₁ ⊞₂ partitionValue W P)) ≤
      √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hAssocDist)
  have hDistLeftT : dist ((ζ.Y X ⊞₂ partitionValue W B₁) ⊞₂ partitionValue W P) ((J.Y U ⊞₂ partitionValue W B₁) ⊞₂ partitionValue W P) ≤ 1 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h1
  have hDistMidDelta : dist (J.Y U ⊞₂ (partitionValue W B₁ ⊞₂ partitionValue W P)) (J.Y U ⊞₂ (partitionValue W B' ⊞₂ partitionValue W P)) ≤ δ := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hδ
  have hDistRightT : dist ((J.Y U ⊞₂ partitionValue W B') ⊞₂ partitionValue W P) ((ζ'.Y X' ⊞₂ partitionValue W B') ⊞₂ partitionValue W P) ≤ 1 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2
  have hDistEndDelta : dist ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B') ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁) ≤ δ := by
    rw [← hFormulaSwap, ← hFormulaBOne]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, zero_add, box_comm (partitionValue W P) (partitionValue W B'), box_comm (partitionValue W P) (partitionValue W B₁), dist_comm]
    exact hδ
  have hDistShift : dist ((ζ.Y X ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁) ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
    rw [← N2]
    have t1 := dist_triangle ((ζ.Y X ⊞₂ partitionValue W B₁) ⊞₂ partitionValue W P) ((J.Y U ⊞₂ partitionValue W B₁) ⊞₂ partitionValue W P)
      ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁)
    have t2 := dist_triangle ((J.Y U ⊞₂ partitionValue W B₁) ⊞₂ partitionValue W P) (J.Y U ⊞₂ (partitionValue W B₁ ⊞₂ partitionValue W P))
      ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁)
    have hTriangle := dist_triangle (J.Y U ⊞₂ (partitionValue W B₁ ⊞₂ partitionValue W P)) (J.Y U ⊞₂ (partitionValue W B' ⊞₂ partitionValue W P))
      ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁)
    have hTriangleB := dist_triangle ((J.Y U ⊞₂ partitionValue W B') ⊞₂ partitionValue W P) ((ζ'.Y X' ⊞₂ partitionValue W B') ⊞₂ partitionValue W P)
      ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁)
    rw [hFormulasU.2.2] at hTriangle hDistMidDelta
    rw [hFormulaB] at hTriangleB hDistRightT
    rw [show 2 / sc.T + 2 * δ = 1 / sc.T + δ + 1 / sc.T + δ by ring]
    linarith
  have hd := dist_nonneg (x := ζ.Y X ⊞₂ partitionValue W P) (y := ζ'.Y X' ⊞₂ partitionValue W P)
  have hd' := dist_nonneg (x := (ζ.Y X ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁) (y := (ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁)
  have hsq : dist (ζ.Y X ⊞₂ partitionValue W P) (ζ'.Y X' ⊞₂ partitionValue W P) ^ 2 ≤
      dist ((ζ.Y X ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁) ((ζ'.Y X' ⊞₂ partitionValue W P) ⊞₂ partitionValue W B₁) ^ 2 := by
    exact le_of_eq (by rw [hIndepFormulas.1]; ring)
  exact ((pow_le_pow_iff_left₀ hd hd' two_ne_zero).1 hsq).trans hDistShift

end ZetaTheory.PrimePowerApproximation.ThreeTermComparison2

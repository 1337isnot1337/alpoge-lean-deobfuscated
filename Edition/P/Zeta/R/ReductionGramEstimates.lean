/- Reading edition
Collects estimates for the reduction map under the shift chain condition, bounding residue
errors by τ/4 and controlling Gram pairings with partition elements by e·T².
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.Zeta.G.GatheredPointEnergyComparisons
public import P.Zeta.P.PrimePowerResidueDecoding
public import P.Zeta.C.ConeMassGram
public import P.Zeta.C.ConeOrthogonality
public import P.Zeta.Q.QuotientResidueIndependence
public import P.ZeroEstimates.V.VanishingApproximantGramBounds
public import P.ZeroEstimates.C.CombinedGoodPointReductionBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ReductionGramEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem ZeroEstimates.Field.Quantitative2 AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates.Locality
  AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem lower_tail_factor_le_two_div_pow {m Q : ℕ} [NeZero Q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m Q) (P : Nat.Primes)
    (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / 4 ∧ (P : ℕ) ^ m ≤ Q := by
  obtain ⟨hCLogTNonneg, hIn, -⟩ := GatheredPointApproximation.normalized_model_identities ha
  obtain ⟨-, -, g, ⟨⟨⟨-, hInvBetaLeTau⟩, ⟨-, -, hTPowLeBeta, hlo, -⟩⟩, -, -, hcLarge⟩, -, -⟩ := ha
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.hundred_le_T
  have hτ := sc.tauPos
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hBetaTLeLo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hOneLeBetaMulT (by omega)).trans hlo
  have hLoPos : 0 < sc.lo := by linarith
  have hYNonneg : 0 ≤ sc.Y := hP0.trans hPLeY
  have hPPowLeYPow : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 hPLeY m
  have hPPowLeQ : ((P : ℕ) ^ m : ℕ) ≤ Q := by
    have h1 : (P : ℝ) ^ m ≤ Q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have hOneLeLo : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg hYNonneg m]
      linarith [hq.1]
    exact_mod_cast h1
  refine ⟨?_, hPPowLeQ⟩
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hCardLog : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.supportedSet 25 with h | h
    · linarith
    · have h2 : w.supportedSet ^ 2 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hYPowMulLoLeQ : sc.Y ^ m * sc.lo ≤ Q := hq.1
  push_cast
  rw [div_le_iff₀ hQPos]
  have hOneLeTauBeta : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hInvBetaLeTau (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hFourCardLeTauLo : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have hYPowNonneg : 0 ≤ sc.Y ^ m := pow_nonneg hYNonneg m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left hPPowLeYPow (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * Q := mul_le_mul_of_nonneg_left hYPowMulLoLeQ (by linarith)

theorem abs_gram_gather_partition_sub_mass_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    |pairing2 (R.evalOrZero a q X) (partitionValue w.W X) - totalWeightSum m a| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨hCLogTNonneg, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  obtain ⟨haPointwise, hsupp, -⟩ := GatheredEnergyEstimates.shift_chain_profile_energy_bounds hTwoLeC3 ha
  have hCardLog := GatheredEnergyEstimates.four_mul_card_index_le_scale ha
  have hReduction := GatheredEnergyEstimates.norm_gather_sq_le2 R hc hTwoLeC3 ha hq hX
  obtain ⟨-, hRedBound, hRedAux⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  set x := R.evalOrZero a q X with hxDef
  have hRedBound2 : w.PathApproximation x sc.G sc.G sc.e := hRedBound
  have hN : sc.ω.ForMostGoodPrimes (1 / 10) fun P => ∀ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n sc.τ E (fun _ => w.galoisIntegerLift 1 X) →
        dist (w.reduce2 P x) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E) ≤ sc.e := hRedAux
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact haPointwise i.2
  have hPerPrime : ∀ P ∈ sc.ω.S, ∀ [Fact (P : ℕ).Prime],
      ∑ i : Unit × (L ≃ₐ[ℚ] L), ZeroEstimates.Cone.mass2 (P : ℕ) (InfiniteDepthScaling.depth sc m).n (a i.2) = totalWeightSum m a := by
    intro P hP _
    rw [GatheredEnergyEstimates.sum_unit_prod_snd (fun τ => ZeroEstimates.Cone.mass2 (P : ℕ) (InfiniteDepthScaling.depth sc m).n (a τ))]
    unfold totalWeightSum
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hn]
    exact cone_mass_eq_totalWeight w.uniform_zilber_pink_of_reduction P (haPointwise τ).1 (hsupp τ) (sc.bounded2 P hP).1
  have hT := sc.hundred_le_T
  have hScaleProperty := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos4 : 0 < sc.T := by linarith
  have heTMulLeOne : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos4] at he1
  have heLeInvHundred : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos4 (by norm_num)]; linarith)
  have hELeOne : sc.e ≤ 1 := by linarith
  have hτ := sc.tauPos
  have hEpsLe := sc.tauBound2
  have hEOverTLe : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ hTPos4]; linarith
  have hEOverTFourthLe : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) hEOverTLe 4
  have hCardLogQLeT : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := hq.2
  have hcard : Real.log (Fintype.card (ResidueVector w.D q)) ≤ sc.T := by
    rw [w.card_copy_sum]; push_cast; rw [Real.log_pow]; exact hCardLogQLeT
  have hPerPrimeLift : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n sc.τ E (fun _ => w.galoisIntegerLift 1 X) →
        dist (w.reduce2 P x) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      ∃ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n),
        dist (w.reduce2 P x) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E) ≤ sc.e ∧
        |pairing2 (partitionValue (w.A.res P) X) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E) - totalWeightSum m a| ≤
          (norm2 x + sc.e) * (4 * sc.e / sc.T) := by
    intro P hP hQ
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    haveI : NeZero ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hSp : P ∈ w.SubFamily := hIn hP
    have hShiftLift2 := lower_tail_factor_le_two_div_pow hc ha hq P hP
    have hm' : (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q := by rw [hn]; exact hShiftLift2.2
    have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4 := by
      rw [hn]; exact hShiftLift2.1
    obtain ⟨Θ, _, _, E, encodeAux, dec, hinj, hELeQ, hApprox, hXDisagreementBound⟩ := PrimePowerResidueDecoding.exists_residue_decoder w hSp hX hm'
    have h1 := hQ E (ZeroEstimates.Field.Quantitative2.GoodPointAssembly.residueNear_mono w hApprox (hε.trans (by linarith)))
    refine ⟨E, h1, ?_⟩
    classical
    have hEncodingBound := ConeMassGram.gram_joint_partition_cone_eq_mass w P (sc.ω.primeGe P hP) hA hELeQ
    rw [hPerPrime P hP, ← partitionElement_injective_decode (w.A.res P) dec hinj (fun o i => E i o) encodeAux] at hEncodingBound
    have hDecodedLoc : Loc (fun o => dec ((fun i => E i o), encodeAux o)) := hELeQ.1.comp dec
    have hε0 : 0 ≤ (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / q := by positivity
    have hCardRatioLe : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / q ≤ (sc.e / sc.T) ^ 4 := by
      linarith
    have hε2 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / q ≤ 1 / 2 := by
      have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have hDisagreementEstimate := partition_dist_le_of_disagreement (w.A.res P) hX.1 hDecodedLoc hXDisagreementBound hε2 hcard
    have hErrorEstimate := errorBound_le_two_e_div_T hT he he1 hε0 hCardRatioLe
    obtain ⟨cc, hcc⟩ : ∃ cc : (w.A.res P).M.F, cc = w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E :=
      ⟨_, rfl⟩
    rw [← hcc]
    rw [← hcc] at hEncodingBound h1
    have hnc : norm2 cc ≤ norm2 x + sc.e := by
      have hDistTriangle3 := dist_triangle cc (w.reduce2 P x) 0
      have hDistCcLeE : dist cc (w.reduce2 P x) ≤ sc.e := (dist_comm _ _).le.trans h1
      have hr : dist (w.reduce2 P x) 0 = norm2 x := (w.reduceAt_firstMoment_and_norm hSp x).2
      calc norm2 cc = dist cc 0 := rfl
        _ ≤ dist cc (w.reduce2 P x) + dist (w.reduce2 P x) 0 := hDistTriangle3
        _ ≤ sc.e + norm2 x := add_le_add hDistCcLeE hr.le
        _ = norm2 x + sc.e := add_comm _ _
    have habs := AuxiliaryTheory.MetricCone.abs_inner_sub_le_norm_mul_dist cc (partitionValue (w.A.res P) X) (partitionValue (w.A.res P) fun o => dec ((fun i => E i o), encodeAux o))
    rw [inner_comm cc, inner_comm cc, hEncodingBound] at habs
    have hdist : dist (partitionValue (w.A.res P) X) (partitionValue (w.A.res P) fun o => dec ((fun i => E i o), encodeAux o)) ≤
        4 * sc.e / sc.T := by
      calc _ ≤ _ := hDisagreementEstimate
        _ ≤ 2 * (2 * sc.e / sc.T) := by linarith
        _ = 4 * sc.e / sc.T := by ring
    have hNormAddENonneg : 0 ≤ norm2 x + sc.e := by have := normOf_nonneg x; linarith
    calc _ ≤ norm2 cc * dist (partitionValue (w.A.res P) X) (partitionValue (w.A.res P) fun o => dec ((fun i => E i o), encodeAux o)) := habs
      _ ≤ (norm2 x + sc.e) * (4 * sc.e / sc.T) := mul_le_mul hnc hdist dist_nonneg hNormAddENonneg
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hTPos4.le
  have hTenLeSqrtT : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hSqrtTBound : 1 ≤ √sc.T := by linarith
  have hSqrtTLeTenth : √sc.T ≤ sc.T / 10 := by nlinarith only [hsq, hTenLeSqrtT]
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [Uniform2.H hX, w.card_copy_sum, Nat.cast_pow, Real.log_pow]
  have hPartitionNormSq : norm2 (partitionValue w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
  have hCardLogQNonneg : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← hPartitionNormSq]; positivity
  have hNormXNonneg : 0 ≤ norm2 x := normOf_nonneg _
  have hA : norm2 x ≤ sc.T := by
    by_contra hlt
    push_neg at hlt
    nlinarith only [hReduction, mul_le_mul_of_nonneg_right hCardLog hTPos4.le, mul_self_lt_mul_self hTPos4.le hlt]
  have hValueNonneg : 0 ≤ totalWeightSum m a := by
    unfold totalWeightSum totalWeight5
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have hNormErrorLe : (norm2 x + sc.e) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
    have h1 : (norm2 x + sc.e) * (4 * sc.e / sc.T) ≤ (sc.T + 1) * (4 * sc.e / sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (sc.T + 1) * (4 * sc.e / sc.T) ≤ 5 * sc.e := by
      rw [mul_div_assoc', div_le_iff₀ hTPos4]; nlinarith only [he, hT]
    linarith
  obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists _ hN (by norm_num)
  have hSp : P ∈ w.SubFamily := hIn hP
  obtain ⟨E, h1, hE⟩ := hPerPrimeLift P hP hQ
  have hPartitionNormSq3 : norm2 (partitionValue (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
  have hResPartNormLe : norm2 (partitionValue (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hPartitionNormSq3]; exact hCardLogQLeT))
  have hTransformEq6 : pairing2 x (partitionValue w.W X) ≤ pairing2 (w.reduce2 P x) (w.reduce2 P (partitionValue w.W X)) := by
    rw [w.prime_reduction_eq_reduce_filtration hSp, w.prime_reduction_eq_reduce_filtration hSp]; exact ZeroEstimates.Field.ReductionData6.inner_le_inner_reduce _ _ _
  rw [w.reduceAt_partitionElement hSp hX.1, inner_comm (w.reduce2 P x)] at hTransformEq6
  have hInnerSubLe := AuxiliaryTheory.MetricCone.inner_sub_le_norm_mul_dist (partitionValue (w.A.res P) X) (w.reduce2 P x)
    (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E)
  have hProductSqBound : norm2 (partitionValue (w.A.res P) X) * dist (w.reduce2 P x) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E) ≤
      √sc.T * sc.e := mul_le_mul hResPartNormLe h1 dist_nonneg (by positivity)
  have hEBounds := abs_le.mp hE
  have hSqrtTMulELe : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtTLeTenth he.le
  have hTSqLower : 40 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hfin : 40 * sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hTSqLower he.le
    linarith
  have hELeET : sc.e ≤ sc.e * sc.T := by nlinarith only [he, hT]
  have hGramUpper : pairing2 x (partitionValue w.W X) ≤ totalWeightSum m a + sc.e * sc.T ^ 2 := by
    linarith only [hTransformEq6, hInnerSubLe, hProductSqBound, hEBounds.2, hNormErrorLe, hSqrtTMulELe, hELeET, hfin, he]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n sc.τ E (fun _ => w.galoisIntegerLift 1 X) →
        dist (w.reduce2 P x) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E) ≤ sc.e) →
      dist (w.reduce2 P x) (w.reduce2 P (partitionValue w.W X)) ≤ sc.e +
        √((norm2 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeightSum m a +
          2 * ((norm2 x + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (norm2 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeightSum m a +
          2 * ((norm2 x + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.SubFamily := hIn hP
    obtain ⟨E, h1, hE⟩ := hPerPrimeLift P hP hQ
    rw [w.reduceAt_partitionElement hSp hX.1]
    set cc := w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun i => a i.2) E with hcc
    have hPartitionNormSq2 : norm2 (partitionValue (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
    have hnc : norm2 cc ≤ norm2 x + sc.e := by
      have hDistTriangle3 := dist_triangle cc (w.reduce2 P x) 0
      have hr : norm2 (w.reduce2 P x) = norm2 x := (w.reduceAt_firstMoment_and_norm hSp x).2
      have h2 : dist cc (w.reduce2 P x) + dist (w.reduce2 P x) 0 ≤ sc.e + norm2 x :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : norm2 cc ≤ sc.e + norm2 x := hDistTriangle3.trans h2
      linarith
    have hc0 := normOf_nonneg cc
    have hEBounds := abs_le.mp hE
    have hcomm : pairing2 cc (partitionValue (w.A.res P) X) = pairing2 (partitionValue (w.A.res P) X) cc := inner_comm _ _
    have hDistSqEq : dist cc (partitionValue (w.A.res P) X) ^ 2 = norm2 cc ^ 2 + norm2 (partitionValue (w.A.res P) X) ^ 2 -
        2 * pairing2 cc (partitionValue (w.A.res P) X) := dist_sq_eq_norm_sq_sub_inner _ _
    have hDistSqUpper : dist cc (partitionValue (w.A.res P) X) ^ 2 ≤ (norm2 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q -
        2 * totalWeightSum m a + 2 * ((norm2 x + sc.e) * (4 * sc.e / sc.T)) := by
      rw [hDistSqEq, hPartitionNormSq2, hcomm]
      have := pow_le_pow_left₀ hc0 hnc 2
      linarith [hEBounds.1]
    refine ⟨?_, le_trans (sq_nonneg _) hDistSqUpper⟩
    calc dist (w.reduce2 P x) (partitionValue (w.A.res P) X)
        ≤ dist (w.reduce2 P x) cc + dist cc (partitionValue (w.A.res P) X) := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le hDistSqUpper)
  have hM := PrimeWeights2.ForMostGoodPrimes.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have hConeSnd := (hcone P hP hQ).2
  have hHXLeSqrtTSq : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact hCardLogQLeT
  have hFa := pathApprox_partitionElement w hX.1 hSqrtTBound he hELeOne hHXLeSqrtTSq
  rw [hsq] at hFa
  have hTenTDivENonneg : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hTenTDivELeSq : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith only [hT]
  have hCardLeT : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_index_le_scale hCLogTNonneg
  have hPowDvdPow : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.supportedSet := le_trans hPowDvdPow w.card_index_le_scale
  have hFieldAux := ZeroEstimates.Field.Quantitative2.VanishingGram.parameter_ratio_lt_one (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT hScaleProperty he he1 sc.lambdaLe hTenTDivENonneg hTenTDivELeSq
    (Real.sqrt_nonneg _) (by linarith only [hSqrtTLeTenth, hT]) hc0 hCLogTNonneg hPowDvdPow hCardLeT rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hTenTDivENonneg, hELeOne]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hELeOne, hScaleProperty, hT]
  have hSumPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hTenTDivENonneg, hScaleProperty, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.gram_lower_of_close_reductions hRedBound2 hFa he hS1 hS2 hK0 sc.ω hIn hM hFieldAux
  have hSqrtEqE : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have hDenomNeZero : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNeZero]]
    exact Real.sqrt_sq he.le
  rw [hSqrtEqE, hPartitionNormSq] at key
  set ρ := (norm2 x + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeightSum m a +
    2 * ((norm2 x + sc.e) * (4 * sc.e / sc.T)) with hρ
  have hSqrtRhoSq := Real.sq_sqrt hConeSnd
  have hs0 := Real.sqrt_nonneg ρ
  have hNormAddESqLe : (norm2 x + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hRhoLeTwoTSq : ρ ≤ (2 * sc.T) ^ 2 := by
    rw [hρ]; nlinarith only [hNormAddESqLe, hCardLogQLeT, hValueNonneg, hNormErrorLe, hELeOne, hT]
  have hSqrtRhoLeTwoT : √ρ ≤ 2 * sc.T := by
    rw [show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hRhoLeTwoTSq
  have hErrorSumSqEq : (sc.e + √ρ + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √ρ ^ 2 + 28 * (√ρ * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hSqrtRhoSqExpanded : √ρ ^ 2 = norm2 x ^ 2 + 2 * (norm2 x * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * totalWeightSum m a + 2 * ((norm2 x + sc.e) * (4 * sc.e / sc.T)) := by rw [hSqrtRhoSq, hρ]; ring
  have hb1 : norm2 x * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √ρ * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hSqrtRhoLeTwoT he.le
  have heSqLe : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right heLeInvHundred he.le
  have hGramLower : totalWeightSum m a - sc.e * sc.T ^ 2 ≤ pairing2 x (partitionValue w.W X) := by
    linarith only [key, hErrorSumSqEq, hSqrtRhoSqExpanded, hb1, hb2, heSqLe, hNormErrorLe, hfin, hELeET, he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gram_gather_optional_cell_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Ω v : ℕ} (hqEqOmegaMulV : q = Ω * v) (hPos22 : IsAdmissibleExtension w sc m Ω) :
    pairing2 (R.evalOrZero a q X) (partitionValue w.W fun o => coordinateQuotient2 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  subst hqEqOmegaMulV
  haveI : NeZero Ω := ⟨left_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  haveI : NeZero v := ⟨right_ne_zero_of_mul (NeZero.ne (Ω * v))⟩
  obtain ⟨hCLogTNonneg, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  have haPointwise : ∀ τ, IsDecreasingProfile m (a τ) := by
    obtain ⟨-, -, g, -, -, hForallTau⟩ := ha
    exact fun τ => (hForallTau τ).1
  have hx := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  obtain ⟨-, -, hM⟩ := hx
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have hTPos4 : 0 < sc.T := by linarith
  obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists _ hM (by norm_num)
  have hSp : P ∈ w.SubFamily := hIn hP
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  haveI : NeZero ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hShiftLift2 := lower_tail_factor_le_two_div_pow hc ha hPos22 P hP
  obtain ⟨E, hE, hEAux⟩ := QuotientResidueIndependence.exists_residues_indep_of_quotient w hSp (n := (InfiniteDepthScaling.depth sc m).n) hX
    (by rw [hn]; exact hShiftLift2.2)
  have hEApprox : w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n (InfiniteDepthScaling.depth sc m).τ E (fun _ => w.galoisIntegerLift 1 X) :=
    ZeroEstimates.Field.Quantitative2.GoodPointAssembly.residueNear_mono w hE (by
      show _ ≤ sc.τ
      rw [hn]
      linarith [hShiftLift2.1, sc.tauPos])
  have h1 : dist (w.reduce2 P (R.evalOrZero a (Ω * v) X)) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n
      (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤ sc.e := hQ E hEApprox
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a i.2) := fun i => by
    rw [hn]; exact haPointwise i.2
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hPartitionEstimate := ConeOrthogonality.gram_partition_cone_eq_zero2 w P hSevenLeP hA hE.1 hEAux
  have hOptionalPartitionEq : partitionValue w.W (fun o => coordinateQuotient2 Ω (X o)) =
      partitionValue w.W (fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2) :=
    partitionElement_eq_of_refines (fun ω ω' h => funext fun j => by
        rw [← quotient_val_eq_cell_code, ← quotient_val_eq_cell_code, h])
      (fun ω ω' h => funext fun j => Fin.ext (by
        rw [quotient_val_eq_cell_code, quotient_val_eq_cell_code]; exact congrFun h j))
  rw [hOptionalPartitionEq]
  obtain ⟨-, hV, hUV⟩ := nondegenerate_indep_remainder_quotient hX
  have hSndLoc : Loc fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2 := hUV.2.1
  have hPartitionNormSq : norm2 (partitionValue (w.A.res P) fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2) ^ 2 =
      (Fintype.card w.D : ℝ) * Real.log v := by
    rw [normFromZero_partitionElement_sq hSndLoc, Uniform2.H hV, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hCardLogVLeT : (Fintype.card w.D : ℝ) * Real.log v ≤ sc.T := by
    have hv1 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
    have hVPos : (0 : ℝ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
    have hVLeOmegaV : (v : ℝ) ≤ ((Ω * v : ℕ) : ℝ) := by push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hVPos hVLeOmegaV) (Nat.cast_nonneg _)) hq.2
  have hSndNormLeSqrtT : norm2 (partitionValue (w.A.res P) fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hPartitionNormSq]; exact hCardLogVLeT))
  have hSqrtTBound : √sc.T ≤ sc.T := by
    have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hTPos4.le
    have : 1 ≤ √sc.T := by rw [Real.one_le_sqrt]; linarith
    nlinarith
  have hInnerSubLe := AuxiliaryTheory.MetricCone.inner_sub_le_norm_mul_dist (partitionValue (w.A.res P) fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2)
    (w.reduce2 P (R.evalOrZero a (Ω * v) X)) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have hTransformEq6 : pairing2 (R.evalOrZero a (Ω * v) X) (partitionValue w.W fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2) ≤
      pairing2 (w.reduce2 P (R.evalOrZero a (Ω * v) X)) (w.reduce2 P (partitionValue w.W fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2)) := by
    rw [w.prime_reduction_eq_reduce_filtration hSp, w.prime_reduction_eq_reduce_filtration hSp]
    exact ZeroEstimates.Field.ReductionData6.inner_le_inner_reduce _ _ _
  rw [w.reduceAt_partitionElement hSp hSndLoc, inner_comm (w.reduce2 P (R.evalOrZero a (Ω * v) X))] at hTransformEq6
  have hPowDvdPow := dist_nonneg (x := w.reduce2 P (R.evalOrZero a (Ω * v) X))
    (y := w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E)
  have hProductSqBound : norm2 (partitionValue (w.A.res P) fun ω => (remainderQuotientEquiv w.D Ω v (X ω)).2) *
      dist (w.reduce2 P (R.evalOrZero a (Ω * v) X)) (w.toBase5.coneSum2 P (InfiniteDepthScaling.depth sc m).n (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) E) ≤
        √sc.T * sc.e := mul_le_mul hSndNormLeSqrtT h1 hPowDvdPow (by positivity)
  have hTSqLower : sc.T ≤ sc.T ^ 2 := by nlinarith
  have hfin : √sc.T * sc.e ≤ sc.e * sc.T ^ 2 := by nlinarith
  linarith

end ZetaTheory.RealizationSystem.ReductionGramEstimates

/- Reading edition
Shows a combined digit map stays nondegenerate and total mass is nonnegative, then
assembles band approximant hypotheses into an iteration step producing new frame data with
controlled energy and path approximation.
-/

module
public import P.Zeta.C.ChannelCoordinateSplitting
public import P.Zeta.C.CellStableGradedFamily
public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Zeta.P.PolarCombinationPathApproximation
public import P.Zeta.L.LiftedInputsLocalPairingBound
public import P.Zeta.B.BalancedScalePathApproximations
public import P.Zeta.P.PrimeModulusEntropyBound
public import P.Zeta.S.SplitLiftGramBound
public import P.Zeta.P.PrimePairingLowerBound
public import P.Zeta.F.FinalBudgetArithmetic
public import P.Zeta.I.IndicatorSumNormBounds
public import P.Zeta.C.CopiedFamilyNormBounds
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.ZeroEstimates.C.ConeStabilizerProjectionAndScaleBounds
public import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
public import P.ZeroEstimates.S.SupportedVectorsBasicClosure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ResidueAssembly.FrameIteration

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory

theorem nondegenerate_combineDigits {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' degreeVec : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (degreeVec α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)) (hU : Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    Uniform2 (fun ω k => liftedInputs ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (degreeVec k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((degreeVec k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.nondegenerate_comp_equiv hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (liftedInputs ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, liftedInputs]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact nondeg_of_pair_nondeg h1

theorem totalMass_nonneg (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ totalProfileMass n a :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => NNReal.coe_nonneg _

theorem frame_iteration_step_exists (hH : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.VanishingWeights sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → CellStableFamily w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : SampleDomain → ZMod (q' α)), Uniform2 X →
        |norm2 ((ζ' α h).Y X) ^ 2 - crossEnergy sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : SampleDomain → ∀ k : σ × Fin N, ZMod (q k.1), Uniform2 X → w.PathApproximation (y.Y X) R D o ∧
        dist (y.Y X) (w.stackedOutput N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, totalProfileMass sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.localPairing2 (Q j) (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω (Q j) (A j) X)) →
    ∀ (degreeVec : σ → ℕ) [∀ α, NeZero (degreeVec α)], (∀ α ∈ ch, degreeVec α = primeProductOf Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (degreeVec α) P) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : SampleDomain → SelectedCoordinatePairs N ch q degreeVec) (Z : SampleDomain → IsFiberStable N ch q q'), Uniform2 (pair2 C Z) →
      ∃ R₁ D₁ : ℝ, R₁ ≤ 4 * sc.T ^ 2 ∧
        R₁ + 1 ≤ 2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
        D₁ ≤ 2 * g.β * sc.T ∧
        D₁ ≤ D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, totalProfileMass sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) ∧
        w.PathApproximation (pre N ch q q' degreeVec y (S ^ 10).toNNReal C Z) R₁ D₁ (o + 1 / sc.T) := by
  obtain ⟨reductionConstant, hCMul, hReductionEstimates⟩ := pathApproximation_of_scaled_sum
  obtain ⟨coeffBound, hI⟩ := SplitGramBound.gram_split_le hH
  obtain ⟨relationDegreeBound, hB⟩ := PrimePairingLowerBounds.prime_pairing_lower_bound hH
  obtain ⟨cN, hSumMul⟩ := BudgetArithmetic.final_budget_bound reductionConstant hCMul
  refine ⟨max (max (max coeffBound relationDegreeBound) cN) 2, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ hqPrimeCondition hqPrimeBound ζ' hζ' y R D o ε hy
    hR1 hSqrtLe12 hD1 hD2Eq2 hOBound4 hoLeInv hkAux4 hε2 m Q A hm hQ hLogQBound4 hL hA' hprim degreeVec _ hSizeCeilingEq hcop hcSmall C Z pairData2
  have hCoeffBoundLeC : coeffBound ≤ c := by omega
  have hDegreeBoundLeC : relationDegreeBound ≤ c := by omega
  have hCNLeC : cN ≤ c := by omega
  have hTwoLeC : 2 ≤ c := by omega
  have hz : (100 : ℝ) ≤ z := hmid.logBound2
  have hS1 : (1 : ℝ) ≤ S := by linarith [hmid.valLeOne]
  have hOneLeSPowTen : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hfr.alphaSizeBound
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ
  have hOneLeCardMulN : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hOneLeScaledCard : (1 : ℝ) ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by nlinarith
  have hOneLeSqrtScaledCard : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt hOneLeScaledCard
    rwa [Real.sqrt_one] at this
  have hρ : ((S ^ 10).toNNReal : ℝ) = S ^ 10 := Real.coe_toNNReal _ (by positivity)
  have hScaleNonneg : 0 ≤ heightScale5 sc g := by
    unfold heightScale5
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.betaPos.le) (Real.exp_pos _).le
  have ht : ((heightScale5 sc g).toNNReal : ℝ) = heightScale5 sc g := Real.coe_toNNReal _ hScaleNonneg
  obtain ⟨X₁, E, X', hU, hrm, -, -, -⟩ := exists_coordinate_extension N ch q q' degreeVec w C Z pairData2
  have hEncodedPairNondeg : Uniform2 (fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) := by
    have e : (fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) = fun ω k => liftedInputs ch X₁ E X' k ω := by
      funext ω k
      exact hrm k ω
    rw [e]
    exact nondegenerate_combineDigits ch X₁ E X' hU
  obtain ⟨hyA, hyB⟩ := hy _ hEncodedPairNondeg
  have hC : Uniform2 C := pairData2.toPaired
  have hEntropyCBound : AuxiliaryTheory.PrimeCoordinates.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) :=
    PrimeModulusEntropy.entropy_le_of_prime_product_moduli N ch q degreeVec (by linarith) hfr.qCondition Q A hSizeCeilingEq hL C hC
  have hnx : norm2 (partitionValue w.A.toEquivariantModel C) ^ 2 ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
    rw [normFromZero_partitionElement_sq hC.1]
    exact hEntropyCBound
  have hPartitionCNormBound : norm2 (partitionValue w.A.toEquivariantModel C) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hnx)
  have h4 : (1 : ℝ) ≤ 4 * sc.T * S ^ 10 := by nlinarith
  have hδ1 : 1 / (4 * sc.T * S ^ 10) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h4
  obtain ⟨yr, hyr, hdr, -⟩ := exists_rat_near_partition w.additionLawsExistIff hC.1 hOneLeSqrtScaledCard (by positivity) hδ1
    (by rw [Real.sq_sqrt (by linarith)]; exact hEntropyCBound)
  have hScaledPartitionC : w.PathApproximation ((S ^ 10).toNNReal • partitionValue w.A.toEquivariantModel C)
      (BudgetArithmetic.entropyCorrection sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
      (BudgetArithmetic.sizeCorrection S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) (1 / (4 * sc.T)) := by
    have h0 : w.PathApproximation ((S ^ 10).toNNReal • partitionValue w.A.toEquivariantModel C)
        (((S ^ 10).toNNReal : ℝ) * (20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
          (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10))))))
        (((S ^ 10).toNNReal : ℝ) * (2000 * (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 1)))
        (((S ^ 10).toNNReal : ℝ) * (1 / (4 * sc.T * S ^ 10))) :=
      ⟨(S ^ 10).toNNReal • yr, IsRat.smul w.additionLawsExistIff hyr _, by
        rw [MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left hdr (NNReal.coe_nonneg _)⟩
    refine ZeroEstimates.Setup2.PathApproximation.mono _ h0 ?_ ?_ ?_
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      apply le_of_eq
      field_simp
  have hOneLeScale : (1 : ℝ) ≤ BudgetArithmetic.entropyCorrection sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    unfold BudgetArithmetic.entropyCorrection
    have hOneLeSqrtRatio : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)) := by
      rw [one_div, div_inv_eq_mul]
      exact one_le_mul_of_one_le_of_one_le hOneLeSqrtScaledCard h4
    have hl := Real.log_nonneg hOneLeSqrtRatio
    have h1 := mul_le_mul hOneLeSqrtScaledCard (by linarith : (1 : ℝ) ≤ 1 + Real.log
      (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) zero_le_one (by positivity)
    have h2 : (1 : ℝ) ≤ 20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
        (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le hOneLeSPowTen h2
  have hOneLeSPowTenNNReal : (1 : ℝ≥0) ≤ (S ^ 10).toNNReal := by
    have : (1 : ℝ) ≤ ((S ^ 10).toNNReal : ℝ) := by rw [hρ]; exact hOneLeSPowTen
    exact_mod_cast this
  have hoLeOne2 : o ≤ 1 := hoLeInv.trans (inv_le_one_of_one_le₀ hOneLeSPowTen)
  have hReductionApplied := hReductionEstimates w (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) (partitionValue w.A.toEquivariantModel C) R D o
    (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))
    (BudgetArithmetic.entropyCorrection sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
    (BudgetArithmetic.sizeCorrection S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) sc.T (S ^ 10).toNNReal
    (heightScale5 sc g).toNNReal (Finset.univ.image Q)
    (fun P => w.localPairing2 P (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
      ((heightScale5 sc g).toNNReal • partitionValue w.A.toEquivariantModel C))
    (y.mean _ hEncodedPairNondeg) hyA (partition_element_representable_of_loc hC.1) hnx hScaledPartitionC hR1 hOneLeScaledCard hOneLeScale
    (by unfold BudgetArithmetic.sizeCorrection; positivity) hT hOBound4 hoLeOne2 hOneLeSPowTenNNReal (fun P _ => le_rfl)
  have hSumLogImageEq : ∑ P ∈ Finset.univ.image Q, Real.log P = ∑ j, Real.log (Q j) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have hWeightedLogSum : ∑ P ∈ Finset.univ.image Q, Real.log P * w.localPairing2 P (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
        ((heightScale5 sc g).toNNReal • partitionValue w.A.toEquivariantModel C) =
      ∑ j, Real.log (Q j) * w.localPairing2 (Q j) (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
        ((heightScale5 sc g).toNNReal • partitionValue w.A.toEquivariantModel C) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have hLogQNonneg : ∀ j, 0 ≤ Real.log (Q j) := fun j => Real.log_nonneg (by
    have := (Q j).prop.two_le
    exact_mod_cast (by omega : 1 ≤ (Q j : ℕ)))
  have hDegreeEstimate := hB c hDegreeBoundLeC w hw sc g S z hmid σ N a q Ω hfr J ch q' m Q A hQ hLogQBound4 hA' hprim degreeVec hSizeCeilingEq hcSmall C Z pairData2
    (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) ε (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) hkAux4 hyB hnx
  have hWeightedSumEstimate : N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, totalProfileMass sc.n (a α) -
      (∑ j, Real.log (Q j)) * (2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        heightScale5 sc g * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) ≤
      ∑ j, Real.log (Q j) * w.localPairing2 (Q j) (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
        ((heightScale5 sc g).toNNReal • partitionValue w.A.toEquivariantModel C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hDegreeEstimate j) (hLogQNonneg j)
    linarith
  have hIp := hI c hCoeffBoundLeC w hw sc g S z hmid σ N a q Ω hfr J M hM1 hM2 hM3 ch q' hqPrimeCondition hqPrimeBound ζ' hζ' m Q A hm hQ hLogQBound4 hL
    hA' degreeVec hSizeCeilingEq hcop hcSmall C Z pairData2
  have hGramBound : pairing2 (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) (partitionValue w.A.toEquivariantModel C) ≤
      100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have hd := AuxiliaryTheory.MetricCone.inner_sub_le_norm_mul_dist (partitionValue w.A.toEquivariantModel C) (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
      (w.stackedOutput N J fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
    rw [inner_comm (partitionValue w.A.toEquivariantModel C), inner_comm (partitionValue w.A.toEquivariantModel C)] at hd
    have hm := mul_le_mul hPartitionCNormBound hyB dist_nonneg (Real.sqrt_nonneg _)
    linarith
  have hNMulKEtaLeZ : (sc.n : ℝ) * (g.K * g.η) ≤ z := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : g.K * g.η ≤ 1 := by linarith [hmid.scaled_bound_le]
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ z := by linarith [hmid.scaled_linear_term_le_fourth_pow]
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
      hmid.width_params_exist.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hTwoLeC))
    calc 100 * sc.e * sc.T ≤ 100 * (sc.T ^ 2)⁻¹ * sc.T := by gcongr
      _ = 100 / sc.T := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
  have hTileEstimate := ZetaTheory.MultiModulusAssembly.IndicatorSumBounds.combinedApproximant_norm_le w (fun k : σ × Fin N => J k.1) (fun k => hfr.tiles k.1) hNMulKEtaLeZ he
    (fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) hEncodedPairNondeg
  rw [Fintype.card_prod, Fintype.card_fin] at hTileEstimate
  have hYNormBound : norm2 (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) ≤
      Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    have h1 := ZetaTheory.WeightedStepFiberCompatibility.CopyNormBounds.norm_le_norm_add_dist2 (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
      (w.stackedOutput N J fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)
    have h2 : norm2 (w.stackedOutput N J fun k ω => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) ≤
        Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) := by
      exact hTileEstimate
    linarith
  obtain ⟨hSumBound, hRS, hDAuxBound, hSumMulBound⟩ := hSumMul c hCNLeC sc g S z hmid σ N a q Ω hfr hσ R D o ε (∑ j, Real.log (Q j))
    (N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, totalProfileMass sc.n (a α))
    (pairing2 (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k) (partitionValue w.A.toEquivariantModel C))
    (norm2 (y.Y fun ω k => assembleCoordinates N ch q q' degreeVec (C ω, Z ω) k)) hR1 hSqrtLe12 hD1 hD2Eq2 hOBound4 hoLeInv hkAux4 hε2
    (Finset.sum_nonneg fun j _ => hLogQNonneg j) hL
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hLogQNonneg j) (Finset.sum_nonneg fun α _ => totalMass_nonneg _ _)))
    hGramBound (MetricCone.normOf_nonneg _) hYNormBound
  refine ⟨_, _, hSumBound, hRS, hDAuxBound, hSumMulBound, ?_⟩
  refine ZeroEstimates.Setup2.PathApproximation.mono _ hReductionApplied le_rfl ?_ le_rfl
  rw [hSumLogImageEq, hWeightedLogSum, hρ, ht]
  unfold BudgetArithmetic.totalErrorBound
  linarith [hWeightedSumEstimate]

end ZetaTheory.ResidueAssembly.FrameIteration

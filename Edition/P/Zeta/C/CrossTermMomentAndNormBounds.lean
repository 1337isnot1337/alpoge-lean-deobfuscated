/- Reading edition
Establishes vanishing of the first moment and polynomial-in-Z bounds on the norm from zero
for both the isolated gathered term and the complementary box sum with shifted partition.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.P.PolarFirstMomentAndGramCentering
public import P.ZeroEstimates.C.CenteredAdjustedHeightAndGridSums
public import P.ZeroEstimates.B.BoxSumNormAndZeroProfilePairing
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling.CrossTermGram

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shifted_partition_sum_norm_bound : ∀ integerShift : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → s ≤ E.A →
    ∀ (a : GaloisWeightFamily L) (k₁ : κ), E.SizeParams m a q →
      (E.ℛ.evalOrZero a q (X k₁)).mean2 = 0 ∧ norm2 (E.ℛ.evalOrZero a q (X k₁)) ≤ E.Z ^ (integerShift + 2) ∧
      (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁)).mean2 = 0 ∧ norm2 (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁)) ≤ E.Z ^ (integerShift + 2) ∧
      (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
          (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints).mean2 = 0 ∧
      norm2 (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
              (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) ≤ E.Z ^ (integerShift + 2) := by
  intro integerShift
  obtain ⟨c1, h1⟩ := ZetaTheory.ZeroDensityData2.norm_gather_sq_le (L := L)
  refine ⟨c1, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF Θ s hOn hsA a k₁ hMemAll
  have hSystem := ZetaTheory.PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF
  obtain ⟨hm1, hMoment, hU, hι, -, hHAux, -, hYPowMulLeQ, hYPowAux, -, -, -⟩ := hF
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBeta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) E.width_params_exist.1.2.2.2.1
  have hAPos : (0 : ℝ) < (E.A : ℝ) := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) hZPos.le)]
    exact mul_pos (by linarith) hZPos
  have hUX : Uniform2 (fun o k => X k o) :=
    Locality.nondegenerate_fst_of_pair (E := fun o k => X k o) (E' := fun o b => blockPoints b o) hU
  have hNondegSwap : Uniform2 (fun o b => blockPoints b o) :=
    Locality.nondegenerate_snd_of_pair (E := fun o k => X k o) (E' := fun o b => blockPoints b o) hU
  have hNondegX : Uniform2 (X k₁) := (nondegenerate_family_iff.mp hUX).1 k₁
  have hNondegAll : ∀ b, Uniform2 (blockPoints b) := (nondegenerate_family_iff.mp hNondegSwap).1
  have hNondegComb : Uniform2 (fun o k => E.shiftByLift matrixBlock X blockPoints k o) :=
    Locality.nondegenerate_snd_of_pair (E := fun o b => blockPoints b o) (E' := fun o k => E.shiftByLift matrixBlock X blockPoints k o) hSystem.1
  have hn : m ≤ E.sc.n := hMemAll.2.1
  have hShiftChain : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨hm1, hn, E.g, E.width_params_exist, E.hAdmit, hMemAll.2.2.2.1⟩
  have hShiftChainAll : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (Θ b) := fun b => ⟨hm1, hn, E.g, E.width_params_exist, E.hAdmit, hOn b⟩
  have hSizeParams : E.SizeParams m (Θ (matrixBlock k₁)) q := ⟨hm1, hn, hMoment, hOn _, hYPowMulLeQ⟩
  have hFixedMomentZero : ∀ {x : E.w.W.M.F}, InFixedPolar x → x.mean2 = 0 := fun hx =>
    ZetaTheory.ZeroDensityData2.Auxiliary28.InitialBound.PolarCentering.firstMoment_eq_zero_of_inFixedPolar E.w.toExt hx
  have hInduct : ∀ {a' : GaloisWeightFamily L} {q₀ : ℕ} [NeZero q₀] {Y : SampleDomain → ResidueVector E.w.D q₀}, E.SizeParams m a' q₀ → Uniform2 Y →
      norm2 (E.ℛ.evalOrZero a' q₀ Y) ≤ E.Z := by
    intro a' q₀ _ Y hf hY
    have h := h1 E hE m q₀ a' Y hf hY
    nlinarith [h, hZPos, AuxiliaryTheory.MetricCone.normOf_nonneg (E.ℛ.evalOrZero a' q₀ Y)]
  have hZLePow : E.Z ≤ E.Z ^ (integerShift + 2) := le_self_pow₀ hOneLeZ (by omega)
  have hScaleLeOne : (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le ((div_le_one hAPos).2 hsA) zero_le_one
  have hFirstMomentZero : (E.shiftedPartition2 matrixBlock X blockPoints).mean2 = 0 := ZeroEstimates.firstMoment_partitionElement E.w.W hNondegComb.1
  have hNormLe : norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ≤ E.Z ^ integerShift := by
    have h := ZetaTheory.ZeroDensityData2.norm_partition_sq_eq_log_card E (fun o k => E.shiftByLift matrixBlock X blockPoints k o) hNondegComb
    have hcard : Real.log (Fintype.card (κ → ResidueVector E.w.D q)) = E.entropyBudget κ q := by
      rw [ZetaTheory.ZeroDensityData2.entropyBudget]
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    have h' : norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ^ 2 ≤ E.Z ^ integerShift := by
      have e : norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ^ 2 = E.entropyBudget κ q := h.trans hcard
      rw [e]; exact hHAux
    have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ integerShift := one_le_pow₀ hOneLeZ
    nlinarith [h', AuxiliaryTheory.MetricCone.normOf_nonneg (E.shiftedPartition2 matrixBlock X blockPoints)]
  have hRestMomentZero : (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b))).mean2 = 0 := by
    rw [ZeroEstimates.Field.Quantitative2.firstMoment_finsetBoxSum (h := E.w.toLocalExpansionData)]
    exact Finset.sum_eq_zero fun b _ => hFixedMomentZero (E.ℛ.outputNode (blockPoints b) (hShiftChainAll b) hYPowAux (hNondegAll b))
  have hRestNormLe : norm2 (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b))) ≤
      (Fintype.card ι : ℝ) * E.Z := by
    calc norm2 (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)))
          ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ matrixBlock k₁), norm2 (E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) :=
          ZeroEstimates.Field.Quantitative2.ZeroProfileEstimates.norm_finsetBoxSum_le E.w _ _
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ matrixBlock k₁), E.Z :=
          Finset.sum_le_sum fun b _ => hInduct ⟨hm1, hn, hMoment, hOn b, hYPowAux⟩ (hNondegAll b)
      _ = ((Finset.univ.filter fun b => b ≠ matrixBlock k₁).card : ℝ) * E.Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * E.Z := by
          refine mul_le_mul_of_nonneg_right ?_ hZPos.le
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  refine ⟨hFixedMomentZero (E.ℛ.outputNode (X k₁) hShiftChain hYPowMulLeQ hNondegX), (hInduct hMemAll hNondegX).trans hZLePow,
    hFixedMomentZero (E.ℛ.outputNode (X k₁) (hShiftChainAll _) hYPowMulLeQ hNondegX), (hInduct hSizeParams hNondegX).trans hZLePow, ?_, ?_⟩
  · rw [AuxiliaryTheory.Filtration2.degree_box, AuxiliaryTheory.Filtration2.degree_smul, hRestMomentZero, hFirstMomentZero]
    simp
  · have hScaledNormLe : norm2 ((s / (E.A : ℝ)).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) ≤ E.Z ^ integerShift := by
      rw [AuxiliaryTheory.MetricCone.normOf_smul]
      calc (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) * norm2 (E.shiftedPartition2 matrixBlock X blockPoints) ≤ 1 * E.Z ^ integerShift :=
            mul_le_mul hScaleLeOne hNormLe (AuxiliaryTheory.MetricCone.normOf_nonneg _) zero_le_one
        _ = E.Z ^ integerShift := one_mul _
    have hNormFromZeroAddLe : ∀ x y : E.w.W.M.F, norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
      intro x y
      have h := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible x y 0 0
      rw [AuxiliaryTheory.MetricCone.box_zero] at h
      exact h
    have hZSqBound : E.Z + 1 ≤ E.Z * E.Z := by nlinarith [E.hundred_le]
    have hZPowSplit : E.Z ^ (integerShift + 2) = E.Z ^ integerShift * (E.Z * E.Z) := by ring
    have hP0 : (0 : ℝ) ≤ E.Z ^ integerShift := pow_nonneg hZPos.le _
    calc _ ≤ _ := hNormFromZeroAddLe _ _
      _ ≤ (Fintype.card ι : ℝ) * E.Z + E.Z ^ integerShift := add_le_add hRestNormLe hScaledNormLe
      _ ≤ E.Z ^ integerShift * E.Z + E.Z ^ integerShift := by nlinarith [hι, hZPos]
      _ = E.Z ^ integerShift * (E.Z + 1) := by ring
      _ ≤ E.Z ^ integerShift * (E.Z * E.Z) := mul_le_mul_of_nonneg_left hZSqBound hP0
      _ = E.Z ^ (integerShift + 2) := hZPowSplit.symm

end ZetaTheory.PairedSumDecoupling.CrossTermGram

end

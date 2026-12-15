/- Reading edition
Assuming band approximants exist, bounds by 10/T the distance between a cell evaluated at
a digit-decomposed coordinate and a coarser cell, each summed with a partition element.
-/

module

public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.V.VanishingWeightGramEstimates
public import P.Zeta.A.AffineRelatedCellsPartitionDistance
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.M.MixedRadixShiftCoupling
public import P.Zeta.B.BlockPartitionIterationEstimate
public import P.Zeta.I.IterationParameterErrorEstimate
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

set_option maxHeartbeats 800000 in
theorem dist_cell_digit_decomposition_le (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → IsDecreasingProfile m a → (∀ j μ, a j μ ≤ 1) → g.IsBandConstant a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
    ∀ (q' : ℕ) [NeZero q'], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q' → ∀ ζ' : ZetaTheory.CellStableFamily w sc q' a,
    ∀ (degreeVec : ℕ) [NeZero degreeVec], (∀ P ∈ sc.ω.S, Nat.Coprime degreeVec P) →
    ∀ (q : ℕ) [NeZero q], (degreeVec : ℝ) * q' * (g.β * sc.T) ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ (M : ℕ) [NeZero M], (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log ((degreeVec * M : ℕ) : ℝ) ≤ sc.T / 2 →
    ∀ (hVanishingM : w.VanishingWeights sc M a) (hVanishingScaledM : w.VanishingWeights sc (degreeVec * M) a),
    ∀ (J : w.VanishingWeights sc q a) (X₁ : SampleDomain → ZMod q) (E : SampleDomain → ZMod degreeVec) (X' : SampleDomain → ZMod q'),
      Uniform2 (fun o => (X₁ o, E o, X' o)) →
      dist (J.Y (fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q)) ⊞₂
          partitionValue w.A.toEquivariantModel (pair2 X₁ E))
        (ζ'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel (pair2 X₁ E)) ≤ 10 / sc.T := by
  obtain ⟨cF, hF⟩ := gram_shifted_cell_partition_small hS 10
  refine ⟨cF + 30, ?_⟩
  intro w sc g hR hG q₀ hq₀ hQ0LeT l L hlLeL hL a m hm hst hle hon hJoin q' _ hq' ζ' degreeVec _ hcop q _ hq hLogQBound M _ hM
    hLogM2 hCellApprox goodSet J X₁ E X' hU
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hELe : sc.e ≤ (sc.T ^ (cF + 30))⁻¹ := hR.1.1
  have hBetaInvLe : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hTPowLeBeta : sc.T ^ (cF + 30) ≤ g.β := hR.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos.le hOneLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc.T := le_trans hOneLeT hTLeBetaT
  have hD1 : 1 ≤ (g.β * sc.T) ^ (cF + 30) := one_le_pow₀ hOneLeBetaT
  have hD0 : 0 < (g.β * sc.T) ^ (cF + 30) := by linarith
  have hTPowLeBetaTPow2 : sc.T ^ 10 ≤ (g.β * sc.T) ^ (cF + 30) :=
    (pow_le_pow_left₀ (by linarith) hTLeBetaT 10).trans (pow_le_pow_right₀ hOneLeBetaT (by omega))
  have hOneLeSize : 1 ≤ degreeVec := Nat.one_le_iff_ne_zero.mpr (NeZero.ne degreeVec)
  have hOneLeSizeReal : (1 : ℝ) ≤ degreeVec := by exact_mod_cast hOneLeSize
  have hOneLeQAux : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hMRealPos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hQPrimeMulLe : (q' : ℝ) * (g.β * sc.T) ^ (cF + 30) ≤ q := by
    refine le_trans ?_ hq
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hOneLeSizeReal
  have hQLeM : (q : ℝ) ≤ M := le_trans (le_mul_of_one_le_right hQPos.le hD1) hM
  have hQPrimeMulLeM : (q' : ℝ) * sc.T ^ 10 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left hTPowLeBetaTPow2 (by positivity)) (hQPrimeMulLe.trans hQLeM)
  have hNM : ((degreeVec * M : ℕ) : ℝ) = degreeVec * M := by push_cast; ring
  have hMLeSizeMulM : (M : ℝ) ≤ ((degreeVec * M : ℕ) : ℝ) := by rw [hNM]; exact le_mul_of_one_le_left hMRealPos.le hOneLeSizeReal
  have hSizeLeSizeMulM : (degreeVec : ℝ) ≤ ((degreeVec * M : ℕ) : ℝ) := by
    rw [hNM]; exact le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have hLogMLeHalfT : Real.log M ≤ sc.T / 2 := le_trans (Real.log_le_log hMRealPos hMLeSizeMulM) hLogM2
  have hLogSizeLeHalfT : Real.log degreeVec ≤ sc.T / 2 := le_trans (Real.log_le_log (by linarith) hSizeLeSizeMulM) hLogM2
  have hLogSumLeHalfT : Real.log degreeVec + Real.log M ≤ sc.T / 2 := by
    rw [← Real.log_mul (by positivity) hMRealPos.ne', ← hNM]; exact hLogM2
  have hSizeMulMLeExp : ((degreeVec * M : ℕ) : ℝ) ≤ Real.exp (sc.T / 2) :=
    (Real.log_le_iff_le_exp (by rw [hNM]; positivity)).1 hLogM2
  have hExpHalfLeExp : Real.exp (sc.T / 2) ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hQPrimeLower : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) (by positivity)) hq'
  have hRAtCF : ScaleConditions2 cF sc g := ScaleConditions2.mono (by omega) hR
  have hBetaTPowLeG : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ hOneLeBetaT (by omega)) hG
  have hETPowLeOne : sc.e * sc.T ^ 20 ≤ 1 := by
    have hInvTPowLe : (sc.T ^ (cF + 30))⁻¹ ≤ (sc.T ^ 20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
    have := mul_le_mul_of_nonneg_right (hELe.trans hInvTPowLe) (by positivity : (0 : ℝ) ≤ sc.T ^ 20)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨r, B'', hConstruction⟩ := MixedRadixCoupling.exists_disjoint_uniform_copy (M := M) X₁ E X' hU
  obtain ⟨hUAux, hNondegV, hVr, hWNondeg, hValid, hNondeg, hXB, hBPrimeIndep, hRatio⟩ := MixedRadixCoupling.additionLawsExistIff hConstruction
  let residueEquiv : ZMod degreeVec × ZMod M × ZMod q' × (ZMod q × ZMod degreeVec) ≃
      (ZMod M × ZMod q') × (ZMod degreeVec × (ZMod q × ZMod degreeVec)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBX : Uniform2 (pair2 B'' X') := (nondegenerate_pair_iff.1 (Locality.nondegenerate_comp_equiv hUAux residueEquiv)).1
  have hBXComponents := nondegenerate_pair_iff.1 hBX
  have hNondegXPrime : Uniform2 X' := hBXComponents.2.1
  have hLr : Loc r := hVr.2.1
  have hLocBPrime : Loc (MixedRadixCoupling.compensatedBase r B'' X₁ E) := hBPrimeIndep.1
  have hLc : Loc (pair2 X₁ E) := hValid.2.1
  have hLocBDoublePrime : Loc B'' := hBXComponents.1.1
  have hLocBC : Loc (pair2 B'' (pair2 X₁ E)) := FiniteProbability.loc_comp_binary hLocBDoublePrime hLc Prod.mk
  have hLocRBC : Loc (pair2 r (pair2 B'' (pair2 X₁ E))) := FiniteProbability.loc_comp_binary hLr hLocBC Prod.mk
  have hlq : Real.log q ≤ sc.T / 4 := hLogQBound
  have hEntropyXOneELeT : H (pair2 X₁ E) ≤ sc.T := by
    refine (entropy_le_log_card hLc).trans ?_
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul hQPos.ne' (by positivity)]
    linarith
  have hHeightBPrime : H (MixedRadixCoupling.compensatedBase r B'' X₁ E) ≤ sc.T := by
    refine (entropy_le_log_card hLocBPrime).trans ?_
    rw [ZMod.card]; linarith
  have hEntropyBCLeT : H (pair2 B'' (pair2 X₁ E)) ≤ sc.T := by
    refine (entropy_le_log_card hLocBC).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul hMRealPos.ne' (by positivity), Real.log_mul hQPos.ne' (by positivity)]
    linarith
  have hHs : H (pair2 r (pair2 B'' (pair2 X₁ E))) ≤ 2 * sc.T := by
    refine (entropy_le_log_card hLocRBC).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hMRealPos.ne' (by positivity), Real.log_mul hQPos.ne' (by positivity)]
    linarith
  have hBPrimeDetermined : determinedBy (MixedRadixCoupling.compensatedBase r B'' X₁ E) (pair2 r (pair2 B'' (pair2 X₁ E))) := by
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [MixedRadixCoupling.compensatedBase, h1, h2, h3, h4]
  have hXPrimePairRelation : determinedBy (MixedRadixCoupling.combinedInput X₁ E X') (pair2 X' (pair2 X₁ E)) := by
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [MixedRadixCoupling.combinedInput, h1, h2, h3]
  have hLiftPairRelation : determinedBy (shift2 B'' (lift2 X')) (pair2 B'' X') := by
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [shift2, lift2, h1, h2]
  have hCardZModLeExp : (Fintype.card (ZMod degreeVec) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact hSizeLeSizeMulM.trans (hSizeMulMLeExp.trans hExpHalfLeExp)
  have h2 := dist_partition_sums_of_affine_relation w goodSet hCellApprox hOneLeSize hcop hLr hCardZModLeExp hNondegV hVr
    (fun d : ZMod degreeVec => ((d.val : ℕ) : ℤ)) hWNondeg
    (by rw [FiniteProbability.prob_eq_zero_of_impossible (fun o ho => ho (MixedRadixCoupling.integer_lift_packed_shift o))]; linarith [sc.tauPos])
  have hCardZModLeExpT : (Fintype.card (ZMod (degreeVec * M)) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact hSizeMulMLeExp.trans hExpHalfLeExp
  have hErrorLeQuarterTau : 2 * degreeVec * q' / q + q' / M + q / (degreeVec * M) ≤ sc.τ / 4 := by
    have a1 : (degreeVec : ℝ) * q' / q ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ hQPos hD0]; linarith
    have a2 : (q' : ℝ) / M ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ hMRealPos hD0]
      have : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (by linarith) hD1) hQPrimeMulLe
      nlinarith [le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ q) hD1]
    have a3 : (q : ℝ) / (degreeVec * M) ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    have hBetaTSqLePow : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cF + 30) := pow_le_pow_right₀ hOneLeBetaT (by omega)
    have hInvBetaTPowLeTau : 16 / (g.β * sc.T) ^ (cF + 30) ≤ sc.τ := by
      refine le_trans ?_ hBetaInvLe
      rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hBetaPos]
      nlinarith
    have e2 : 2 * (degreeVec : ℝ) * q' / q = 2 * ((degreeVec : ℝ) * q' / q) := by ring
    rw [e2]
    have : 1 / (g.β * sc.T) ^ (cF + 30) = (16 / (g.β * sc.T) ^ (cF + 30)) / 16 := by ring
    linarith
  have h1 := dist_partition_sums_of_affine_relation w goodSet J (degreeVec := 1) le_rfl (fun P _ => Nat.coprime_one_left _) hLocBPrime hCardZModLeExpT hNondeg hXB
    (fun b : ZMod (degreeVec * M) => ((b.val : ℕ) : ℤ)) hWNondeg ((MixedRadixCoupling.packed_shift_add_failure_le hConstruction).trans hErrorLeQuarterTau)
  have h3 := hF w sc g hRAtCF hBetaTPowLeG q₀ hq₀ hQ0LeT l L hlLeL hL a m hm hst hle hon hJoin q' hQPrimeLower M hQPrimeMulLeM hLogMLeHalfT hCellApprox B'' X' hBX
  have hC := ζ'.cell M hQPrimeMulLeM hLogMLeHalfT hCellApprox B'' X' hBX
  have hVanishingWeights := Setup2.VanishingWeights.gram_partition_lower_bound w goodSet hWNondeg hLocBC hEntropyBCLeT
  have key := PartitionIteration.dist_box_block_partition_le w.A hUAux hBPrimeDetermined hRatio hBPrimeIndep hXPrimePairRelation hLiftPairRelation hValid (goodSet.mean _ hWNondeg) (hCellApprox.mean _ hNondegV)
    (J.mean _ hNondeg) (ζ'.mean _ hNondegXPrime) (goodSet.fix _ hWNondeg) (hCellApprox.fix _ hNondegV) (J.fix _ hNondeg) (ζ'.fix _ hNondegXPrime)
    (by linarith [sc.tPowInvPos] : (0 : ℝ) ≤ 50 * sc.e) (by positivity : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹)
    (one_le_pow₀ hOneLeT : (1 : ℝ) ≤ sc.T ^ 3) hEntropyXOneELeT hHeightBPrime h1 h2 h3 hC hVanishingWeights
  exact key.trans (PartitionIteration.combined_sqrt_error_le_ten_div hT sc.tPowInvPos.le hETPowLeOne hHs (by linarith) (by linarith))

end ZetaTheory.SelectedCoordinatePairs

/- Reading edition
Uses the band approximant existence hypothesis to derive quantitative size and asymptotic
monotonicity bounds for normalized graded families constructed from band expansions.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.D.DescendingStackBounds
public import P.Zeta.T.ThreeNodeGradedFamilyTransfer
public import P.Zeta.U.UnselectedFactorWittBound
public import P.Zeta.U.UnselectedFactorScaling
public import P.Zeta.C.ChartParameterBoundAssembly
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.A.AsymptoticModulusStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem wittInputs_pushed (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      HasUniformPathApproximation (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (modulus5 / (2 / 5 * h) + 2)
              ((10 * r : ℝ)⁻¹ * (10 * (r + 1).choose 2 * D + C * (2 / 5 * h) * r ^ 3 * (familyNorm S.st.y + 1) ^ 2) +
                sc.T ^ c)
              (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        HasUniformBoundedApproximation (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (modulus5 / (2 / 5 * h) + 2) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        familyNorm (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) ≤ C * Real.sqrt r * (familyNorm S.st.y + 1) ∧
        AsympMonotone (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T) := by
  obtain ⟨C₀, hC₀, hC0Bound⟩ := ThreeNodeTransfer.exists_three_node_transfer_bounds
  refine ⟨0, 1000 * C₀, by linarith, fun ce _ => ⟨10000 * (⌈1000 * C₀⌉₊ + 1), ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hq hlq hRadiusEstimate hRadiusUpper
    hD0 hD1 hR1 hNonzero hONonneg hOBound4 hδ hU S
  have hCardPos : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have hTPowLeQ : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have hOneLeLogQ : 1 ≤ Real.log q := by
    have hTLePow : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.hundred_le_T]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.hundred_le_T]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have hYNonneg : 0 ≤ familyNorm S.st.y := by
    unfold familyNorm; split_ifs
    exacts [dist_nonneg, le_rfl]
  have hRat := UnselectedFactorBounds.unselectedFactor_le_of_wittInputs (by linarith) hONonneg S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := ChartParameterBounds.scale_parameter_estimates C₀ sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o modulus5
    (familyNorm S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hC₀ sc.hundred_le_T hEnergy.ge hEnergy.pow_le hProdCompat.hPowLeH hProdCompat.lambdaLe hEnergy.hT
    (by exact_mod_cast hr1) hrM hEnergy.names hOneLeLogQ hlq hRadiusEstimate hRadiusUpper hD0 hD1 hR1 hONonneg hOBound4 hYNonneg hRat (by positivity) hch
  dsimp only at N
  obtain ⟨⟨hhNonneg, hHundredLeS, hT9, hTS, hTNegEight, hδ1, hδ2, hwit⟩, ⟨hW, hwMem⟩, ⟨hSigmaPos, hσ1, hCardSigma, hSigmaAux, heR, hERest⟩,
      ⟨hOneLeVarpi, hRadiusPowNonneg, hOffsetNonneg, hCaseZero, hc1, hCarryCardEq, hc3⟩, ⟨hs1, hSqrtAux2, hScaleBound31⟩, ⟨hfR, hFinAux, hfo⟩, ⟨hFLeN, hMLeS2, hMem20, hmError⟩⟩ := N
  have hParams : ApproxRegime ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨hHundredLeS, hT9, hTS, hTNegEight, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := DescendingStackBounds.descendingStack_wittInputs hParams hr1 (y := S.st.y) (by linarith) hD0 hONonneg hW hwMem S.st.rat
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with hUniformizerDef
  have hϖ : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by linarith)
  have hLogProdLe : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact hSigmaAux
  have hRoots : ∀ v : Option ℤ, HasUniformPathApproximation (ZetaTheory.GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y))
      (((r : ℝ) + 1) ^ 2 * (R + sc.T⁻¹) + 20 * ((r : ℝ) + 1) *
          (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) *
          (1 + Real.log ((Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) / sc.T⁻¹)) + r + 2)
      ((((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
      (((r : ℝ) + 1) ^ 2 * (o + sc.T⁻¹) + (2 * (r : ℝ) + r + 3) * sc.T⁻¹) := by
    intro v
    have := ZetaTheory.GradedFlag.wittInputs_pushed (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') hParams v 0 (by rw [NNReal.coe_zero, add_zero]; exact hSigmaPos) hσ1 hCardSigma hLogProdLe
      (by rw [NNReal.coe_zero, add_zero]; exact heR) hERest hrows
    simpa only [NNReal.coe_zero, add_zero] using this
  have hsum : ∀ E : ℝ, ∑ i, ((ZetaTheory.Filter.nodeWeight (ZetaTheory.Filter.nodeChoices i) : ℝ≥0) : ℝ) * E = 10 * E := by
    intro E
    simp [Fin.sum_univ_three, ZetaTheory.Filter.nodeChoices, ZetaTheory.Filter.nodeWeight] <;> ring
  obtain ⟨hVarpiEstimate, hPartSpec⟩ := hC0Bound w hParams ϖ (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hϖ]; exact hOneLeVarpi) modulus5
    (fun v => ZetaTheory.GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y))
    (fun _ => (((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
    (ν := Real.sqrt ((r : ℝ) ^ 3) * familyNorm S.st.y) hRadiusPowNonneg hOffsetNonneg (by positivity) (fun _ => hCaseZero)
    (fun i => hRoots _)
    (fun i => (ZetaTheory.GradedFlag.unselectedFactor_pushed_le (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') _ _ _).trans (DescendingStackBounds.unselectedFactor_descendingStack_le r _))
    (by rw [hϖ]; exact hc1) (by rw [hϖ]; exact hCarryCardEq) (by rw [hsum, hϖ]; exact hc3)
  rw [hsum, hϖ] at hVarpiEstimate
  have hcs : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  have hWitness := smul_compatibility hParams (10 * r : ℝ≥0)⁻¹ (by rw [hcs]; exact hs1) hSqrtAux2 hScaleBound31 hVarpiEstimate
  rw [hcs] at hWitness
  have hfin := pathApprox_mono hWitness hfR hFinAux hfo
  refine ⟨hfin, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hfin X hX
    exact ⟨u, hu.range, hd⟩
  · show familyNorm (StructuralData.smul (10 * r : ℝ≥0)⁻¹ (ZetaTheory.Filter.combineNodes ϖ modulus5 _)) ≤ _
    rw [UnselectedFactorScaling.unselected_factor_smul, hcs]
    refine le_trans ?_ hFLeN
    gcongr
  · have hS' : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact hMLeS2
    have hw : ∀ i : Fin 3, AsympMonotone (StructuralData.smul (ZetaTheory.Filter.nodeWeight (ZetaTheory.Filter.nodeChoices i))
        (ZetaTheory.GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') (ZetaTheory.Filter.nodeChoices i) 0 (descendingWeightedStack r S.st.y)))
        (sc.T ^ (1 / 1000 : ℝ)) (8 * r) 0 := by
      intro i
      refine asympMonotone_mono (asympMonotone_smul3 _ (ZetaTheory.GradedFlag.asympMonotone_pushed (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') (ZetaTheory.Filter.nodeChoices i) 0 _ hS')) ?_ (by simp)
      have hCeilDivLe : ((ZetaTheory.Filter.nodeWeight (ZetaTheory.Filter.nodeChoices i) : ℝ≥0) : ℝ) ≤ 4 := by
        fin_cases i <;> simp [ZetaTheory.Filter.nodeChoices, ZetaTheory.Filter.nodeWeight] <;> norm_num
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hScaledByR := mul_le_mul_of_nonneg_right hCeilDivLe (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [NNReal.coe_zero, add_zero]
      linarith
    have hCert : admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
    have hVarpiPos : 0 < ϖ := by rw [← NNReal.coe_pos, hϖ]; linarith
    have hm := asympMonotone_smul3 (10 * r : ℝ≥0)⁻¹
      (asympMonotone_smul3 3 (asympMonotone_saturated ZetaTheory.Filter.three_injective hCert (by norm_num) hVarpiPos modulus5 hw))
    refine asympMonotone_mono hm ?_ ?_
    · rw [hcs]; push_cast; linarith [hMem20]
    · rw [hcs, hϖ]; push_cast; linarith [hmError]

end ZetaTheory.DefectVanishesOn

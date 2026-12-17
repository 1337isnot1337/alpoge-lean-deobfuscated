/- Reading edition
Combines two elementary inequalities with weights at most four with imported scale,
descending stack, and graded flag inputs. It shows a pushed node family of a descending
weighted stack, scaled by the node weight, has a uniform bounded approximation. The scale
is the modulus divided by 2h/5 and the error is C0r²o + T^(-9/10), for all large enough
thresholds under profile scale and band scale hypotheses. The name graded_piece_map_le
asserts a graded piece map that its statement does not contain. The statement is a real
inequality. The name hNonzero asserts a nonzero element that its statement does not
contain. It states the index type is nonempty.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.P.PushedFamilyProperties
import P.Zeta.D.DescendingStackBounds
import P.Zeta.C.ChartParameterBoundAssembly
import P.Zeta.U.UnselectedFactorWittBound
import P.Zeta.S.ShearCarryApproximationEstimates
import P.Zeta.P.PathApproximationStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BandUpperComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.ProjectiveLineShells

open Classical

namespace WeightedStackBounds

theorem scale_upper_bound {nodeWeight mainTerm slackTerm ϖ scaleBound t : ℝ} (hFactorLeFour : nodeWeight ≤ 4) (hMainTermNonneg : 0 ≤ mainTerm) (hSlackTermNonneg : 0 ≤ slackTerm) (hϖ : 1 ≤ ϖ) (ht : t ≤ 1)
    (hc : ϖ * (4 * mainTerm + 4 * slackTerm + 2) + 4 ≤ scaleBound) : nodeWeight * mainTerm + t ≤ scaleBound / ϖ := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : nodeWeight * mainTerm ≤ 4 * mainTerm := mul_le_mul_of_nonneg_right hFactorLeFour hMainTermNonneg
  have h2 : nodeWeight * mainTerm + t ≤ 4 * mainTerm + 4 * slackTerm + 2 := by linarith
  have h3 : (nodeWeight * mainTerm + t) * ϖ ≤ (4 * mainTerm + 4 * slackTerm + 2) * ϖ := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem graded_piece_map_le {nodeWeight o r T : ℝ} (hFactorLeFour : nodeWeight ≤ 4) (ho : 0 ≤ o) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hScaledRSqLe : 17 * (r + 1) ^ 2 ≤ T ^ (1 / 10 : ℝ)) :
    nodeWeight * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) + T⁻¹ ≤ 1000 * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
  have hTPos : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 hTPos
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos]
    norm_num
  have hX : 0 ≤ (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := by positivity
  have h1 : nodeWeight * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) ≤
      4 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) := mul_le_mul_of_nonneg_right hFactorLeFour hX
  have h2 : 4 * (r + 1) ^ 2 * o ≤ 1000 * r ^ 2 * o :=
    mul_le_mul_of_nonneg_right (by nlinarith) ho
  have h3 : (4 * (r + 1) ^ 2 + 4 * (2 * r + r + 3) + 1) * T⁻¹ ≤ 17 * (r + 1) ^ 2 * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha.le
  have h4 : 17 * (r + 1) ^ 2 * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_right hScaledRSqLe ha.le
  rw [e]
  nlinarith [h1, h2, h3, h4]

end WeightedStackBounds

theorem exists_uniform_graded_flag_bound : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (scaleBound : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ scaleBound →
    (scaleBound : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o →
    o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ, ∀ v : IntegralProjectivePoint,
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y)))
        (scaleBound / (2 / 5 * h)) (C₀ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨1000, by norm_num, fun C hC ce => ⟨10000 * (⌈1000 * (C / 1000)⌉₊ + 1), fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ scaleBound D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hq hlq hRadiusEstimate hRadiusUpper
    hD0 hD1 hR1 hNonzero hONonneg hOBound hδ hU S v
  have hOneLeC : 1 ≤ C / 1000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hCMulEq : 1000 * (C / 1000) = C := by ring
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hEnergy.ge]
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hThetaPowLe : Θ ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.T :=
    (pow_le_pow_right₀ hOneLeTheta hc).trans hEnergy.pow_le
  have hTPowLeH : sc.T ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ h :=
    (pow_le_pow_right₀ hOneLeT hc).trans hProdCompat.hPowLeH
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hProdCompat.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hΛ : (h * sc.T) ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.ω.Λ :=
    (pow_le_pow_right₀ hOneLeHT hc).trans hProdCompat.lambdaLe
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
  have N := ChartParameterBounds.scale_parameter_estimates (C / 1000) sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o scaleBound
    (familyNorm S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hOneLeC sc.hundred_le_T hEnergy.ge hThetaPowLe hTPowLeH hΛ hEnergy.hT
    (by exact_mod_cast hr1) hrM hEnergy.names hOneLeLogQ hlq (by rw [hCMulEq]; exact hRadiusEstimate) (by rw [hCMulEq]; exact hRadiusUpper)
    hD0 hD1 hR1 hONonneg hOBound hYNonneg hRat (by positivity) hch
  dsimp only at N
  obtain ⟨⟨hhNonneg, hHundredLeS, hT9, hTS, hTNegEight, hδ1, hδ2, hwit⟩, ⟨hW, hwMem⟩, ⟨hSigmaPos, hσ1, hCardSigma, hSigmaAux, heR, hERest⟩,
      ⟨hOneLeVarpi, hRadiusPowNonneg, hOffsetNonneg, hCaseZero, hc1, -, -⟩, -, -, ⟨-, hCardLogQLeTPow, -, -⟩⟩ := N
  have hParams : ApproxRegime ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨hHundredLeS, hT9, hTS, hTNegEight, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := DescendingStackBounds.descendingStack_wittInputs hParams hr1 (y := S.st.y) (by linarith) hD0 hONonneg hW hwMem S.st.rat
  have hLogProdLe : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact hSigmaAux
  have hZeroBound := ZetaTheory.GradedFlag.wittInputs_pushed (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q')
    hParams v 0 (by rw [NNReal.coe_zero, add_zero]; exact hSigmaPos) hσ1 hCardSigma hLogProdLe
    (by rw [NNReal.coe_zero, add_zero]; exact heR) hERest hrows
  simp only [NNReal.coe_zero, add_zero] at hZeroBound
  have hFactorLeFour : ((ZetaTheory.Filter.nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> simp [ZetaTheory.Filter.nodeWeight] <;> norm_num
  have hFilter := smul_compatibility hParams (ZetaTheory.Filter.nodeWeight v) (by linarith) heR hERest hZeroBound
  have hSeventeenPow : (17 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
    have hThousandLeC : 1000 ≤ c := by
      have : 10000 ≤ 10000 * (⌈1000 * (C / 1000)⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    calc (17 : ℝ) ^ (1000 : ℕ) ≤ 100 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ Θ ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) hEnergy.ge _
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta hThousandLeC
      _ ≤ sc.T := hEnergy.pow_le
  have hSeventeenLe : (17 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc (17 : ℝ) = ((17 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hSeventeenPow (by norm_num)
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr' : (r : ℝ) + 1 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hrM.trans ((le_mul_of_one_le_right hCardNonneg hOneLeLogQ).trans hCardLogQLeTPow)
  have hp : sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hTPos : 0 < sc.T := lt_of_lt_of_le one_pos hOneLeT
    rw [← Real.rpow_add hTPos, ← Real.rpow_add hTPos]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hScaledRSqLe : 17 * ((r : ℝ) + 1) ^ 2 ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    calc 17 * ((r : ℝ) + 1) ^ 2 = 17 * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) := by gcongr
      _ ≤ _ := hp
  refine filtered_shifted_of_witt_inputs (pathApprox_mono hFilter ?_ le_rfl ?_)
  · exact WeightedStackBounds.scale_upper_bound hFactorLeFour hRadiusPowNonneg hOffsetNonneg hOneLeVarpi hδ2 hc1
  · exact WeightedStackBounds.graded_piece_map_le hFactorLeFour hONonneg (by exact_mod_cast hr1) hOneLeT hScaledRSqLe

end ZetaTheory.DefectVanishesOn.BandUpperComparison

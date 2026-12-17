/- Reading edition
Assuming the band approximant hypothesis, turns a local product expansion over a stage
setup into an approximant on the index set times a layer range, with valuation domination
and bounded error.
-/

module

public import P.Zeta.S.StageSetupAndItsConsequences
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.S.StageWeightSystemAvailability
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.L.LayerIndexOrderReindexing
public import P.Zeta.R.RepeatedExpansionValuationDomination
public import P.Zeta.R.RepeatedExpansionDistanceBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.AuxiliaryEstimates7

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

theorem transfer_product_expansion (hH : BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → WeightSystem) (U : ℝ),
    StageAssembly.StageSetup ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : HasLocalProductExpansion w sc h η P (fun _ => 2 ^ e) D R o ε,
      PrimePowerApproximation.UniformStackApproximation sc (fun α => (P α).toBoundedStep h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ y : StructuralData w (∀ k : τ × Fin N, ZMod (2 ^ e)),
      HasUniformPathApproximation y (Θ ^ 5 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.VanishingWeights sc (2 ^ e) ((P α).toBoundedStep h η)) (X : SampleDomain → ∀ k : τ × Fin N, ZMod (2 ^ e)), Uniform2 X →
        dist (y.Y X) (w.stackedOutput N J fun k ω => X ω k) ≤
          (ε + PrimePowerApproximation.lowDigitSum sc 6) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      PrimePowerApproximation.UniformStackApproximation sc (fun k : τ × Fin N => (P k.1).toBoundedStep h η) y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + PrimePowerApproximation.lowDigitSum sc 6) := by
  obtain ⟨ceFirst, H₁⟩ := RepeatedDomination.exists_repeated_dominating_expansion hH
  obtain ⟨ceSecond, H₂⟩ := StageAssembly.stage_weight_systems_exist hH 0
  obtain ⟨ceThird, H₃⟩ := StageAssembly.stage_setup_consequences 0
  refine ⟨max ceFirst (max ceSecond ceThird), fun ce hce => ?_⟩
  obtain ⟨c₁, H₁'⟩ := H₁ ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, H₂'⟩ := H₂ ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hcThreeSpec⟩ := H₃ ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max c₁ (max c₂ c₃), fun c hc => ?_⟩
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 hND hRBound hRUpper hONonneg hOBound hε0 hEpsLeOne hDeltaNonneg hU s hS
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hHPos : 0 < h := lt_of_lt_of_le (pow_pos hTPos _) hN.scale9.hPowLeH
  obtain ⟨hFirstEstimate, -⟩ := hcThreeSpec c (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ
    M N e P (fun _ => e) U hHPos hN.step.hEtaPos7 (by linarith [hN.step.scaleEta_pos_le_one]) hN
  obtain ⟨-, -, -, hQAux, hSecondEstimate, hThirdEstimate, -⟩ :=
    H₂' c (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ M N e P (fun _ => e) U hN
  obtain ⟨s', hsPrimeBound, hsPrimeSpec⟩ := H₁' c (le_trans (le_max_left _ _) hc) Θ B x w sc h η n m τ M N e P U hN hD0 hND hRBound
    hRUpper hONonneg hOBound hε0 hEpsLeOne hDeltaNonneg hU s hS
  have hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.VanishingWeights sc Q ((P α).toBoundedStep h η)) := fun α =>
    ⟨2 ^ (e + 2 * sc.n), inferInstance, (hSecondEstimate α).1, (hSecondEstimate α).2.2.2,
      hQAux α (2 ^ (e + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hTwoDivTLeLowDigitSum : 2 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    unfold PrimePowerApproximation.lowDigitSum
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have h2 : 2 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hTPos.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hTPos]
      have hs : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hTPos.le
      have hTenLeSqrtT : 10 ≤ Real.sqrt sc.T := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sc.hundred_le_T])
      have hSqrtTPos : 0 < Real.sqrt sc.T := by linarith
      have hInvSqrtMulT : (Real.sqrt sc.T)⁻¹ * sc.T = Real.sqrt sc.T := by
        rw [inv_mul_eq_div, div_eq_iff hSqrtTPos.ne']
        exact hs.symm
      rw [hInvSqrtMulT]
      linarith
    linarith
  have hErrorLeLowDigitSum : o₁ sc ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  refine ⟨ProductReindex.reindexedStack N s.y, ?_, fun J X hX => ?_, ?_⟩
  · have := pathApprox_comap (TransferCertificate.uniform_fibers_equiv (ProductReindex.swapBoxEquiv N τ (2 ^ e))) s'.rat
    rw [hsPrimeBound] at this
    exact this
  · refine (RepeatedExpansion2.repeated_expansion_dist_le hFirstEstimate N s hε0 (hThirdEstimate (Classical.arbitrary τ)) hQ J X hX).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have := ProductReindex.dominates_valuation_comap_swap (p := fun α => (P α).toBoundedStep h η) hsPrimeSpec
    rw [hsPrimeBound] at this
    exact dominance_mono_upper_error le_rfl (by linarith) this

end ZetaTheory.DefectVanishesOn.GridAssembly.AuxiliaryEstimates7

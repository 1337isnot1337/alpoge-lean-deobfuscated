/- Reading edition
Combines band, Gram approximation, and filter hypotheses to approximate a graded family by
stacked block approximants with error proportional to the square root of their count.
-/

module

public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.F.FilterMainStatement
public import P.Zeta.S.ScalingLogarithmComparison
public import P.Zeta.B.BlockApproximationParameterSelection
public import P.Zeta.B.BlockStackApproximationFromStageBounds
public import P.Zeta.B.BlockDataMonotonicityAndSizeBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem exists_asymptotic_block_stack_approx (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) (hF : ZetaTheory.Filter.FilterStatement) :
    ∃ (threshold3 : ℕ) (C₁ : ℝ), ∀ ce : ℕ, threshold3 ≤ ce → ∀ β cp : ℝ, 0 < β → β ≤ 1 / 500 → 0 < cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∃ A' h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ),
      (Fintype.card Λ : ℝ) ≤ x ^ a → UnitIntervalModel η f → isConcentratedProfile cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      (n : ℝ) * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 → e₀ ≤ side →
    ∃ N₁ eq eq₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧ eq ≤ side ∧
      (side : ℝ) - eq ≤ C * n ∧ (eq : ℝ) - eq₁ ≤ C * n ∧
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h E ρ o ε U δ : ℝ), ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → sc.n = n →
      0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
      0 ≤ o → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-C₁) → 0 ≤ δ → δ ≤ x ^ (-A') →
      stageDominates w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : BlockApproximationData w sc h η β ⌊cp * m / 2⌋₊ (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) (2 ^ eq) (2 ^ eq₁)
        (replicatedBlockWeight f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * totalReplicatedBlockWeight η m ⌊cp * m / 2⌋₊ N₁ f * (eq * Real.log 2) +
          C * h * Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ N₁) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ N₁)))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (C * ⌊cp * m / 2⌋₊ * Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ N₁)))
        (3 * sc.n * Real.log sc.Y) (U / 2) (C * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ N₁, CellStableFamily w sc (2 ^ eq) ((replicatedBlockWeight f α).toBoundedStep h η),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
        ControlledApprox S.y (StructuralData.stack fun α => (ζ α).toStructuralData)
          ((C * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ N₁))) := by
  obtain ⟨witness, hW⟩ := BlockApproximation.block_stack_approx_of_stage_bounds hH hT
  refine ⟨witness, 2, fun ce hce β cp hβ hBetaAux hcp => ?_⟩
  obtain ⟨constantValue, hConstantAux, hW⟩ := hW ce hce cp hcp
  obtain ⟨finalConstant, hCf, hN⟩ := BlockApproximation.exists_stage_parameters constantValue hConstantAux cp hcp
  refine ⟨finalConstant, hCf, fun ϑ A₁ hTheta hA₁ => ?_⟩
  obtain ⟨threshold, hW⟩ := hW (A₁ + 4) (by linarith)
  refine ⟨0, 4, by norm_num, fun a => ?_⟩
  obtain ⟨a', c, hcc, hN⟩ := hN ϑ A₁ hTheta hA₁ threshold a
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hx₀, hN⟩ := hN B
  refine ⟨x₀, fun x hx η hEtaLe hEtaSmall n hn1 hn2 m hm1 hmUpper Λ _ _ _ f e₀ side hΛ hAdmissible hFm hfm hs1 hSqrtLe he₀ => ?_⟩
  obtain ⟨N₀, κ, N', N'', eq', e₁, e₁', eq₂, e₃, indexSet, xSecond, xThird, xFinal, hN1, hMulX, hMulY, heLe, hExponentBound2, hSizeBound12, hN⟩ :=
    hN x hx η hEtaLe hEtaSmall n hn1 hn2 m hm1 hmUpper (Fintype.card Λ) Fintype.card_pos hΛ side hs1 hSqrtLe
  refine ⟨N₀ * κ * N' * N'', eq₂, e₃, hN1, hMulX, hMulY, heLe, hExponentBound2, hSizeBound12, ?_⟩
  intro w sc h E ρ o ε U δ hS hn hENonneg hE hρ hStepLe hStepAux hONonneg ho hε0 hε hDeltaNonneg _ hUAux
  have hx1 : (1 : ℝ) ≤ x := hx₀.trans hx
  have hnum := hN sc.T h sc.Y E ρ o ε U δ hS.hundred_le_T hS.hPowLeH (mul_log_hT_le_mul_log_x hS (by linarith)) hS.hLogBound18 (BlockApproximation.one_le_y3 hS) hENonneg hE hρ
    hONonneg ho hε0 hε hDeltaNonneg hStepLe hStepAux
  exact hW c finalConstant A₁ β B x η n m Λ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' indexSet xSecond xThird xFinal w sc h E ρ o ε U δ hcc hS
    hn hβ hBetaAux hAdmissible hFm hfm he₀ hENonneg hε0 hDeltaNonneg hONonneg hnum hUAux

end ZetaTheory.DefectVanishesOn

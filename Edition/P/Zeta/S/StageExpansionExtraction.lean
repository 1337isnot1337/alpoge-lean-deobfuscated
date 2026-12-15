/- Reading edition
Extracts from a stage structure a local product expansion whose output is the swapped
stage output, and refines it to an asymptotically monotone expansion satisfying transport
bounds across all moduli families.
-/

module

public import P.Zeta.R.RepeatedExpansionFamily
public import P.Zeta.S.SplitIndexTranslationTransfer
public import P.Zeta.S.SumComponentSwap
public import P.Zeta.C.ComparisonTransportLemmas
public import P.Zeta.G.GradedStackReindexing

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ScaledHeight

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.Sieve.RepeatedExpansion

variable {w : ZeroEstimates.Setup2}

theorem exists_expansion_of_stage {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → WeightSystem}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (hExpansionConditions : CappedProfileApproximationData w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) :
    ∃ s : HasLocalProductExpansion w sc h η (Sum.elim P (cappedWeights θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      s.y = SumSwap.swapSumFamily (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) hExpansionConditions.st.y := by
  refine ⟨{ ζ := fun
              | .inl i => hExpansionConditions.st.ζ (.inr i)
              | .inr i => hExpansionConditions.st.ζ (.inl i)
            good := fun
              | .inl i => hExpansionConditions.st.good (.inr i)
              | .inr i => hExpansionConditions.st.good (.inl i)
            y := SumSwap.swapSumFamily (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) hExpansionConditions.st.y
            rat := pathApprox_comap (TransferCertificate.uniform_fibers_equiv _) hExpansionConditions.st.rat
            controlled_approx_of_same_point := ?_ }, rfl⟩
  intro X hX
  have hX' := nondegenerate_comp_balanced
    (TransferCertificate.uniform_fibers_equiv (SumSwap.boxSumSwapEquiv (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e))) X hX
  have hn := hExpansionConditions.st.controlled_approx_of_same_point _ hX'
  have key := ZetaTheory.DefectVanishesOn.StackReindexing.stack_eval_reindex (Equiv.sumComm σ σ) (fun α => (hExpansionConditions.st.ζ α).toStructuralData) _ hX'
  rw [← key] at hn
  refine le_of_eq_of_le ?_ hn
  congr 1
  show StructuralData.lowerProfile _ X = StructuralData.lowerProfile _ _
  unfold StructuralData.lowerProfile
  congr 1
  funext k
  rcases k with i | i <;> rfl

theorem exists_monotone_expansion_of_stage {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → WeightSystem}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (hExpansionConditions : CappedProfileApproximationData w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    ∃ s : HasLocalProductExpansion w sc h η (Sum.elim P (cappedWeights θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      AsympMonotone s.y S Λ em ∧
      (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.VanishingWeights sc (Q k) (boundedStepFamily h η P k.1),
          Le DigitMap.addLeftCoordinates (StructuralData.stack fun k => (J k).toRationalApproximantFamily.toStructuralData) (repeatFamily N s.y)
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, CellStableFamily w sc (2 ^ e₃) (boundedStepFamily h η P k.1), (∀ k, PrimePowerApproximation.CellApproximationBounds (ζ k)) →
        Le (shiftResidues (DigitMap.extendByZero10 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (repeatFamily N s.y) (StructuralData.stack fun k => (ζ k).toStructuralData) (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  obtain ⟨hk, hu⟩ := SumSwap.swapped_stage_bounds hExpansionConditions N
  obtain ⟨s, hs⟩ := exists_expansion_of_stage hExpansionConditions
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact asympMonotone_comap (TransferCertificate.uniform_fibers_equiv _) hExpansionConditions.mod
  · rw [hs]
    exact hk
  · rw [hs]
    exact hu

end ZetaTheory.SieveParams.Sieve.ScaledHeight

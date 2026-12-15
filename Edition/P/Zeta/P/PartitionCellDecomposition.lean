/- Reading edition
Constructs a graded cell decomposition whose primary element is the normalized truncation
of a scaled partition element and whose step-cancellation property holds for all
stabilizer-fixed elements.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Auxiliary.C.CellDecompositionClosure
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.F.FiltrationStepReuseAndOpposites

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.PartitionCellDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem exists_cellDecomposition_cancels {Γ : Type} [Fintype Γ] (X : SampleDomain → Γ) (hX : Uniform2 X) {t : ℝ≥0} (ht : 0 < t)
    (R₀ : ℕ) :
    ∃ c : LocalModels.CellDecomposition w.A.M, c.z = LocalModels.normalizeTrunc R₀ (t • partitionValue w.A.toEquivariantModel X) ∧
      ∀ y : w.A.M.F, Invariant2 X y → ∀ R : ℕ, Filtration2.CancelsOnSteps c.z c.z' (LocalModels.normalizeTrunc R (t • y)) := by
  obtain ⟨B, hB⟩ := Uniform2.exists_signed_digit_expansion2 hX
  have hOpposite : Filtration2.IsOpposite (partitionValue w.A.toEquivariantModel X) (B.neg2 w.A.toEquivariantModel) := by
    have := SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) B
    rwa [hB.top] at this
  have hInvTNeZero : (t⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero ht.ne'
  obtain ⟨c, -, hcz, hCellSpec⟩ := LocalModels.exists_cellDecomposition hOpposite hInvTNeZero 0 R₀
  refine ⟨c, ?_, ?_⟩
  · rw [hcz, inv_inv, Filtration2.translate_zero]
  · intro y hy R
    have hCancelsOnSteps : Filtration2.CancelsOnSteps (partitionValue w.A.toEquivariantModel X) (B.neg2 w.A.toEquivariantModel) y := by
      have := SignedDigitExpansion.cancelsOnSteps_of_on (W := w.A.toEquivariantModel) (Invariant2.on hy (B := B) hB.ge)
      rwa [hB.top] at this
    have hyc : Filtration2.CancelsOnSteps c.z c.z' y := fun a => hCellSpec _ (hCancelsOnSteps a)
    have hSmulCancelsOnSteps : Filtration2.CancelsOnSteps c.z c.z' (t • y) := c.of_equiv2.compatible_smul hyc t
    have hst : Truncation2.UsesStepsOf2 (LocalModels.normalizeTrunc R (t • y)) (t • y) := by
      intro a
      simp only [LocalModels.normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    exact hst.eval_pairing_cancels c.of_equiv2 hSmulCancelsOnSteps

end ZetaTheory.PartitionCellDecomposition

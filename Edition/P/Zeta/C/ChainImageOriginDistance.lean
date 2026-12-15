/- Reading edition
Shows that for sufficiently large parameters, every selected support element, and every
admissible input pair, the chain-mapped combined element has zero volume and distance at
most a0√I x⁴ from the origin.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.S.ShiftedPairAndPartNormBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SectorPieceBounds.ChainImage

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem chain_image_volume_zero_and_dist_le :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedSuppAtQ, ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      (R.chain2 p.1).volume3 ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) = 0 ∧
        dist ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) ImportedChain.o ≤ Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.OutputNormBounds.hPart_norm_le (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 scale windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ bound5 scale windowProfileFamily2 upperExponent c B
  refine ⟨x₀, fun Support2 R hx p _ X blockPoints hBound => ⟨?_, ?_⟩⟩
  · exact ((R.chain2 p.1).stageFactor.center_properties (R.hPart2 X blockPoints) (R.hPart2 X blockPoints)).2.1
  · calc dist ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) ImportedChain.o
          = dist ((R.chain2 p.1).stageFactor.nu2 (R.hPart2 X blockPoints)) ((R.chain2 p.1).stageFactor.nu2 0) :=
            congrArg (dist ((R.chain2 p.1).stageFactor.nu2 (R.hPart2 X blockPoints))) (R.chain2 p.1).stageFactor.center_zero.symm
      _ ≤ dist (R.hPart2 X blockPoints) 0 :=
          ((R.chain2 p.1).stageFactor.center_properties _ _).1.trans
            (Filtration2.dist_truncation_le (R.chain2 p.1).stageFactor.mass_eq_one _ _)
      _ = norm2 (R.hPart2 X blockPoints) := rfl
      _ ≤ Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4 := hx₀ Support2 R hx X blockPoints hBound

end ZetaTheory.SectorPieceBounds.ChainImage

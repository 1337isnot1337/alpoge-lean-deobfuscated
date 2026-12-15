/- Reading edition
Proves that the pairing of a gathered profile element with the scaled companion of a
second gathered element is invariant across nondegenerate residue maps of the same
modulus.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.H.HeightTransferSiteEquivariance

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem extendedGroupLaw (E : ZeroDensityData2 L) {m q : ℕ} [NeZero q] {a Θ : GaloisWeightFamily L} (ha : E.SizeParams m a q) (hΘ : E.SizeParams m Θ q)
    (ξ : ℝ≥0) {X X' : SampleDomain → ResidueVector E.w.D q} (hX : Uniform2 X) (hX' : Uniform2 X') :
    E.S.b (E.ℛ.evalOrZero a q X') (E.S.nu2 (ξ • E.ℛ.evalOrZero Θ q X')) =
      E.S.b (E.ℛ.evalOrZero a q X) (E.S.nu2 (ξ • E.ℛ.evalOrZero Θ q X)) := by
  obtain ⟨g, hg⟩ := AuxiliaryTheory.PrimeCoordinates.Uniform2.conj hX hX'
  subst hg
  have hRuleImp : ∀ {b : GaloisWeightFamily L}, E.SizeParams m b q → ShiftChainCondition E.w E.sc E.depth6 E.B m b := fun h =>
    ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have h1 : E.ℛ.evalOrZero a q (AuxiliaryTheory.PrimeCoordinates.rename2 g X) = g • E.ℛ.evalOrZero a q X :=
    ((E.ℛ.eqv (hRuleImp ha) ha.2.2.2.2) g X hX).symm
  have h2 : E.ℛ.evalOrZero Θ q (AuxiliaryTheory.PrimeCoordinates.rename2 g X) = g • E.ℛ.evalOrZero Θ q X :=
    ((E.ℛ.eqv (hRuleImp hΘ) hΘ.2.2.2.2) g X hX).symm
  rw [h1, h2, ← AuxiliaryTheory.PrimeCoordinates.smul_nnreal_comm, ZetaTheory.ImportedHeightTransferSite.nu_action E.S, ZetaTheory.ImportedHeightTransferSite.pairing_action_invariant E.S]

end ZetaTheory.LocalCoverBounds

end

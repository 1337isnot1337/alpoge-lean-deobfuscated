/- Reading edition
Combines frame selection, tangent translation, extraction and transfer of vanishing
relations, and parameter estimates to establish the per-degree transfer statement.
-/

module
public import P.Vojta.T.TangentFrameRelationTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Fintype (card)

theorem assemble_transfer_per_degree (frame : GermDerivationEvaluation) (types : FiniteTypeTangentTranslationBound) (torusElement : ImplicitSystemReduction)
    (hEtale3 : ResidueRelationStatement) (push : SpecializedRelationTransfer2) (DegreeEstimates3 : RelationTransferParameterBounds) : TransferPerDegreeGate := by
  intro projective_input hInput11 hBase16 base_supplement_chain_rule dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha hEvent
    hLevelAux hbasis hVanish2 hind hTrace4
  obtain ⟨hs, hLimitEq, hLBound, hX, m, hPhiAux2, hNotSmall⟩ := hEvent
  obtain ⟨h1, h2, h3, h4, h5⟩ := DegreeEstimates3 a L m X J ha hLimitEq hX hPhiAux2
  have hIndexJ : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) hPhiAux2
  have ready : 𝒢.Admissible4 a X L 2 :=
    ((((hBase16 ℚ 𝒢 a X L).2.2.2.2.2.2 (endpointCutWeight a 9 * L) J ⟨hs, hLimitEq, hLBound, hX, m, hPhiAux2, hNotSmall⟩).2
      a L (endpointCutWeight a 9 * L) hs hLimitEq hLBound).2.1 2) (by omega)
  obtain ⟨I, P, hI, hDetAux4, hVanish, hP⟩ :=
    frame hBase16 base_supplement_chain_rule dependent 𝒢 a X L ι κ β f v u ready hLevelAux.1 hbasis hVanish2 hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) hLevelAux.1.1
  obtain ⟨H, hHNonneg, hHBound2, hHSpec13⟩ := torusElement projective_input hInput11 types a X (L + endpointCutWeight a 2)
    (2 * (m + 1) * size (One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2) + endpointCutWeight a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound u f) I P ha h3 hLevelAux.1.1 hX hIndexJ (fun l => (hLevelAux.1.2 l).2)
    hLevelAux.2 hI hDetAux4 hP h4 hTrace4
  obtain ⟨p, hp0, hpDeg, hEvalEq31⟩ := push hBase16 hEtale3 𝒢 a X L
    (One.towerExponent (2 * a + 1) a (L + endpointCutWeight a 2)) (endpointCutWeight a 9 * L) m J β (f ∘ I) H hs hβ hLimitEq
    (by omega) h1 hX (fun b => (hLevelAux.1.2 (I b)).1) hVanish hHNonneg hHBound2 hHSpec13 h5
  exact hNotSmall p hp0 hpDeg hEvalEq31

end ArithmeticCore.V.AtlasAssembly

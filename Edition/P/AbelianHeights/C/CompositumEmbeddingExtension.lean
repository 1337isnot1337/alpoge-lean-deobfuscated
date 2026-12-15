/- Reading edition
Proves that compatible embeddings of a field and of a finite extension extend to a common
embedding of a compositum, satisfying the compositum conditions.
-/

module
public import P.AbelianHeights.R.RelativeAlgebraicClosureCompositum
public import P.AbelianHeights.C.CompositumTransitivity

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAtEachPlace
open Module

theorem compositum_embedding_extension_holds : CompositumEmbeddingExtension := by
  intro L K L₃ K₃ L' K' _ _ _ _ _ _ _ _ _ _ p q j c φ β hK hpq hJ hφ hβ hfin
  subst hβ
  obtain ⟨f, hfq, hf⟩ := formHeightBaseChangeInvariant.compositum_of_tower β c φ
    (isCompositum_of_closure_eq_top p q hK hpq hJ) hφ hfin
  exact ⟨f, hfq, hf.1, hf⟩

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAtEachPlace

/- Reading edition
States that a computable enumeration of abelian varieties with good reduction away from δ
exists whose listed encodings are pairwise non isomorphic, conditional on height bound
hypotheses.
-/

import P.AdditionalResults.E.EnumerationAwayFromDelta

namespace PeriodLatticeMain

open CategoryTheory NumberField IntermediateField Module

def IsIrredundantEnumeration (L : (Algebraic2 × Algebraic2) × ℕ → List (List Algebraic2 × List (List (Algebraic2 × List ℕ))))
    (b : ℕ) : Prop := isEnumerationAwayFrom L b ∧ ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
  (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A B : AbelianVariety2 ℚ⟮α⟯, QuotientRepresentation x A → QuotientRepresentation y B →
    IsEmpty (A.toGrp ≅ B.toGrp)

def irredundantEnumerationStatement : Prop := ∀ [Primcodable Algebraic2], fieldOpsComputable →
  (HeightFunctions.CenteredGaussianCombinations → ∀ b, ∃ L, Computable L ∧ IsIrredundantEnumeration L b) ∧
    (HeightFunctions.IsEffective → ∃ L, Computable L ∧ ∀ b, IsIrredundantEnumeration L b)

end PeriodLatticeMain

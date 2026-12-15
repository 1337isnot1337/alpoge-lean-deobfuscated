/- Reading edition
Descends the compatible lift condition to a smaller intermediate field when two valuation
rings agree on the coefficient algebra of the given polynomial relations.
-/

import P.AdditionalResults.R.ResidualPolynomialRelationTransfer
import P.AdditionalResults.P.PolynomialCriterionForCompatibleLifts

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.TranscDegree
open MvPolynomial IntermediateField pairs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem compatible_lift_descent {O' : ValuationSubring Ω} {E' : IntermediateField k Ω} (hle : E ≤ E') (hO : Over k O)
    (G : Finset (MvPolynomial ι Ω)) (hG : coefficientSet2 G ⊆ E) {x : ι → Ω} (h0 : ∀ g ∈ G, eval x g = 0)
    (hd : GeneratesOverCoefficientSubrings G {P | HasCoeffsIn P E ∧ eval x P = 0})
    (hc : ∀ a ∈ Algebra.adjoin k (coefficientSet2 G), a ∈ O ∧ a ∈ O' ∧ (O.valuation a < 1 ↔ O'.valuation a < 1))
    {h : MvPolynomial ι k} (H : LocalRealization E' O' x m h) : LocalRealization E O x m h := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := H
  have hR : ∀ r ∈ Algebra.adjoin k (coefficientSet2 G), r ∈ E' := fun r hr => hle ((Algebra.adjoin_le hG : _ ≤ E.toSubalgebra) hr)
  refine compatible_lift_of_coeff_bound hO x w h fun j Q P a1 a2 a3 hPQ hRest => ?_
  let A : Subring Ω := E.toSubring ⊓ O.toSubring
  let c : k →+* A := (algebraMap k Ω).codRestrict A fun a => ⟨E.algebraMap_mem a, hO a⟩
  have hA : HasCoeffsIn (MvPolynomial.map (algebraMap k Ω) h ^ j * bind₁ (fun i => MvPolynomial.map (algebraMap k Ω) (w i)) Q - P)
      A := fun α => by
    obtain ⟨Q, rfl⟩ := exists_map_eq_of_coeff_mem_range7 A.subtype Q fun α => ⟨⟨_, a1 α, a2 α⟩, rfl⟩
    have e : ∀ T : MvPolynomial ι k, MvPolynomial.map (algebraMap k Ω) T =
      MvPolynomial.map A.subtype (MvPolynomial.map c T) := fun T => (MvPolynomial.map_map c A.subtype T).symm
    simp only [e]
    rw [← map_bind₁, ← map_pow, ← map_mul, coeff_sub, coeff_map]
    exact sub_mem (Subtype.property _) ⟨a3 α, (O.valuation_le_one_iff _).1 (hPQ α).le⟩
  obtain ⟨a, hAMem, hASpec⟩ := hd A (fun r hr => ⟨hG hr, (hc r (Algebra.subset_adjoin hr)).1⟩) _ ⟨fun α => (hA α).1, by
    rw [map_sub, map_mul, map_pow, eval_map_algebra_map_eq_aeval3, ← hRest, sub_eq_zero, ← funext fun a => eval_map_algebra_map_eq_aeval3 x (w a)]
    exact congrArg _ (eval₂Hom_bind₁ _ _ _ _)⟩ hA
  exact coeff_lt_one_of_relation_transfer G (fun r hr => hle (hG hr)) (fun r hr => ⟨(hc r hr).1, (h1 r (hR r hr)).2 (hc r hr).2.1,
    (hc r hr).2.2.trans (valuation_lt_one_iff_of_agree_on_field h1 (hR r hr)).symm⟩) h2 h0 h3 h4 j Q P a a2 hPQ (fun g α => (hAMem g α).2) hASpec

end
end BoundContext.TranscDegree

/- Reading edition
Identifies p-adic satisfaction of field formulas with ordinary satisfaction in the
algebraic closure of ℚ_p using the images of ℚ_p and ℤ_p as distinguished subsets, and
assembles a decision procedure for p-adic sentences.
-/

import P.AdditionalResults.M.ModelCompletenessAndEnumerableValidity
import P.AdditionalResults.B.BackAndForthElementaryEquivalence
import P.AdditionalResults.U.UltrapowerTransferAndCountableSaturation

namespace Computable2

theorem padicHolds_iff_holds_with_padic_subsets (p : ℕ) [Fact p.Prime] (φ : ValuedFieldFormula) (v : ℕ → PadicAlgCl p) :
    φ.realizePadic p v ↔ φ.realize3 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p)))
      (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) v := by
  induction φ generalizing v with
  | eq a b => rfl
  | base a => rfl
  | int a => rfl
  | not φ ih => exact not_congr (ih v)
  | and φ ψ ih ih' => exact and_congr (ih v) (ih' v)
  | ex φ ih => exact exists_congr fun x => ih _
  | reindex2 l φ ih => exact ih _

theorem padic_sentences_decidable : PadicSentencesDecidable := by
  classical
  obtain ⟨hBase, h1, h2⟩ := exists_computable_model_axioms
  have key : ∀ (p : ℕ) [Fact p.Prime] (φ : ValuedFieldFormula), (∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (hBase (p, n)).realize3 P O v) → φ.realize3 P O fun _ => 0) ↔ φ.realizePadic p fun _ => 0 := by
    intro p _ φ
    rw [padicHolds_iff_holds_with_padic_subsets]
    refine ⟨fun h => h _ _ _ ((h2 p _ _ _).2 (padicAlgCl_is_model p)), fun h Ω _ P O hm => ?_⟩
    obtain ⟨_, _, _, _, a1, a2⟩ := exists_saturated_model_equiv ((h2 p _ _ _).1 hm)
    obtain ⟨_, _, _, _, hScaledNOneLe, hTagCapacity⟩ := exists_saturated_model_equiv (padicAlgCl_is_model p)
    exact (a2 φ).2 ((saturated_models_elem_equiv hScaledNOneLe a1 φ).1 ((hTagCapacity φ).1 h))
  have hp : ComputablePred fun x : ℕ × ℕ => x.1.Prime := tailComplementSum.pred_nat_prime Computable.fst
  have re : REPred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : ValuedFieldFormula),
      φ.centeredMatrixOfCode = x.2 ∧ φ.realizePadic x.1 fun _ => 0 :=
    (ComputableAlg.rePred_and hp.to_re (re_pred_semantic_consequence h1)).of_eq fun x =>
      ⟨fun ⟨a, φ, b, c⟩ => have : Fact x.1.Prime := ⟨a⟩; ⟨this, φ, b, (key _ φ).1 c⟩,
        fun ⟨a, φ, b, c⟩ => ⟨a.out, φ, b, (key _ φ).2 c⟩⟩
  refine ComputablePred.computable_iff_re_compl_re.2 ⟨re, ?_⟩
  refine (ComputableAlg.rePred_or hp.not.to_re (ComputableAlg.rePred_or (tailComplementSum.pred_comp computablePred_formula_code Computable.snd).not.to_re
    (ComputableAlg.rePred_comp re (g := fun x : ℕ × ℕ => (x.1, Nat.pair 3 x.2)) (by fun_prop)))).of_eq fun x => ?_
  constructor
  · rintro (h | h | ⟨_, ψ, b, c⟩) ⟨a, φ, rfl', d⟩
    · exact h a.out
    · exact h ⟨φ, rfl'⟩
    · obtain rfl : ψ = φ.not := encode_injective2 (by rw [b, ← rfl']; rfl)
      exact c d
  · intro h
    by_cases a : x.1.Prime
    · by_cases b : ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = x.2
      · obtain ⟨φ, b⟩ := b
        exact Or.inr (Or.inr ⟨⟨a⟩, φ.not, by rw [← b]; rfl, fun c => h ⟨⟨a⟩, φ, b, c⟩⟩)
      · exact Or.inr (Or.inl b)
    · exact Or.inl a

end Computable2

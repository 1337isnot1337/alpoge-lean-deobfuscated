/- Reading edition
Defines computable field structure on algebraic numbers and an effective embedding class,
and proves addition, multiplication, inversion, powers and list sums are computable.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.A.AnalyticThetaArithmeticModel
import P.AdditionalResults.P.PadicFieldFormulaSyntax
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace AbelianVarietyArithmetic.tailComplementSum

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem exists_computable_choice {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    pred_exists_mem_list (r := fun (x : α × ℕ) b => r x.1 b) (pred_comp hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableArith [Primcodable AlgNumbers] : Prop where
  add : Computable₂ fun a b : AlgNumbers => a + b
  mul : Computable₂ fun a b : AlgNumbers => a * b

variable [Primcodable AlgNumbers]

structure _root_.AbelianVarietyArithmetic.EffectiveEmbedding (e : PadicEmbeddings) : Prop where
  add : Computable₂ fun a b : AlgNumbers => a + b
  mul : Computable₂ fun a b : AlgNumbers => a * b
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : ValuedFieldFormula),
    φ.centeredMatrixOfCode = x.1.2 ∧ φ.realizePadic x.1.1 fun i => e x.1.1 (x.2.getD i 0)

theorem _root_.AbelianVarietyArithmetic.EffectiveEmbedding.toComputableArith2 {e : PadicEmbeddings} (he : EffectiveEmbedding e) : ComputableArith := ⟨he.add, he.mul⟩

variable [ComputableArith] {f g : α → AlgNumbers}

@[fun_prop] theorem computable_add7 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableArith.add.comp hf hg

@[fun_prop] theorem computable_mul9 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableArith.mul.comp hf hg

@[fun_prop] theorem quotOfSize_inv (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := exists_computable_choice (r := fun a b : AlgNumbers => a * b = 1 ∨ a = 0 ∧ b = 0)
    (pred_or (pred_eq (by fun_prop) (by fun_prop))
      (pred_and (pred_eq (by fun_prop) (by fun_prop)) (pred_eq (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_pow7 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem hQBound9 {l : α → List AlgNumbers} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

end AbelianVarietyArithmetic.tailComplementSum

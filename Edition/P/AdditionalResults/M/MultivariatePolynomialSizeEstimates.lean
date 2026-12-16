/- Reading edition
Bounds finite sums of integer polynomials, counts supported monomials using total degree,
and controls renamed monomials multiplied by a variable.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.E.EffectiveAlgebraicBoundStatements
import P.AdditionalResults.B.BoundedPolynomialExceptionalSets
set_option autoImplicit false
open IntermediateField ArithmeticBackground SupportingFramework SupplementaryContext EffectiveAlgebra.Vojta MvPolynomial
open Fintype (card)
open scoped Classical
noncomputable section
namespace BoundConditions
namespace DegreeBounds11
variable {σ κ ι : Type} {e g : ℕ}
theorem bounded_mono243 {P : MvPolynomial σ ℤ} (l : e ≤ g) (h : Bounded2 e P) : Bounded2 g P := SupplementaryConsequences.B.Z.bounded_mono183 h l
theorem bounded_sum29 {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ a ∈ s, Bounded2 e (f a)) : Bounded2 (e + s.card) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s m ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (SupplementaryConsequences.shiftedVertexProduct σ σ (e + s.card) (e + s.card) _ _).2.2.2.2.2.1 (bounded_mono243 le_self_add (h a (by simp))) (ih fun b k => h b (by simp [k]))
theorem card_support_le_pow_of_total_degree_le4 [Fintype σ] {Q : MvPolynomial σ AlgNumbers} (h : Q.totalDegree ≤ e) : Q.support.card ≤ (e + 1) ^ card σ :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun m : σ →₀ ℕ => (m : σ → ℕ))
    (fun m k => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree Q i).trans h))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem bounded_rename_monomial_mul_X (m : σ →₀ ℕ) (h : (m.sum fun _ e => e) ≤ e) (v : σ → κ) (c : κ) : Bounded2 (e + 1) (rename v (monomial m 1) * X c) :=
  SupplementaryConsequences.B.Z.bounded_mul49 (SupplementaryConsequences.B.Z.bounded_rename23 ⟨(totalDegree_monomial m one_ne_zero).trans_le h, by simp [support_monomial, Nat.one_le_two_pow]⟩ v) (SupplementaryConsequences.B.Z.bounded_X7 c)
end DegreeBounds11
open DegreeBounds11
end BoundConditions

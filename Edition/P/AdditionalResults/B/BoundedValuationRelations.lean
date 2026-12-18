/- Reading edition
Constructs bounded integer polynomial relations with nonzero constant coefficient for
graded families satisfying the valuation hypothesis, using intermediate relations for
finite families of polynomial evaluations.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialExceptionalSets
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SupplementaryConsequences.B
open MvPolynomial EffectiveAlgebra.Vojta EffectiveAlgebra.Nullstellensatz2 Z Set
open Fintype (card)
variable {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g k : ℕ} {y : τ → L} {w : κ → L}
theorem Z.certificateBound_add_le_pow (h : 3 * g + 5 ≤ k) : uniformCertificateBound (3 * g) (k + 2) + k + 1 ≤ k ^ (8 * (3 * g + 2) ^ 3 + 1) := by
  have a : uniformCertificateBound (3 * g) (k + 2) ≤ k ^ (8 * (3 * g + 2) ^ 3) :=
    (Nat.pow_le_pow_left (show _ ≤ k ^ 2 by nlinarith) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have b := Nat.le_self_pow (show 8 * (3 * g + 2) ^ 3 ≠ 0 by positivity) k
  rw [pow_succ]
  nlinarith
theorem StructuralData.exists_dominating_embedding (F : StructuralData g y w) {σ : Type} [Fintype σ] (p : Option σ → MvPolynomial κ ℤ) (c : card (Option σ) ≤ g) (h : 3 * g + 5 ≤ k)
    (b : ∀ i, Bounded2 k (p i) ∧ constantCoeff (p i) = 0) (f : ExistsCoordValuationGeOne fun i => aeval w (p i))
    (i : AlgebraicIndependent ℤ fun i => aeval w (p (some i))) :
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1))) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  obtain ⟨n, l⟩ := f.exists_dominating_embedding i
  obtain ⟨P, o, s, e⟩ := F.exceptional_of_dependent (u := fun i => aeval w (p i)) (fun i => ⟨p i, 1, (b i).1, b1, by simp, by simp⟩) (by omega) c n
  obtain ⟨W, d, z, a⟩ := l P o e
  have t := certificateBound_add_le_pow h
  generalize k ^ (8 * (3 * g + 2) ^ 3 + 1) = K at t ⊢
  replace s : Bounded2 K P := bounded_mono183 s
  have hDegBound : Bounded2 (3 * (K + 1) ^ Nat.card (Option σ) + K) W := ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans (Nat.le_add_left _ _),
    (kroneckerIdentity o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩
  refine ⟨aeval p W, bounded_mono183 ((shiftedVertexProduct _ κ _ k W 0).2.2.2.2.2.2.2.2.2.2.2.1 hDegBound p fun i => (b i).1) ?_, (aeval_mem_of_total_degree_le (aeval w : _ →ₐ[ℤ] L).toRingHom p W).trans z,
    a p fun i => (b i).2⟩
  have := self_le_T 0 K
  have : k ≤ T 0 K := le_tower3 0
  have : Nat.card (Option σ) ≤ T 0 K := le_tower3 0 (by rw [Nat.card_eq_fintype_card]; omega)
  refine boostedConfig 8 0 ?_
  repeat' first | exact Le.pairSub (by with_reducible assumption) | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow
theorem StructuralData.exists_bounded_aeval_zero_constantCoeff_ne_zero (F : StructuralData g y w) (n : ℕ) : ∀ (k : ℕ) (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ ℤ), card σ = n → n ≤ g → 3 * g + 5 ≤ k →
    (∀ i, Bounded2 k (p i) ∧ constantCoeff (p i) = 0) → (ExistsCoordValuationGeOne fun i => aeval w (p i)) →
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1) ^ n)) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  classical
  induction n with
  | zero => exact fun k σ _ p c _ _ _ f => (Fintype.card_eq_zero_iff.1 c).elim (f ⊤ fun _ => ValuationSubring.mem_top _).choose
  | succ n ih =>
    intro k σ _ p c l h b f
    obtain ⟨j, -⟩ := f ⊤ fun _ => ValuationSubring.mem_top _
    have cd : ∀ j : σ, card {i // i ≠ j} = n := fun j => by
      have := Fintype.card_congr (Equiv.optionSubtypeNe j)
      rw [Fintype.card_option] at this
      omega
    have t := certificateBound_add_le_pow h
    by_cases i : AlgebraicIndependent ℤ fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j)
    · obtain ⟨j', i'⟩ := exists_independent_of_ratios_independent (u := fun i => aeval w (p i)) j i
      obtain ⟨R, r, s⟩ := F.exists_dominating_embedding (p ∘ Equiv.optionSubtypeNe j') (by rw [Fintype.card_option, cd]; exact l) h (fun _ => b _)
        (fun O q => let ⟨l, m⟩ := f O q; ⟨(Equiv.optionSubtypeNe j').symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using m⟩) i'
      exact ⟨R, bounded_mono183 r (T_mono le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow n.succ_ne_zero _))), s⟩
    · obtain ⟨μ, o, s, e⟩ := F.exceptional_of_dependent (k := k) (u := fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j))
        (fun i => if z : aeval w (p j) = 0 then ⟨0, 1, base_specialization, b1, by simp, by simp [z]⟩ else
        ⟨p i, p j, (b _).1, (b _).1, z, mul_div_cancel₀ _ z⟩) (by omega) (by rw [cd]; omega) i
      obtain ⟨v, m, z⟩ := point2 o
      rw [pow_succ' _ n, pow_mul]
      refine ih _ _ (fun i : {i // i ≠ j} => p i - C (v i) * p j) (cd j) (by omega) (by omega) (fun i => ⟨bounded_mono183 (bounded_sub6 (bounded_mono183 (b i).1)
        (bounded_mul49 (bounded_C3 (((m i).trans s.1).trans Nat.lt_two_pow_self.le)) (b j).1)) t, by simp [(b _).2]⟩) ?_
      simpa using f.proj j e z

theorem valuationIntegralRelation_holds : ValuationIntegralRelation := by
  intro L τ κ _ _ _ _ g y w F f
  have := F.2.1
  obtain ⟨R, b, r⟩ := F.exists_bounded_aeval_zero_constantCoeff_ne_zero _ (3 * g + 5) κ X rfl (by omega) le_rfl (fun i => ⟨bounded_mono183 (bounded_X7 i), by simp⟩) (by simp only [aeval_X]; exact f)
  refine ⟨R, bounded_mono183 b (le_T_of_le_T (T_comp_le (k := 10) (x := g) ?_)), r⟩
  have x : ∀ {j}, Le j (T 0 g) g := .pairSub (self_le_T 0 g)
  exact boostedConfig 10 0 (.pow (.add (.mul .discriminant_estimates_le_bound x) .discriminant_estimates_le_bound) (.pow (.add (.mul .discriminant_estimates_le_bound (.pow (.add (.mul .discriminant_estimates_le_bound x) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound)) .discriminant_estimates_le_bound) (.pairSub (le_tower3 0))))

end SupplementaryConsequences.B

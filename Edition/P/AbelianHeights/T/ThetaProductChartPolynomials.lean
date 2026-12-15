/- Reading edition
Shows that products of level-two theta coordinates are monomials of degree 4^g, bounds
integer combinations of them, and builds bounded weighted-homogeneous chart polynomials
realizing a chosen product and a nonzero combination.
-/

module
public import P.AbelianHeights.C.ChartDataToConeDatum

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem sum_nat_abs_coeff_add_le13 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  have e : ∀ r : MvPolynomial σ ℤ, r.support ⊆ p.support ∪ q.support →
      ∑ a ∈ r.support, (r.coeff a).natAbs = ∑ a ∈ p.support ∪ q.support, (r.coeff a).natAbs := by
    intro r hr
    refine Finset.sum_subset hr fun a _ ha => ?_
    rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e p Finset.subset_union_left, e q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem sum_nat_abs_coeff_sum_le2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_nat_abs_coeff_add_le13 _ _).trans (Nat.add_le_add_left ih _)

private theorem theta_product_eq_monomial {η : Type} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) :
    (selectedThetaMonomial σ : MvPolynomial (ThetaCharacteristic g M ⊕ η) ℤ) =
      monomial (∑ s, Finsupp.single (Sum.inl (σ s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem card_contact_derivation_frame_two2 : card (ThetaCharacteristic g 2) = 4 ^ g := by
  simp only [ThetaCharacteristic, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem bounded_theta_combination {η : Type} {b : ℕ} (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ)
    (hn : ∀ σ, (n σ).natAbs ≤ b) :
    Bounded2 (4 ^ g + card (ThetaCharacteristic g 2 → ThetaCharacteristic g M) * b) (thetaProductPolynomial (η := η) n) := by
  classical
  unfold thetaProductPolynomial
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, selectedThetaMonomial]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, card_contact_derivation_frame_two2, smul_eq_mul, mul_one]
    omega
  · refine (sum_nat_abs_coeff_sum_le2 _ _).trans ?_
    have h1 : ∀ σ, ∑ a ∈ (C (n σ) * selectedThetaMonomial (η := η) σ).support,
        ((C (n σ) * selectedThetaMonomial (η := η) σ).coeff a).natAbs ≤ b := by
      intro σ
      rw [theta_product_eq_monomial, C_mul_monomial, mul_one]
      exact (Finset.sum_le_sum_of_subset support_monomial_subset).trans (by simpa using hn σ)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
theorem exists_bounded_weighted_charts (P : NormalThetaPresentation g M) {B : ℕ} (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsParityLift σ) (h₂ : thetaProductLinearCombination M n₂ ≠ 0) (hB : ∀ σ, (n₂ σ).natAbs ≤ B)
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (hAdmissibleSigma : IsParityLift σ₀)
    (h₀ : (selectedThetaProduct M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ), r ≤ card (ThetaCharacteristic g 2 → ThetaCharacteristic g M) + 1 ∧
      (∀ k, Bounded2 (4 ^ g + card (ThetaCharacteristic g 2 → ThetaCharacteristic g M) * (B + 1)) (ch k)) ∧
      (∀ k, (ch k).IsWeightedHomogeneous P.lossWeight (4 ^ g)) ∧
      (∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
        aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n)) ∧
      (∀ k, aeval P.generator4 (ch k) ≠ 0) ∧
      (∀ σ, IsParityLift σ → (selectedThetaProduct M σ).1 ≠ 0 → ∃ k,
        aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1) ∧
      ∃ k₁ k₂, aeval P.generator4 (ch k₁) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 ∧
        aeval P.generator4 (ch k₂) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) := by
  classical
  let weightFun : Option {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M //
      IsParityLift σ ∧ (selectedThetaProduct M σ).1 ≠ 0} → (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have hWeightNonzero : ∀ o σ, weightFun o σ ≠ 0 → IsParityLift σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [weightFun, hs] at h
  have hnB : ∀ o σ, (weightFun o σ).natAbs ≤ B + 1 := by
    rintro (_ | σ') σ
    · exact (hB σ).trans (Nat.le_succ B)
    · dsimp only [weightFun, Option.elim]
      split_ifs <;> simp
  have hte : ∀ σ', thetaProductLinearCombination M (weightFun (some σ')) = (selectedThetaProduct M σ'.1).1 := by
    intro σ'
    simp [weightFun, thetaProductLinearCombination]
  have hnz : ∀ o, thetaProductLinearCombination M (weightFun o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M //
    IsParityLift σ ∧ (selectedThetaProduct M σ).1 ≠ 0})
  refine ⟨_, fun k => thetaProductPolynomial (weightFun (e.symm k)), ?_, fun k => bounded_theta_combination _ (hnB _),
    fun k => P.thetaProductPolynomial_homogeneous _,
    fun k => ⟨_, hWeightNonzero _, P.aeval_thetaProductPolynomial _⟩, fun k => ?_, fun σ hσ hSigmaMem => ⟨e (some ⟨σ, hσ, hSigmaMem⟩), ?_⟩,
    e (some ⟨σ₀, hAdmissibleSigma, h₀⟩), e none, ?_, ?_⟩
  · rw [Fintype.card_option]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
  · rw [P.aeval_thetaProductPolynomial]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_thetaProductPolynomial, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_thetaProductPolynomial, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_thetaProductPolynomial]
    rfl

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

/- Reading edition
Provides growth-function iteration bounds, ℓ¹ coefficient estimates under sums, monomials
and renaming, a flattening of polynomial-coefficient polynomials, and a height bound for
evaluated quotients.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate.Growth3
open MvPolynomial NumberField StatementData ArithmeticCore.V.QuotientClosure
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

theorem self_le_growth (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem add_two_sq_le_growth3 (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem iterate_le_iterate_of_le26 (hG : Good G) {i j : ℕ} (b : ℕ) (h : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (self_le_growth hG b) h

theorem iterate_bound_combine (hG : Good G) {x y i j m b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i < m) (hj : j < m) : x + y ≤ G^[m] b ∧ x * y ≤ G^[m] b := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx' := hx.trans (iterate_le_iterate_of_le26 hG b (Nat.lt_succ_iff.mp hi))
  have hy' := hy.trans (iterate_le_iterate_of_le26 hG b (Nat.lt_succ_iff.mp hj))
  have h2 := add_two_sq_le_growth3 hG (G^[m] b)
  rw [Function.iterate_succ_apply']
  constructor <;> nlinarith

end Bounds

section TranscendenceBasisAlgSize
variable {ι : Type}

theorem sum_nat_abs_coeff_add_le7 (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp [notMem_support_iff.mp ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      exact Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_nat_abs_coeff_sum_le2 {κ : Type} (s : Finset κ) (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ i ∈ s, P i).support, ((∑ i ∈ s, P i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (P i).support, ((P i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_nat_abs_coeff_add_le7 _ _).trans (Nat.add_le_add_left ih _)

theorem sum_nat_abs_coeff_monomial_le (a : ι →₀ ℕ) (m : ℤ) :
    ∑ b ∈ (monomial a m).support, ((monomial a m).coeff b).natAbs ≤ m.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h
  · simp
  · simp

theorem coeff_sum_rename_mul_X_pow_le (P : MvPolynomial ι ℤ) (k : ℕ) :
    ∑ a ∈ (rename some P * X none ^ k).support, ((rename some P * X none ^ k).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  have h : rename some P * X none ^ k =
      ∑ a ∈ P.support, monomial (Finsupp.mapDomain some a + Finsupp.single none k) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial, Finset.sum_mul, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
  rw [h]
  exact (sum_nat_abs_coeff_sum_le2 _ _).trans
    (Finset.sum_le_sum fun a _ => sum_nat_abs_coeff_monomial_le _ _)

theorem totalDegree_le_of_bounded {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) :
    Bounded2 g (rename some P) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, le_trans ?_ h.2⟩
  simpa using coeff_sum_rename_mul_X_pow_le P 0

def rootEvalPoly (g : ℕ) (q : Polynomial (MvPolynomial ι ℤ)) : MvPolynomial (Option ι) ℤ :=
  ∑ k ∈ Finset.range (g + 1), rename some (q.coeff k) * X none ^ k

theorem coeffBound_of_univariate {g : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (h : UnivariateCoefficientBound g q) :
    Bounded2 (2 * g) (rootEvalPoly g q) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), ?_⟩
  · have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (rename some (q.coeff k) * X none ^ k).totalDegree
        ≤ (rename some (q.coeff k)).totalDegree +
            (X (none : Option ι) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ g + k :=
          Nat.add_le_add ((totalDegree_rename_le _ _).trans (h.2 k).1) (by rw [totalDegree_X_pow])
      _ ≤ 2 * g := by omega
  · calc _ ≤ ∑ k ∈ Finset.range (g + 1),
          ∑ a ∈ (rename some (q.coeff k) * X none ^ k).support,
            ((rename some (q.coeff k) * X none ^ k).coeff a).natAbs := sum_nat_abs_coeff_sum_le2 _ _
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (coeff_sum_rename_mul_X_pow_le _ _).trans (h.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

variable {γ F : Type} [Field F]

theorem aeval_rename_some (c : γ → F) (t : ι → F) (ϑ : F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (rename some P) = evaluationHom2 c t P := by
  rw [aeval_rename, aeval_eq_eval₂Hom, algebraMap_int_eq]
  rfl

theorem aeval_root_poly (c : γ → F) (t : ι → F) (ϑ : F) {g : ℕ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h : q.natDegree ≤ g) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (rootEvalPoly g q) =
      evalCoeffPoly c t ϑ q := by
  rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h), rootEvalPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_rename_some, aeval_X]
  rfl

end TranscendenceBasisAlgSize
section LocalModels3
variable {ι : Type}

theorem bounded_mono {g g' : ℕ} {P : MvPolynomial ι ℤ} (hg : g ≤ g') (h : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem univariate_coefficient_bound_mono4 {g g' : ℕ} {q : Polynomial (MvPolynomial ι ℤ)} (hg : g ≤ g')
    (h : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨h.1.trans hg, fun k => bounded_mono hg (h.2 k)⟩

theorem period_representation_bound_mono5 {γ ζ φ : Type} {g g' : ℕ} {𝒜 : PeriodRepresentation γ ι ζ φ} (hg : g ≤ g')
    (h : periodRepresentationBound g 𝒜) : periodRepresentationBound g' 𝒜 :=
  ⟨bounded_mono hg h.1, univariate_coefficient_bound_mono4 hg h.2.1, fun f i => univariate_coefficient_bound_mono4 hg (h.2.2.1 f i),
    fun f => univariate_coefficient_bound_mono4 hg (h.2.2.2 f)⟩

end LocalModels3

theorem bounds_of_quotient {G : ℕ → ℕ} (quot : QuotientHeightBound G) {γ ι F : Type} [Fintype γ]
    [Fintype ι] [Field F] [NumberField F] {g : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J) {D : MvPolynomial (γ ⊕ ι) ℤ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hKey : Bounded2 g D) (hq : UnivariateCoefficientBound g q)
    {c : γ → F} {t : ι → F} {ϑ : F} (hc : ∀ j, ht (c j) ≤ g * J) (ht' : ∀ l, ht (t l) ≤ g * J)
    (hTheta13 : ht ϑ ≤ g * J) (hD : evaluationHom2 c t D ≠ 0) :
    ht (evalCoeffPoly c t ϑ q / evaluationHom2 c t D) ≤
      ((G (2 * g) * (1 + card (Option (γ ⊕ ι)) * g) : ℕ) : ℝ) * J := by
  have hx : QuotOfSize2 (2 * g) (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t))
      (evalCoeffPoly c t ϑ q / evaluationHom2 c t D) := by
    refine ⟨rootEvalPoly g q, rename some D, coeffBound_of_univariate hq,
      bounded_mono (by omega) (totalDegree_le_of_bounded hKey), ?_, ?_⟩
    · rwa [aeval_rename_some]
    · rw [aeval_rename_some, aeval_root_poly c t ϑ hq.1, mul_div_cancel₀ _ hD]
  have hsum : ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤
      card (Option (γ ⊕ ι)) * (g * J) := by
    calc ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤ ∑ _o : Option (γ ⊕ ι), (g : ℝ) * J :=
          Finset.sum_le_sum fun o _ => by rcases o with _ | j | l; exacts [hTheta13, hc j, ht' l]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hGNonneg : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have hCardMulNonneg : 0 ≤ (card (Option (γ ⊕ ι)) : ℝ) * g * (J - 1) := by
    have : (0 : ℝ) ≤ J - 1 := by linarith
    positivity
  calc ht (evalCoeffPoly c t ϑ q / evaluationHom2 c t D)
      ≤ G (2 * g) * (1 + ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t))) := quot _ _ _ _ _ hx
    _ ≤ G (2 * g) * (1 + card (Option (γ ⊕ ι)) * (g * J)) := by gcongr
    _ ≤ G (2 * g) * ((1 + card (Option (γ ⊕ ι)) * g) * J) := by gcongr; nlinarith
    _ = _ := by push_cast; ring

end ArithmeticCore.V.Vojta.TransferCertificate.Growth3

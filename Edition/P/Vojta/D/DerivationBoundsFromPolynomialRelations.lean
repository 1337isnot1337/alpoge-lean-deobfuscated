/- Reading edition
Combines coefficient and degree estimates for partial derivatives with the chain rule and
bounded polynomial relations to control the algebraic size of derivatives.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private def coeffL1Norm6 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private lemma coeff_l1_norm_add_le12 {σ : Type} (A B : MvPolynomial σ ℤ) :
    coeffL1Norm6 (A + B) ≤ coeffL1Norm6 A + coeffL1Norm6 B := by
  unfold coeffL1Norm6
  calc ∑ a ∈ (A + B).support, ((A + B).coeff a).natAbs
      ≤ ∑ a ∈ (A + B).support, ((A.coeff a).natAbs + (B.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (A.coeff a) (B.coeff a)
    _ = ∑ a ∈ (A + B).support, (A.coeff a).natAbs + ∑ a ∈ (A + B).support, (B.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_)
          (Finset.sum_le_sum_of_ne_zero fun a _ h => ?_) <;>
        · rw [mem_support_iff]
          exact fun h' => h (by rw [h', Int.natAbs_zero])

private lemma coeff_l1_norm_sum_le13 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm6 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm6 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm6]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le12 _ _).trans (by gcongr)

private lemma coeff_l1_norm_monomial5 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : coeffL1Norm6 (monomial s c) = c.natAbs := by
  classical
  unfold coeffL1Norm6
  rw [support_monomial]
  split_ifs with h <;> simp [h]

private lemma coeff_l1_norm_neg5 {σ : Type} (P : MvPolynomial σ ℤ) : coeffL1Norm6 (-P) = coeffL1Norm6 P := by
  simp [coeffL1Norm6, support_neg]

private lemma linear_map_bounds_of_monomial_bounds {σ τ : Type} (L : MvPolynomial σ ℤ →ₗ[ℤ] MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ)
    (K k : ℕ) (hL : ∀ s ∈ P.support, coeffL1Norm6 (L (monomial s (P.coeff s))) ≤ K * (P.coeff s).natAbs ∧
      (L (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + k) :
    coeffL1Norm6 (L P) ≤ K * coeffL1Norm6 P ∧ (L P).totalDegree ≤ P.totalDegree + k := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, ← P.as_sum]
  refine ⟨(coeff_l1_norm_sum_le13 _ _).trans ?_, (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => (hL s hs).2)⟩
  rw [coeffL1Norm6, Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs => (hL s hs).1

private lemma coeff_abs_sum_and_degree_pderiv_le {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm6 (pderiv i P) ≤ P.totalDegree * coeffL1Norm6 P ∧ (pderiv i P).totalDegree ≤ P.totalDegree := by
  simpa using linear_map_bounds_of_monomial_bounds (pderiv i).toLinearMap P P.totalDegree 0 fun s hs => by
    have hdeg : Finsupp.degree s ≤ P.totalDegree := le_totalDegree hs
    have hsi : s i ≤ Finsupp.degree s := by
      simpa using Finsupp.degree_mono (show Finsupp.single i (s i) ≤ s from fun j => by
        by_cases h : j = i <;> simp [h])
    refine ⟨?_, ?_⟩
    · change coeffL1Norm6 (pderiv i (monomial s (P.coeff s))) ≤ _
      simp only [pderiv_monomial, coeff_l1_norm_monomial5, Int.natAbs_mul, Int.natAbs_natCast]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (hsi.trans hdeg)
    · change (pderiv i (monomial s (P.coeff s))).totalDegree ≤ P.totalDegree + 0
      rw [pderiv_monomial, add_zero]
      exact (totalDegree_monomial_le _ _).trans
        ((Finsupp.degree_mono tsub_le_self).trans hdeg)

private lemma coeff_l1_norm_rename_le4 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm6 (rename f P) ≤ coeffL1Norm6 P := by
  simpa using (linear_map_bounds_of_monomial_bounds (rename (R := ℤ) f).toLinearMap P 1 0 fun s hs => by
    refine ⟨by rw [AlgHom.toLinearMap_apply, rename_monomial, coeff_l1_norm_monomial5, one_mul], ?_⟩
    rw [AlgHom.toLinearMap_apply, add_zero]
    exact (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))).1

private lemma coeff_abs_sum_mul_X_le {σ : Type} (j : σ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm6 (P * X j) ≤ coeffL1Norm6 P := by
  simpa using (linear_map_bounds_of_monomial_bounds (LinearMap.mulRight ℤ (X j : MvPolynomial σ ℤ)) P 1 1 fun s hs => by
    simp only [LinearMap.mulRight_apply, X, monomial_mul_monomial, mul_one, coeff_l1_norm_monomial5, one_mul, le_refl,
      true_and]
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    exact Nat.add_le_add_right (le_totalDegree hs) 1).1

private lemma derivation_aeval_eq_sum_pderiv19 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (v : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ ℤ)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := ℤ) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

private lemma bounded_mono81 {σ : Type} {a b : ℕ} (hab : a ≤ b) {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) :
    Bounded2 b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private lemma alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hx : AlgOfSize2 a y x)
    (hab : a ≤ b) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono81 hab hb, he⟩

private lemma three_mul_add_one_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

theorem derivation_bound_of_relation_estimates : DerivationBoundOfSimpleRelation := by
  intro G G' hL hA hR hS E g D x hD hx
  obtain ⟨P, hPb, hP0, hP1⟩ := hS E g x hx
  let v : Option E.τ → E.K := fun o => o.elim x E.y
  let w : Option E.τ ⊕ E.τ → E.K := Sum.elim v fun i => D (E.y i)
  have hchain : aeval v (pderiv none P) * D x + ∑ i, aeval v (pderiv (some i) P) * D (E.y i) = 0 := by
    have := derivation_aeval_eq_sum_pderiv19 D v P
    rw [hP0, map_zero, Fintype.sum_option] at this
    exact this.symm
  let N : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := -∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)
  let B : MvPolynomial (Option E.τ ⊕ E.τ) ℤ := rename Sum.inl (pderiv none P)
  have hB : aeval w B = aeval v (pderiv none P) := by simp [B, w, aeval_rename]
  have hN : aeval w N = -∑ i, aeval v (pderiv (some i) P) * D (E.y i) := by simp [N, w, aeval_rename]
  set L := g + 2 * G g + 1 with hLDef
  have hpd : ∀ o, coeffL1Norm6 (pderiv o P) ≤ G g * 2 ^ G g ∧ (pderiv o P).totalDegree ≤ G g := fun o => by
    obtain ⟨h1, h2⟩ := coeff_abs_sum_and_degree_pderiv_le o P
    exact ⟨h1.trans (Nat.mul_le_mul hPb.1 hPb.2), h2.trans hPb.1⟩
  have hPowBound8 : G g * 2 ^ G g ≤ 2 ^ L ∧ g * (G g * 2 ^ G g) ≤ 2 ^ L := by
    have h1 : G g * 2 ^ G g ≤ 2 ^ G g * 2 ^ G g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have h2 : g * (G g * 2 ^ G g) ≤ 2 ^ g * (2 ^ G g * 2 ^ G g) := Nat.mul_le_mul Nat.lt_two_pow_self.le h1
    rw [← pow_add] at h1 h2
    rw [← pow_add] at h2
    exact ⟨h1.trans (Nat.pow_le_pow_right two_pos (by omega)), h2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  have hBb : Bounded2 L B :=
    ⟨(totalDegree_rename_le _ _).trans ((hpd none).2.trans (by omega)),
      (coeff_l1_norm_rename_le4 _ _).trans ((hpd none).1.trans hPowBound8.1)⟩
  have hNAux : Bounded2 L N := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_neg]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans ?_)
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : _ → _ ⊕ E.τ) (pderiv (some i) P)).trans (hpd (some i)).2
      omega
    · show coeffL1Norm6 N ≤ 2 ^ L
      calc coeffL1Norm6 N = coeffL1Norm6 (∑ i, rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := coeff_l1_norm_neg5 _
        _ ≤ ∑ i, coeffL1Norm6 (rename Sum.inl (pderiv (some i) P) * X (Sum.inr i)) := coeff_l1_norm_sum_le13 _ _
        _ ≤ ∑ _i : E.τ, G g * 2 ^ G g := Finset.sum_le_sum fun i _ =>
            (coeff_abs_sum_mul_X_le _ _).trans ((coeff_l1_norm_rename_le4 _ _).trans (hpd _).1)
        _ = Fintype.card E.τ * (G g * 2 ^ G g) := by simp
        _ ≤ g * (G g * 2 ^ G g) := Nat.mul_le_mul_right _ hD.1
        _ ≤ 2 ^ L := hPowBound8.2
  have hq : QuotOfSize2 L w (D x) :=
    ⟨N, B, hNAux, hBb, by rw [hB]; exact hP1, by rw [hB, hN]; linear_combination hchain⟩
  have hgg : g ≤ G g := by have := three_mul_add_one_le_growth hL.1 g; omega
  have hw : ∀ l, AlgOfSize2 L E.y (w l) := by
    rintro ((_ | i) | i)
    · exact alg_of_size_mono2 hx (by omega)
    · exact alg_of_size_mono2 ((hA E g x x hx hx).2.2.2.2.1 i) (by omega)
    · exact alg_of_size_mono2 (hD.2.2 i) (by omega)
  refine alg_of_size_mono2 ((hR E L _).1 w (D x) hw hq) ?_
  have auxiliaryBlockCompatibility : id ≤ G := fun b => by have := three_mul_add_one_le_growth hL.1 b; simp only [id]; omega
  have h3 : G^[3] g ≤ G^[99] g := Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by norm_num : 3 ≤ 99) g
  have hGProperty2 : L ≤ G (G g) := by have := three_mul_add_one_le_growth hL.1 (G g); omega
  calc G L ≤ G (G (G g)) := hL.1.1 hGProperty2
    _ = G^[3] g := rfl
    _ ≤ G^[99] g := h3
    _ ≤ G' g := hL.2 g

end ArithmeticCore.V.Vojta.Size2

/- Reading edition
Bounds coefficient absolute sums of integer polynomials and combines monic relation
estimates with growth function bounds to show bounded algebraic size is preserved under
addition and multiplication.
-/

module
public import P.Vojta.A.AlgebraicSizeArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private def coeffAbsSum3 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_abs_sum_eq_sum_of_support_subset3 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffAbsSum3 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem coeff_abs_sum_add_le2 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffAbsSum3 (P + Q) ≤ coeffAbsSum3 P + coeffAbsSum3 Q := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset3 (P + Q) support_add, coeff_abs_sum_eq_sum_of_support_subset3 P Finset.subset_union_left,
    coeff_abs_sum_eq_sum_of_support_subset3 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeffAbsSum_monomial_le2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffAbsSum3 (monomial m c) ≤ c.natAbs := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset3 _ support_monomial_subset]
  simp [coeff_monomial]

private theorem coeff_abs_sum_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffAbsSum3 (P * Q) ≤ coeffAbsSum3 P * coeffAbsSum3 Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have hZeroTerm : coeffAbsSum3 (0 : MvPolynomial σ ℤ) = 0 := by simp [coeffAbsSum3]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, coeffAbsSum3 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive coeffAbsSum3 hZeroTerm.le coeff_abs_sum_add_le2 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive coeffAbsSum3 hZeroTerm.le coeff_abs_sum_add_le2 _ _).trans
          (Finset.sum_le_sum fun b _ => (coeffAbsSum_monomial_le2 _ _).trans (Int.natAbs_mul _ _).le)
    _ = coeffAbsSum3 P * coeffAbsSum3 Q := by rw [coeffAbsSum3, coeffAbsSum3, Finset.sum_mul_sum]

private theorem bounded_mono87 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem univariate_coefficient_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono87 h (hq.2 k)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono87 h hb, hz⟩

private theorem bounded_mul24 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coeff_abs_sum_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_C_of_nat_abs_le3 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change coeffAbsSum3 (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [coeff_abs_sum_eq_sum_of_support_subset3 _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

private theorem univariate_coefficient_bound_X_sub_C {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : Bounded2 n c) :
    UnivariateCoefficientBound n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [Bounded2] using hc
  · simpa using bounded_C_of_nat_abs_le3 (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using bounded_C_of_nat_abs_le3 (σ := σ) (g := n) (m := 0) (by simp)

private theorem exists_bounded_monic_add_mul_relations (hM : MonicRootAddMulBound) (hC : CharacteristicPolynomialBound) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (hVSpec : UnivariateCoefficientBound n V)
    (hFrame : UnivariateCoefficientBound n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ UnivariateCoefficientBound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ UnivariateCoefficientBound ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW hVSpec hFrame hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, univariate_coefficient_bound_mono hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, univariate_coefficient_bound_mono hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem add_two_le_growth5 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem self_le_growth_iterate4 {G : ℕ → ℕ} (hG : Good G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (add_two_le_growth5 hG _))

private theorem sq_add_two_mul_add_one_sq_le_growth {G : ℕ → ℕ} (hG : Good G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem algebraic_size_arithmetic_holds : AlgebraicSizeArithmeticStep := by
  intro hMain6 hStep42 hC hM carryDigits G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with hnNonneg
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set hFirstBound4 := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have hN0Le3 : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [hnNonneg]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hN1Le3 : n1 ≤ G (G g) := sq_add_two_mul_add_one_sq_le_growth hG hN0Le3 (by have := add_two_le_growth5 hG g; omega)
  have hN2Le3 : hFirstBound4 ≤ G (G (G g)) := sq_add_two_mul_add_one_sq_le_growth hG hN1Le3 (by have := add_two_le_growth5 hG (G g); omega)
  have hTLeG : (hFirstBound4 + 2) ^ 2 ≤ G' g := by
    have h4 : (hFirstBound4 + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := add_two_le_growth5 hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : hFirstBound4 + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have hIterate2 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact self_le_growth_iterate4 hG 95 _
    exact h4.trans (hIterate2.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [hnNonneg]; nlinarith
  have hPair2 : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ hFirstBound4 := by rw [hn2]; nlinarith
  have hT : hFirstBound4 ≤ (hFirstBound4 + 2) ^ 2 := by nlinarith
  have hOneLeN0 : 1 ≤ n0 := by omega
  obtain ⟨hia, hy, hm⟩ := hMain6 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, alg_of_size_mono2 (by omega) hia.1, alg_of_size_mono2 (by omega) hia.2,
    fun i => alg_of_size_mono2 (by omega) (hy i), fun m hm' => alg_of_size_mono2 (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨hAgreement2, mappedCurve, hca, hcy, hW7, haCoeffBound, haSpec9⟩ := hStep42 E g a ha
    obtain ⟨finalCost, ambient, hcb, hcbY, hFrame, hbCoeffBound, hbSpec10⟩ := hStep42 E g b hb
    have haCoeffMono : UnivariateCoefficientBound n0 mappedCurve := univariate_coefficient_bound_mono (by omega) haCoeffBound
    have hbCoeffMono : UnivariateCoefficientBound n0 ambient := univariate_coefficient_bound_mono (by omega) hbCoeffBound
    have hc : Bounded2 hFirstBound4 (hAgreement2 * finalCost) := bounded_mono87 (by omega) (bounded_mul24 hca hcb)
    have hc0 : aeval E.y (hAgreement2 * finalCost) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hcy hcbY
  ·
    have hRoot5 : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, hNeg, hStepLe2, haStepAux, haStepSpec⟩ := exists_bounded_monic_add_mul_relations hM hC E.y n0 mappedCurve _ _ _ hW7 (Polynomial.monic_X_sub_C finalCost)
      haCoeffMono (univariate_coefficient_bound_X_sub_C hOneLeN0 (bounded_mono87 (by omega) hcb)) haSpec9 (hRoot5 finalCost)
    obtain ⟨-, hSq2, hScaledSum4, hDropAux, hbStepSpec⟩ := exists_bounded_monic_add_mul_relations hM hC E.y n0 ambient _ _ _ hFrame (Polynomial.monic_X_sub_C hAgreement2)
      hbCoeffMono (univariate_coefficient_bound_X_sub_C hOneLeN0 (bounded_mono87 (by omega) hca)) hbSpec10 (hRoot5 hAgreement2)
    obtain ⟨⟨U, hU, hUNondeg, hEvalZ⟩, -⟩ := exists_bounded_monic_add_mul_relations hM hC E.y n1 hNeg hSq2 _ _ hStepLe2 hScaledSum4 haStepAux hDropAux haStepSpec hbStepSpec
    refine alg_of_size_mono2 hTLeG (carryDigits E.y hFirstBound4 (hAgreement2 * finalCost) U (a + b) hc hc0 hU hUNondeg ?_)
    rw [← hEvalZ, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, hUNondeg, hEvalZ⟩ := exists_bounded_monic_add_mul_relations hM hC E.y n0 mappedCurve ambient _ _ hW7 hFrame haCoeffMono hbCoeffMono haSpec9 hbSpec10
    refine alg_of_size_mono2 hTLeG (carryDigits E.y hFirstBound4 (hAgreement2 * finalCost) U (a * b) hc hc0 hU (univariate_coefficient_bound_mono h12 hUNondeg) ?_)
    rw [← hEvalZ, map_mul]; ring_nf

end ArithmeticCore.V.Vojta.Size2

/- Reading edition
Bounds degree and coefficient norm under monomial substitution, proves closure of small
polynomials, and enlarges sum-product state bounds while preserving restricted
coordinates.
-/

import P.ExplicitBounds.I.IntegralClosureSizeFramework

section

noncomputable section
namespace ArithBounds.Construction6
open MvPolynomial
variable {σ : Type}

private theorem coeffL1Norm_eq_explicitBounds (P : MvPolynomial σ ℤ) : coeffL1Norm P = ArithBounds.coeffL1Norm P := rfl

theorem aeval_monomial_degree_and_norm_le {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, Small2 X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      coeffL1Norm (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [coeffL1Norm_eq_explicitBounds, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (ArithBounds.coeff_l1_norm_mul_le _ _).trans ?_
    rw [ArithBounds.coeff_l1_norm_const]
    refine Nat.mul_le_mul_left _ ((ArithBounds.coeff_l1_norm_prod_le _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (ArithBounds.coeff_l1_norm_pow_le _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem small_polynomial_calculus : SmallPolyClosure := by
  intro σ X a b P P' hX
  have hXPos : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right hXPos hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (ArithBounds.coeff_l1_norm_neg P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc ArithBounds.coeffL1Norm (P + P') ≤ X ^ max a b + X ^ max a b :=
          (ArithBounds.coeff_l1_norm_add_le _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right hXPos (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right hXPos (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (ArithBounds.coeff_l1_norm_mul_le _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (ArithBounds.coeff_l1_norm_sum_le _ _).trans ?_
      calc ∑ m ∈ P.support, ArithBounds.coeffL1Norm (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [ArithBounds.coeff_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = coeffL1Norm P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (ArithBounds.self_le_pow_of_two_le hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((aeval_monomial_degree_and_norm_le Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (ArithBounds.coeff_l1_norm_sum_le _ _).trans ?_
      calc ∑ m ∈ P.support, ArithBounds.coeffL1Norm (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (aeval_monomial_degree_and_norm_le Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hXPos (hm m hm')))
        _ = coeffL1Norm P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem pow_le_pow_of_le_of_le {X X' b b' : ℕ} (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow hXBound9 (hX.trans hXBound9) hb

theorem Small2.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Small2 X b P) (hX : 1 ≤ X)
    (hXBound9 : X ≤ X') (hb : b ≤ b') : Small2 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (pow_le_pow_of_le_of_le hX hXBound9 hb)⟩

theorem HasSmallCoefficientsAndDegree.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : HasSmallCoefficientsAndDegree X b q) (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hb : b ≤ b') : HasSmallCoefficientsAndDegree X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX hXBound9 hb⟩

def SumProductState.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (hX : 1 ≤ X)
    (hXBound9 : X ≤ X')
    (hb : b ≤ b') : SumProductState X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (pow_le_pow_of_le_of_le hX hXBound9 hb),
    fun i j => (S.inv.2.2.2 i j).trans (pow_le_pow_of_le_of_le hX hXBound9 hb)⟩
  scale := S.scale
  hDenom3 := ⟨S.hDenom3.1, S.hDenom3.2.trans (pow_le_pow_of_le_of_le hX hXBound9 hb)⟩
  eqn := S.eqn
  hEntries2 := fun i => ⟨(S.hEntries2 i).1, (S.hEntries2 i).2.1.mono hX hXBound9 hb, (S.hEntries2 i).2.2⟩

theorem sum_product_state_and_relation_mono : SumProductStateAndRelationMonotonicity :=
  ⟨fun _ _ _ _ _ _ _ _ S hX hXBound9 hb => ⟨S.mono (by omega) hXBound9 hb, rfl⟩,
    fun _ _ _ _ _ _ hX hXBound9 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) hXBound9 hκ, he⟩⟩

end ArithBounds.Construction6

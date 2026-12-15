/- Reading edition
Builds a polynomial in one extra variable from a monic relation satisfied by a scaled
element, bounds its size and nonvanishing, and deduces a bounded algebraic size for the
unscaled element.
-/

module

public import P.Vojta.A.AlgebraicSizeArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace AlgOfSizeFromScaledMonicRelation

def coeffAbsSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_abs_sum_eq_sum_of_support_subset5 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coeffAbsSum P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem coeff_abs_sum_add_le8 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffAbsSum (P + Q) ≤ coeffAbsSum P + coeffAbsSum Q := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset5 (P + Q) support_add, coeff_abs_sum_eq_sum_of_support_subset5 P Finset.subset_union_left,
    coeff_abs_sum_eq_sum_of_support_subset5 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem coeff_abs_sum_sum_le4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffAbsSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffAbsSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsSum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_abs_sum_add_le8 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_abs_sum_monomial_le2 {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : coeffAbsSum (monomial m r) ≤ r.natAbs := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset5 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem coeff_abs_sum_mul_le3 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffAbsSum (P * Q) ≤ coeffAbsSum P * coeffAbsSum Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coeff_abs_sum_sum_le4 _ _).trans ?_
  rw [coeffAbsSum, coeffAbsSum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (coeff_abs_sum_sum_le4 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact coeff_abs_sum_monomial_le2 _ _

theorem coeff_abs_sum_pow_le3 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : coeffAbsSum (P ^ k) ≤ coeffAbsSum P ^ k := by
  induction k with
  | zero =>
    have h := coeff_abs_sum_monomial_le2 (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_abs_sum_mul_le3 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_abs_sum_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffAbsSum (rename f P) ≤ coeffAbsSum P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_abs_sum_sum_le4 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact coeff_abs_sum_monomial_le2 _ _

def scaledRelation2 {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem aeval_scaled_relation {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (scaledRelation2 c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [scaledRelation2, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem option_equiv_left_rename_some5 {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem scaledSeq_ne_zero {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : scaledRelation2 c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [scaledRelation2, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    option_equiv_left_rename_some5, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem bounded_scaledSeq {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : Bounded2 s c) (hW : UnivariateCoefficientBound s W) : Bounded2 ((s + 2) ^ 2) (scaledRelation2 c W) := by
  have hd := hW.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
    have h1 := (hW.2 k).1
    have h2 : (c ^ k).totalDegree ≤ k * s := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc.1)
    calc (rename some (W.coeff k * c ^ k) * X none ^ k).totalDegree
        ≤ (rename some (W.coeff k * c ^ k)).totalDegree + (X (none : Option τ) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (W.coeff k).totalDegree + (c ^ k).totalDegree + k := by
          rw [totalDegree_X_pow]
          exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (totalDegree_mul _ _)) _
      _ ≤ (s + 2) ^ 2 := by nlinarith
  · have hTermSizeBound : ∀ k ∈ Finset.range (W.natDegree + 1),
        coeffAbsSum (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : coeffAbsSum (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact coeff_abs_sum_monomial_le2 _ _
      calc coeffAbsSum (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ coeffAbsSum (W.coeff k) * coeffAbsSum c ^ k * 1 :=
            (coeff_abs_sum_mul_le3 _ _).trans (Nat.mul_le_mul ((coeff_abs_sum_rename_le _ _).trans
              ((coeff_abs_sum_mul_le3 _ _).trans (Nat.mul_le_mul_left _ (coeff_abs_sum_pow_le3 _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (coeff_abs_sum_sum_le4 _ _).trans (Finset.sum_le_sum hTermSizeBound)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc coeffAbsSum (scaledRelation2 c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end AlgOfSizeFromScaledMonicRelation

open AlgOfSizeFromScaledMonicRelation in
theorem alg_of_size_from_scaled_monic_holds : AlgOfSizeFromScaledMonicRelation := by
  intro τ K _ y s c W x hc hCoeff hW hFrame hRoot
  have hc0 : c ≠ 0 := fun h => hCoeff (by rw [h, map_zero])
  exact ⟨scaledRelation2 c W, scaledSeq_ne_zero hc0 hW, bounded_scaledSeq hc hFrame, by rw [aeval_scaled_relation, hRoot]⟩

end ArithmeticCore.V.Vojta.Size2

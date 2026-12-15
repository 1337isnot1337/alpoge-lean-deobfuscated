/- Reading edition
Establishes bounds for absolute coefficient sums under polynomial operations and
substitution, then decomposes a polynomial into its constant term and bounded variable
multiples.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.polynomialFamilyBounds
open MvPolynomial

variable {σ κ : Type}

def coeffL1Norm12 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_l1_norm_eq_sum_of_support_subset11 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffL1Norm12 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

theorem coeff_natAbs_le_coeff_abs_sum (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (P.coeff a).natAbs ≤ coeffL1Norm12 P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.1 ha]

theorem coeff_abs_sum_zero : coeffL1Norm12 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffL1Norm12]

theorem coeff_l1_norm_monomial7 (a : σ →₀ ℕ) (c : ℤ) : coeffL1Norm12 (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffL1Norm12]
  · simp [coeffL1Norm12, support_monomial, hc]

theorem coeff_abs_sum_neg2 (P : MvPolynomial σ ℤ) : coeffL1Norm12 (-P) = coeffL1Norm12 P := by
  simp [coeffL1Norm12, support_neg]

theorem coeff_l1_norm_add_le15 (P Q : MvPolynomial σ ℤ) : coeffL1Norm12 (P + Q) ≤ coeffL1Norm12 P + coeffL1Norm12 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset11 (support_add (p := P) (q := Q)),
    coeff_l1_norm_eq_sum_of_support_subset11 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_l1_norm_eq_sum_of_support_subset11 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem coeff_l1_norm_sum_le15 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    coeffL1Norm12 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, coeffL1Norm12 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_abs_sum_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le15 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_mul_le8 (P Q : MvPolynomial σ ℤ) : coeffL1Norm12 (P * Q) ≤ coeffL1Norm12 P * coeffL1Norm12 Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coeff_l1_norm_sum_le15 _ _).trans ?_
  rw [coeffL1Norm12, coeffL1Norm12, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coeff_l1_norm_sum_le15 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, coeff_l1_norm_monomial7, Int.natAbs_mul]

theorem coeff_l1_norm_one3 : coeffL1Norm12 (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using coeff_l1_norm_monomial7 (σ := σ) 0 1

theorem coeff_abs_sum_X_pow (i : σ) (n : ℕ) : coeffL1Norm12 (X i ^ n : MvPolynomial σ ℤ) = 1 := by
  rw [X_pow_eq_monomial, coeff_l1_norm_monomial7]
  rfl

theorem coeff_l1_norm_pow_le5 (P : MvPolynomial σ ℤ) (n : ℕ) : coeffL1Norm12 (P ^ n) ≤ coeffL1Norm12 P ^ n := by
  induction n with
  | zero => simp [coeff_l1_norm_one3]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_l1_norm_mul_le8 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_abs_sum_prod_le {ι : Type} (s : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    coeffL1Norm12 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, coeffL1Norm12 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_l1_norm_one3]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeff_l1_norm_mul_le8 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeff_abs_sum_homogeneousComponent_le (n : ℕ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm12 (homogeneousComponent n P) ≤ coeffL1Norm12 P := by
  classical
  rw [coeffL1Norm12, support_homogeneousComponent]
  refine (Finset.sum_le_sum fun a ha => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ P.support))
  rw [coeff_homogeneousComponent, ite_eq_left (Finset.mem_filter.1 ha).2]

theorem coeff_abs_sum_aeval_le (f : κ → MvPolynomial σ ℤ) {L : ℕ} (hL : 1 ≤ L)
    (hf : ∀ k, coeffL1Norm12 (f k) ≤ L) (P : MvPolynomial κ ℤ) :
    coeffL1Norm12 (aeval f P) ≤ coeffL1Norm12 P * L ^ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le15 _ _).trans ?_
  rw [coeffL1Norm12, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, C_apply, Finsupp.prod]
  refine (coeff_l1_norm_mul_le8 _ _).trans ?_
  rw [coeff_l1_norm_monomial7]
  refine Nat.mul_le_mul_left _ ((coeff_abs_sum_prod_le _ _).trans ?_)
  calc ∏ k ∈ a.support, coeffL1Norm12 (f k ^ a k) ≤ ∏ k ∈ a.support, L ^ a k :=
        Finset.prod_le_prod fun k _ => (coeff_l1_norm_pow_le5 _ _).trans (Nat.pow_le_pow_left (hf k) _)
    _ = L ^ (a.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ P.totalDegree := Nat.pow_le_pow_right hL (le_totalDegree ha)

theorem exponent_le_totalDegree_of_mem_support {R : Type} [CommSemiring R] {P : MvPolynomial κ R} {a : κ →₀ ℕ}
    (ha : a ∈ P.support) (k : κ) : a k ≤ P.totalDegree :=
  (Finsupp.le_degree k a).trans (le_totalDegree ha)

theorem card_support_le_total_degree_succ_pow [Fintype κ] {R : Type} [CommSemiring R] (P : MvPolynomial κ R) :
    P.support.card ≤ (P.totalDegree + 1) ^ Fintype.card κ := by
  classical
  calc P.support.card ≤ (Finset.univ : Finset (κ → Fin (P.totalDegree + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun a k => (⟨min (a k) P.totalDegree, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin _))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun a ha b hb hab => ?_
        ext k
        have h1 := exponent_le_totalDegree_of_mem_support ha k
        have h2 := exponent_le_totalDegree_of_mem_support hb k
        have h3 := congrArg Fin.val (congrFun hab k)
        simp only at h3
        rwa [min_eq_left h1, min_eq_left h2] at h3
    _ = _ := by simp

theorem homogeneous_component_mul_of_homogeneous {R : Type} [CommRing R]
    {p f : MvPolynomial σ R} {m : ℕ} (hf : f.IsHomogeneous m) (n : ℕ) :
    homogeneousComponent n (p * f) =
      if m ≤ n then homogeneousComponent (n - m) p * f else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  have key : ∀ j, homogeneousComponent n (homogeneousComponent j p * f) =
      if n = j + m then homogeneousComponent j p * f else 0 := fun j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j p).mul hf))
  simp_rw [key]
  split_ifs with hmn
  · rw [Finset.sum_eq_single (n - m)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro hj
      rw [ite_eq_left (by omega), homogeneousComponent_eq_zero, zero_mul]
      simp only [Finset.mem_range] at hj
      omega
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem homogeneousComponent_sum_mul {R : Type} [CommRing R] [Fintype κ]
    (b f : κ → MvPolynomial σ R) {m n : ℕ} (hf : ∀ k, (f k).IsHomogeneous m) (hmn : m ≤ n) :
    homogeneousComponent n (∑ k, b k * f k) = ∑ k, homogeneousComponent (n - m) (b k) * f k := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [homogeneous_component_mul_of_homogeneous (hf k), ite_eq_left hmn]

theorem exists_bounded_X_mul_decomposition [Fintype κ] (P : MvPolynomial κ ℤ) :
    ∃ s : κ → MvPolynomial κ ℤ, P = C (P.coeff 0) + ∑ k, X k * s k ∧
      ∀ k, coeffL1Norm12 (s k) ≤ coeffL1Norm12 P ∧ (s k).totalDegree ≤ P.totalDegree := by
  classical
  by_cases hκ : IsEmpty κ
  · refine ⟨0, ?_, fun k => isEmptyElim k⟩
    simpa using P.eq_C_of_isEmpty
  obtain ⟨k₀⟩ := not_isEmpty_iff.1 hκ
  let pick : (κ →₀ ℕ) → κ := fun a => if h : ∃ k, a k ≠ 0 then h.choose else k₀
  let T := P.support.filter (· ≠ 0)
  have hTermEq : ∀ a ∈ T, X (pick a) * monomial (a - Finsupp.single (pick a) 1) (P.coeff a) =
      monomial a (P.coeff a) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_filter.1 ha).2
    have hex : ∃ k, a k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (Finsupp.ext h)
    have hk : a (pick a) ≠ 0 := by
      simp only [pick, dite_eq_left hex]
      exact hex.choose_spec
    rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
    exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
  refine ⟨fun k => ∑ a ∈ T with pick a = k, monomial (a - Finsupp.single k 1) (P.coeff a), ?_,
    fun k => ⟨?_, ?_⟩⟩
  · have hk : ∀ k, X k * ∑ a ∈ T with pick a = k, monomial (a - Finsupp.single k 1) (P.coeff a) =
        ∑ a ∈ T with pick a = k, monomial a (P.coeff a) := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨haMem, rfl⟩ := Finset.mem_filter.1 ha
      exact hTermEq a haMem
    rw [Finset.sum_congr rfl fun k _ => hk k,
      show ∑ k, ∑ a ∈ T with pick a = k, monomial a (P.coeff a) =
        ∑ a ∈ T, monomial a (P.coeff a) from Finset.sum_fiberwise T pick _]
    conv_lhs => rw [P.as_sum, ← Finset.sum_filter_add_sum_filter_not P.support (· ≠ 0)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single 0, C_apply]
    · intro b hb hbCond
      exact absurd (Finset.mem_filter.1 hb).2 (not_not.2 hbCond)
    · intro h0
      rw [notMem_support_iff.1 fun h => h0 (Finset.mem_filter.2 ⟨h, not_not.2 rfl⟩)]
      simp
  · refine (coeff_l1_norm_sum_le15 _ _).trans ?_
    simp_rw [coeff_l1_norm_monomial7]
    exact Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    have haSupport : a ∈ P.support := Finset.mem_of_mem_filter a (Finset.mem_of_mem_filter a ha)
    calc (monomial (a - Finsupp.single k 1) (P.coeff a)).totalDegree
        ≤ (a - Finsupp.single k 1).degree := totalDegree_monomial_le _ _
      _ ≤ a.degree := Finsupp.degree_mono tsub_le_self
      _ ≤ P.totalDegree := le_totalDegree haSupport

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.polynomialFamilyBounds

/- Reading edition
Controls polynomial coefficient sums and reverses the distinguished exponent to establish
algebraic size bounds for negation, inversion, parameters and integer constants.
-/

module
public import P.Vojta.A.AlgebraicSizeArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace ElementaryAlgebraicSizeBounds

def coeffAbsSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ u ∈ P.support, (P.coeff u).natAbs

theorem coeff_abs_sum_add_le7 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffAbsSum (P + Q) ≤ coeffAbsSum P + coeffAbsSum Q := by
  classical
  unfold coeffAbsSum
  have hP : ∑ u ∈ P.support, (P.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (P.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  have hQ : ∑ u ∈ Q.support, (Q.coeff u).natAbs = ∑ u ∈ P.support ∪ Q.support, (Q.coeff u).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [mem_support_iff, not_not] at hu; simp [hu]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ u ∈ (P + Q).support, ((P + Q).coeff u).natAbs
      ≤ ∑ u ∈ P.support ∪ Q.support, ((P + Q).coeff u).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun u _ => Int.natAbs_add_le (P.coeff u) (Q.coeff u)

theorem coeff_abs_sum_monomial6 {σ : Type} (u : σ →₀ ℕ) (c : ℤ) : coeffAbsSum (monomial u c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [coeffAbsSum, hc]
  · simp [coeffAbsSum, support_monomial, hc]

theorem coeff_abs_sum_sum_le3 {σ ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    coeffAbsSum (∑ i ∈ S, F i) ≤ ∑ i ∈ S, coeffAbsSum (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeffAbsSum]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeff_abs_sum_add_le7 _ _).trans (Nat.add_le_add_left ih _)

theorem bounded_monomial_sum_of_reindex {σ : Type} {g g' : ℕ} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ)
    (c : (σ →₀ ℕ) → ℤ) (hH : Bounded2 g H) (hg : g ≤ g') (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs)
    (hf : ∀ s ∈ H.support, Finsupp.degree (f s) ≤ g') :
    Bounded2 g' (∑ s ∈ H.support, monomial (f s) (c s)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (hf s hs)
  · calc _ = coeffAbsSum (∑ s ∈ H.support, monomial (f s) (c s)) := rfl
      _ ≤ ∑ s ∈ H.support, coeffAbsSum (monomial (f s) (c s)) := coeff_abs_sum_sum_le3 _ _
      _ = ∑ s ∈ H.support, (H.coeff s).natAbs := by simp only [coeff_abs_sum_monomial6, hc]
      _ ≤ 2 ^ g := hH.2
      _ ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg

theorem sum_monomial_ne_zero_of_inj_on_support {σ : Type} {H : MvPolynomial σ ℤ} (f : (σ →₀ ℕ) → σ →₀ ℕ) (c : (σ →₀ ℕ) → ℤ)
    (hH : H ≠ 0) (hc : ∀ s, (c s).natAbs = (H.coeff s).natAbs) (hf : Set.InjOn f H.support) :
    ∑ s ∈ H.support, monomial (f s) (c s) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := ne_zero_iff.mp hH
  intro hP
  have hcoeff : (∑ s ∈ H.support, monomial (f s) (c s)).coeff (f t) = c t := by
    rw [coeff_sum, Finset.sum_eq_single t]
    · simp [coeff_monomial]
    · intro s hs hst
      rw [coeff_monomial, ite_eq_right_iff]
      intro h
      exact absurd (hf hs (mem_support_iff.mpr ht) h) hst
    · exact fun h => absurd (mem_support_iff.mpr ht) h
  have hct : c t = 0 := by rw [hP] at hcoeff; simpa using hcoeff.symm
  have := hc t
  rw [hct, Int.natAbs_zero] at this
  exact ht (Int.natAbs_eq_zero.mp this.symm)

theorem aeval_eq_sum_coeff_mul_prod_pow {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x P = ∑ s ∈ P.support, (P.coeff s : K) * s.prod fun i k => x i ^ k := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast]

theorem erase_none_add_single_eq {τ : Type} (s : Option τ →₀ ℕ) :
    s.erase none + Finsupp.single none (s none) = s := by
  ext i
  cases i <;> simp [Finsupp.erase_ne]

theorem prod_pow_add_single_none {τ K : Type} [CommRing K] (x : Option τ → K) (u : Option τ →₀ ℕ) (k : ℕ) :
    ((u + Finsupp.single none k).prod fun i n => x i ^ n) = (u.prod fun i n => x i ^ n) * x none ^ k := by
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

theorem prod_pow_eq_erase_none_mul {τ K : Type} [CommRing K] (x : Option τ → K) (s : Option τ →₀ ℕ) :
    (s.prod fun i n => x i ^ n) = ((s.erase none).prod fun i n => x i ^ n) * x none ^ s none := by
  rw [← prod_pow_add_single_none, erase_none_add_single_eq]

theorem prod_pow_erase_none_congr {τ K : Type} [CommRing K] (x x' : Option τ → K) (h : ∀ i, x (some i) = x' (some i))
    (s : Option τ →₀ ℕ) :
    ((s.erase none).prod fun i n => x i ^ n) = (s.erase none).prod fun i n => x' i ^ n := by
  classical
  refine Finsupp.prod_congr fun i hi => ?_
  cases i with
  | none => simp at hi
  | some j => rw [h]

theorem degree_eq_erase_none_add {τ : Type} (s : Option τ →₀ ℕ) :
    Finsupp.degree s = Finsupp.degree (s.erase none) + s none := by
  conv_lhs => rw [← erase_none_add_single_eq s]
  rw [map_add, Finsupp.degree_single]

def reverseNoneExponent {τ : Type} (g : ℕ) (s : Option τ →₀ ℕ) : Option τ →₀ ℕ :=
  s.erase none + Finsupp.single none (g - s none)

theorem reverse_none_exponent_twice {τ : Type} {g : ℕ} {s : Option τ →₀ ℕ} (hs : s none ≤ g) :
    reverseNoneExponent g (reverseNoneExponent g s) = s := by
  ext i
  cases i <;> simp [reverseNoneExponent, Finsupp.erase_ne, Nat.sub_sub_self hs]

theorem degree_le_of_mem_support_of_bounded {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded2 g H) {s : σ →₀ ℕ}
    (hs : s ∈ H.support) : Finsupp.degree s ≤ g :=
  (le_totalDegree hs).trans hH.1

theorem one_le_of_alg_of_size {τ K : Type} [Field K] {y : τ → K} {g : ℕ} {a : K} (h : AlgOfSize2 g y a) : 1 ≤ g := by
  obtain ⟨H, hHNeZero15, hH, hHProp4⟩ := h
  by_contra hg
  have hTotalDegZero : H.totalDegree = 0 := by have := hH.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at hTotalDegZero
  set c := H.coeff 0
  have hc0 : c ≠ 0 := fun hc => hHNeZero15 (by rw [hTotalDegZero, hc, map_zero])
  have hnorm : c.natAbs ≤ 1 := by
    have := hH.2
    rw [show (∑ u ∈ H.support, (H.coeff u).natAbs) = coeffAbsSum H from rfl, hTotalDegZero, C_apply,
      coeff_abs_sum_monomial6] at this
    simpa [show g = 0 by omega] using this
  have h1 : c.natAbs = 1 := by have := Int.natAbs_ne_zero.mpr hc0; omega
  have hCZero : (c : K) = 0 := by rw [hTotalDegZero, aeval_C] at hHProp4; simpa using hHProp4
  rcases Int.natAbs_eq c with hc | hc <;> rw [hc, h1] at hCZero <;> simp at hCZero

theorem alg_of_size_neg {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : AlgOfSize2 g y a) :
    AlgOfSize2 g y (-a) := by
  classical
  obtain ⟨H, hHNeZero15, hH, hHProp4⟩ := h
  have hc : ∀ s, ((-1) ^ s none * H.coeff s).natAbs = (H.coeff s).natAbs := fun s => by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨∑ s ∈ H.support, monomial (id s) ((-1) ^ s none * H.coeff s),
    sum_monomial_ne_zero_of_inj_on_support id _ hHNeZero15 hc (Set.injOn_id _),
    bounded_monomial_sum_of_reindex id _ hH le_rfl hc fun s hs => degree_le_of_mem_support_of_bounded hH hs, ?_⟩
  refine Eq.trans ?_ hHProp4
  rw [aeval_eq_sum_coeff_mul_prod_pow _ H]
  simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, id]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [prod_pow_eq_erase_none_mul (fun o : Option τ => o.elim (-a) y) s, prod_pow_eq_erase_none_mul (fun o : Option τ => o.elim a y) s,
    prod_pow_erase_none_congr (fun o : Option τ => o.elim (-a) y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
  simp only [Option.elim_none, neg_pow a, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hNegOneSq : (-1 : K) ^ s none * (-1) ^ s none = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => Option.elim i a y ^ n) * a ^ s none) * hNegOneSq

theorem alg_of_size_inv {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K) (h : AlgOfSize2 g y a) :
    AlgOfSize2 (2 * g) y a⁻¹ := by
  classical
  have hg1 := one_le_of_alg_of_size h
  by_cases ha : a = 0
  · subst ha
    refine ⟨X none, X_ne_zero _, ⟨(totalDegree_X _).trans_le (by omega), ?_⟩, by simp⟩
    rw [show (∑ u ∈ (X none : MvPolynomial (Option τ) ℤ).support, ((X none : MvPolynomial (Option τ) ℤ).coeff u).natAbs)
      = coeffAbsSum (monomial (Finsupp.single none 1) (1 : ℤ)) from rfl, coeff_abs_sum_monomial6]
    exact Nat.one_le_two_pow
  obtain ⟨H, hHNeZero15, hH, hHProp4⟩ := h
  have hnone : ∀ s ∈ H.support, Finsupp.degree (s.erase none) + s none ≤ g := fun s hs => by
    rw [← degree_eq_erase_none_add]; exact degree_le_of_mem_support_of_bounded hH hs
  have hinj : Set.InjOn (reverseNoneExponent g) (H.support : Set (Option τ →₀ ℕ)) := by
    intro s hs t ht hst
    rw [← reverse_none_exponent_twice (by have := hnone s (Finset.mem_coe.mp hs); omega : s none ≤ g),
      ← reverse_none_exponent_twice (by have := hnone t (Finset.mem_coe.mp ht); omega : t none ≤ g), hst]
  have hc : ∀ s, (H.coeff s).natAbs = (H.coeff s).natAbs := fun _ => rfl
  refine ⟨∑ s ∈ H.support, monomial (reverseNoneExponent g s) (H.coeff s), sum_monomial_ne_zero_of_inj_on_support _ _ hHNeZero15 hc hinj,
    bounded_monomial_sum_of_reindex _ _ hH (by omega) hc fun s hs => ?_, ?_⟩
  · have := hnone s hs
    rw [reverseNoneExponent, map_add, Finsupp.degree_single]
    omega
  have key : aeval (fun o : Option τ => o.elim a⁻¹ y) (∑ s ∈ H.support, monomial (reverseNoneExponent g s) (H.coeff s)) *
      a ^ g = aeval (fun o : Option τ => o.elim a y) H := by
    rw [aeval_eq_sum_coeff_mul_prod_pow _ H]
    simp only [map_sum, aeval_monomial, algebraMap_int_eq, eq_intCast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hk : s none ≤ g := by have := hnone s hs; omega
    rw [reverseNoneExponent, prod_pow_add_single_none, prod_pow_eq_erase_none_mul (fun o : Option τ => o.elim a y) s,
      prod_pow_erase_none_congr (fun o : Option τ => o.elim a⁻¹ y) (fun o : Option τ => o.elim a y) (fun _ => rfl) s]
    have hPowSplit : a ^ g = a ^ (g - s none) * a ^ s none := by rw [← pow_add, Nat.sub_add_cancel hk]
    have hInvMulCancel : (a ^ (g - s none))⁻¹ * a ^ (g - s none) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    simp only [Option.elim_none]
    rw [hPowSplit, inv_pow]
    linear_combination ((H.coeff s : K) * ((s.erase none).prod fun i n => (fun o : Option τ => o.elim a y) i ^ n) *
      a ^ s none) * hInvMulCancel
  rw [hHProp4] at key
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ha)

theorem alg_of_size_parameter2 {τ K : Type} [Field K] (y : τ → K) (i : τ) : AlgOfSize2 1 y (y i) := by
  classical
  have hsplit : (X none - X (some i) : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial (Finsupp.single (some i) 1) (-1) := by
    show monomial _ 1 - monomial _ 1 = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - X (some i), fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - X (some i) : MvPolynomial (Option τ) ℤ).support,
        ((X none - X (some i) : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = coeffAbsSum (X none - X (some i)) from rfl,
      hsplit]
    refine (coeff_abs_sum_add_le7 _ _).trans ?_
    rw [coeff_abs_sum_monomial6, coeff_abs_sum_monomial6]
    norm_num

theorem alg_of_size_int_cast2 {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize2 (g + 1) y (m : K) := by
  classical
  have hsplit : (X none - C m : MvPolynomial (Option τ) ℤ) =
      monomial (Finsupp.single none 1) 1 + monomial 0 (-m) := by
    show monomial _ 1 - monomial _ m = _
    rw [sub_eq_add_neg, ← map_neg]
  refine ⟨X none - C m, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have := congrArg (aeval fun o : Option τ => o.elim (m + 1) fun _ => 0) h
    simp at this
  · rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [show (∑ u ∈ (X none - C m : MvPolynomial (Option τ) ℤ).support,
        ((X none - C m : MvPolynomial (Option τ) ℤ).coeff u).natAbs) = coeffAbsSum (X none - C m) from rfl, hsplit]
    refine (coeff_abs_sum_add_le7 _ _).trans ?_
    rw [coeff_abs_sum_monomial6, coeff_abs_sum_monomial6, Int.natAbs_neg, pow_succ]
    have := Nat.one_le_two_pow (n := g)
    simp only [Int.natAbs_one]
    omega

end ElementaryAlgebraicSizeBounds

theorem elementary_algebraic_size_bounds : ElementaryAlgebraicSizeBounds := fun y g a =>
  ⟨fun h => ⟨ElementaryAlgebraicSizeBounds.alg_of_size_neg y g a h, ElementaryAlgebraicSizeBounds.alg_of_size_inv y g a h⟩,
    ElementaryAlgebraicSizeBounds.alg_of_size_parameter2 y, fun m hm => ElementaryAlgebraicSizeBounds.alg_of_size_int_cast2 y g m hm⟩

end ArithmeticCore.V.Vojta.Size2

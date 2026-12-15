/- Reading edition
Constructs approximate polynomial roots by iterating Taylor corrections and bounds their
monomial supports to obtain effective expansions and polynomial size estimates.
-/

module
public import P.Arithmetic.W.WittEvaluationAndDescentOperators
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta

section Taylor

variable {R : Type*} [CommRing R]

private def taylorRemainder2 (f : Polynomial R) (a e : R) : R :=
  f.eval (a + e) - f.eval a - f.derivative.eval a * e

private theorem taylor_remainder_sub_factor (f : Polynomial R) (a e e' : R) :
    ∃ t : R, taylorRemainder2 f a e - taylorRemainder2 f a e' =
      (e - e') * (f.derivative.eval (a + e') - f.derivative.eval a + t * (e - e')) := by
  obtain ⟨t, ht⟩ := f.binomExpansion (a + e') (e - e')
  refine ⟨t, ?_⟩
  rw [show a + e' + (e - e') = a + e by ring] at ht
  unfold taylorRemainder2
  linear_combination ht

private theorem taylor_remainder_sub_mem_mul (f : Polynomial R) (a : R) {I J : Ideal R} {e e' : R}
    (hOneLeE4 : e' ∈ I) (hIndexJ : e - e' ∈ J) (hI : e - e' ∈ I) :
    taylorRemainder2 f a e - taylorRemainder2 f a e' ∈ J * I := by
  obtain ⟨t, ht⟩ := taylor_remainder_sub_factor f a e e'
  rw [ht]
  refine Ideal.mul_mem_mul hIndexJ (I.add_mem ?_ (I.mul_mem_left _ hI))
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (a + e') a f.derivative
  rw [hc, add_sub_cancel_left]
  exact I.mul_mem_right _ hOneLeE4

private theorem taylor_remainder_mem (f : Polynomial R) (a : R) {I : Ideal R} {e : R} (he : e ∈ I) :
    taylorRemainder2 f a e ∈ I := by
  have h := taylor_remainder_sub_mem_mul f a (J := I) (zero_mem I) (by rwa [sub_zero]) (by rwa [sub_zero])
  have h0 : taylorRemainder2 f a 0 = 0 := by simp [taylorRemainder2]
  rw [h0, sub_zero] at h
  exact Ideal.mul_le_left h

private theorem taylor_remainder_eq_sum (f : Polynomial R) (a e : R) :
    taylorRemainder2 f a e =
      ∑ n ∈ Finset.range f.natDegree, (Polynomial.taylor a f).coeff (n + 2) * e ^ (n + 2) := by
  have h := Polynomial.eval_eq_sum_range' (p := Polynomial.taylor a f) (n := f.natDegree + 2)
    (by rw [Polynomial.natDegree_taylor]; omega) e
  rw [Polynomial.taylor_eval, Finset.sum_range_succ', Finset.sum_range_succ',
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_one, add_comm e a] at h
  rw [taylorRemainder2, h]
  simp only [pow_zero, pow_one, mul_one, zero_add]
  ring

private def taylorCorrectionIterate (f : Polynomial R) (a w y : R) : ℕ → R
  | 0 => 0
  | k + 1 => -(w * (y + taylorRemainder2 f a (taylorCorrectionIterate f a w y k)))

variable (f : Polynomial R) (a w y : R) {I : Ideal R}

private theorem witt_root_iterate_mem (hy : y ∈ I) (k : ℕ) : taylorCorrectionIterate f a w y k ∈ I := by
  induction k with
  | zero => exact zero_mem I
  | succ k ih => exact neg_mem (I.mul_mem_left _ (add_mem hy (taylor_remainder_mem f a ih)))

private theorem witt_root_iterate_sub_mem_pow (hy : y ∈ I) (k : ℕ) :
    taylorCorrectionIterate f a w y (k + 1) - taylorCorrectionIterate f a w y k ∈ I ^ (k + 1) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact sub_mem (witt_root_iterate_mem f a w y hy 1) (witt_root_iterate_mem f a w y hy 0)
  | succ k ih =>
    have hQ := taylor_remainder_sub_mem_mul f a (witt_root_iterate_mem f a w y hy k) ih
      (sub_mem (witt_root_iterate_mem f a w y hy (k + 1)) (witt_root_iterate_mem f a w y hy k))
    have h2 : taylorCorrectionIterate f a w y (k + 2) =
        -(w * (y + taylorRemainder2 f a (taylorCorrectionIterate f a w y (k + 1)))) := rfl
    have h1 : taylorCorrectionIterate f a w y (k + 1) = -(w * (y + taylorRemainder2 f a (taylorCorrectionIterate f a w y k))) :=
      rfl
    have key : taylorCorrectionIterate f a w y (k + 2) - taylorCorrectionIterate f a w y (k + 1) =
        -w * (taylorRemainder2 f a (taylorCorrectionIterate f a w y (k + 1)) -
          taylorRemainder2 f a (taylorCorrectionIterate f a w y k)) := by
      linear_combination h2 - h1
    rw [key, pow_succ]
    exact Ideal.mul_mem_left _ _ hQ

private theorem witt_root_iterate_eval_mem (hy : y ∈ I) (m : ℕ) :
    f.eval (a + taylorCorrectionIterate f a w y (m + 1)) - f.eval a + y ∈
      I ^ (m + 1) ⊔ Ideal.span {f.derivative.eval a * w - 1} := by
  have hQ := taylor_remainder_sub_mem_mul f a (witt_root_iterate_mem f a w y hy m)
    (witt_root_iterate_sub_mem_pow f a w y hy m)
    (sub_mem (witt_root_iterate_mem f a w y hy (m + 1)) (witt_root_iterate_mem f a w y hy m))
  have key : ∀ e e' : R, e' = -(w * (y + taylorRemainder2 f a e)) →
      f.eval (a + e') - f.eval a + y = (taylorRemainder2 f a e' - taylorRemainder2 f a e) +
        (f.derivative.eval a * w - 1) * -(y + taylorRemainder2 f a e) := by
    intro e e' hOneLeE4
    unfold taylorRemainder2 at hOneLeE4 ⊢
    linear_combination f.derivative.eval a * hOneLeE4
  rw [key (taylorCorrectionIterate f a w y m) (taylorCorrectionIterate f a w y (m + 1)) rfl]
  refine add_mem (Ideal.mem_sup_left ((Ideal.mul_le_left : I ^ (m + 1) * I ≤ I ^ (m + 1)) hQ))
    (Ideal.mem_sup_right ?_)
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (f.derivative.eval a * w - 1))

end Taylor

section Weight

open scoped Pointwise

variable {ι κ : Type} [Fintype κ]

private def supportRegion (c : ℕ) (a b : ℤ) : Set (ι ⊕ Option κ →₀ ℕ) :=
  {m | (m (.inr none) : ℤ) + a ≤ 2 * ∑ i, (m (.inr (some i)) : ℤ) ∧
    (m.degree : ℤ) + b ≤ 2 * c * ∑ i, (m (.inr (some i)) : ℤ)}

private theorem support_region_add_subset (c : ℕ) (a b a' b' : ℤ) :
    supportRegion (ι := ι) (κ := κ) c a b + supportRegion (ι := ι) (κ := κ) c a' b' ⊆
      supportRegion c (a + a') (b + b') := by
  rintro _ ⟨m, hm, m', hm', rfl⟩
  simp only [supportRegion, Set.mem_ofPred_eq, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_add,
    Finset.sum_add_distrib] at hm hm' ⊢
  constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]

private theorem support_region_antitone {c : ℕ} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b) :
    supportRegion (ι := ι) (κ := κ) c a b ⊆ supportRegion (ι := ι) (κ := κ) c a' b' :=
  fun _ hm => ⟨by linarith [hm.1], by linarith [hm.2]⟩

variable {c : ℕ}

private theorem restrict_support_region_weaken {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b' ≤ b)
    {P : MvPolynomial (ι ⊕ Option κ) ℤ} (hP : P ∈ restrictSupport ℤ (supportRegion c a b)) :
    P ∈ restrictSupport ℤ (supportRegion c a' b') :=
  restrictSupport_mono ℤ (support_region_antitone ha hb) hP

private theorem mul_mem_support_region {a b a' b' : ℤ} {P Q : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (supportRegion c a b))
    (hQ : Q ∈ restrictSupport ℤ (supportRegion c a' b')) :
    P * Q ∈ restrictSupport ℤ (supportRegion c (a + a') (b + b')) := by
  refine restrictSupport_mono ℤ (support_region_add_subset c a b a' b') ?_
  rw [restrictSupport_add]
  exact Submodule.mul_mem_mul hP hQ

private theorem monomial_mem_support_region {a b : ℤ} {m : ι ⊕ Option κ →₀ ℕ} (hm : m ∈ supportRegion c a b) :
    monomial m (1 : ℤ) ∈ restrictSupport ℤ (supportRegion c a b) :=
  (monomial_mem_restrictSupport ℤ).2 (Or.inl hm)

private theorem one_mem_support_region : (1 : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (supportRegion c 0 0) :=
  monomial_mem_support_region (by simp [supportRegion])

private theorem pow_mem_support_region {a b : ℤ} {P : MvPolynomial (ι ⊕ Option κ) ℤ}
    (hP : P ∈ restrictSupport ℤ (supportRegion c a b)) (n : ℕ) :
    P ^ n ∈ restrictSupport ℤ (supportRegion c (n * a) (n * b)) := by
  induction n with
  | zero => simpa using one_mem_support_region
  | succ n ih =>
    rw [pow_succ]
    convert mul_mem_support_region ih hP using 3 <;> push_cast <;> ring

private theorem prod_mem_support_region {β : Type} {d : ℕ} (s : Finset β)
    (f : β → MvPolynomial (ι ⊕ Option κ) ℤ)
    (hf : ∀ i ∈ s, f i ∈ restrictSupport ℤ (supportRegion c 0 (-d))) :
    ∏ i ∈ s, f i ∈ restrictSupport ℤ (supportRegion c 0 (-(s.card * d : ℕ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_support_region
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    convert mul_mem_support_region (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 3 <;> push_cast
    ring

private theorem relation_var_mem_support_region (i : κ) : (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (supportRegion c 2 (2 * c - 1)) := by
  classical
  refine monomial_mem_support_region ?_
  simp [supportRegion, Finsupp.single_apply]

private theorem inverse_var_mem_support_region : (X (.inr none) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (supportRegion c (-1) (-1)) := by
  classical
  refine monomial_mem_support_region ?_
  simp [supportRegion]

private theorem base_var_mem_support_region (l : ι) : (X (.inl l) : MvPolynomial (ι ⊕ Option κ) ℤ) ∈
    restrictSupport ℤ (supportRegion c 0 (-1)) := by
  classical
  refine monomial_mem_support_region ?_
  simp [supportRegion]

private theorem rename_left_mem_support_region {α : Type} (f : α → ι) (P : MvPolynomial α ℤ) :
    rename (fun x => (Sum.inl (f x) : ι ⊕ Option κ)) P ∈
      restrictSupport ℤ (supportRegion c 0 (-(P.totalDegree : ℤ))) := by
  classical
  rw [mem_restrictSupport_iff]
  intro m hm
  have hWitness : m (.inr none) = 0 := by
    by_contra h
    have := vars_rename _ P ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h⟩)
    simp at this
  have hd : m.degree ≤ P.totalDegree :=
    (le_totalDegree hm).trans (totalDegree_rename_le _ P)
  have hs : 0 ≤ ∑ i, (m (.inr (some i)) : ℤ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc : 0 ≤ (c : ℤ) * ∑ i, (m (.inr (some i)) : ℤ) := mul_nonneg (Nat.cast_nonneg _) hs
  refine ⟨by simp [hWitness]; linarith, ?_⟩
  have : (m.degree : ℤ) ≤ P.totalDegree := by exact_mod_cast hd
  linarith

end Weight

section SelectionBounds

variable {ι : Type}

private theorem specialized_eval_eq_aeval {T : Finset ι} (q : Polynomial (MvPolynomial T ℤ)) (x : ι) :
    evalNested (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q =
      aeval (fun o : Option T => o.elim (X x) fun t => X t.1) ((optionEquivLeft ℤ T).symm q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalNested, map_add, Polynomial.eval₂_add] at *; rw [hp, hq]
  | monomial n r =>
    simp [evalNested, optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, bind₁_rename,
      Function.comp_def]
    rfl

private theorem bounded_eval_nested_X {T : Finset ι} {b : ℕ} {q : Polynomial (MvPolynomial T ℤ)}
    (hq : UnivariateCoefficientBound b q) (x : ι) :
    Bounded2 (4 * b + 2) (evalNested (fun t : T => (X t.1 : MvPolynomial ι ℤ)) (X x) q) := by
  obtain ⟨-, -, hX, -⟩ := polynomial_bound_properties2 ι ι 1 1 0 0
  have h0 : Bounded2 (2 * b + 1) ((optionEquivLeft ℤ T).symm q) :=
    (polynomial_bound_properties2 T ι b b 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((optionEquivLeft ℤ T).symm q) (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := (polynomial_bound_properties2 (Option T) ι (2 * b + 1) 1 ((optionEquivLeft ℤ T).symm q) 0
    ).2.2.2.2.2.2.2.2.2.2.2.1 h0
    (fun o : Option T => o.elim (X x) fun t => X t.1) (fun o => by cases o <;> exact hX _)
  rw [specialized_eval_eq_aeval]
  convert h1 using 1
  ring

private theorem univariate_coefficient_bound_derivative7 {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound (2 * g) (Polynomial.derivative q) := by
  obtain ⟨-, hZeroTerm, -, hC, -, -, hmul, -⟩ := polynomial_bound_properties2 σ σ g g (q.coeff 0) (q.coeff 0)
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hC' : Bounded2 g ((k : MvPolynomial σ ℤ) + 1) := by
      have := hC ((k + 1 : ℕ) : ℤ) (by
        rw [Int.natAbs_natCast]
        exact hk.trans (Nat.lt_two_pow_self).le)
      simpa using this
    have := (polynomial_bound_properties2 σ σ g g (q.coeff (k + 1)) ((k : MvPolynomial σ ℤ) + 1)).2.2.2.2.2.2.1
      (hq.2 _) hC'
    rwa [two_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact (polynomial_bound_properties2 σ σ (2 * g) 0 0 0).2.1

end SelectionBounds

namespace AlgebraicPresentation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι)

private def renamedPolynomial (l : {l // l ∉ 𝒟.T}) :
    Polynomial (MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ) :=
  (𝒟.ν l).map (rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom

omit [Fintype ι] [DecidableEq ι] in
private theorem map_specialized_eval (φ : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ)
    (hφ : ∀ t : 𝒟.T, φ (X t.1) = X (.inl t.1)) (q : Polynomial (MvPolynomial 𝒟.T ℤ))
    (x : MvPolynomial ι ℤ) :
    φ (evalNested (fun t : 𝒟.T => X t.1) x q) =
      (q.map (rename fun t : 𝒟.T =>
        (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T})).toRingHom).eval (φ x) := by
  have h : φ.comp (aeval fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) =
      rename fun t : 𝒟.T => (Sum.inl t.1 : ι ⊕ Option {l // l ∉ 𝒟.T}) := by
    rw [comp_aeval]
    ext t
    simp [hφ]
  rw [evalNested, Polynomial.eval_map, ← h]
  exact Polynomial.hom_eval₂ q _ φ.toRingHom x

omit [Fintype ι] [DecidableEq ι] in
private theorem rename_relation_eq_eval (l : {l // l ∉ 𝒟.T}) :
    rename Sum.inl (𝒟.rel l) = (𝒟.renamedPolynomial l).eval (X (.inl l.1)) := by
  rw [rel, map_specialized_eval 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, renamedPolynomial]

private def derivativeProductExcept (l : {l // l ∉ 𝒟.T}) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  ∏ l' ∈ Finset.univ.erase l, (𝒟.renamedPolynomial l').derivative.eval (X (.inl l'.1))

private theorem derivative_mul_deflated_fiber (l : {l // l ∉ 𝒟.T}) :
    (𝒟.renamedPolynomial l).derivative.eval (X (.inl l.1)) * 𝒟.derivativeProductExcept l = rename Sum.inl 𝒟.derivativeProduct := by
  rw [derivativeProductExcept, Finset.mul_prod_erase _
    (fun l' => (𝒟.renamedPolynomial l').derivative.eval (X (.inl l'.1))) (Finset.mem_univ l), derivativeProduct,
    map_prod]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [map_specialized_eval 𝒟 (rename Sum.inl) (fun t => rename_X _ _), rename_X, renamedPolynomial,
    Polynomial.derivative_map]

private def rootCorrection2 (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  taylorCorrectionIterate (𝒟.renamedPolynomial l) (X (.inl l.1)) (X (.inr none) * 𝒟.derivativeProductExcept l)
    (X (.inr (some l))) N

private def quotientWittFamily (N : ℕ) (i : ι) : MvPolynomial (ι ⊕ Option {l // l ∉ 𝒟.T}) ℤ :=
  if h : i ∈ 𝒟.T then 0 else 𝒟.rootCorrection2 N ⟨i, h⟩

private theorem shifted_relation_eq_eval (N : ℕ) (l : {l // l ∉ 𝒟.T}) :
    aeval (fun i => X (.inl i) + 𝒟.quotientWittFamily N i) (𝒟.rel l) =
      (𝒟.renamedPolynomial l).eval (X (.inl l.1) + 𝒟.rootCorrection2 N l) := by
  have hc : 𝒟.quotientWittFamily N l.1 = 𝒟.rootCorrection2 N l := by simp [quotientWittFamily, l.2]
  rw [rel, map_specialized_eval 𝒟 (aeval _) (fun t => by simp [quotientWittFamily, t.2]), aeval_X, hc,
    renamedPolynomial]

end AlgebraicPresentation

namespace AlgebraicPresentation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι)

private theorem taylor_coeff_mem_support_region (c : ℕ) {g : ℕ} (l : {l // l ∉ 𝒟.T})
    (hν : UnivariateCoefficientBound g (𝒟.ν l)) (n : ℕ) :
    (Polynomial.taylor (X (.inl l.1)) (𝒟.renamedPolynomial l)).coeff n ∈
      restrictSupport ℤ (supportRegion c 0 (-(2 * g + 1 : ℕ))) := by
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun e he => ?_
  have hOneLeE4 : e ≤ g := (Polynomial.le_natDegree_of_mem_supp e he).trans
    ((Polynomial.natDegree_hasseDeriv_le _ n).trans
      ((Nat.sub_le _ _).trans ((Polynomial.natDegree_map_le ..).trans hν.1)))
  have hc : ((𝒟.ν l).coeff (e + n)).totalDegree ≤ g := (hν.2 (e + n)).1
  rw [Polynomial.hasseDeriv_coeff, renamedPolynomial, Polynomial.coeff_map, ← nsmul_eq_mul]
  have h1 := restrict_support_region_weaken (c := c) (b' := -(g : ℤ)) le_rfl (by omega)
    (rename_left_mem_support_region (κ := {l // l ∉ 𝒟.T}) (c := c) Subtype.val ((𝒟.ν l).coeff (e + n)))
  have h2 := pow_mem_support_region (base_var_mem_support_region (κ := {l // l ∉ 𝒟.T}) (c := c) l.1) e
  exact restrict_support_region_weaken (by simp) (by push_cast; omega) (mul_mem_support_region (nsmul_mem h1 _) h2)

private theorem inverse_mul_fiber_mem_support_region (c : ℕ) {g : ℕ} (hg : 𝒟.Bounds19 g)
    (l : {l // l ∉ 𝒟.T}) : X (.inr none) * 𝒟.derivativeProductExcept l ∈
      restrictSupport ℤ (supportRegion c (-1) (-1 - (g * (2 * g + 1) : ℕ))) := by
  have hcard : (Finset.univ.erase l).card ≤ g :=
    (Finset.card_erase_le.trans (Finset.card_univ.trans_le (Fintype.card_subtype_le _))).trans
      hg.card_le
  have hp := prod_mem_support_region (c := c) (d := 2 * g + 1) (Finset.univ.erase l)
      (fun l' => (𝒟.renamedPolynomial l').derivative.eval (X (.inl l'.1))) fun l' _ => by
    rw [← Polynomial.taylor_coeff_one]
    exact 𝒟.taylor_coeff_mem_support_region c l' (hg.bounded l') 1
  have hle : ((Finset.univ.erase l).card * (2 * g + 1) : ℕ) ≤ g * (2 * g + 1) :=
    Nat.mul_le_mul_right _ hcard
  refine restrict_support_region_weaken (by simp) ?_ (mul_mem_support_region inverse_var_mem_support_region hp)
  have : (((Finset.univ.erase l).card * (2 * g + 1) : ℕ) : ℤ) ≤ (g * (2 * g + 1) : ℕ) := by
    exact_mod_cast hle
  linarith

private theorem root_correction_mem_support_region {g : ℕ} (hg : 𝒟.Bounds19 g) (l : {l // l ∉ 𝒟.T})
    (k : ℕ) : 𝒟.rootCorrection2 k l ∈ restrictSupport ℤ
      (supportRegion (2 * g + 2 + g * (2 * g + 1)) 1 (2 * g + 2 + g * (2 * g + 1) : ℕ)) := by
  set c := 2 * g + 2 + g * (2 * g + 1) with hc
  induction k with
  | zero => exact zero_mem _
  | succ k ih =>
    have hy := restrict_support_region_weaken (c := c) (b' := 2 * c - (2 * g + 1 : ℕ)) le_rfl (by push_cast; omega)
      (relation_var_mem_support_region (ι := ι) (c := c) l)
    have htail : taylorRemainder2 (𝒟.renamedPolynomial l) (X (.inl l.1)) (𝒟.rootCorrection2 k l) ∈
        restrictSupport ℤ (supportRegion c 2 (2 * c - (2 * g + 1 : ℕ))) := by
      rw [taylor_remainder_eq_sum]
      refine Submodule.sum_mem _ fun n _ => ?_
      have hp := restrict_support_region_weaken (a' := 2) (b' := 2 * c) (by push_cast; omega)
        (by push_cast; nlinarith) (pow_mem_support_region ih (n + 2))
      exact restrict_support_region_weaken (by simp) (by push_cast; omega)
        (mul_mem_support_region (𝒟.taylor_coeff_mem_support_region c l (hg.bounded l) (n + 2)) hp)
    refine neg_mem (restrict_support_region_weaken (by simp) ?_
      (mul_mem_support_region (𝒟.inverse_mul_fiber_mem_support_region c hg l) (add_mem hy htail)))
    push_cast
    linarith

private theorem has_expansion_of_sized {g : ℕ} (hg : 𝒟.Bounds19 g) {c : ℕ}
    (hc : 2 * (2 * g + 2 + g * (2 * g + 1)) ≤ c) : HasBoundedPolynomialShifts 𝒟.rel 𝒟.derivativeProduct c := by
  intro N
  refine ⟨𝒟.quotientWittFamily N, fun l m hm => ?_, fun i => ?_⟩
  · unfold quotientWittFamily at hm
    split_ifs at hm with h
    · simp at hm
    obtain ⟨h1, h2⟩ := ((mem_restrictSupport_iff ℤ).1 (𝒟.root_correction_mem_support_region hg ⟨l, h⟩ N)) hm
    have hx : ∑ l', m (.inl l') ≤ m.degree := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
      exact Nat.le_add_right _ _
    rw [← Nat.cast_sum] at h1 h2
    set j := ∑ i, m (.inr (some i))
    refine ⟨by omega, by omega, ?_⟩
    have hcj : 2 * (2 * g + 2 + g * (2 * g + 1)) * j ≤ c * j := Nat.mul_le_mul_right _ hc
    have h3 : (m.degree : ℤ) ≤ (2 * (2 * g + 2 + g * (2 * g + 1)) * j : ℕ) := by
      push_cast at h2 ⊢
      nlinarith
    have h4 : m.degree ≤ 2 * (2 * g + 2 + g * (2 * g + 1)) * j := by exact_mod_cast h3
    omega
  · rw [shifted_relation_eq_eval, rename_relation_eq_eval]
    rcases N with _ | m
    · simp
    have h := witt_root_iterate_eval_mem (𝒟.renamedPolynomial i) (X (.inl i.1)) (X (.inr none) * 𝒟.derivativeProductExcept i)
      (X (.inr (some i))) (I := Ideal.span (Set.range fun i => X (.inr (some i))))
      (Ideal.subset_span ⟨i, rfl⟩) m
    rw [mul_left_comm, 𝒟.derivative_mul_deflated_fiber i] at h
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact h

private theorem relation_bounded {g : ℕ} (hg : 𝒟.Bounds19 g) (l : {l // l ∉ 𝒟.T}) :
    Bounded2 (4 * g + 2) (𝒟.rel l) :=
  bounded_eval_nested_X (hg.bounded l) l.1

private theorem derivative_product_bounded {g : ℕ} (hg : 𝒟.Bounds19 g) : Bounded2 (g * (8 * g + 2)) 𝒟.derivativeProduct := by
  have h := ((polynomial_bound_properties2 ι {l // l ∉ 𝒟.T} (4 * (2 * g) + 2) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ _ fun l _ => bounded_eval_nested_X (univariate_coefficient_bound_derivative7 (hg.bounded l)) l.1).2
  refine (polynomial_bound_properties2 ι ι _ _ 𝒟.derivativeProduct 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hg.card_le) (by omega)

private theorem leading_product_bounded {g : ℕ} (hg : 𝒟.Bounds19 g) : Bounded2 (g * g) 𝒟.lead := by
  have h := ((polynomial_bound_properties2 ι {l // l ∉ 𝒟.T} g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
    fun l _ => (polynomial_bound_properties2 𝒟.T ι g 0 (𝒟.ν l).leadingCoeff 0).2.2.2.2.2.2.2.2.2.1
      ((hg.bounded l).2 _) Subtype.val).2
  refine (polynomial_bound_properties2 ι ι _ _ 𝒟.lead 0).1 ?_ h
  rw [Finset.card_univ]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hg.card_le)

end AlgebraicPresentation

private theorem quadratic_bound_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    8 * g * g + 8 * g + 4 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have auxiliaryBlockCompatibility : ∀ b, b ≤ G b := fun b =>
    (Nat.le_succ_of_le (Nat.le_succ b)).trans ((Nat.le_self_pow (by omega) _).trans (hG b))
  have hIterate2 : G g ≤ G' g := by
    refine le_trans ?_ (hG' g)
    rw [show 99 = 98 + 1 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G g)
  refine le_trans ?_ ((hG g).trans hIterate2)
  rcases g with _ | g
  · norm_num
  have h3 : (g + 1 + 2) ^ 3 ≤ (g + 1 + 2) ^ (g + 1 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 8 * (g + 1) * (g + 1) + 8 * (g + 1) + 4 ≤ (g + 1 + 2) ^ 3 := by
    ring_nf
    nlinarith [sq_nonneg g]
  exact h4.trans h3

theorem effective_expansion_of_lift : descentBoundsFromLift := by
  intro G G' hL ι _ _ 𝒟 g hg
  have hB := quadratic_bound_le_lift hL g
  refine ⟨𝒟.has_expansion_of_sized hg (by nlinarith), fun l => ?_, ?_, ?_⟩
  · exact (polynomial_bound_properties2 ι ι _ _ (𝒟.rel l) 0).1 (by nlinarith) (𝒟.relation_bounded hg l)
  · exact (polynomial_bound_properties2 ι ι _ _ 𝒟.derivativeProduct 0).1 (by nlinarith) (𝒟.derivative_product_bounded hg)
  · exact (polynomial_bound_properties2 ι ι _ _ 𝒟.lead 0).1 (by nlinarith) (𝒟.leading_product_bounded hg)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta

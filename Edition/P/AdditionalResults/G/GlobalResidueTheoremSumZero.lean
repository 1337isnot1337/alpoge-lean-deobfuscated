/- Reading edition
Proves that only finitely many residues of a differential are nonzero and that their sum
is zero, by reducing to the rational subfield and using partial fraction decompositions of
rational functions.
-/

module
public import P.AdditionalResults.P.PlaceSumsOverSimpleFieldFibers
public import P.AdditionalResults.R.ResiduesOfPowersInRationalField

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField Polynomial
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

private theorem residue_support_subset_divisors {x : F} (hx : isSeparatingParameter k x) (h : F) :
    {P : Place2 k F | localBallFamily k x P h ≠ 0} ⊆
      Function.support (principalDivisorOfFunction k h) ∪ Function.support (differentialDivisor k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply residue_zero_of_regular hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← Place2.order_nonneg_iff_valuation_le_one2, ← principal_divisor_apply, hnot.1]
  · rw [← Place2.order_nonneg_iff_valuation_le_one2]
    have e := differential_divisor_apply hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem residue_support_finite {x : F} (hx : isSeparatingParameter k x) (h : F) :
    {P : Place2 k F | localBallFamily k x P h ≠ 0}.Finite :=
  (Set.Finite.union (principalDivisorOfFunction k h).hasFiniteSupport (differentialDivisor k x).hasFiniteSupport).subset
    (residue_support_subset_divisors hx h)

private theorem finsum_residue_add {x : F} (hx : isSeparatingParameter k x) (g h : F) :
    ∑ᶠ P : Place2 k F, localBallFamily k x P (g + h) =
      ∑ᶠ P : Place2 k F, localBallFamily k x P g + ∑ᶠ P : Place2 k F, localBallFamily k x P h := by
  simp_rw [localBallFamily_add hx]
  exact finsum_add_distrib (residue_support_finite hx g) (residue_support_finite hx h)

private theorem finsum_residue_const_mul {x : F} (hx : isSeparatingParameter k x) (a : k) (h : F) :
    ∑ᶠ P : Place2 k F, localBallFamily k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : Place2 k F, localBallFamily k x P h := by
  simp_rw [residue_const_mul hx]
  exact (mul_finsum _ _).symm

private theorem finsum_residue_zpow_eq_zero {t : F} (ht : isSeparatingParameter k t) (n : ℤ) :
    ∑ᶠ P : Place2 k F, localBallFamily k t P (t ^ n) = 0 := by
  have hTNeZero : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : Place2 k F, localBallFamily k t P (t ^ (-1 : ℤ)) = ((principalDivisorOfFunction k t P : ℤ) : k) := by
      intro P
      rw [principal_divisor_apply, ← residue_log_deriv_eq_order ht P hTNeZero, deriv_self_of_separating ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (principalDivisorOfFunction k t).support), ← Int.cast_sum]
    · have := degree_principal_divisor (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.ord2 t) 0 with hlt | htLe
  · rw [residue_zpow_at_pole ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.ord2 t
  · apply residue_zero_of_regular ht
    rw [map_mul]
    refine mul_le_one' ?_ (uniformizer_deriv_preserves_integral P ((Place2.order_nonneg_iff_valuation_le_one2 P t).1 htLe))
    rw [← Place2.order_nonneg_iff_valuation_le_one2, Place2.order_zpow2]
    exact hreg
  have hpos : 0 < P.ord2 t := by
    rcases htLe.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') htLe)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, residue_inv_shift_pow_at_zero ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem finsum_residue_shift_zpow_eq_zero {x : F} (hx : isSeparatingParameter k x) (c : k) (n : ℤ) :
    ∑ᶠ P : Place2 k F, localBallFamily k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with htDef
  have hdt : derivWithRespectTo k x t = 1 := by
    rw [htDef, map_sub, deriv_self_of_separating hx, Derivation.map_algebraMap, sub_zero]
  have ht : isSeparatingParameter k t := (separating_iff_deriv_ne_zero hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : derivWithRespectTo k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [htDef, sub_add_cancel]
    rw [this, map_add, deriv_self_of_separating ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : Place2 k F, localBallFamily k x P (t ^ n) = localBallFamily k t P (t ^ n) := fun P => by
    rw [residue_change_parameter ht hx P, hdx, mul_one]
  simp_rw [e]
  exact finsum_residue_zpow_eq_zero ht n

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem separating_sub_const_ne_zero {x : F} (hx : isSeparatingParameter k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem finsum_residue_aeval_eq_zero {x : F} (hx : isSeparatingParameter k x) (B : k[X]) :
    ∑ᶠ P : Place2 k F, localBallFamily k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, finsum_residue_add hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, finsum_residue_const_mul hx, finsum_residue_shift_zpow_eq_zero hx, mul_zero]

private theorem finsum_residue_div_shift_pow_zero {x : F} (hx : isSeparatingParameter k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : Place2 k F, localBallFamily k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact finsum_residue_aeval_eq_zero hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have hNonzero := separating_sub_const_ne_zero hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, finsum_residue_add hx, ih, finsum_residue_const_mul hx, finsum_residue_shift_zpow_eq_zero hx,
      mul_zero, add_zero]

private theorem finsum_residue_div_aeval_zero {x : F} (hx : isSeparatingParameter k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : Place2 k F, localBallFamily k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      finsum_residue_const_mul hx, finsum_residue_aeval_eq_zero hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases hDegZero3 : q.natDegree = 0
    · exact ih q (by omega) p
    have hQNeZero : q ≠ 0 := by
      rintro rfl
      exact hDegZero3 natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => hDegZero3 (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, hQFactorization, hLinearNotDvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hQNeZero c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos hQNeZero).2 hc
    have hRNeZero2 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQFactorization
      exact hQNeZero hQFactorization
    have hRDegreeLe : R.natDegree ≤ n := by
      have hDegreeEq := congrArg natDegree hQFactorization
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hRNeZero2, natDegree_pow,
        natDegree_X_sub_C] at hDegreeEq
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 hLinearNotDvd).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have hNonzero := pow_ne_zero (rootMultiplicity c q) (separating_sub_const_ne_zero hx c)
    have hAevalRNeZero : aeval x R ≠ 0 := fun e => hx.1 ⟨R, hRNeZero2, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [hQFactorization]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ hAevalRNeZero hNonzero, div_eq_div_iff (mul_ne_zero hNonzero hAevalRNeZero) (mul_ne_zero hAevalRNeZero hNonzero)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, finsum_residue_add hx, ih R hRDegreeLe, finsum_residue_div_shift_pow_zero hx, add_zero]

private theorem finsum_residue_simple_subfield_zero {x : F} (hx : isSeparatingParameter k x) (g : k⟮x⟯) :
    let _ : hasGraphSizeBound k k⟮x⟯ := simple_subfield_is_function_field (k := k) hx
    ∑ᶠ b : Place2 k k⟮x⟯, localBallFamily k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : hasGraphSizeBound k k⟮x⟯ := simple_subfield_is_function_field (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact finsum_residue_div_aeval_zero (adjoin_simple_gen_is_separating hx) _ s le_rfl r

private theorem finsum_eq_finsum_fibers {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

theorem finsum_localBall_eq_zero {x : F} (hx : isSeparatingParameter k x) (h : F) :
    ∑ᶠ P : Place2 k F, localBallFamily k x P h = 0 := by
  let _ : hasGraphSizeBound k k⟮x⟯ := simple_subfield_is_function_field (k := k) hx
  rw [finsum_eq_finsum_fibers _ (simpleSubfieldInclusion x).upper_companion (residue_support_finite hx h)]
  refine (finsum_congr fun b => place_sum_over_base_fiber hx h b).trans ?_
  exact finsum_residue_simple_subfield_zero hx _

end FunctionFields

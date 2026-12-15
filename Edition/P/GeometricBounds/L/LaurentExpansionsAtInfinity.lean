/- Reading edition
Develops order and coefficient facts for Laurent series in the inverse variable, including
truncation by polynomials, and builds the valuation subring pulled back along a Laurent
embedding, then assembles a derivation input statement.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace HyperellipticGenus

variable {k : Type} [Field k]

theorem order_eq_of_first_nonzero_coeff2 {s : k⸨X⸩} {m : ℤ} (hm : s.coeff m ≠ 0) (hlt : ∀ n < m, s.coeff n = 0) :
    s.order = m := by
  have hs : s ≠ 0 := by rintro rfl; simp at hm
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  rw [not_le] at h
  exact hs (HahnSeries.coeff_order_eq_zero.1 (hlt _ h))

theorem eq_zero_or_one_le_order {s : k⸨X⸩} (hs : ∀ n ≤ 0, s.coeff n = 0) : s = 0 ∨ 1 ≤ s.order := by
  by_cases h : s = 0
  · exact Or.inl h
  · right
    by_contra h'
    rw [not_le] at h'
    exact h (HahnSeries.coeff_order_eq_zero.1 (hs _ (by omega)))

theorem coeff_aeval_inv_variable (q : k[X]) (n : ℤ) :
    (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff n =
      if n ≤ 0 then q.coeff (-n).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i r =>
    rw [aeval_monomial, HahnSeries.single_pow, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, coeff_monomial]
    simp only [smul_neg, nsmul_eq_mul, mul_one, one_pow, smul_eq_mul]
    by_cases h1 : n = -(i : ℤ)
    · subst h1
      simp
    · simp only [h1, ↓reduceIte, mul_zero]
      by_cases h2 : n ≤ 0
      · have h3 : i ≠ (-n).toNat := by omega
        simp [h2, h3]
      · simp [h2]

theorem order_aeval_inv_variable {q : k[X]} (hq : q ≠ 0) :
    aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q ≠ 0 ∧
      (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).order = -(q.natDegree : ℤ) := by
  have hc : (aeval (HahnSeries.single (-1 : ℤ) (1 : k)) q).coeff (-(q.natDegree : ℤ)) ≠ 0 := by
    have h0 : -(q.natDegree : ℤ) ≤ 0 := by omega
    simp only [coeff_aeval_inv_variable, h0, ↓reduceIte]
    simpa using hq
  refine ⟨fun h => by rw [h] at hc; simp at hc, order_eq_of_first_nonzero_coeff2 hc fun n hn => ?_⟩
  rw [coeff_aeval_inv_variable]
  split_ifs with h
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

theorem exists_polynomial_matching_nonpos_coeffs (s : k⸨X⸩) (M : ℕ) (hs : ∀ n < -(M : ℤ), s.coeff n = 0) :
    ∃ P : k[X], ∀ n ≤ 0, (s - aeval (HahnSeries.single (-1 : ℤ) (1 : k)) P).coeff n = 0 := by
  refine ⟨∑ i ∈ Finset.range (M + 1), monomial i (s.coeff (-(i : ℤ))), fun n hn => ?_⟩
  rw [HahnSeries.coeff_sub, coeff_aeval_inv_variable, finsetSum_coeff]
  simp only [hn, ↓reduceIte, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · have : -(((-n).toNat : ℕ) : ℤ) = n := by omega
    rw [this, sub_self]
  · rw [Finset.mem_range] at h
    rw [hs n (by omega), sub_zero]

theorem order_add_of_neg_order {a b : k⸨X⸩} (ha : ∀ n < 0, a.coeff n = 0) (hb : b ≠ 0) (hbo : b.order < 0) :
    (a + b).order = b.order := by
  refine order_eq_of_first_nonzero_coeff2 ?_ fun n hn => ?_
  · rw [HahnSeries.coeff_add, ha _ hbo, zero_add]
    exact mt HahnSeries.coeff_order_eq_zero.1 hb
  · rw [HahnSeries.coeff_add, ha _ (by omega), HahnSeries.coeff_eq_zero_of_lt_order hn, add_zero]

def nonnegOrderSubring : Subring k⸨X⸩ where
  carrier := {s | 0 ≤ s.order}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    by_cases h : a + b = 0
    · simp [h]
    · exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  mul_mem' := by
    intro a b ha hb
    by_cases h1 : a = 0
    · simp [h1]
    by_cases h2 : b = 0
    · simp [h2]
    show 0 ≤ (a * b).order
    rw [HahnSeries.order_mul h1 h2]
    exact add_nonneg ha hb
  neg_mem' := by
    intro a ha
    show 0 ≤ (-a).order
    rw [HahnSeries.order_neg]
    exact ha

def orderValuationSubring2 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K where
  toSubring := (nonnegOrderSubring (k := k)).comap j.toRingHom
  mem_or_inv_mem' := by
    intro f
    by_cases h : 0 ≤ (j f).order
    · exact Or.inl h
    · right
      rw [not_le] at h
      have hf : j f ≠ 0 := by
        intro h0
        rw [h0, HahnSeries.order_zero] at h
        exact lt_irrefl _ h
      show 0 ≤ (j.toRingHom f⁻¹).order
      change 0 ≤ (j f⁻¹).order
      rw [map_inv₀]
      have := HahnSeries.order_mul hf (inv_ne_zero hf)
      rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at this
      omega

theorem mem_fractionValuationSubring_iff {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    f ∈ orderValuationSubring2 j ↔ 0 ≤ (j f).order := Iff.rfl

end HyperellipticGenus

theorem derivation_input_holds : GenusFromCurveInputs := by
  intro E curveInput periodPoints rev k K _ _ _ _ g G x y hG hH
  classical
  obtain ⟨h2, hsep, hGProp, c, hc⟩ := id hG
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    simp at hGProp
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, leadingCoeff_eq_zero] at hc
    exact hGNeZero hc
  have hDegPos : 0 < G.natDegree := by omega
  obtain ⟨hRev2, hFinrank, hEntropyBound⟩ := rev k K g G hG
  have hHReal := hEntropyBound x y hH
  have hEvalZero : (reflect (2 * g + 2) G).eval 0 = c * c := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega), Nat.sub_zero, ← hGProp, ← hc]
    rfl
  obtain ⟨jp, hPosRange, hPosOrder, hPosCoeff, -⟩ :=
    periodPoints k K _ _ _ h2 hRev2 hFinrank hHReal 0 c hc0 (by rw [hEvalZero]; ring)
  obtain ⟨laurentMap, hPrevRange, hNegOrder, hNegCoeff, -⟩ :=
    periodPoints k K _ _ _ h2 hRev2 hFinrank hHReal 0 (-c) (neg_ne_zero.mpr hc0) (by rw [hEvalZero]; ring)
  set T : k⸨X⸩ := HahnSeries.single (-1 : ℤ) 1 with hT
  have hx0 : x ≠ 0 := fun h => hH.1 (h ▸ isAlgebraic_zero)
  have hSingleMulT : (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) * T = 1 := by
    rw [hT, HahnSeries.single_mul_single]
    simp
  have jx : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 → j x = T := by
    intro j hj
    rw [map_zero, zero_add] at hj
    have h1 : j x * j x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    rw [hj] at h1
    calc j x = j x * (HahnSeries.single 1 1 * T) := by rw [hSingleMulT, mul_one]
      _ = T := by rw [← mul_assoc, h1, one_mul]
  have hjpX := jx jp hPosRange
  have hjmX := jx laurentMap hPrevRange
  have hMapAeval4 : ∀ j : K →ₐ[k] k⸨X⸩, j x = T → ∀ p : k[X], j (aeval x p) = aeval T p := by
    intro j h p
    rw [← Polynomial.aeval_algHom_apply, h]
  set y' := y / x ^ (g + 1) with hy'
  have hyFactor : y = x ^ (g + 1) * y' := by
    rw [hy']
    field_simp
  have hsq : ∀ j : K →ₐ[k] k⸨X⸩, j x⁻¹ = algebraMap k _ 0 + HahnSeries.single 1 1 →
      j y' ^ 2 = aeval (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) (reflect (2 * g + 2) G) := by
    intro j hj
    rw [← map_pow, hHReal.2.1, ← Polynomial.aeval_algHom_apply, hj, map_zero, zero_add]
  have hJpNeg : jp y' = -laurentMap y' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq jp hPosRange).trans (hsq laurentMap hPrevRange).symm) with h | h
    · exfalso
      have h' := congrArg (fun s : k⸨X⸩ => s.coeff 0) h
      simp only [hPosCoeff, hNegCoeff] at h'
      have hTwoCZero : (2 : k) * c = 0 := by linear_combination h'
      rcases mul_eq_zero.mp hTwoCZero with h3 | h3
      · exact h2 h3
      · exact hc0 h3
    · exact h
  have hjmY : laurentMap y = T ^ (g + 1) * laurentMap y' := by rw [hyFactor, map_mul, map_pow, hjmX]
  have eval_homogeneous_rel : jp y = -laurentMap y := by rw [hjmY, hyFactor, map_mul, map_pow, hjpX, hJpNeg, mul_neg]
  have hjmYPrimeNe : laurentMap y' ≠ 0 := by
    intro h
    rw [h] at hNegCoeff
    simp only [HahnSeries.coeff_zero] at hNegCoeff
    exact hc0 (neg_eq_zero.mp hNegCoeff.symm)
  have hTNe : T ≠ 0 := by simp [hT]
  have hTOrder : T.order = -1 := HahnSeries.order_single one_ne_zero
  have hImgYNe : laurentMap y ≠ 0 := by
    rw [hjmY]
    exact mul_ne_zero (pow_ne_zero _ hTNe) hjmYPrimeNe
  have hImgYOrder : (laurentMap y).order = -((g : ℤ) + 1) := by
    rw [hjmY, HahnSeries.order_mul (pow_ne_zero _ hTNe) hjmYPrimeNe, HahnSeries.order_pow, hTOrder, hNegOrder]
    simp
  have hjmInj : Function.Injective laurentMap := laurentMap.toRingHom.injective
  have hjpInj : Function.Injective jp := jp.toRingHom.injective
  obtain ⟨-, -, hrep⟩ := curveInput k K G x y h2 hsep hDegPos hH
  let S := Algebra.adjoin k {x}
  let IC := integralClosure S K
  let V := HyperellipticGenus.orderValuationSubring2 laurentMap
  let valSubalg : Subalgebra k K :=
    { toSubsemiring := V.toSubring.toSubsemiring
      algebraMap_mem' := fun a => by
        show 0 ≤ (laurentMap (algebraMap k K a)).order
        rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] }
  let R : Subalgebra k K := IC.restrictScalars k ⊓ valSubalg
  have hMemR : ∀ f, f ∈ R ↔ IsIntegral S f ∧ 0 ≤ (laurentMap f).order := fun f => Iff.rfl
  have hjmEval : ∀ p q : k[X], laurentMap (aeval x p + aeval x q * y) = aeval T p + aeval T q * laurentMap y := by
    intro p q
    rw [map_add, map_mul, hMapAeval4 laurentMap hjmX, hMapAeval4 laurentMap hjmX]
  have hjpEval : ∀ p q : k[X], jp (aeval x p + aeval x q * y) =
      laurentMap (aeval x p + aeval x q * y) + HahnSeries.C (-2 : k) * (aeval T q * laurentMap y) := by
    intro p q
    rw [hjmEval, map_add, map_mul, hMapAeval4 jp hjpX, hMapAeval4 jp hjpX, eval_homogeneous_rel]
    simp only [map_neg, map_ofNat]
    ring
  have hC : (HahnSeries.C (-2 : k) : k⸨X⸩) ≠ 0 := by
    intro h
    rw [map_eq_zero_iff _ HahnSeries.C_injective, neg_eq_zero] at h
    exact h2 h
  have hOrderCancellation : ∀ p q : k[X], q ≠ 0 → 0 ≤ (laurentMap (aeval x p + aeval x q * y)).order →
      (jp (aeval x p + aeval x q * y)).order = -((q.natDegree : ℤ) + g + 1) := by
    intro p q hq hV
    obtain ⟨hOrderBound14, hQ⟩ := HyperellipticGenus.order_aeval_inv_variable hq
    have hB0 : HahnSeries.C (-2 : k) * (aeval T q * laurentMap y) ≠ 0 :=
      mul_ne_zero hC (mul_ne_zero hOrderBound14 hImgYNe)
    have hOrderEq : (HahnSeries.C (-2 : k) * (aeval T q * laurentMap y)).order =
        -((q.natDegree : ℤ) + g + 1) := by
      rw [HahnSeries.order_mul hC (mul_ne_zero hOrderBound14 hImgYNe), HahnSeries.order_mul hOrderBound14 hImgYNe,
        HahnSeries.order_C, hQ, hImgYOrder]
      ring
    rw [hjpEval, HyperellipticGenus.order_add_of_neg_order (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order
      (by omega)) hB0 (by rw [hOrderEq]; omega), hOrderEq]
  have hOrderDichotomy : ∀ f ∈ R, (jp f).order = 0 ∨ (jp f).order ≤ -((g : ℤ) + 1) := by
    intro f hf
    obtain ⟨hI, hV⟩ := (hMemR f).1 hf
    obtain ⟨p, q, rfl⟩ := ((hrep f).2).1 hI
    by_cases hq : q = 0
    · left
      subst hq
      rw [hjpEval, hjmEval] at *
      simp only [map_zero, zero_mul, mul_zero, add_zero] at hV ⊢
      refine le_antisymm ?_ hV
      by_cases hp : p = 0
      · simp [hp]
      · rw [(HyperellipticGenus.order_aeval_inv_variable hp).2]
        omega
    · right
      rw [hOrderCancellation p q hq hV]
      omega
  have hu : ∀ i : ℕ, ∃ u ∈ R, (jp u).order = -((i : ℤ) + g + 1) ∧ u ≠ 0 ∧
      ∀ n ≤ 0, (laurentMap u).coeff n = 0 := by
    intro i
    have hXPowNe : (X ^ i : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    obtain ⟨hOrderBound14, hQ⟩ := HyperellipticGenus.order_aeval_inv_variable hXPowNe
    have hs : ∀ n < -((i + g + 1 : ℕ) : ℤ), (aeval T (X ^ i : k[X]) * laurentMap y).coeff n = 0 := by
      intro n hn
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hOrderBound14 hImgYNe, hQ, natDegree_X_pow, hImgYOrder]
      push_cast at hn
      omega
    obtain ⟨P, hP⟩ := HyperellipticGenus.exists_polynomial_matching_nonpos_coeffs _ _ hs
    have hjmMonomialEval : laurentMap (aeval x (-P) + aeval x (X ^ i : k[X]) * y) =
        aeval T (X ^ i : k[X]) * laurentMap y - aeval T P := by
      rw [hjmEval, map_neg]
      ring
    have hCoeffNonpos : ∀ n ≤ 0, (laurentMap (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).coeff n = 0 := by
      rw [hjmMonomialEval]
      exact hP
    have hV : 0 ≤ (laurentMap (aeval x (-P) + aeval x (X ^ i : k[X]) * y)).order := by
      rcases HyperellipticGenus.eq_zero_or_one_le_order hCoeffNonpos with h | h
      · rw [h, HahnSeries.order_zero]
      · omega
    have ho := hOrderCancellation (-P) (X ^ i) hXPowNe hV
    rw [natDegree_X_pow] at ho
    refine ⟨_, (hMemR _).2 ⟨(hrep _).2.2 ⟨-P, X ^ i, rfl⟩, hV⟩, ho, ?_, hCoeffNonpos⟩
    intro h0
    rw [h0, map_zero, HahnSeries.order_zero] at ho
    omega
  obtain ⟨u, huMem, -, hu0, huOrder⟩ := hu 0
  have hImgUNe : laurentMap u ≠ 0 := fun h => hu0 (hjmInj (h.trans (map_zero laurentMap).symm))
  have hu1 : 1 ≤ (laurentMap u).order := (HyperellipticGenus.eq_zero_or_one_le_order huOrder).resolve_left hImgUNe
  have hPowMulMem : ∀ z : K, IsIntegral S z → ∃ N : ℕ, u ^ N * z ∈ R := by
    intro z hz
    refine ⟨(-(laurentMap z).order).toNat, (hMemR _).2 ⟨(((hMemR u).1 huMem).1.pow _).mul hz, ?_⟩⟩
    by_cases hzZero10 : z = 0
    · simp [hzZero10]
    have hImgZNe : laurentMap z ≠ 0 := fun h => hzZero10 (hjmInj (h.trans (map_zero laurentMap).symm))
    rw [map_mul, map_pow, HahnSeries.order_mul (pow_ne_zero _ hImgUNe) hImgZNe, HahnSeries.order_pow,
      nsmul_eq_mul]
    have hN := Int.self_le_toNat (-(laurentMap z).order)
    nlinarith
  have hClearDenom : ∀ f : K, ∃ c ∈ R, c ≠ 0 ∧ c * f ∈ R := by
    intro f
    obtain ⟨p, q, s, hs0, hfRep⟩ := (hrep f).1
    have hSIntegral : IsIntegral S (aeval x s) := (hrep _).2.2 ⟨s, 0, by simp⟩
    have hfI : IsIntegral S (f * aeval x s) := (hrep _).2.2 ⟨p, q, hfRep⟩
    obtain ⟨expN, h1⟩ := hPowMulMem _ hSIntegral
    obtain ⟨N2, h2'⟩ := hPowMulMem _ hfI
    have hSNe : aeval x s ≠ 0 := fun h => hH.1 ⟨s, hs0, h⟩
    refine ⟨u ^ (expN + N2) * aeval x s, ?_, ?_, ?_⟩
    · have : u ^ (expN + N2) * aeval x s = u ^ N2 * (u ^ expN * aeval x s) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem huMem _) h1
    · exact mul_ne_zero (pow_ne_zero _ hu0) hSNe
    · have : u ^ (expN + N2) * aeval x s * f = u ^ expN * (u ^ N2 * (f * aeval x s)) := by ring
      rw [this]
      exact R.mul_mem (R.pow_mem huMem _) h2'
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨c, hc, hc0, hcz⟩ := hClearDenom z
    refine ⟨⟨c * z, hcz⟩, ⟨c, hc⟩, ?_⟩
    change z = c * z / c
    field_simp
  have hIntClosed : IsIntegrallyClosed R := by
    rw [isIntegrallyClosed_iff K]
    intro z hz
    have hzV : IsIntegral V z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom V
        fun r => ((hMemR r.1).1 r.2).2) (RingHom.id K) (by ext; rfl) hz
    have hzI : IsIntegral IC z :=
      IsIntegral.map_of_comp_eq (RingHom.codRestrict (R.val : R →ₐ[k] K).toRingHom IC
        fun r => ((hMemR r.1).1 r.2).1) (RingHom.id K) (by ext; rfl) hz
    have hzIntegral : IsIntegral S z := isIntegral_trans (A := IC) z hzI
    obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff K).1 (inferInstance : IsIntegrallyClosed V) hzV
    have hOrderNonneg3 : 0 ≤ (laurentMap z).order := by
      rw [← hw]
      exact w.2
    exact ⟨⟨z, (hMemR z).2 ⟨hzIntegral, hOrderNonneg3⟩⟩, rfl⟩
  let A : Subalgebra k k⸨X⸩ := R.map jp
  have hA : ∀ f ∈ A, f.order = 0 ∨ f.order ≤ -((g : ℤ) + 1) := by
    rintro f ⟨r, hr, rfl⟩
    exact hOrderDichotomy r hr
  refine (E.riemann_roch_genus_realization k K g jp A ⟨fun f hf => ?_, ?_⟩
    (IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R jp hjpInj).toRingEquiv)
    ⟨?_, fun f => ?_⟩).1
  · rcases hA f hf with h | h <;> omega
  · have hGapSet : {n : ℕ | ∀ f ∈ A, f.order ≠ -n} = (Finset.Icc 1 g : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · intro h
        constructor
        · by_contra h0
          have hn : n = 0 := by omega
          apply h 1 A.one_mem
          simp [hn]
        · by_contra hn
          obtain ⟨v, hvMem, hvo, -⟩ := hu (n - (g + 1))
          apply h (jp v) ⟨v, hvMem, rfl⟩
          rw [hvo]
          omega
      · rintro ⟨h1, h2⟩ f hf
        rcases hA f hf with h | h <;> omega
    rw [hGapSet, Set.encard_coe_eq_coe_finsetCard]
    simp
  · rintro _ ⟨r, -, rfl⟩
    exact ⟨r, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := hClearDenom f
    refine ⟨jp c, ⟨c, hc, rfl⟩, fun h => hc0 (hjpInj (h.trans (map_zero jp).symm)), ?_⟩
    rw [← map_mul]
    exact ⟨c * f, hcf, rfl⟩

end ArithmeticCore.MilnorWood2.Algebra3

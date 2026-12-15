/- Reading edition
Classifies places of the rational function field k(X) by computing orders of linear
polynomials X − a, showing each place is either a finite place at some a or the infinite
place.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open Polynomial

variable {k : Type} [Field k]

private theorem algebraMap_X_sub_C2 (a : k) :
    algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - algebraMap k (RatFunc k) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem polynomial_algebra_map_ne_zero {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

private theorem ratFunc_X_sub_ne_zero (a : k) : RatFunc.X - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [← algebraMap_X_sub_C2]
  exact polynomial_algebra_map_ne_zero (X_sub_C_ne_zero a)

private theorem order_const_add_of_pos (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) {F : Type} [Field F]
    [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F) {c : k} (hc : c ≠ 0) {v : F} (hWitness : P.OrderAtLeast3 1 v) :
    P.order3 (algebraMap k F c + v) = 0 := by
  have h0 : P.OrderAtLeast3 0 (algebraMap k F c + v) :=
    hA k F P 0 _ _ (P.ordGe_zero_algebraMap hC c) (P.bounded_mono232 (by norm_num) hWitness)
  have hNonzero : algebraMap k F c + v ≠ 0 := by
    intro h
    have hcEqNegV : algebraMap k F c = -v := eq_neg_of_add_eq_zero_left h
    apply hc
    apply P.eq_zero_of_const_upperTail_one hC
    rw [hcEqNegV]
    exact P.bounded_neg7 hM hWitness
  rcases h0 with h | h
  · exact absurd h hNonzero
  by_contra h1
  have hPMem : P.OrderAtLeast3 1 (algebraMap k F c + v) := Or.inr (by omega)
  have hsub := P.bounded_sub8 hM hA hPMem hWitness
  rw [add_sub_cancel_right] at hsub
  exact hc (P.eq_zero_of_const_upperTail_one hC hsub)

private theorem exists_order_one (hD : PlaceRingIsDVR) {F : Type} [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (P : Place5 k F) : ∃ z : F, P.order3 z = 1 := by
  have := hD k F P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨(ϖ : F), ?_⟩
  have hmem : (ϖ : F) ∈ P.R := ϖ.2
  unfold Place5.order3
  simp only [hmem, ↓reduceIte]
  unfold Place5.idealOrder2
  have hS : {n : ℕ | ∃ h : (ϖ : F) ∈ P.R, (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}
      ⊆ {n | n ≤ 1} := by
    rintro n ⟨_, hn⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal P.R) ^ 2 := Ideal.pow_le_pow_right hlt hn
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have hMulEq : ϖ * (ϖ * r) = ϖ * 1 := by rw [mul_one, ← mul_assoc, ← pow_two]; exact hr.symm
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hϖ.ne_zero hMulEq))
  have h1 : 1 ∈ {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
    ⟨hmem, by rw [pow_one, hmax]; exact Ideal.mem_span_singleton_self ϖ⟩
  have hsup : sSup {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun n hn => hS hn) (le_csSup ⟨1, fun n hn => hS hn⟩ h1)
  rw [hsup]
  rfl

section Rat

variable [IsCurveFunctionField k (RatFunc k)]

private theorem order_prod_linear_factors (hM : OrderMul) (P : Place5 k (RatFunc k)) (s : Multiset k) :
    P.order3 (algebraMap k[X] (RatFunc k) ((s.map fun a => X - C a).prod)) =
      (s.map fun a => P.order3 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [P.order_one13 hM]
  | cons a s ih =>
    have hs : (s.map fun a => X - C a).prod ≠ 0 :=
      Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      hM k _ P _ _ (polynomial_algebra_map_ne_zero (X_sub_C_ne_zero a)) (polynomial_algebra_map_ne_zero hs),
      algebraMap_X_sub_C2, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem order_eq_num_sub_denom (hM : OrderMul) (P : Place5 k (RatFunc k)) {f : RatFunc k}
    (hf : f ≠ 0) : P.order3 f = P.order3 (algebraMap k[X] (RatFunc k) f.num) -
      P.order3 (algebraMap k[X] (RatFunc k) f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact P.order_div9 hM (polynomial_algebra_map_ne_zero (RatFunc.num_ne_zero hf))
    (polynomial_algebra_map_ne_zero (RatFunc.denom_ne_zero f))

variable [IsAlgClosed k]

private theorem order_poly_eq_sum_roots (hM : OrderMul) (hC : orderConstZero) (P : Place5 k (RatFunc k)) {p : k[X]}
    (hp : p ≠ 0) : P.order3 (algebraMap k[X] (RatFunc k) p) =
      (p.roots.map fun a => P.order3 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  have hs : (p.roots.map fun a => X - C a).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [map_mul, hM k _ P _ _ (polynomial_algebra_map_ne_zero (C_ne_zero.mpr hl)) (polynomial_algebra_map_ne_zero hs),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hC k _ P _ hl, zero_add,
    order_prod_linear_factors hM P]

private theorem dvd_order_of_dvd_linear (hM : OrderMul) (hC : orderConstZero) (P : Place5 k (RatFunc k)) (d : ℤ)
    (hd : ∀ a : k, d ∣ P.order3 (RatFunc.X - algebraMap k (RatFunc k) a)) {f : RatFunc k}
    (hf : f ≠ 0) : d ∣ P.order3 f := by
  have hsum : ∀ s : Multiset k,
      d ∣ (s.map fun a => P.order3 (RatFunc.X - algebraMap k (RatFunc k) a)).sum := fun s =>
    Multiset.dvd_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hd a
  rw [order_eq_num_sub_denom hM P hf, order_poly_eq_sum_roots hM hC P (RatFunc.num_ne_zero hf),
    order_poly_eq_sum_roots hM hC P (RatFunc.denom_ne_zero f)]
  exact dvd_sub (hsum _) (hsum _)

private theorem place_ext_of_linear_orders (hM : OrderMul) (hC : orderConstZero) (hR : memRingIffUpperTail)
    (P Q : Place5 k (RatFunc k))
    (h : ∀ a : k, P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) =
      Q.order3 (RatFunc.X - algebraMap k (RatFunc k) a)) : P = Q := by
  have hValEq : ∀ f : RatFunc k, f ≠ 0 → P.order3 f = Q.order3 f := by
    intro f hf
    rw [order_eq_num_sub_denom hM P hf, order_eq_num_sub_denom hM Q hf,
      order_poly_eq_sum_roots hM hC P (RatFunc.num_ne_zero hf),
      order_poly_eq_sum_roots hM hC P (RatFunc.denom_ne_zero f),
      order_poly_eq_sum_roots hM hC Q (RatFunc.num_ne_zero hf),
      order_poly_eq_sum_roots hM hC Q (RatFunc.denom_ne_zero f)]
    simp only [h]
  apply Place5.ext_of_valuation_subring_eq
  ext f
  rw [hR k _ P, hR k _ Q]
  by_cases hf : f = 0
  · exact ⟨fun _ => Or.inl hf, fun _ => Or.inl hf⟩
  rw [P.upperTail_iff_of_ne_zero hf, Q.upperTail_iff_of_ne_zero hf, hValEq f hf]

private theorem linear_orders_finite_or_infinite (hD : PlaceRingIsDVR) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hR : memRingIffUpperTail) (P : Place5 k (RatFunc k)) :
    (∃ a : k, ∀ b : k, P.order3 (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0) ∨
      ∀ b : k, P.order3 (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  obtain ⟨z, hz⟩ := exists_order_one hD P
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    rw [P.valuation_order_zero] at hz
    exact absurd hz (by norm_num)
  by_cases hX : P.OrderAtLeast3 0 (RatFunc.X : RatFunc k)
  · left
    have hnn : ∀ b : k, 0 ≤ P.order3 (RatFunc.X - algebraMap k (RatFunc k) b) := fun b => by
      rcases P.bounded_sub8 hM hA hX (P.ordGe_zero_algebraMap hC b) with h | h
      · exact absurd h (ratFunc_X_sub_ne_zero b)
      · exact h
    have hex : ∃ a : k, P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := by
      by_contra hParamShift
      push Not at hParamShift
      apply P.ne_top
      rw [eq_top_iff]
      intro f _
      rw [hR k _ P]
      by_cases hf : f = 0
      · exact Or.inl hf
      have h0 := dvd_order_of_dvd_linear hM hC P 0 (fun a => by rw [hParamShift a]) hf
      rw [zero_dvd_iff] at h0
      exact Or.inr h0.ge
    obtain ⟨a, ha⟩ := hex
    have hpos : 1 ≤ P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) := by
      have := hnn a
      omega
    have hValZeroLinear : ∀ b : k, b ≠ a → P.order3 (RatFunc.X - algebraMap k (RatFunc k) b) = 0 := by
      intro b hb
      have heq : RatFunc.X - algebraMap k (RatFunc k) b =
          algebraMap k (RatFunc k) (a - b) + (RatFunc.X - algebraMap k (RatFunc k) a) := by
        rw [map_sub]
        ring
      rw [heq]
      exact order_const_add_of_pos hM hA hC P (sub_ne_zero.mpr (Ne.symm hb)) (Or.inr hpos)
    have hdvd : P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) ∣ P.order3 z := by
      refine dvd_order_of_dvd_linear hM hC P _ (fun b => ?_) hZNeZero
      by_cases hb : b = a
      · rw [hb]
      · rw [hValZeroLinear b hb]
        exact dvd_zero _
    rw [hz] at hdvd
    have h1 : P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) = 1 :=
      le_antisymm (Int.le_of_dvd one_pos hdvd) hpos
    refine ⟨a, fun b => ?_⟩
    split_ifs with hb
    · rw [hb, h1]
    · exact hValZeroLinear b hb
  · right
    have hXNeZero : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hneg : P.order3 (RatFunc.X : RatFunc k) < 0 := by
      rw [P.upperTail_iff_of_ne_zero hXNeZero] at hX
      omega
    have hParamShift : ∀ b : k, P.order3 (RatFunc.X - algebraMap k (RatFunc k) b) =
        P.order3 (RatFunc.X : RatFunc k) := by
      intro b
      have hinv : P.OrderAtLeast3 1 (algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        have hi : P.OrderAtLeast3 1 (RatFunc.X⁻¹ : RatFunc k) :=
          Or.inr (by rw [P.valuation_order_inv hM hXNeZero]; omega)
        simpa using P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC (-b)) hi
      have heq : RatFunc.X - algebraMap k (RatFunc k) b = RatFunc.X *
          (algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        rw [map_one, map_neg]
        field_simp
        ring
      have hNonzero : algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹ ≠ 0 := by
        intro h
        rw [h, mul_zero] at heq
        exact ratFunc_X_sub_ne_zero b heq
      rw [heq, hM k _ P _ _ hXNeZero hNonzero, order_const_add_of_pos hM hA hC P one_ne_zero hinv, add_zero]
    have hdvd : P.order3 (RatFunc.X : RatFunc k) ∣ P.order3 z :=
      dvd_order_of_dvd_linear hM hC P _ (fun b => by rw [hParamShift b]) hZNeZero
    rw [hz] at hdvd
    have hle : -P.order3 (RatFunc.X : RatFunc k) ≤ 1 := Int.le_of_dvd one_pos (neg_dvd.mpr hdvd)
    intro b
    rw [hParamShift b]
    omega

end Rat

private noncomputable def linearPrime (a : k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

private theorem linearValuation_const_le_one (a c : k) :
    (linearPrime a).valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem linearValuation_uniformizer_lt_one (a : k) :
    (linearPrime a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a) < 1 := by
  rw [← algebraMap_X_sub_C2, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem linearValuation_inv_not_le_one (a : k) :
    ¬ (linearPrime a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero (ratFunc_X_sub_ne_zero a)), inv_inv]
  exact linearValuation_uniformizer_lt_one a

private noncomputable def finitePlace (a : k) : Place5 k (RatFunc k) where
  R := ((linearPrime a).valuation (RatFunc k)).valuationSubring
  algebraMapMem c := linearValuation_const_le_one a c
  ne_top h := linearValuation_inv_not_le_one a (by
    have hm : (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∈
        ((linearPrime a).valuation (RatFunc k)).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    exact hm)

private noncomputable def infinitePlace2 : Place5 k (RatFunc k) where
  R := (RatFunc.inftyValuation k).valuationSubring
  algebraMapMem c := by
    show RatFunc.inftyValuation k (algebraMap k (RatFunc k) c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C k hc]
  ne_top h := by
    have hm : (RatFunc.X : RatFunc k) ∈ (RatFunc.inftyValuation k).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega

section CaseAnalysis

variable [IsCurveFunctionField k (RatFunc k)] [IsAlgClosed k]

private theorem linear_orders_of_order_one (hD : PlaceRingIsDVR) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hR : memRingIffUpperTail) (P : Place5 k (RatFunc k)) {a : k}
    (ha : P.order3 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) (b : k) :
    P.order3 (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0 := by
  rcases linear_orders_finite_or_infinite hD hM hA hC hR P with ⟨a', h⟩ | h
  · have haEq : a = a' := by
      by_contra hNonzero
      rw [h a] at ha
      simp [hNonzero] at ha
    subst haEq
    exact h b
  · rw [h a] at ha
    exact absurd ha (by norm_num)

private theorem linear_orders_of_X_order_neg_one (hD : PlaceRingIsDVR) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hR : memRingIffUpperTail) (P : Place5 k (RatFunc k)) (hX : P.order3 (RatFunc.X : RatFunc k) = -1) (b : k) :
    P.order3 (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  rcases linear_orders_finite_or_infinite hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h0 := h 0
    rw [map_zero, sub_zero, hX] at h0
    have hnn : (0 : ℤ) ≤ if (0 : k) = a' then 1 else 0 := by split_ifs <;> norm_num
    omega
  · exact h b

private theorem finitePlace_order_uniformizer (hD : PlaceRingIsDVR) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hR : memRingIffUpperTail) (a : k) :
    (finitePlace a).order3 (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
  have hmem : (finitePlace a).OrderAtLeast3 0 (RatFunc.X - algebraMap k (RatFunc k) a) :=
    (hR k _ (finitePlace a) _).mp (linearValuation_uniformizer_lt_one a).le
  have hinv : ¬ (finitePlace a).OrderAtLeast3 0 (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ := fun h =>
    linearValuation_inv_not_le_one a ((hR k _ (finitePlace a) _).mpr h)
  have hNonzero := ratFunc_X_sub_ne_zero a
  rw [(finitePlace a).upperTail_iff_of_ne_zero hNonzero] at hmem
  rw [(finitePlace a).upperTail_iff_of_ne_zero (inv_ne_zero hNonzero), (finitePlace a).valuation_order_inv hM hNonzero] at hinv
  rcases linear_orders_finite_or_infinite hD hM hA hC hR (finitePlace a) with ⟨a', h⟩ | h
  · rw [h a] at hinv ⊢
    split_ifs at hinv ⊢ <;> omega
  · rw [h a] at hmem
    omega

private theorem infinitePlace_order_X (hD : PlaceRingIsDVR) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hR : memRingIffUpperTail) : (infinitePlace2 (k := k)).order3 RatFunc.X = -1 := by
  have hX : ¬ (infinitePlace2 (k := k)).OrderAtLeast3 0 RatFunc.X := fun h => by
    have hm := (hR k _ infinitePlace2 _).mpr h
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega
  rcases linear_orders_finite_or_infinite hD hM hA hC hR (infinitePlace2 (k := k)) with ⟨a', h⟩ | h
  · refine absurd (Or.inr ?_) hX
    have h0 := h 0
    rw [map_zero, sub_zero] at h0
    rw [h0]
    split_ifs <;> norm_num
  · have h0 := h 0
    rwa [map_zero, sub_zero] at h0

end CaseAnalysis

theorem rational_places_classification : RationalFieldPlacesStep := by
  intro hX hD hM hA hC hR k _ _ _
  have := hX k
  refine ⟨fun P => ?_, fun a => ?_, ?_⟩
  · rcases linear_orders_finite_or_infinite hD hM hA hC hR P with ⟨a, ha⟩ | h
    · exact Or.inl ⟨a, by rw [ha a]; simp⟩
    · right
      have h0 := h 0
      rwa [map_zero, sub_zero] at h0
  · refine ⟨finitePlace a, finitePlace_order_uniformizer hD hM hA hC hR a, fun Q hQ => ?_⟩
    apply place_ext_of_linear_orders hM hC hR
    intro b
    rw [linear_orders_of_order_one hD hM hA hC hR Q hQ b,
      linear_orders_of_order_one hD hM hA hC hR (finitePlace a) (finitePlace_order_uniformizer hD hM hA hC hR a) b]
  · refine ⟨infinitePlace2, infinitePlace_order_X hD hM hA hC hR, fun Q hQ => ?_⟩
    apply place_ext_of_linear_orders hM hC hR
    intro b
    rw [linear_orders_of_X_order_neg_one hD hM hA hC hR Q hQ b,
      linear_orders_of_X_order_neg_one hD hM hA hC hR infinitePlace2 (infinitePlace_order_X hD hM hA hC hR) b]

end ArithmeticCore.ValuedFunctionFields

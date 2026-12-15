/- Reading edition
Relates canonical divisor orders in an extension to those below through ramification
indices, combining Laurent order comparisons and derivation compatibility to assemble a
Riemann–Hurwitz type formula.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

section Helpers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem order_zero12 (P : Place5 k F) : P.order3 0 = 0 := by
  have hZeroPowAll : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  have hnot : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  unfold Place5.order3 Place5.idealOrder2
  rw [hZeroPowAll, Nat.sSup_of_not_bddAbove hnot]
  simp

private theorem laurent_expansion_coeff (P : Place5 k F) (z f : F) (i : ℤ) :
    (P.laurentExpansion z f).coeff i = P.laurentCoeff z i f := by
  have h : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.order3 f, ?_⟩).isPWO
    intro i hi
    by_contra hlt
    exact hi (by simp [Place5.laurentCoeff, lt_of_not_ge hlt])
  simp [Place5.laurentExpansion, h]

private theorem laurent_order_eq_place_order [IsCurveFunctionField k F] (hmul : OrderMul) (hconst : orderConstZero) (P : Place5 k F)
    (z : F) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.laurentExpansion z f) {f : F} (hf : f ≠ 0) :
    (φ f).order = P.order3 f := by
  have low : ∀ g : F, g ≠ 0 → P.order3 g ≤ (φ g).order := by
    intro g hg
    have hNonzero : φ g ≠ 0 := (map_ne_zero φ).mpr hg
    by_contra hlt
    push Not at hlt
    have hc : (φ g).coeff (φ g).order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp hNonzero
    have hCoeffEq49 : ∀ i, (φ g).coeff i = P.laurentCoeff z i g := fun i => by rw [hφ g, laurent_expansion_coeff]
    rw [hCoeffEq49] at hc
    exact hc (by simp [Place5.laurentCoeff, hlt])
  have hsum : P.order3 f + P.order3 f⁻¹ = 0 := by
    rw [← hmul k F P f f⁻¹ hf (inv_ne_zero hf), mul_inv_cancel₀ hf, ← map_one (algebraMap k F)]
    exact hconst k F P 1 one_ne_zero
  have horder : (φ f).order + (φ f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero φ).mpr hf) ((map_ne_zero φ).mpr (inv_ne_zero hf)),
      ← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one]
  have h1 := low f hf
  have h2 := low f⁻¹ (inv_ne_zero hf)
  omega

private def toLinearDerivation {E : Type} [Field E] [Algebra k E] (A : Derivation ℤ E E)
    (h : ∀ c : k, A (algebraMap k E c) = 0) : Derivation k E E where
  toFun := A
  map_add' := A.map_add
  map_smul' c e := by
    simp only [RingHom.id_apply, Algebra.smul_def, A.leibniz, h, Algebra.algebraMap_self,
      mul_zero, add_zero]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

end Helpers

section Local

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

private theorem canonical_order_ramification (hmul : OrderMul) (hconst : orderConstZero) (hmem : memRingIffUpperTail)
    (hMemTransfer : existsUniformizer) (hOrderPullback : orderPullbackRamification) (hRamAux : canonicalOrderUniformizer) (hLaurentEmbed : laurentEmbedding)
    (hDerivCoeffs : derivationLaurentCoeffs) (baseFrame : Frame k F) (extendedFrame : Frame k E)
    (hD : ∀ f : F, extendedFrame.D (algebraMap F E f) = algebraMap F E (baseFrame.D f)) (Q : Place5 k E) :
    extendedFrame.K Q = (Q.ramificationIndex F : ℤ) * baseFrame.K (Q.le_ack_five_factorial_add F) + Q.ramificationIndex F - 1 := by
  have : CharZero k := IsCurveFunctionField.charZero3 (F := F)
  obtain ⟨t, ht⟩ := hMemTransfer k F (Q.le_ack_five_factorial_add F)
  obtain ⟨w, hw⟩ := hMemTransfer k E Q
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    rw [order_zero12] at ht
    exact zero_ne_one ht
  have hte : Q.order3 (algebraMap F E t) = Q.ramificationIndex F := by rw [hOrderPullback k F E Q t hTNeZero, ht, mul_one]
  have hpos : 0 < (Q.ramificationIndex F : ℤ) := by
    have hsum : (Q.le_ack_five_factorial_add F).order3 t + (Q.le_ack_five_factorial_add F).order3 t⁻¹ = 0 := by
      rw [← hmul k F _ t t⁻¹ hTNeZero (inv_ne_zero hTNeZero), mul_inv_cancel₀ hTNeZero,
        ← map_one (algebraMap k F)]
      exact hconst k F _ 1 one_ne_zero
    have hinv : Q.order3 (algebraMap F E t⁻¹) = -(Q.ramificationIndex F : ℤ) := by
      rw [hOrderPullback k F E Q t⁻¹ (inv_ne_zero hTNeZero)]
      have h1 : (Q.le_ack_five_factorial_add F).order3 t⁻¹ = -1 := by linarith
      rw [h1]
      ring
    have hInvNotMem3 : t⁻¹ ∉ (Q.le_ack_five_factorial_add F).R := by
      rw [hmem k F _ t⁻¹]
      rintro (h | h)
      · exact inv_ne_zero hTNeZero h
      · linarith
    have hNotTail : ¬ Q.OrderAtLeast3 0 (algebraMap F E t⁻¹) := by
      rw [← hmem k E Q]
      exact fun h => hInvNotMem3 (ValuationSubring.mem_comap.mpr h)
    simp only [Place5.OrderAtLeast3, not_or, not_le] at hNotTail
    linarith [hNotTail.2]
  obtain ⟨φ, hφ, -⟩ := hLaurentEmbed k E Q w hw
  have hCoeffEq49 : ∀ f i, (φ f).coeff i = Q.laurentCoeff w i f := fun f i => by rw [hφ, laurent_expansion_coeff]
  have hb : ∀ c : k, (extendedFrame.D.restrictScalars ℤ) (algebraMap k E c) =
      algebraMap k E ((0 : Derivation ℤ k k) c) := by
    intro c
    simp
  have hCoeffD : ∀ (f : E) (i : ℤ), Q.laurentCoeff w i (extendedFrame.D f) =
      ∑ j ∈ Finset.Icc (Q.order3 (extendedFrame.D w)) (i + 1 - Q.order3 f),
        Q.laurentCoeff w j (extendedFrame.D w) * ((i - j + 1 : ℤ) : k) * Q.laurentCoeff w (i - j + 1) f := by
    intro f i
    have h := (hDerivCoeffs k E Q w (extendedFrame.D.restrictScalars ℤ) 0 hw hb).2 f i
    simpa only [Derivation.restrictScalars_apply, Derivation.zero_apply, zero_add] using h
  have hDwNe : extendedFrame.D w ≠ 0 := by
    intro h0
    have hCoeffZero : ∀ i, (φ (extendedFrame.D extendedFrame.x)).coeff i = 0 := by
      intro i
      rw [hCoeffEq49, hCoeffD, h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← hCoeffEq49, map_zero, HahnSeries.coeff_zero, zero_mul, zero_mul]
    have h1 : φ (extendedFrame.D extendedFrame.x) = 0 := HahnSeries.ext (funext hCoeffZero)
    rw [extendedFrame.hD, map_one] at h1
    exact one_ne_zero h1
  have hlead : ∀ f : E, f ≠ 0 → Q.laurentCoeff w (Q.order3 f) f ≠ 0 := by
    intro f hf
    rw [← hCoeffEq49, ← laurent_order_eq_place_order hmul hconst Q w φ hφ hf]
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hf)
  have hMapTNeZero : algebraMap F E t ≠ 0 := (map_ne_zero _).mpr hTNeZero
  have hLowCoeffZero : ∀ i < Q.order3 (extendedFrame.D w) + Q.ramificationIndex F - 1, Q.laurentCoeff w i (extendedFrame.D (algebraMap F E t)) = 0 := by
    intro i hi
    rw [hCoeffD, hte, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hat : Q.laurentCoeff w (Q.order3 (extendedFrame.D w) + Q.ramificationIndex F - 1) (extendedFrame.D (algebraMap F E t)) ≠ 0 := by
    rw [hCoeffD, hte, show Q.order3 (extendedFrame.D w) + (Q.ramificationIndex F : ℤ) - 1 + 1 - Q.ramificationIndex F = Q.order3 (extendedFrame.D w) by ring,
      Finset.Icc_self, Finset.sum_singleton,
      show Q.order3 (extendedFrame.D w) + (Q.ramificationIndex F : ℤ) - 1 - Q.order3 (extendedFrame.D w) + 1 = Q.ramificationIndex F by ring]
    refine mul_ne_zero (mul_ne_zero (hlead _ hDwNe) ?_) ?_
    · have hNonzero : Q.ramificationIndex F ≠ 0 := by omega
      exact_mod_cast hNonzero
    · rw [← hte]
      exact hlead _ hMapTNeZero
  have hDtNe2 : extendedFrame.D (algebraMap F E t) ≠ 0 := by
    intro h0
    rw [h0, ← hCoeffEq49, map_zero, HahnSeries.coeff_zero] at hat
    exact hat rfl
  have hOrderEq : Q.order3 (extendedFrame.D (algebraMap F E t)) = Q.order3 (extendedFrame.D w) + Q.ramificationIndex F - 1 := by
    rw [← laurent_order_eq_place_order hmul hconst Q w φ hφ hDtNe2]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rwa [hCoeffEq49])) ?_
    by_contra hlt
    push Not at hlt
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hDtNe2)
      (by rw [hCoeffEq49]; exact hLowCoeffZero _ hlt)
  have hBaseDtNe : baseFrame.D t ≠ 0 := fun h => hDtNe2 (by rw [hD, h, map_zero])
  have hOrderMapMul : Q.order3 (extendedFrame.D (algebraMap F E t)) = Q.ramificationIndex F * (Q.le_ack_five_factorial_add F).order3 (baseFrame.D t) := by
    rw [hD]
    exact hOrderPullback k F E Q _ hBaseDtNe
  rw [hRamAux k E extendedFrame Q w hw, hRamAux k F baseFrame _ t ht]
  linear_combination hOrderEq - hOrderMapMul

end Local

theorem riemann_hurwitz_canonical : HurwitzFormulaStep := by
  intro hsum hOrderPullback hFractionDegree hRamAux hframe hHomExt _ hExpBound hExpAddLe hmul _ hconst hmem hMemTransfer _ k F E
    _ _ _ _ _ _ _ _ _ _
  have : CharZero k := IsCurveFunctionField.charZero3 (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hDFrame⟩ := hframe k F x hxc
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨A, hA, -⟩ := hHomExt F E (D.restrictScalars ℤ)
  have hAConst : ∀ c : k, A (algebraMap k E c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F E, hA]
    simp
  let baseFrame : Frame k F := ⟨x, D, hDFrame⟩
  let extendedFrame : Frame k E := ⟨algebraMap F E x, toLinearDerivation A hAConst, by
    change A (algebraMap F E x) = 1
    rw [hA, Derivation.restrictScalars_apply, hDFrame, map_one]⟩
  have hD : ∀ f : F, extendedFrame.D (algebraMap F E f) = algebraMap F E (baseFrame.D f) := fun f => hA f
  have hloc : ∀ Q : Place5 k E, extendedFrame.K Q = (Q.ramificationIndex F : ℤ) * baseFrame.K (Q.le_ack_five_factorial_add F) + Q.ramificationIndex F - 1 :=
    canonical_order_ramification hmul hconst hmem hMemTransfer hOrderPullback hRamAux hExpAddLe hExpBound baseFrame extendedFrame hD
  choose T hT hLogSumBound9 using fun P : Place5 k F => hsum k F E P
  have hU : ∀ Q : Place5 k E, Q ∉ baseFrame.K.support.biUnion T → baseFrame.K (Q.le_ack_five_factorial_add F) = 0 := by
    intro Q hQ
    by_contra h
    exact hQ (Finset.mem_biUnion.mpr ⟨_, Finsupp.mem_support_iff.mpr h, (hT _ Q).mp rfl⟩)
  refine ⟨extendedFrame.K.support ∪ baseFrame.K.support.biUnion T, fun Q hQ => ?_, ?_⟩
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hQ
    have h := hloc Q
    rw [hQ.1, hU Q hQ.2] at h
    omega
  · have hDegSum : extendedFrame.K.indexWeight = ∑ Q ∈ extendedFrame.K.support ∪ baseFrame.K.support.biUnion T, extendedFrame.K Q :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)
    have hBaseDegSum : baseFrame.K.indexWeight = ∑ P ∈ baseFrame.K.support, baseFrame.K P := rfl
    rw [Finset.sum_congr rfl (fun Q _ => hloc Q)] at hDegSum
    simp only [add_sub_assoc] at hDegSum
    rw [Finset.sum_add_distrib] at hDegSum
    have hdisj : Set.PairwiseDisjoint (baseFrame.K.support : Set (Place5 k F)) T := by
      intro P _ P' _ hNonzero
      exact Finset.disjoint_left.mpr fun Q h1 h2 =>
        hNonzero (((hT P Q).mpr h1).symm.trans ((hT P' Q).mpr h2))
    have hSumEq : ∑ Q ∈ extendedFrame.K.support ∪ baseFrame.K.support.biUnion T,
        (Q.ramificationIndex F : ℤ) * baseFrame.K (Q.le_ack_five_factorial_add F) = Module.finrank F E * baseFrame.K.indexWeight := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hQ => by rw [hU Q hQ, mul_zero]), Finset.sum_biUnion hdisj, hBaseDegSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [(hT P Q).mpr hQ] :
          ∀ Q ∈ T P, (Q.ramificationIndex F : ℤ) * baseFrame.K (Q.le_ack_five_factorial_add F) = (Q.ramificationIndex F : ℤ) * baseFrame.K P),
        ← Finset.sum_mul, ← Nat.cast_sum, hLogSumBound9 P]
    linear_combination -hFractionDegree k E extendedFrame + hDegSum + hSumEq + (Module.finrank F E : ℤ) * hFractionDegree k F baseFrame

end ArithmeticCore.ValuedFunctionFields

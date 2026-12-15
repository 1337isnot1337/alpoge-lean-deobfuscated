/- Reading edition
Shows that a function locally bounded near each branch pair has bounded scaled valuation
everywhere, using unit reductions, nonnegative degrees, connectedness and the genus degree
sum identity.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace DirectionalRigidity

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

omit [Algebra L Ω] in
theorem valuation_div_gen_eq_of_unit {i : S.ι} {β : S.ComponentPlace} (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) (g : F) :
    M.v i (g / M.gen X β) = M.v i (g * X.D (M.z i)) := by
  have h0 : M.gen X β * X.D (M.z i) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : g / M.gen X β = g * X.D (M.z i) / (M.gen X β * X.D (M.z i)) := by
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]
  rw [e, map_div₀, h1, div_one]

theorem reduction_div_gen_mul (hV : IsReductionModel b M.toReductionData5) {i : S.ι} {β : S.ComponentPlace}
    (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) {g : F} (hg : M.v i (g * X.D (M.z i)) ≤ 1) :
    M.red i (g / M.gen X β) * M.red i (M.gen X β * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
  have h0 : M.gen X β ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  rw [← hV.addLe i _ _ ((valuation_div_gen_eq_of_unit h1 g).trans_le hg) h1.le]
  congr 1
  field_simp

variable [IsCurveFunctionField Ω F]

theorem comp (hC : FunctionFieldInputs) (hsk : SkeletonAxioms) (hM : IsAdaptedModel X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.ComponentPlace, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.other4 β).1 (M.gen X β * X.D (M.z (S.other4 β).1)) = 1 ∧
      β.2.order3 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) {g : F} (hg1 : ∀ i, M.v i (g * X.D (M.z i)) ≤ 1)
    (hH : ∀ β : S.ComponentPlace, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.other4 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.OrderAtLeast3 0 ((g - f') / M.gen X β))
    {i : S.ι} (hi : M.v i (g * X.D (M.z i)) = 1) :
    S.d i ≤ 0 ∧ ∀ P : Place5 L (S.K i), (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 →
      M.v (S.other4 ⟨i, P⟩).1 (g * X.D (M.z (S.other4 ⟨i, P⟩).1)) = 1 := by
  have hV := hM.toIsReductionModel
  have hr0 : M.red i (g * X.D (M.z i)) ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero (hg1 i)).1 hi
  have hdi : S.d i = ((S.X i).K + S.indicatorDivisor i).indexWeight := rfl
  have loc : ∀ P : Place5 L (S.K i), ∃ a ∈ M.CoordPolynomial ⟨i, P⟩,
      M.v (S.other4 ⟨i, P⟩).1 (a - g / M.gen X ⟨i, P⟩) < 1 ∧ P.OrderAtLeast3 0 (M.red i a) ∧
      M.red i a * M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
    intro P
    obtain ⟨f', h1, h2, h3⟩ := hH ⟨i, P⟩
    obtain ⟨e1, e2, -⟩ := hF ⟨i, P⟩
    have hgi : M.v i (g / M.gen X ⟨i, P⟩) ≤ 1 := (valuation_div_gen_eq_of_unit e1 g).trans_le (hg1 i)
    have hValQuotLeOne : M.v (S.other4 ⟨i, P⟩).1 (g / M.gen X ⟨i, P⟩) ≤ 1 := (valuation_div_gen_eq_of_unit e2 g).trans_le (hg1 _)
    have ha : (g - f') / M.gen X ⟨i, P⟩ ∈ M.CoordPolynomial ⟨i, P⟩ := by
      refine ⟨h3, ?_, ?_⟩
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgi h1.le)
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hValQuotLeOne h2.le)
    refine ⟨_, ha, ?_, (hM.value ⟨i, P⟩ _ ha).1, ?_⟩
    · rw [sub_div, sub_sub_cancel_left, Valuation.map_neg]
      exact h2
    · have hRedEq : M.red i ((g - f') / M.gen X ⟨i, P⟩) = M.red i (g / M.gen X ⟨i, P⟩) := by
        rw [hV.red_eq_red_iff ha.2.1 hgi, sub_div, sub_sub_cancel_left, Valuation.map_neg]
        exact h1
      rw [hRedEq]
      exact reduction_div_gen_mul hV e1 (hg1 i)
  have hρ : ∀ P : Place5 L (S.K i), M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 ∧
      P.order3 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) = ((S.X i).K + S.indicatorDivisor i) P := by
    intro P
    obtain ⟨e1, -, hThird16⟩ := hF ⟨i, P⟩
    obtain ⟨s0, s1⟩ := (hsk L S).2.2.1 ⟨i, P⟩
    have h0 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero e1.le).1 e1
    refine ⟨h0, ?_⟩
    have hJointZero : P.order3 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) / S.gen ⟨i, P⟩) = 0 := hThird16
    have s1' : P.order3 (S.gen ⟨i, P⟩) = (S.X i).K P + S.indicatorDivisor i P := s1
    rw [P.order_div9 hC.existence3 h0 s0] at hJointZero
    rw [Finsupp.add_apply]
    omega
  have hDivisorLe : ∀ P : Place5 L (S.K i), ((S.X i).K + S.indicatorDivisor i) P ≤ P.order3 (M.red i (g * X.D (M.z i))) := by
    intro P
    obtain ⟨a, -, -, hLocProp, hm⟩ := loc P
    obtain ⟨h0, hSubMem⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    rw [← hm, hC.existence3 L (S.K i) P _ _ ha0 h0, hSubMem]
    have := (P.upperTail_iff_of_ne_zero ha0).1 hLocProp
    omega
  have hDegNonneg : ∀ D : Divisor2 L (S.K i), (∀ P, -(D P) ≤ P.order3 (M.red i (g * X.D (M.z i)))) → 0 ≤ D.indexWeight := by
    intro D hD
    by_contra hneg
    have hmem : M.red i (g * X.D (M.z i)) ∈ riemannRochSpace2 L D :=
      (hC.spaceMono L (S.K i) D _).2 fun P => (P.upperTail_iff_of_ne_zero hr0).2 (hD P)
    rw [hC.weightGluing L (S.K i) D (by omega), Submodule.mem_bot] at hmem
    exact hr0 hmem
  refine ⟨?_, ?_⟩
  · have h := hDegNonneg (-((S.X i).K + S.indicatorDivisor i)) fun P => by
      rw [Finsupp.neg_apply, neg_neg]
      exact hDivisorLe P
    rw [Divisor2.degree_neg2, ← hdi] at h
    omega
  · intro P hP
    obtain ⟨a, ha, hlt, hLocProp, hm⟩ := loc P
    obtain ⟨h0, hSubMem⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    have hex : P.order3 (M.red i (g * X.D (M.z i))) = ((S.X i).K + S.indicatorDivisor i) P := by
      refine le_antisymm ?_ (hDivisorLe P)
      by_contra hgt
      have h := hDegNonneg (-((S.X i).K + S.indicatorDivisor i) - Finsupp.single P 1) fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hQ]
          have := hDivisorLe Q
          omega
      have h1 : Divisor2.indexWeight (Finsupp.single P (1 : ℤ) : Divisor2 L (S.K i)) = 1 := by
        simp [Divisor2.indexWeight]
      rw [Divisor2.degree_sub, Divisor2.degree_neg2, ← hdi, h1] at h
      have := hd i
      omega
    have hJointRedZero : P.order3 (M.red i a) = 0 := by
      rw [← hm, hC.existence3 L (S.K i) P _ _ ha0 h0, hSubMem] at hex
      omega
    have hValRedNeZero : P.val (M.red i a) ≠ 0 := (P.val_ne_zero_iff2 hC ha0 hLocProp).2 hJointRedZero
    have hBasisProp := hM.node_values_agree hb ha
    have hj0 : M.red (S.other4 ⟨i, P⟩).1 a ≠ 0 := by
      intro h
      apply hValRedNeZero
      rw [h] at hBasisProp
      exact hBasisProp.trans (((S.other4 ⟨i, P⟩).2.val_eq_zero_iff hC (Place5.upperTail_zero2 _ 0)).2
        (Place5.upperTail_zero2 _ 1))
    have hValEqOne : M.v (S.other4 ⟨i, P⟩).1 a = 1 := (hV.val_eq_one_iff_reduce_ne_zero ha.2.2).2 hj0
    rw [← valuation_div_gen_eq_of_unit (hF ⟨i, P⟩).2.1 g]
    have e : g / M.gen X ⟨i, P⟩ = a + -(a - g / M.gen X ⟨i, P⟩) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hValEqOne]; exact hlt), hValEqOne]

theorem valuation_mul_derivative_le_one (hC : FunctionFieldInputs) (hsk : SkeletonAxioms) (hM : IsAdaptedModel X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.ComponentPlace, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.other4 β).1 (M.gen X β * X.D (M.z (S.other4 β).1)) = 1 ∧
      β.2.order3 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) (hconn : S.IsConnected2) (hDegSum5 : ∑ i, S.d i = 2 * (genus2 Ω F : ℤ) - 2)
    (hg : 2 ≤ genus2 Ω F) {f : F}
    (hf : ∀ β : S.ComponentPlace, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.other4 β).1 (f' / M.gen X β) ≤ 1 ∧
      ∀ y, M.Over y β → y.OrderAtLeast3 0 ((f - f') / M.gen X β)) (i : S.ι) :
    M.v i (f * X.D (M.z i)) ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have := S.pos
  obtain ⟨i0, -, hMaxImage⟩ := Finset.exists_max_image Finset.univ (fun j => M.v j (f * X.D (M.z j)))
    Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hM.group i0 (f * X.D (M.z i0))
  have hOneLtB : 1 < b c := hc ▸ lt_of_lt_of_le hlt (hMaxImage i (Finset.mem_univ _))
  have hbc : b c ≠ 0 := (zero_lt_one.trans hOneLtB).ne'
  have hScaleVal : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = (b c)⁻¹ * M.v j (f * X.D (M.z j)) := by
    intro j
    rw [mul_assoc, Valuation.map_mul, hM.ext, map_inv₀]
  have hg1 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) ≤ 1 := by
    intro j
    rw [hScaleVal, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbc), mul_one, ← hc]
    exact hMaxImage j (Finset.mem_univ _)
  have hScaledEqOne : M.v i0 (algebraMap Ω F c⁻¹ * f * X.D (M.z i0)) = 1 := by
    rw [hScaleVal, hc, inv_mul_cancel₀ hbc]
  have hScaledLtOne : ∀ j (q : F), M.v j q ≤ 1 → M.v j (algebraMap Ω F c⁻¹ * q) < 1 := by
    intro j q hq
    rw [Valuation.map_mul, hM.ext, map_inv₀]
    calc (b c)⁻¹ * M.v j q ≤ (b c)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ hOneLtB
  have hH : ∀ β : S.ComponentPlace, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.other4 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.OrderAtLeast3 0 ((algebraMap Ω F c⁻¹ * f - f') / M.gen X β) := by
    intro β
    obtain ⟨f', h1, h2, h3⟩ := hf β
    refine ⟨algebraMap Ω F c⁻¹ * f', ?_, ?_, ?_⟩
    · rw [mul_div_assoc]
      exact hScaledLtOne _ _ h1
    · rw [mul_div_assoc]
      exact hScaledLtOne _ _ h2
    · intro y hy
      have e : (algebraMap Ω F c⁻¹ * f - algebraMap Ω F c⁻¹ * f') / M.gen X β =
          algebraMap Ω F c⁻¹ * ((f - f') / M.gen X β) := by ring
      rw [e]
      simpa using y.bounded_mul67 hC.existence3 (y.ordGe_zero_algebraMap hC.valZero c⁻¹) (h3 y hy)
  have hT : {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} = Set.univ := by
    refine hconn _ ⟨i0, hScaledEqOne⟩ ?_
    rintro ⟨j, P⟩ hj
    by_cases hn : (⟨j, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2
    · exact (comp hC hsk hM hb hF hd hg1 hH hj).2 P hn
    · rw [S.not_mem_branches_iff.1 hn]
      exact hj
  have hsum : ∑ j, S.d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    (comp hC hsk hM hb hF hd hg1 hH (show j ∈ {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} by
      rw [hT]
      trivial)).1
  omega

end DirectionalRigidity

theorem directional_rigidity_holds2 : MainImplication2 := by
  intro K _ hT L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP f hf β
  have hF : ∀ β : S.ComponentPlace, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.other4 β).1 (M.gen X β * X.D (M.z (S.other4 β).1)) = 1 ∧
      β.2.order3 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0 := fun β => by
    obtain ⟨e1, e2, hThird16⟩ := (K.form.forms2 L Ω F t hB hg X b S M hM).2.2.1 β
    simp only [GaussianRayAgreement.differentialNorm, GaussianRayAgreement.reduceQuotientByDerivPow, zpow_neg_one, div_inv_eq_mul] at e1 e2 hThird16
    exact ⟨e1, e2, hThird16⟩
  have hm := DirectionalRigidity.valuation_mul_derivative_le_one K.saturated_of_lift_base K.model.skel hM b.2.1 hF (hT L Ω F t hB hg X b S M hM P hP).1
    (K.conn L Ω F t hB hg X b S M hM) (K.model.degree L Ω F t hB X b S M hM.pre) hg hf
  exact (DirectionalRigidity.valuation_div_gen_eq_of_unit (hF β).1 f).trans_le (hm β.1)

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

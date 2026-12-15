/- Reading edition
Relates order bounds for quotients to order bounds shifted by the divisor order, then
patches compatible local data into a single global element agreeing modulo the generators.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace local_patching_exists

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem order_div_ge_iff (hM : OrderMul) (P : Place5 k F) {a g : F} (hg : g ≠ 0) :
    P.OrderAtLeast3 0 (a / g) ↔ P.OrderAtLeast3 (P.order3 g) a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_div]
    exact ⟨fun _ => P.upperTail_zero2 _, fun _ => P.upperTail_zero2 _⟩
  · rw [P.upperTail_iff_of_ne_zero (div_ne_zero ha hg), P.upperTail_iff_of_ne_zero ha, P.order_div9 hM ha hg]
    constructor <;> intro h <;> linarith

end local_patching_exists

theorem local_patching_exists : LocalPatchingReduction := by
  intro k hR hGOne hO L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hT h hOpposite hHeightBound hfin
  have cl := k.saturated_of_lift_base
  have hVanishMul := cl.existence3
  have hClSpec := cl.dualSpan
  have hBaseBound := k.underlying_model_of_model ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := hGOne L Ω F t ht X b S M hM G hG
  obtain ⟨hOff5, hon⟩ := hO L Ω F t ht X b S M hM G T hG hT
  have := S.pos
  have hs0 : ∀ i, componentGeneratorSize M G i ≠ 0 := g1.2.2.1
  have hGeneratorSizePos : ∀ i, 0 < componentGeneratorSize M G i := fun i => pos_iff_ne_zero.mpr (hs0 i)
  have hGeneratorValEq : ∀ (β : S.ComponentPlace) j, (j = β.1 ∨ j = (S.other4 β).1) → M.v j (G β) = componentGeneratorSize M G j := by
    rintro β j (rfl | rfl)
    · exact ((g1.2.1 β).2.2.1).symm
    · exact ((g1.2.1 β).2.2.2).symm
  have hdx : ∀ x : Place5 Ω F, negativeWeightDivisor M G x = -x.order3 (G (M.sp x)) := fun x =>
    g1.1 x (M.sp x) (Or.inl rfl)
  have hP : ∀ i, Nonempty (Place5 L (S.K i)) := fun i => by
    have := cl.liftExt L (S.K i)
    infer_instance
  let P0 : ∀ i, Place5 L (S.K i) := fun i => (hP i).some
  obtain ⟨i0⟩ := S.pos
  set m : ℝ≥0 := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ (componentGeneratorSize M G) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => hGeneratorSizePos i
  obtain ⟨approximation, hApproximation⟩ := k.approx L Ω F b.1 (k.valuation_property_of_scaled_point ht b) S.ι M.v hM.inj
    (fun i => hBaseBound.valuationCondition i) (fun i => h ⟨i, P0 i⟩) m hm0
  have hApproxErrorLe : ∀ i, M.v i (approximation - h ⟨i, P0 i⟩) ≤ componentGeneratorSize M G i := fun i =>
    (hApproximation i).le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hB1 : ∀ β : S.ComponentPlace, M.v β.1 (h β - approximation) ≤ componentGeneratorSize M G β.1 := by
    intro β
    have e : h β - approximation = (h β - h ⟨β.1, P0 β.1⟩) - (approximation - h ⟨β.1, P0 β.1⟩) := by ring
    rw [e]
    exact ((M.v β.1).map_sub _ _).trans (max_le (hHeightBound β.1 β.2 (P0 β.1)) (hApproxErrorLe β.1))
  have hB : ∀ (β : S.ComponentPlace) j, (j = β.1 ∨ j = (S.other4 β).1) →
      M.v j (h β - approximation) ≤ componentGeneratorSize M G j := by
    rintro β j (rfl | rfl)
    · exact hB1 β
    · have h1 := (hOpposite β).2.2
      have hpos : 0 < M.v (S.other4 β).1 (G β) := by
        rw [hGeneratorValEq β _ (Or.inr rfl)]
        exact hGeneratorSizePos _
      rw [map_div₀, div_le_one hpos, hGeneratorValEq β _ (Or.inr rfl)] at h1
      have e : h β - approximation = -(h (S.other4 β) - h β) + (h (S.other4 β) - approximation) := by ring
      rw [e]
      refine ((M.v _).map_add _ _).trans (max_le ?_ (hB1 (S.other4 β)))
      rw [Valuation.map_neg]
      exact h1
  have hUnionFinite := hfin.union hG.fin
  obtain ⟨f1, hfOneMem3, hfOneSpec⟩ := (cl.diffAux Ω F X (negativeWeightDivisor M G) hUnionFinite.toFinset
      (fun x => h (M.sp x))).mpr (by
    intro q hq
    have hQZero : q = 0 := by
      have h' : q ∈ riemannRochSpace2 Ω ((1 : ℤ) • X.K + -negativeWeightDivisor M G) := hq
      rw [one_smul, ← sub_eq_add_neg, hOff5] at h'
      exact (Submodule.mem_bot Ω).mp h'
    subst hQZero
    apply Finset.sum_eq_zero
    intro P _
    have h3 := (cl.basisData3 Ω F X P 0 0 0).1
    simp only [mul_zero, add_zero] at h3 ⊢
    linear_combination -h3)
  have hLocalError : ∀ x : Place5 Ω F, x.OrderAtLeast3 (-(negativeWeightDivisor M G x)) (f1 - h (M.sp x)) := by
    intro x
    by_cases hx : x ∈ hUnionFinite.toFinset
    · exact hfOneMem3 x hx
    · have hx' := hx
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx'
      have h0 : negativeWeightDivisor M G x = 0 := by rw [hdx x, hx'.2, neg_zero]
      have h1 := hfOneSpec x hx
      rw [h0, neg_zero] at h1 ⊢
      exact x.bounded_sub8 hVanishMul hClSpec h1 hx'.1
  have hSectionLocalBound : ∀ ℓ ∈ riemannRochSpace2 Ω (negativeWeightDivisor M G), ∀ x : Place5 Ω F, x.OrderAtLeast3 (-(negativeWeightDivisor M G x)) ℓ :=
    fun ℓ hℓ => (cl.spaceMono Ω F (negativeWeightDivisor M G) ℓ).mp hℓ
  set E := riemannRochSpace2 Ω (negativeWeightDivisor M G) with hE
  set g := f1 - approximation with hg
  have : FiniteDimensional Ω E := cl.finiteDim Ω F (negativeWeightDivisor M G)
  set W : Submodule Ω F := E ⊔ Submodule.span Ω {g} with hW
  have hGMemW : g ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)
  have hWSpec := g1.2.2.2.2.2 W inferInstance
  obtain ⟨v, hVMemW, hQuotientEq, hVSpec⟩ := ((k.degreeSub.norm Ω F (F ⧸ E) b.1).quotient2 (normalizedSectionSize M G) E.mkQ W
    hWSpec).2 (E.mkQ g) (Submodule.mem_map_of_mem hGMemW)
  have hVMinimal : ∀ ℓ ∈ E, normalizedSectionSize M G v ≤ normalizedSectionSize M G (g + ℓ) := by
    intro ℓ hℓ
    rw [hVSpec]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨g + ℓ, W.add_mem hGMemW (Submodule.mem_sup_left hℓ), ?_, rfl⟩
    simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hℓ, add_zero]
  have hSubMemE : v - g ∈ E := by
    have := hQuotientEq
    simp only [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.eq E).mp this
  have hvm : ∀ (ψ : F) j, M.v j ψ ≤ normalizedSectionSize M G ψ * componentGeneratorSize M G j := fun ψ j => by
    have h1 : M.v j ψ / componentGeneratorSize M G j ≤ normalizedSectionSize M G ψ :=
      Finset.le_sup (f := fun i => M.v i ψ / componentGeneratorSize M G i) (Finset.mem_univ j)
    rwa [div_le_iff₀ (hGeneratorSizePos j)] at h1
  have hA : ∀ r : Ω, b.1 r ≤ 1 → b.1 r * normalizedSectionSize M G v ≤ 1 → ∀ β : S.ComponentPlace,
      r • ((v + approximation - h β) / G β) ∈ M.CoordPolynomial β := by
    intro r hr1 hrm β
    have hScaledRatioLeOne : ∀ j, (j = β.1 ∨ j = (S.other4 β).1) →
        M.v j (r • ((v + approximation - h β) / G β)) ≤ 1 := by
      intro j hj
      have hpos : 0 < M.v j (G β) := by
        rw [hGeneratorValEq β j hj]
        exact hGeneratorSizePos j
      rw [hBaseBound.smul, map_div₀, mul_div_assoc', div_le_one hpos, hGeneratorValEq β j hj]
      have e : v + approximation - h β = v + -(h β - approximation) := by ring
      have h1 : M.v j (v + approximation - h β) ≤ max (M.v j v) (M.v j (h β - approximation)) := by
        rw [e]
        exact ((M.v j).map_add _ _).trans (by rw [Valuation.map_neg])
      calc b.1 r * M.v j (v + approximation - h β) ≤ b.1 r * max (M.v j v) (M.v j (h β - approximation)) :=
            mul_le_mul' le_rfl h1
        _ ≤ componentGeneratorSize M G j := by
            rcases max_cases (M.v j v) (M.v j (h β - approximation)) with ⟨hMaxEq8, -⟩ | ⟨hMaxEq8, -⟩ <;>
              rw [hMaxEq8]
            · calc b.1 r * M.v j v ≤ b.1 r * (normalizedSectionSize M G v * componentGeneratorSize M G j) :=
                    mul_le_mul' le_rfl (hvm v j)
                _ = (b.1 r * normalizedSectionSize M G v) * componentGeneratorSize M G j := (mul_assoc _ _ _).symm
                _ ≤ 1 * componentGeneratorSize M G j := mul_le_mul' hrm le_rfl
                _ = componentGeneratorSize M G j := one_mul _
            · calc b.1 r * M.v j (h β - approximation) ≤ 1 * componentGeneratorSize M G j := mul_le_mul' hr1 (hB β j hj)
                _ = componentGeneratorSize M G j := one_mul _
    refine ⟨fun x hx => ?_, hScaledRatioLeOne β.1 (Or.inl rfl), hScaledRatioLeOne _ (Or.inr rfl)⟩
    have e1 : x.order3 (G β) = -(negativeWeightDivisor M G x) := by rw [g1.1 x β hx, neg_neg]
    have h3 : x.OrderAtLeast3 (-(negativeWeightDivisor M G x)) (h (M.sp x) - h β) := by
      rcases hx with hx | hx
      · rw [hx, sub_self]
        exact x.upperTail_zero2 _
      · rw [hx, ← e1]
        exact (local_patching_exists.order_div_ge_iff hVanishMul x (hG.ne β)).mp ((hOpposite β).1 x (Or.inr hx))
    have e2 : v + approximation - h β = (f1 - h (M.sp x)) + (v - g) + (h (M.sp x) - h β) := by
      rw [hg]
      ring
    have h4 : x.OrderAtLeast3 (x.order3 (G β)) (v + approximation - h β) := by
      rw [e2, e1]
      exact hClSpec _ _ x _ _ _ (hClSpec _ _ x _ _ _ (hLocalError x) (hSectionLocalBound _ hSubMemE x)) h3
    have h5 := x.bounded_mul67 hVanishMul (x.ordGe_zero_algebraMap cl.valZero r)
      ((local_patching_exists.order_div_ge_iff hVanishMul x (hG.ne β)).mpr h4)
    rw [zero_add, ← Algebra.smul_def] at h5
    exact h5
  have hle : normalizedSectionSize M G v ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨maxIndex, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => M.v i v / componentGeneratorSize M G i)
    have hSizeEqRatio : normalizedSectionSize M G v = M.v maxIndex v / componentGeneratorSize M G maxIndex := hi1
    obtain ⟨c1, hc1⟩ := (hBaseBound.valuationCondition maxIndex).2 v
    obtain ⟨c2, hValWitness⟩ := (hBaseBound.valuationCondition maxIndex).2 (G ⟨maxIndex, P0 maxIndex⟩)
    have hGeneratorSizeEq : componentGeneratorSize M G maxIndex = b.1 c2 := by
      rw [← hValWitness]
      exact (hGeneratorValEq ⟨maxIndex, P0 maxIndex⟩ maxIndex (Or.inl rfl)).symm
    have hb1 : b.1 c1 ≠ 0 := by
      intro h0
      rw [hSizeEqRatio, hc1, h0, zero_div] at hlt
      simp at hlt
    have hb2 : b.1 c2 ≠ 0 := by
      rw [← hGeneratorSizeEq]
      exact hs0 maxIndex
    obtain ⟨c, hc⟩ : ∃ c : Ω, c = c2 / c1 := ⟨_, rfl⟩
    have hScaledSizeOne : b.1 c * normalizedSectionSize M G v = 1 := by
      rw [hSizeEqRatio, hc1, hGeneratorSizeEq, hc, map_div₀, div_mul_div_comm, mul_comm (b.1 c2),
        div_self (mul_ne_zero hb1 hb2)]
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at hScaledSizeOne
      exact zero_ne_one hScaledSizeOne
    have hValCLtOne : b.1 c < 1 := by
      by_contra h0
      push Not at h0
      have := one_lt_mul_of_le_of_lt h0 hlt
      rw [hScaledSizeOne] at this
      exact lt_irrefl _ this
    set u : S.ComponentPlace → F := fun β => c • ((v + approximation - h β) / G β) with hu
    set e : S.ComponentPlace → F := fun β => c • ((h β - approximation) / G β) with he
    have hRatioDecomp : ∀ β, c • v / G β = u β + e β := fun β => by
      simp only [hu, he, Algebra.smul_def, div_eq_mul_inv]
      ring
    have hUMem : ∀ β, u β ∈ M.CoordPolynomial β := fun β => hA c hValCLtOne.le hScaledSizeOne.le β
    have hErrorLtOne : ∀ (β : S.ComponentPlace) j, (j = β.1 ∨ j = (S.other4 β).1) → M.v j (e β) < 1 := by
      intro β j hj
      have hpos : 0 < M.v j (G β) := by
        rw [hGeneratorValEq β j hj]
        exact hGeneratorSizePos j
      simp only [he]
      rw [hBaseBound.smul, map_div₀]
      calc b.1 c * (M.v j (h β - approximation) / M.v j (G β)) ≤ b.1 c * 1 :=
            mul_le_mul' le_rfl ((div_le_one hpos).mpr (by rw [hGeneratorValEq β j hj]; exact hB β j hj))
        _ < 1 := by rw [mul_one]; exact hValCLtOne
    have huv : ∀ (β : S.ComponentPlace) j, (j = β.1 ∨ j = (S.other4 β).1) → M.v j (u β) ≤ 1 := by
      rintro β j (rfl | rfl)
      · exact (hUMem β).2.1
      · exact (hUMem β).2.2
    have hPairBound : ∀ (β : S.ComponentPlace) j, (j = β.1 ∨ j = (S.other4 β).1) →
        M.v j (c • v / G β) ≤ 1 ∧ M.red j (c • v / G β) = M.red j (u β) := by
      intro β j hj
      rw [hRatioDecomp]
      refine ⟨((M.v j).map_add _ _).trans (max_le (huv β j hj) (hErrorLtOne β j hj).le), ?_⟩
      rw [hM.mulLe _ _ _ (huv β j hj) (hErrorLtOne β j hj).le,
        (hM.regularMem _ _ (hErrorLtOne β j hj).le).mpr (hErrorLtOne β j hj), add_zero]
    have hScaledRatioMem : ∀ β : S.ComponentPlace, (fun _ : S.ι => c • v) β.1 / G β ∈ componentPlaceValuationSubring M β := by
      intro β
      show c • v / G β ∈ componentPlaceValuationSubring M β
      rw [(hRb β).1]
      obtain ⟨h1, h2⟩ := hPairBound β β.1 (Or.inl rfl)
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (((hRb β).1 (u β)).mp ((hRb β).2.2.2 (u β) (hUMem β)).1).2
    have hEvalEq : ∀ β ∈ S.nodeSupport2, M.ev β ((fun _ : S.ι => c • v) β.1 / G β) =
        M.ev (S.other4 β) ((fun _ : S.ι => c • v) (S.other4 β).1 / G β) := by
      intro β _
      show β.2.val (M.red β.1 (c • v / G β)) =
        (S.other4 β).2.val (M.red (S.other4 β).1 (c • v / G β))
      rw [(hPairBound β β.1 (Or.inl rfl)).2, (hPairBound β _ (Or.inr rfl)).2]
      exact ((hRb β).2.2.2 (u β) (hUMem β)).2.1.symm
    obtain ⟨φ', hφ', hPhiApprox⟩ := hon (fun _ => c • v) hScaledRatioMem hEvalEq
    have hPhiMemE : φ' ∈ E := ((g1.2.2.2.1 φ').mp hφ').1
    have hErrorSizeLtOne : normalizedSectionSize M G (c • v - φ') < 1 := by
      show Finset.univ.sup (fun i => M.v i (c • v - φ') / componentGeneratorSize M G i) < 1
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      rw [div_lt_one (hGeneratorSizePos i), Valuation.map_sub_swap]
      exact hPhiApprox i
    have hMinimalAtCorrection := hVMinimal (v - g - c⁻¹ • φ') (E.sub_mem hSubMemE (E.smul_mem _ hPhiMemE))
    have hCorrectionEq : g + (v - g - c⁻¹ • φ') = c⁻¹ • (c • v - φ') := by
      rw [smul_sub, inv_smul_smul₀ hc0]
      abel
    rw [hCorrectionEq, g1.2.2.2.2.1, map_inv₀, inv_eq_of_mul_eq_one_right hScaledSizeOne] at hMinimalAtCorrection
    exact lt_irrefl _ (hMinimalAtCorrection.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) hErrorSizeLtOne))
  refine ⟨v + approximation, fun β => ?_⟩
  have := hA 1 (by rw [map_one]) (by rw [map_one, one_mul]; exact hle) β
  rwa [one_smul] at this

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

/- Reading edition
Proves the local count identity relating frame weights to shifted coordinate orders on
equivalent branches, combining tangent solutions with frame order formulas and branch
centre uniqueness.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module
open scoped NNReal Classical

private theorem val_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : FunctionFieldInputs)
    (P : Place5 k F) : P.val 0 = 0 := (P.val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_order_ne_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place5 k F} {a : F} (h : P.order3 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_order_zero

theorem local_up_count_identity : LocalUpCountStep := by
  intro cl hK hC hS hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β a hT hβ hExists huniq
  have K := hK L Ω F b S V hb hV
  have hFull := hC L Ω F b S V hb hV f hT.full
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have first : ∀ β', V.Auxiliary3 Ω f β β' → S.branchCanonicalOrder β' = V.normalizedReductionOrder Ω β' (X.x - algebraMap Ω F a) - 1 := by
    intro γ hγ
    obtain ⟨π, hπ, hz⟩ := hT.vert γ.1
    have hr : algebraMap Ω F (π.2 - π.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 hπ).2.2.symm
    obtain ⟨c, hc⟩ := K.scale γ.1 _ ht
    have e : c • (X.x - algebraMap Ω F a) = (c * (π.2 - π.1)) • V.z γ.1 + algebraMap Ω F (c * (π.1 - a)) := by
      rw [hz, normalizedCoordinate2]
      simp only [Algebra.smul_def, map_mul]
      field_simp
      simp only [map_sub]
      ring
    have hGammaFix := hExists γ hγ
    rw [K.reduceUnit γ _ c hc, e] at hGammaFix ⊢
    rw [e] at hc
    generalize c * (π.2 - π.1) = u at hc hGammaFix
    generalize c * (π.1 - a) = w at hc hGammaFix
    have huw : b u ≤ 1 ∧ b w ≤ 1 := by
      by_cases hu : u = 0
      · rw [hu, zero_smul, zero_add, hV.ext] at hc
        simp [hu, hc]
      · have e' : u • V.z γ.1 + algebraMap Ω F w = u • (V.z γ.1 - algebraMap Ω F (-(w / u))) := by
          have : algebraMap Ω F u ≠ 0 := by simpa using hu
          simp only [Algebra.smul_def, map_neg, map_div₀]
          field_simp
          ring
        have hbu : b u ≠ 0 := by simpa using hu
        rw [e', K.smul, (K.parameterCondition γ.1 _).2, Valuation.map_neg, map_div₀, mul_max_of_nonneg _ _ zero_le, mul_one,
          mul_div_cancel₀ _ hbu] at hc
        exact max_le_iff.1 hc.le
    obtain ⟨u', hu'⟩ := hb.residue _ huw.1
    obtain ⟨w', hw'⟩ := hb.residue _ huw.2
    have h1 := (hV.frame γ.1).1
    rw [hV.mulLe _ _ _ (by rw [K.smul]; exact mul_le_one' huw.1 h1) (by rw [hV.ext]; exact huw.2),
      K.residue_map_smul _ _ _ _ hu' h1, K.const _ _ _ hw', (hV.frame γ.1).2] at hGammaFix ⊢
    refine (hD L _ (S.X γ.1) γ.2).2.2 u' w' (fun h => hGammaFix ?_) hGammaFix
    rw [h, zero_smul, zero_add]
    by_cases hw : w' = 0
    · rw [hw, map_zero, γ.2.valuation_order_zero]
    · exact cl.valZero _ _ _ _ hw
  refine ⟨first, ?_⟩
  have slope := hS L Ω F b S V hb hV f β _ hT.full hβ ht
  have fin := finite_setOf_order_ne_zero cl (V.Compatibility2 b f β) ht
  have up : ∀ y, V.Compatibility2 b f β y → y.order3 (X.x - algebraMap Ω F a) = 0 → X.K y = 0 := fun y hy h0 => by
    by_contra hGammaFix
    have hreg : y.OrderAtLeast3 0 X.x := by
      simpa using cl.dualSpan _ _ y 0 _ _ (Or.inr h0.ge) (y.ordGe_zero_algebraMap cl.valZero a)
    have := y.sub_val_upperTail_one cl hreg
    rw [huniq y hy hreg (hT.ramificationIndex y hreg hGammaFix), y.upperTail_iff_of_ne_zero ht] at this
    omega
  have e1 : fin.toFinset.filter (V.Compatibility2 b f β) = fin.toFinset := Finset.filter_true_of_mem fun y hy => by
    simpa using (fin.mem_toFinset.1 hy).1
  have e2 : (hFull.fin β).toFinset.filter (V.Auxiliary3 Ω f β) = (hFull.fin β).toFinset :=
    Finset.filter_true_of_mem fun y hy => (hFull.fin β).mem_toFinset.1 hy
  rw [finsum_cond_eq_finset_sum_filter _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, h'⟩,
    finsum_cond_eq_finset_sum_filter (V.Auxiliary3 Ω f β) _ _ fun y h _ => (hFull.fin β).mem_toFinset.2 h, e1, e2] at slope
  rw [ReductionData5.up, ReductionData5.descentMultiplicity, ReductionData5.identifiedPlaceCount,
    finsum_cond_eq_finset_sum_filter _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, fun h0 => h' (up y h h0)⟩,
    finsum_cond_eq_finset_sum_filter (V.Auxiliary3 Ω f β) _ _ fun y h _ => (hFull.fin β).mem_toFinset.2 h, e1, e2,
    Set.ncard_eq_toFinset_card _ fin, Set.ncard_eq_toFinset_card _ (hFull.fin β),
    Finset.sum_congr rfl fun γ hγ => first γ ((hFull.fin β).mem_toFinset.1 hγ),
    Finset.sum_congr rfl (g := fun y => y.order3 (X.x - algebraMap Ω F a) - 1) fun y hy => ?_]
  · simp only [Finset.sum_sub_distrib, slope, Finset.sum_const, nsmul_one]
    ring
  · have := (hD Ω F X y).2.2 1 (-a) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at this
    exact this (fin.mem_toFinset.1 hy).2

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

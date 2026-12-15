/- Reading edition
Combines genus, height, Jacobian, rank, chart and smoothness inputs into the final
assembled statement for this stage of the argument.
-/

import P.SurfaceInequalities.H.HalfMassBadReductionExample
import P.SurfaceInequalities.O.OcticPolynomialAtFiveIdentities
import P.SurfaceInequalities.O.OcticCurveNotGoodSplitPart2
import P.SurfaceInequalities.N.NodalDepthOfHyperellipticModels
import P.SurfaceInequalities.O.OneNodeBadReductionAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CurveData2

open SmoothCurveData Polynomial IntermediateField NumberField Coordinates4 EquivariantFiltrationPair
open EquivariantFiltrationPair.octic_polynomial_input_holds (localizationAtFive is_unit_two five_not_isUnit valuation_subring_ne_top4 squarefree_of_map_squarefree)

theorem done (g : HodgeIndexProperty.ArithmeticPrerequisites) (nodalReduction : ValuedFunctionFields.GluingAndGenusBound.FrameDifferentOrder) (hb : CurveArithmeticPrerequisites) (hj : WeightedCopyFamily.JacobianDerivationExists)
    (hr : WeightedCopyFamily.IndependentDerivationsAtDualisingZero) (hc : WeightedCopyFamily.BoundedLinearSystemSolution) (hs : WeightedCopyFamily.SmoothLocusOfJacobianDerivation) : ExistsHalfMassBadReductionCurve := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    octic_hyperelliptic_model_exists hb (A.map localizationAtFive.subtype) octic_map_separable.squarefree (by rw [octic_monic.natDegree_map, octic_natDegree])
  have hCoprime : IsCoprime A.reverse A.reverse.derivative := octic_reverse_eq ▸ reversed_isCoprime_derivative
  have hUnit : IsUnit (A.coeff 8) := octic_coeff_eight ▸ isUnit_one
  have sq := squarefree_of_map_squarefree _ 8 hUnit octic_map_separable.squarefree
  have a1 : A.coeff 0 ∈ IsLocalRing.maximalIdeal localizationAtFive ^ 2 := by
    rw [octic_coeff_zero, show (25 : localizationAtFive) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow five_not_isUnit 2
  have a0 : A.coeff 0 ≠ 0 := fun h => by
    have := congrArg localizationAtFive.subtype (octic_coeff_zero ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨C, ⟨e⟩, hT⟩ := exists_curve_of_nodal_closure_charts hb (dualising_smoothness_reduction_holds hr hc hs) hc two_pos hK hd.1
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x y A is_unit_two hd sq ⟨8, hUnit⟩ formally_unramified_derivative_quotient)
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x⁻¹ (y / x ^ 4) A.reverse is_unit_two
      (reverse_map (f := localizationAtFive.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree hCoprime)
      ⟨0, by rw [octic_reverse_eq, reversed_coeff_zero]; exact isUnit_one⟩ (formallyUnramified_quotient_deriv _ hCoprime)) hCoprime
    (nodal_depth_of_hyperelliptic hj hyperelliptic_integral_closure is_unit_two hd sq formally_unramified_derivative_quotient X_mem_span_polynomial_derivative a0 a1 octic_coeff_one) fun k _ _ =>
      Set.encard_le_one_iff.mpr fun c d h h' => (eq_zero_of_aeval_and_derivative_eq_zero k c h.1 h.2).trans (eq_zero_of_aeval_and_derivative_eq_zero k d h'.1 h'.2).symm
  obtain ⟨l, hLt, hl⟩ := errorSubspace.exists_place_five g.place
  replace hLt : l 25 < 1 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
    exact pow_lt_one₀ (apply_nonneg l 5) hLt two_ne_zero
  have h3 := three_le_genus_of_forms hb C K e hK _ hli hreg
  have h0 : ¬HasBoundedNodalModel C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := HodgeIndexProperty.plane_presentation_step_holds g.scheme_inputs_hold ℚ C
    obtain ⟨K', _, _, _, _, j, P, hPSpec, gen, -, -, rat⟩ :=
      HodgeIndexProperty.base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 25 * ι x ^ 6 - ι x ^ 2 + 25 := by
      rw [← map_pow, hd.2.2.1, octic_map_subtype]
      simp [map_ofNat]
    have top : adjoin Qbar {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (hPSpec.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin Qbar {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin Qbar {ι _, ι y} (by simp)
        · exact subset_adjoin Qbar {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.saturated_of_lift_base.valMul2 Qbar K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 25 * c ^ 6 - c ^ 2 + 25) two_pos
      have h1 : ι y ^ 2 = algebraMap Qbar K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := ValuedFunctionFields.IsCurveFunctionField.exists_transcendental5 (k := Qbar) (F := K')
      have h2 : adjoin Qbar {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have hPRatX : P.IsDefinedOver ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact not_good_split_of_octic_curve g.saturated_of_lift_base nodalReduction g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 hPRatX hLt
      (HodgeIndexProperty.good_split_step_holds g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.toImportedCharts g.chartData6 ℚ K' C j hPSpec n P _ l 0 (by omega) rat hPRatX h)
  exact ⟨C, l.maximalIdeal, h3, hl ▸ hT, h0, fun h => h0 (g.good_reduction_has_model ℚ C _ (hl ▸ valuation_subring_ne_top4) h)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CurveData2

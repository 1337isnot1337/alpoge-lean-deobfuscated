/- Reading edition
States an assembly result deriving a key bounded-keys conclusion from finite orbit,
scheme, Jacobian and several weighted-copy family inputs.
-/

import P.SurfaceInequalities.H.HyperellipticDepthWithSlope
import P.SurfaceInequalities.O.OcticCurveIntegralityAndBadReduction

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open SmoothCurveData Polynomial IntermediateField NumberField Coordinates4 EquivariantFiltrationPair OcticCurve IsLocalRing
open EquivariantFiltrationPair.octic_polynomial_input_holds (localizationAtFive is_unit_two isUnit_of_not_dvd_five five_not_isUnit squarefree_of_map_squarefree)

theorem exists_rational_curve_scaled_local (g : HodgeIndexProperty.ArithmeticPrerequisites) (nodalReduction : ValuedFunctionFields.GluingAndGenusBound.FrameDifferentOrder) (hb : CurveArithmeticPrerequisites) (hj : WeightedCopyFamily.JacobianDerivationExists)
    (hr : WeightedCopyFamily.IndependentDerivationsAtDualisingZero) (hc : WeightedCopyFamily.BoundedLinearSystemSolution) (hs : WeightedCopyFamily.SmoothLocusOfJacobianDerivation) : ExistsCurvesForEachMultiplicity := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨hOcticProp, hOcticCond, hCoeffEightEqOne, hOcticSpec⟩ := octic_coeff_facts (c : localizationAtFive)
  have a1 : (c : localizationAtFive) ∈ maximalIdeal localizationAtFive ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow five_not_isUnit m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : localizationAtFive) ^ 3) ^ 2) := .mul (by simpa using isUnit_of_not_dvd_five 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : localizationAtFive.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : localizationAtFive)).map localizationAtFive.subtype) := by
    rw [octic_map_subtype]
    exact (octic_separable (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map localizationAtFive.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := octic_hyperelliptic_model_exists hb _ sep (by rw [octic_map_subtype, octic_natDegree])
  have : CharZero K := algebraRat.charZero K
  have hyNeZero : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have huSpec := reversed_isCoprime_derivative u
  have hIsUnitCoeffEight : IsUnit ((A (c : localizationAtFive)).coeff 8) := hCoeffEightEqOne ▸ isUnit_one
  have sq := squarefree_of_map_squarefree _ 8 hIsUnitCoeffEight sep
  rw [reverse_map (f := localizationAtFive.subtype) Subtype.val_injective, octic_reverse_eq] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := ActiveKeysBounded.exists_curve_of_nodal_closure_charts hb (dualising_smoothness_reduction_holds hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero hyNeZero)
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x y _ is_unit_two hd sq ⟨8, hIsUnitCoeffEight⟩ (formally_unramified_derivative_quotient u))
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x⁻¹ (y / x ^ 4) _ is_unit_two hdr (Separable.squarefree huSpec)
      ⟨0, hOcticSpec ▸ isUnit_one⟩ (formallyUnramified_quotient_deriv _ huSpec)) huSpec
    (ActiveKeysBounded.nodal_depth_of_hyperelliptic (n := m) hj hyperelliptic_integral_closure is_unit_two hd sq (formally_unramified_derivative_quotient u)
      (.inr ⟨X_mem_span_polynomial_derivative u, fun h => q0 (by rw [← hOcticProp, h, map_zero]), by rwa [hOcticProp], hOcticCond⟩))
    (ActiveKeysBounded.nodal_depth_of_hyperelliptic hj hyperelliptic_integral_closure is_unit_two hdr (Separable.squarefree huSpec) (formallyUnramified_quotient_deriv _ huSpec) (.inl rfl))
    (by rwa [hOcticProp]) hOcticCond fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (eq_zero_of_aeval_and_derivative_eq_zero u k a h.1 h.2).trans (eq_zero_of_aeval_and_derivative_eq_zero u k d h'.1 h'.2).symm
  obtain ⟨l, hlProp, hl⟩ := errorSubspace.exists_place_five g.place
  have h3 := three_le_genus_of_forms hb C K e hK _ hli hreg
  have h0 : ¬HasBoundedNodalModel C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := HodgeIndexProperty.plane_presentation_step_holds g.scheme_inputs_hold ℚ C
    obtain ⟨K', _, _, _, _, j, P, hPSpec, gen, -, -, rat⟩ :=
      HodgeIndexProperty.base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, octic_map_subtype, map_natCast]
      simp [A]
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
    obtain ⟨D, hD⟩ := g.saturated_of_lift_base.valMul2 Qbar K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap Qbar K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := ValuedFunctionFields.IsCurveFunctionField.exists_transcendental5 (k := Qbar) (F := K')
      have h2 : adjoin Qbar {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have hPRatX : P.IsDefinedOver ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact not_good_split_of_octic_curve g.saturated_of_lift_base nodalReduction g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr hyNeZero) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 hPRatX hlProp
      (HodgeIndexProperty.good_split_step_holds g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.toImportedCharts g.chartData6 ℚ K' C j hPSpec n P _ l 0 (by omega) rat hPRatX h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT m0, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

/- Reading edition
Exhibits a finite place of ℚ above 5 matching the localization at five, then combines
Jacobian orbit finiteness with curve prerequisites to conclude a curve with one-node bad
reduction exists.
-/

import P.SurfaceInequalities.S.SingleNodeBadReductionExample
import P.SurfaceInequalities.O.OcticCurveNotGoodSplit
import P.SurfaceInequalities.C.CurveModelFinalStatement
import P.SurfaceInequalities.D.DegreeEstimateInputsCompleted

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.errorSubspace

open SmoothCurveData Polynomial IntermediateField NumberField Coordinates4 EquivariantFiltrationPair EquivariantFiltrationPair.octic_polynomial_input_holds

theorem exists_place_five (pl : TangentFrame.PlaceProperties) :
    ∃ l : FinitePlace ℚ, l 5 < 1 ∧ localizationAtFive = (l.maximalIdeal.valuation ℚ).valuationSubring := by
  obtain ⟨l, hl⟩ : ∃ l : FinitePlace ℚ, l ((5 : ℕ) : ℚ) ≠ 1 := by
    by_contra! h
    have := ((pl.plain ℚ).2.2.2.2 5 (by norm_num)).2
    simp only [h, Real.log_one, finsum_zero, Module.finrank_self, Nat.cast_one, one_mul] at this
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < (5 : ℕ))]
  have h1 : l ((5 : ℕ) : ℚ) < 1 := hl.lt_of_le (IsNonarchimedean.apply_natCast_le_one (f := fun x => l x) (by simp)
    (map_one l) fun a b => FinitePlace.add_le l a b)
  refine ⟨l, h1, ?_⟩
  rw [← l.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_lt_one_iff_mem,
    ← l.maximalIdeal.valuation_lt_one_iff_mem (K := ℚ)] at h1
  generalize l.maximalIdeal.valuation ℚ = w at h1
  replace h1 : w 5 < 1 := h1
  have int (n : ℤ) : w n ≤ 1 := intCast_mem w.valuationSubring n
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun q hq => ?_) fun h => ?_
  · obtain ⟨⟨a, s, hs⟩, e⟩ := IsLocalization.surj hValBound5.asIdeal.primeCompl (⟨q, hq⟩ : localizationAtFive)
    replace e : q * s = a := by simpa using congrArg localizationAtFive.subtype e
    obtain ⟨c, d, h⟩ : IsCoprime 5 s := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible.coprime_iff_not_dvd.mpr
      (by simpa [Ideal.primeCompl, fivePrime_asIdeal, Ideal.mem_span_singleton] using hs)
    have h2 : w (1 - c * 5) = 1 :=
      w.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (int c)).trans_lt h1)
    have h3 : q * (1 - c * 5) = (d * a : ℤ) := by
      have : (c * 5 + d * s : ℚ) = 1 := by exact_mod_cast h
      push_cast
      linear_combination d * e - q * this
    have h4 := int (d * a)
    rwa [← h3, map_mul, h2, mul_one] at h4
  · have : w 5⁻¹ ≤ 1 := (h.ge (ValuationSubring.mem_top _) : (5⁻¹ : ℚ) ∈ w.valuationSubring)
    rw [map_inv₀, inv_le_one_iff₀] at this
    exact h1.not_ge (this.resolve_left (by simp))

theorem done (g : HodgeIndexProperty.ArithmeticPrerequisites) (nodalReduction : ValuedFunctionFields.GluingAndGenusBound.FrameDifferentOrder) (hb : CurveArithmeticPrerequisites) (hj : WeightedCopyFamily.JacobianDerivationExists)
    (hr : WeightedCopyFamily.IndependentDerivationsAtDualisingZero) (hc : WeightedCopyFamily.BoundedLinearSystemSolution) (hs : WeightedCopyFamily.SmoothLocusOfJacobianDerivation) : ExistsOneNodeBadReductionCurve := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    octic_hyperelliptic_model_exists hb (A.map localizationAtFive.subtype) octic_map_separable.squarefree (by rw [octic_monic.natDegree_map, octic_natDegree])
  have hCoprime : IsCoprime A.reverse A.reverse.derivative := octic_reverse_eq ▸ reversed_isCoprime_derivative
  have hLeadUnit : IsUnit (A.coeff 8) := octic_coeff_eight ▸ isUnit_one
  obtain ⟨C, 𝒳, hModel, t, i, ⟨e⟩, hiff⟩ := reciprocal_chart_model_reduction2 hb (dualising_smoothness_reduction_holds hr hc hs) (sector_piece_of_cramer_bound hc) ℚ K localizationAtFive x A A.reverse hK hd.1
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x y A is_unit_two hd (squarefree_of_map_squarefree _ 8 hLeadUnit octic_map_separable.squarefree)
      ⟨8, hLeadUnit⟩ formally_unramified_derivative_quotient)
    (nodal_chart_reduction_holds hj hyperelliptic_integral_closure ℚ K localizationAtFive x⁻¹ (y / x ^ 4) A.reverse is_unit_two
      (reverse_map (f := localizationAtFive.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree hCoprime)
      ⟨0, by rw [octic_reverse_eq, reversed_coeff_zero]; exact isUnit_one⟩ (formallyUnramified_quotient_deriv _ hCoprime)) hCoprime
  obtain ⟨l, hlMem, hl⟩ := exists_place_five g.place
  have h3 := three_le_genus_of_forms hb C K e hK _ hli hreg
  have h0 : ¬HasBoundedNodalModel C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := HodgeIndexProperty.plane_presentation_step_holds g.scheme_inputs_hold ℚ C
    obtain ⟨K', _, _, _, _, j, P, hPSpec, gen, -, -, rat⟩ :=
      HodgeIndexProperty.base_estimates_of_scheme_inputs g.scheme_inputs_hold g.schemeData2 g.isGalois2 g.varietyBounds g.towerInput3 g.expTower ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 5 * ι x ^ 6 - ι x ^ 2 + 5 := by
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
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 5 * c ^ 6 - c ^ 2 + 5) two_pos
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
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 hPRatX hlMem
      (HodgeIndexProperty.good_split_step_holds g.saturated_of_lift_base g.scheme_inputs_hold g.schemeData2 g.toImportedCharts g.chartData6 ℚ K' C j hPSpec n P _ l 0 (by omega) rat hPRatX h)
  refine ⟨C, l.maximalIdeal, h3, hl ▸ ⟨𝒳, hModel, t, i, (hiff 1).mpr fun k _ _ => ?_⟩, h0,
    fun h => h0 (g.good_reduction_has_model ℚ C _ (hl ▸ valuation_subring_ne_top4) h)⟩
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro c d ⟨c1, c2⟩ ⟨d1, d2⟩
  rw [eq_zero_of_aeval_and_derivative_eq_zero k c c1 c2, eq_zero_of_aeval_and_derivative_eq_zero k d d1 d2]

end ArithmeticCore.BogomolovMiyaokaYauTheory.errorSubspace

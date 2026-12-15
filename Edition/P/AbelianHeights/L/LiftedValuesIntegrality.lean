/- Reading edition
Proves that suitable products of lifted coordinate values lie in the valuation ring,
assembling the extension, étale derivation and divisor hypotheses.
-/

module
public import P.AbelianHeights.V.ValuationIntegralityLemmas

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.extensionImpliesReduction
open MvPolynomial ArithmeticCore.V.Vojta Fintype LiftedValuesIntegral

public theorem lifted_values_integral : LiftedValuesIntegral := by
  intro hIJ hAux hR ι α β γ K _ _ _ _ s ρ b n w θ u v π p _ hp ha c hc S _ _ O t y f hf i j a
  obtain ⟨hinj, hfp, hfCond, hfExtra, hF⟩ := hf
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S).injective p
  have hAevalCast : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      aeval (R := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) t (map (Int.castRingHom _) g) = aeval t g := fun g => by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have hLeadCoeffNe : (map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) π.Δ).coeff (Finsupp.single 0 π.Δ.totalDegree) ≠ 0 :=
    coeff_map_ne_zero_of_bounded p π.size.2.2.1 hp π.ne_zero.2.2.1
  have hMapNe5 : map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) π.Δ ≠ 0 := fun h => hLeadCoeffNe (by rw [h]; simp)
  have hDeltaNe : aeval t π.Δ ≠ 0 := by
    rw [← hAevalCast]
    exact (map_ne_zero_iff _ hinj).2 hMapNe5
  have hHomMap := π.homogeneous.1.map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))
  have hDegF := hHomMap.totalDegree hMapNe5
  have hres : ∀ g : MvPolynomial (Fin (n + 1)) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p), g ≠ 0 → ¬ f ∣ rename Fin.succ g :=
    fun g hg => hR _ (n + 1) _ f g (by rw [hDegF]; exact hHomMap) (by rw [hDegF]; exact hLeadCoeffNe) hg hfp hfCond
  have hAevalMem5 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval t g ∈ O := fun g => by
    rw [← hAevalCast]; exact (hfExtra _).1
  have hsep : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (e : ℕ), Polynomial.derivative π.F * p₁ + π.F * p₂ = Polynomial.C π.Δ ^ e := by
    obtain ⟨a₁, a₂, h⟩ := Ideal.mem_span_pair.mp π.separable
    exact ⟨a₂, a₁, 1, by rw [pow_one, ← h]; ring⟩
  let etalePair : StandardEtalePair (MvPolynomial (Fin (n + 2)) ℤ) := ⟨π.F, π.monic.1, Polynomial.C π.Δ, hsep⟩
  letI : Algebra (MvPolynomial (Fin (n + 2)) ℤ) S := (aeval (R := ℤ) t).toRingHom.toAlgebra
  have hHasMap : etalePair.HasMap y := ⟨by rw [Polynomial.aeval_def]; exact hF, by
    rw [Polynomial.aeval_C]; exact hDeltaNe.isUnit⟩
  let ev : etalePair.Ring →+* S := (etalePair.lift y hHasMap).toRingHom
  have hEvAlg : ∀ g, ev (algebraMap _ etalePair.Ring g) = aeval t g := fun g => (etalePair.lift y hHasMap).commutes g
  have hEvX : ev etalePair.X = y := etalePair.lift_X y hHasMap
  set ringGens : Fin (n + 2) → etalePair.Ring := fun j => algebraMap (MvPolynomial (Fin (n + 2)) ℤ) etalePair.Ring (X j) with hHDef4
  have hAevalEq6 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval ringGens g = algebraMap _ etalePair.Ring g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => first | simp | rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hf, ringGens]
  have hAevalAlgMap : (aeval ringGens).toRingHom = algebraMap _ etalePair.Ring := RingHom.ext hAevalEq6
  have hDeltaUnit : IsUnit (aeval ringGens π.Δ) := by
    rw [hAevalEq6]
    have h2 : IsUnit (Polynomial.aeval etalePair.X (Polynomial.C π.Δ)) := StandardEtalePair.hasMap_X.2
    rwa [Polynomial.aeval_C] at h2
  have hFH : π.F.eval₂ (aeval ringGens).toRingHom etalePair.X = 0 := by
    rw [hAevalAlgMap, ← Polynomial.aeval_def]
    exact (StandardEtalePair.hasMap_X (P := etalePair)).1
  obtain ⟨i₀, j₀, hPoint⟩ := π.point
  have hP := hPoint etalePair.Ring ringGens etalePair.X hDeltaUnit.unit hDeltaUnit.unit_spec.symm hFH
  set xH : Option ι → etalePair.Ring := fun o => hDeltaUnit.unit⁻¹.1 * (π.num o).eval₂ (aeval ringGens).toRingHom etalePair.X with hxH
  set invCoords : Fin π.N → etalePair.Ring := fun k => hDeltaUnit.unit⁻¹.1 * (π.polys4 k).eval₂ (aeval ringGens).toRingHom etalePair.X with hHEval2
  have hPFirst2 : Specialises2 w (xH ∘ some) := hP.1
  have hBaseEq : ∀ j, ringGens j = ∑ q, (π.ℓ j q : etalePair.Ring) * weightedTripleMonomial ρ θ u xH q := hP.2.2.1
  have hBaseComp : invCoords ∘ π.base = ringGens := hP.2.2.2.1
  have hProductEq : ∀ q, invCoords (π.product q) = π.lead * weightedTripleMonomial ρ θ u xH q := hP.2.2.2.2.1
  have hRelZero : ∀ i, aeval invCoords (π.rel i) = 0 := hP.2.2.2.2.2.1
  have hEqnEval : ∀ k, (π.eqn k).eval₂ (aeval ringGens).toRingHom (invCoords k) = 0 := hP.2.2.2.2.2.2
  have hEvalComp3 : ev.comp (aeval ringGens).toRingHom = (aeval (R := ℤ) t).toRingHom := by
    rw [hAevalAlgMap]; exact RingHom.ext hEvAlg
  have hEvInv : ev (hDeltaUnit.unit⁻¹.1) = (aeval t π.Δ)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
    exact congrArg _ (RingHom.congr_fun hEvalComp3 π.Δ)
  have hPolyEval2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      ev (P.eval₂ (aeval ringGens).toRingHom etalePair.X) = P.eval₂ (aeval (R := ℤ) t).toRingHom y := fun P => by
    rw [Polynomial.hom_eval₂, hEvalComp3, hEvX]
  have hL : ∀ o, ev (xH o) = presentationCoordinate π t y o := fun o => by
    simp only [xH, presentationCoordinate, map_mul, hEvInv, hPolyEval2]
  have hEvalH3 : ∀ j, ev (ringGens j) = t j := fun j => by
    show ev (algebraMap (MvPolynomial (Fin (n + 2)) ℤ) etalePair.Ring (X j)) = t j
    rw [hEvAlg, aeval_X]
  have hEvalBase : ∀ j, ev (invCoords (π.base j)) = t j := fun j => by
    rw [show invCoords (π.base j) = ringGens j from congrFun hBaseComp j, hEvalH3]
  have hIndetProp : Specialises2 w (presentationCoordinate π t y ∘ some) := fun g hg => by
    have := congrArg ev (hPFirst2 g hg)
    rw [map_aeval_int, map_zero] at this
    simpa [Function.comp_def, hL] using this
  have hint : ∀ k, ev (invCoords k) ∈ O := fun k => by
    refine root_mem_valuation_subring_of_monic3 O ((π.monic.2 k).map (aeval (R := ℤ) t).toRingHom) (fun l => ?_) (r := ev (invCoords k)) ?_
    · rw [Polynomial.coeff_map]; exact hAevalMem5 _
    · rw [Polynomial.eval_map, ← hEvalComp3, ← Polynomial.hom_eval₂, hEqnEval, map_zero]
  set valCoords : Fin π.N → O := fun k => ⟨ev (invCoords k), hint k⟩ with hLiftDef6
  have hCoordsEval : ∀ g : MvPolynomial (Fin π.N) ℤ, ((aeval valCoords g : O) : S) = ev (aeval invCoords g) := fun g => by
    show algebraMap O S _ = _
    rw [map_aeval_int, map_aeval_int]
    rfl
  have hMvEval : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      ((aeval (fun j => valCoords (π.base j)) g : O) : S) = aeval t g := fun g => by
    show algebraMap O S _ = _
    rw [map_aeval_int]
    exact congrArg (fun x => aeval x g) (funext hEvalBase)
  have hSmooth := π.smooth (IsLocalRing.ResidueField O) (fun k => IsLocalRing.residue O (valCoords k))
    (fun i => by
      rw [← map_aeval_int, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, hCoordsEval, hRelZero, map_zero,
        map_zero]
      exact zero_lt_one)
    (by
      rw [show ((fun k => IsLocalRing.residue O (valCoords k)) ∘ π.base) =
          (fun j => IsLocalRing.residue O (valCoords (π.base j))) from rfl, ← map_aeval_int,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, hMvEval, ← hAevalCast]
      exact ((hfExtra _).2).2 hfCond)
    (by
      intro h0
      rw [show ((fun k => IsLocalRing.residue O (valCoords k)) ∘ π.base ∘ Fin.succ) =
          (fun j => IsLocalRing.residue O (valCoords (π.base j))) ∘ Fin.succ from rfl, ← aeval_rename, ← map_aeval_int,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, hMvEval, ← hAevalCast, map_rename] at h0
      exact hres _ (map_ne_zero_of_bounded p π.size.2.2.2.2.2.1 hp π.ne_zero.2.2.2.1) (((hfExtra _).2).1 h0))
  have hRelValuation : hasNonsingularMinor (card (Fin (n + 2))) π.rel (ev ∘ invCoords) (O.valuation · = 1) := by
    rw [Fintype.card_fin]
    exact nonsingularMinor_lift_residue O (n + 2) π.rel valCoords hSmooth
  have hDerivExt : ∀ ξ : Fin (n + 2) → S, ∃ δ, SlotRelation.IsPDerivation p ev 1 δ ∧ ∀ j, δ (invCoords (π.base j)) = ξ j := fun ξ => by
    obtain ⟨δ, hδ, hDeltaBase⟩ := hAux p (Fin (n + 2)) S etalePair ev ξ
    exact ⟨δ, hδ, fun j => by rw [show invCoords (π.base j) = ringGens j from congrFun hBaseComp j]; exact hDeltaBase j⟩
  obtain ⟨deltaMap, hDetBound, hDeltaZ⟩ := hIJ p etalePair.Ring S (Fin π.N) ℕ (Fin (n + 2)) O ev invCoords π.base π.rel hRelZero hint hRelValuation hDerivExt
  set δ : MvPolynomial ι ℤ → S := fun g => deltaMap (aeval (xH ∘ some) g) with hDeltaDef
  have hEvComp : ev.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom = (aeval (R := ℤ) (presentationCoordinate π t y ∘ some)).toRingHom :=
    RingHom.ext fun g => by
      show ev (aeval (xH ∘ some) g) = aeval (presentationCoordinate π t y ∘ some) g
      rw [map_aeval_int]
      simp [Function.comp_def, hL]
  have hChartEquations : IsConeDerivation p (Specialization12.differenceChartEquations w) (presentationCoordinate π t y ∘ some) δ := by
    refine ⟨?_, fun G hG => ?_⟩
    · have := hDetBound.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom
      rwa [hEvComp] at this
    · have hG' : aeval w G = 0 := by simpa [Specialization12.differenceChartEquations] using hG
      show deltaMap (aeval (xH ∘ some) G) = 0
      rw [hPFirst2 G hG', hDetBound.map_zero5]
  set coneVals : β × α × α → S := weightedTripleMonomial ρ θ u (presentationCoordinate π t y) with hConeDef
  have hEvalCone : ∀ q, ev (weightedTripleMonomial ρ θ u xH q) = coneVals q := fun q => by
    simp only [weightedTripleMonomial, coneVals, map_mul, map_pow, hL]
  have hLeadNe : (π.lead : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    intro hd
    have h1 : π.lead ≤ s := by have := π.size.1; omega
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    exact absurd (Nat.le_of_dvd π.ne_zero.2.1 hd) (by omega)
  have hMemO : ∀ q, coneVals q ∈ O := fun q => by
    have h := hint (π.product q)
    rw [hProductEq, map_mul, map_natCast, hEvalCone] at h
    rw [← inv_mul_cancel_left₀ hLeadNe (coneVals q)]
    exact mul_mem (natCast_inv_mem p O _) h
  have hDeltaMem : ∀ q, deltaMap (weightedTripleMonomial ρ θ u xH q) ∈ O := fun q => by
    refine pDerivation_mem_of_mul_nat p O hDetBound π.lead _ hLeadNe (by rw [hEvalCone]; exact hMemO q) ?_
    rw [← hProductEq]
    exact hDeltaZ _
  have htS : ∀ j, t j = ∑ q, (π.ℓ j q : S) * coneVals q := fun j => by
    rw [← hEvalH3, hBaseEq j, map_sum]
    simp only [map_mul, map_intCast, hEvalCone]
  have hValNotLt : ¬ O.valuation (t 1) < 1 := by
    intro h
    rw [← aeval_X (R := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) t 1] at h
    refine hres (X 0) (X_ne_zero _) ?_
    rw [rename_X, Fin.succ_zero_eq_one]
    exact ((hfExtra _).2).1 h
  obtain ⟨qs, hqs⟩ := exists_unit_of_sum_not_lt O coneVals (π.ℓ 1) hMemO (by rw [← htS]; exact hValNotLt)
  obtain ⟨a₀, ha₀⟩ := ha
  have hθ₀ : presentationCoordinate π t y (some (θ a₀)) = 1 := by
    have h := hIndetProp (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using h
  haveI : Nonempty α := ⟨a₀⟩
  obtain ⟨a', ha'⟩ := Finite.exists_max fun a => O.valuation (presentationCoordinate π t y (some (θ a)))
  have h1 : 1 ≤ O.valuation (presentationCoordinate π t y (some (θ a'))) := by
    simpa [hθ₀] using ha' a₀
  have hM : O.valuation (coneVals (qs.1, a', a')) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hMemO _)) ?_
    rw [← hqs]
    simp only [coneVals, weightedTripleMonomial, map_mul, map_pow]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (ha' _) ρ) _) (ha' _)
  have hValNe : presentationCoordinate π t y (some (θ a')) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact not_le.mpr zero_lt_one h1
  have hDerivRelation : isIntegralWittPoint p O (presentationCoordinate π t y ∘ some ∘ θ) (fun b => δ (X (θ b))) a' := by
    refine ⟨hValNe, fun b' => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      rw [← O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (by rwa [Ne, map_eq_zero]))).2 (ha' b')
    · simp only [δ, aeval_X, Function.comp_apply]
      set coneFactor := xH none * xH (some (u qs.1)) * xH (some (θ a')) ^ ρ with hHAux10
      have hConeSplit : ∀ b'', weightedTripleMonomial ρ θ u xH (qs.1, a', b'') = coneFactor * xH (some (θ b'')) := fun _ => rfl
      have hE : ∀ b'', ev coneFactor ^ p * deltaMap (xH (some (θ b''))) + presentationCoordinate π t y (some (θ b'')) ^ p * deltaMap coneFactor ∈ O :=
        fun b'' => by
          rw [← hL, ← hDetBound.map_mul, ← hConeSplit]
          exact hDeltaMem _
      have hShiftMul : ∀ b'', ev coneFactor * presentationCoordinate π t y (some (θ b'')) = coneVals (qs.1, a', b'') := fun b'' => by
        rw [← hL, ← map_mul, ← hConeSplit, hEvalCone]
      exact normalized_cross_difference_mem O p (by rw [hShiftMul]; exact hM) (hE a') (hE b') (by rw [hShiftMul]; exact hMemO _)
  obtain ⟨i', hi'⟩ := hc S O (presentationCoordinate π t y ∘ some) δ a' hIndetProp hChartEquations hDerivRelation j
  exact combined_product_mem O p ρ b hi' (ha' a) h1 (hMemO (i', a', a')) (hMemO (i, a', a'))

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.extensionImpliesReduction

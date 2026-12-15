/- Reading edition
Establishes base-change compatibility for discriminant evaluation and partial derivatives,
then applies the discriminant ideal square criterion to a Laurent branch over a base ring
to deduce a branch discriminant relation.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PrimitiveTripleDenominatorClearing
import P.GeometricBounds.D.DiscriminantDenominatorClearing
import P.GeometricBounds.N.NodalReductionAndPowerSeriesDivisibility
import P.GeometricBounds.P.PowerSeriesDerivativesAndCrossProducts

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

private lemma eval_smul_of_isHomogeneous5 {O S : Type} [CommRing O] [CommRing S] {P : CoordDual O} {n : ℕ}
    (h : P.IsHomogeneous n) (g : O →+* S) (c : S) (y : Fin 3 → S) :
    eval₂ g (fun k => c * y k) P = c ^ n * eval₂ g y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupportSum : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSupportSum]
  ring

private lemma value_map_ringHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CoordDual A) : coeffInvariant Δ (map f G) = f (coeffInvariant Δ G) := by
  simp only [coeffInvariant, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma pderiv_eval_map_eq_eval2 {O E S : Type} [CommRing O] [CommRing E] [CommRing S] [Algebra E S]
    (f : O →+* E) (G : CoordDual O) (y : Fin 3 → S) (l : Fin 3) :
    evalGradient (map f G) y l = eval₂ ((algebraMap E S).comp f) y (pderiv l G) := by
  rw [evalGradient, pderiv_map, aeval_def, eval₂_map]

theorem branch_discriminant_of_ideal_square : BranchIntegralityFromIdealSquare := by
  intro hsq δ Δ hδ hΔ O E _ _ _ _ _ _ G x X ρ c i hG hTrans6 hx hB hc hW
  obtain ⟨hBFirst, hBSecond, hBThird, -, hBLast⟩ := hB
  set f := algebraMap O E with hfDef
  have hf : Function.Injective f := IsFractionRing.injective O E
  set κ := HahnSeries.ofPowerSeries ℤ E with hKappaDef
  have hκ : Function.Injective κ := HahnSeries.ofPowerSeries_injective
  set m : (PowerSeries O) →+* PowerSeries E := PowerSeries.map f with hValMul
  have hm : Function.Injective m := PowerSeries.map_injective f hf
  set ι : (PowerSeries O) →+* E⸨X⸩ := κ.comp m with hIotaDef
  have hι : Function.Injective ι := hκ.comp hm
  set toPowerSeries2 : O →+* PowerSeries E := (algebraMap E (PowerSeries E)).comp f with hBaseMap2
  choose P hP using fun j => SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.exists_power_series_of_neg_coeff_eq_zero (X j) (hBSecond j).2
  obtain ⟨r, hr⟩ := SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.exists_power_series_of_neg_coeff_eq_zero ρ hBThird
  have hP0 : ∀ j, PowerSeries.constantCoeff (P j) = x j := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hP]
    exact (hBSecond j).1
  have hr0 : PowerSeries.constantCoeff r = ρ.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hr]
    rfl
  have hEvalMap3 : ∀ (y : Fin 3 → PowerSeries E) (F : CoordDual O),
      κ (eval₂ toPowerSeries2 y F) = eval₂ ((algebraMap E E⸨X⸩).comp f) (fun j => κ (y j)) F := by
    intro y F
    rw [eval₂_comp_left]
    congr 1
  have hXEqKappaP : X = fun j => κ (P j) := funext fun j => (hP j).symm
  subst hXEqKappaP
  have hPG : eval₂ toPowerSeries2 P G = 0 := by
    apply hκ
    rw [hEvalMap3, map_zero, ← hBFirst, aeval_def, eval₂_map]
  have hCrossDeriv : ∀ l, (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l =
      r * eval₂ toPowerSeries2 P (pderiv l G) := by
    intro l
    apply hκ
    have h1 := congrFun hBLast l
    have h2 := congrFun (SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.map_cross_product κ P fun k => PowerSeries.derivative (R := E) (P k)) l
    have h3 : (fun k => LaurentSeries.derivative E (κ (P k))) =
        ⇑κ ∘ fun k => PowerSeries.derivative (R := E) (P k) :=
      funext fun k => SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.derivative_ofPowerSeries2 (P k)
    rw [map_mul, hEvalMap3, hr, ← pderiv_eval_map_eq_eval2]
    rw [h2, ← h3]
    exact h1
  set c₀ := c.powerSeriesPart with hC0Def
  have hcc : c = HahnSeries.single c.order 1 * κ c₀ :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  have hConstCoeffNeZero : PowerSeries.constantCoeff c₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using HahnSeries.coeff_order_eq_zero.not.mpr hc
  have hZc : ∀ j (n : ℕ), ∃ a, f a = PowerSeries.coeff n (c₀ * P j) := by
    intro j n
    have h : (c * κ (P j)).coeff ((n : ℤ) + c.order) ∈ (f.range : Set E) := hW j _
    have hScaleKappa : c * κ (P j) = HahnSeries.single c.order 1 * κ (c₀ * P j) := by
      rw [map_mul, ← mul_assoc, ← hcc]
    rw [hScaleKappa, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h
    exact RingHom.mem_range.mp h
  choose z hz using hZc
  set Z : Fin 3 → (PowerSeries O) := fun j => PowerSeries.mk (z j) with hZDef3
  have hMapZEq : ∀ j, m (Z j) = c₀ * P j := by
    intro j
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz]
  obtain ⟨idx, hj0⟩ := Function.ne_iff.mp hx
  have hZNeZero : Z ≠ 0 := by
    intro hZZero
    have h := congrArg PowerSeries.constantCoeff (hMapZEq idx)
    rw [hZZero, Pi.zero_apply, map_zero, map_zero, map_mul, hP0] at h
    exact mul_ne_zero hConstCoeffNeZero hj0 h.symm
  obtain ⟨g, hg0, Y, hYSpec13, hFactorEq⟩ := SeriesExpansion.BranchDifferentialIntegrality.PrimitiveTripleDenominators.exists_pointFactor_quotient Z hZNeZero
  have hYNeZero : Y ≠ 0 := by
    rintro rfl
    apply hZNeZero
    funext j
    simp [hFactorEq j]
  set v := m g with hvDef2
  have hvNeZero : v ≠ 0 := (map_ne_zero_iff m hm).mpr hg0
  set Ŷ : Fin 3 → PowerSeries E := fun j => m (Y j) with hYHat
  have hScaledEq : (fun k => v * Ŷ k) = fun k => c₀ * P k :=
    funext fun k => by simp only [v, Ŷ, ← map_mul, ← hFactorEq k, hMapZEq]
  have hEvalComm : ∀ F : CoordDual O, m (eval Y (map (algebraMap O (PowerSeries O)) F)) = eval₂ toPowerSeries2 Ŷ F := by
    intro F
    rw [eval_map, eval₂_comp_left]
    congr 1
    ext a n
    simp [m, toPowerSeries2, PowerSeries.coeff_C]
  have hEvalYGZero : eval Y (map (algebraMap O (PowerSeries O)) G) = 0 := by
    apply hm
    rw [hEvalComm, map_zero]
    have h := eval_smul_of_isHomogeneous5 hG toPowerSeries2 v Ŷ
    rw [hScaledEq, eval_smul_of_isHomogeneous5 hG, hPG, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hvNeZero)
  have hPderivEval : ∀ l, v ^ (δ - 1) * eval₂ toPowerSeries2 Ŷ (pderiv l G) =
      c₀ ^ (δ - 1) * eval₂ toPowerSeries2 P (pderiv l G) := by
    intro l
    rw [← eval_smul_of_isHomogeneous5 hG.pderiv, ← eval_smul_of_isHomogeneous5 hG.pderiv, hScaledEq]
  have hWronskian : v ^ 2 • (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) =
      c₀ ^ 2 • (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) := by
    have h := congrArg (fun w : Fin 3 → PowerSeries E =>
      w ⨯₃ fun k => PowerSeries.derivative (R := E) (w k)) hScaledEq
    rw [SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.cross_derivation_smul, SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.cross_derivation_smul] at h
    exact h
  set τ := P i ^ (δ - 3) * r with hTau4
  have hTauPderivEq : ∀ l, τ * eval₂ toPowerSeries2 Ŷ (pderiv l G) =
      Ŷ i ^ (δ - 3) * (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    have e1 := hPderivEval l
    have e2 := hCrossDeriv l
    have hEqAtL := congrFun hWronskian l
    have hScaledAtI : v * Ŷ i = c₀ * P i := congrFun hScaledEq i
    have hPowEq7 : (v * Ŷ i) ^ k = (c₀ * P i) ^ k := by rw [hScaledAtI]
    simp only [Pi.smul_apply, smul_eq_mul, show k + 3 - 1 = k + 2 by omega] at e1 hEqAtL
    simp only [τ, show k + 3 - 3 = k by omega]
    apply mul_left_cancel₀ (pow_ne_zero (k + 2) hvNeZero)
    linear_combination (P i ^ k * r) * e1 - (v ^ k * Ŷ i ^ k) * hEqAtL -
      (c₀ ^ 2 * (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l) * hPowEq7 -
      (P i ^ k * c₀ ^ (k + 2)) * e2
  set t := κ τ with htDef
  have hPderivMap : ∀ l, m (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      eval₂ toPowerSeries2 Ŷ (pderiv l G) := by
    intro l
    rw [pderiv_map, hEvalComm]
  have hCrossMap : ∀ l, m ((Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) =
      (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    have h := congrFun (SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.map_cross_product m Y fun k => PowerSeries.derivative (R := O) (Y k)) l
    have hd : (⇑m ∘ fun k => PowerSeries.derivative (R := O) (Y k)) =
        fun k => PowerSeries.derivative (R := E) (Ŷ k) :=
      funext fun k => (SeriesExpansion.BranchDifferentialIntegrality.PowerSeriesDifferentialIdentities.derivative_map4 f (Y k)).symm
    rw [hd] at h
    exact h
  have ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) := by
    intro l
    show κ τ * κ (m _) = κ (m _)
    rw [hPderivMap, ← map_mul, hTauPderivEq, map_mul m, map_pow m, hCrossMap]
  obtain ⟨l, hl⟩ : ∃ l, eval₂ f x (pderiv l G) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    set toAlgClosure : O →+* AlgebraicClosure E := (algebraMap E (AlgebraicClosure E)).comp f
    have hMapInj : Function.Injective toAlgClosure := (algebraMap E (AlgebraicClosure E)).injective.comp hf
    have hDeltaMapNeZero : coeffInvariant Δ (map toAlgClosure G) ≠ 0 := by
      rw [value_map_ringHom]
      exact (map_ne_zero_iff toAlgClosure hMapInj).mpr hTrans6
    apply hDeltaMapNeZero
    refine (hΔ.2.2 (AlgebraicClosure E) (map toAlgClosure G) (hG.map toAlgClosure)).mpr
      ⟨fun j => algebraMap E (AlgebraicClosure E) (x j), ?_, ?_⟩
    · intro h0
      apply hx
      funext j
      exact (algebraMap E (AlgebraicClosure E)).injective (by simpa using congrFun h0 j)
    · funext l
      have h := congrArg (algebraMap E (AlgebraicClosure E)) (hcon l)
      rw [map_zero, eval₂_comp_left] at h
      rw [pderiv_eval_map_eq_eval2, Algebra.algebraMap_self, RingHom.id_comp]
      exact h
  have hExistsPderivNeZero : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0 := by
    refine ⟨l, fun h0 => hl ?_⟩
    have h1 := congrArg PowerSeries.constantCoeff (hPderivEval l)
    have h2 : PowerSeries.constantCoeff (eval₂ toPowerSeries2 P (pderiv l G)) = eval₂ f x (pderiv l G) := by
      rw [eval₂_comp_left]
      have hx' : (⇑PowerSeries.constantCoeff ∘ P) = x := funext hP0
      rw [hx']
      congr 1
    rw [← hPderivMap, h0, map_zero, mul_zero, map_zero, map_mul, map_pow, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hConstCoeffNeZero)
  have hBranchProp := fun j => SeriesExpansion.BranchDifferentialIntegrality.DiscriminantDenominators.exists_coord_pow_mul_scaled_value_in_range hsq hδ hΔ ι (hG.map (algebraMap O (PowerSeries O))) hEvalYGZero (t := t)
    (fun k => ⟨_, (ht k).symm⟩) j
  have hDeltaGMapEq : coeffInvariant Δ (map (algebraMap O (PowerSeries O)) G) =
      algebraMap O (PowerSeries O) (coeffInvariant Δ G) := value_map_ringHom _ _ _
  have hTSqDeltaMemRange : t ^ 2 * ι (coeffInvariant Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    SeriesExpansion.BranchDifferentialIntegrality.PrimitiveTripleDenominators.mem_range_of_primitive_coord_powers ι hι hYSpec13 hYNeZero fun j => (hBranchProp j).1
  have hTMulDeltaMemRange : t * ι (coeffInvariant Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    SeriesExpansion.BranchDifferentialIntegrality.PrimitiveTripleDenominators.mem_range_of_primitive_coord_powers ι hι hYSpec13 hYNeZero fun j => (hBranchProp j).2
  have hconst : ∀ b : PowerSeries E, κ b ∈ ι.range → PowerSeries.constantCoeff b ∈ f.range := by
    rintro b ⟨q, hq⟩
    have hb : m q = b := hκ hq
    refine ⟨PowerSeries.constantCoeff q, ?_⟩
    rw [← hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have hTauConstCoeff : PowerSeries.constantCoeff τ = x i ^ (δ - 3) * ρ.coeff 0 := by
    simp [τ, hP0, hr0]
  have hIotaAlgMap : ∀ a : O, ι (algebraMap O (PowerSeries O) a) = κ (PowerSeries.C (f a)) := by
    intro a
    show κ (m _) = _
    congr 1
    ext n
    simp [m, PowerSeries.coeff_C]
  refine ⟨?_, fun hHyp => ?_⟩
  · have h := hconst (τ ^ 2 * PowerSeries.C (f (coeffInvariant Δ G)))
      (by rw [map_mul, map_pow, ← hIotaAlgMap, ← hDeltaGMapEq]; exact hTSqDeltaMemRange)
    simpa [hTauConstCoeff] using h
  · have h := SeriesExpansion.BranchDifferentialIntegrality.NodalPowerSeriesIntegrality.nodal_branch_differential_integrality ι hι hG hHyp hYSpec13 hEvalYGZero hExistsPderivNeZero i ht hTrans6 (by rw [← hDeltaGMapEq]; exact hTMulDeltaMemRange)
    have h' := hconst τ h
    rwa [hTauConstCoeff] at h'

end ArithmeticCore.MilnorWood2.PlaneCurveHeights

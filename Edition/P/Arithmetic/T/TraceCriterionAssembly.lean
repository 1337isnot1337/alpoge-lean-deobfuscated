/- Reading edition
Combines uniformizer properties, derivative bounds and the different exponent bound to
prove regularity of s·dt above an irreducible P matches integrality of traces of s against
local integral elements.
-/

module
public import P.Arithmetic.R.RegularDifferentialTraceStatements
public import P.Arithmetic.D.DifferentialsRankOneOverCurve
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.forAllCurveFunctionFields
open Polynomial IntermediateField

namespace TraceCriterionReduction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem inv_not_mem_of_valuation_lt_one2 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (hWitness : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)

theorem trdeg_eq_one_of_finite_dimensional_adjoin2 {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

theorem transcendental_of_valuation_lt_one {O : ValuationSubring K} (hO : ContainsConstants k K O) {π : K} (hPiNeZero : π ≠ 0)
    (hWitness : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have hInt9 : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hInt9
  exact inv_not_mem_of_valuation_lt_one2 hPiNeZero hWitness (hy ▸ y.2)

theorem directionalDerivative_ne_zero [CharZero k] (hStepError : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : differentialRatio k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := DifferentialsRankOne.exists_pair_det_eq_vanishingProduct hStepError t ht
  obtain ⟨c, hc⟩ := DifferentialsRankOne.exists_pair_det_eq_vanishingProduct hStepError π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [differentialRatio, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs

theorem regular_iff_mul_poly_div_uniformizer [CharZero k] (hD : UniformizerDifferentialGeneration) (hProdAux : RegularDifferentialCriterion) (hConstBound3 : UniformizerDerivativeBound)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : TowerMatchesFrame k K t P O) {π : K} (hπ : IsUniformizer K O π) (s : K) :
    IsIntegralDifferentialAt k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have hValPi : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : differentialRatio k K t π ≠ 0 := directionalDerivative_ne_zero (trdeg_eq_one_of_finite_dimensional_adjoin2 ht hfin) ht
    (transcendental_of_valuation_lt_one hO.1 hπ.2.1 hValPi)
  have hPAux : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have hPiNeZero := hπ.2.1
  obtain ⟨hu, hu'⟩ := hConstBound3 hD k K t P O π ht hfin hP hO hπ
  rw [hProdAux hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp

end TraceCriterionReduction

open TraceCriterionReduction in
theorem trace_criterion_assembly : TraceCriterionReduction := by
  intro hU hD hProdAux hConstBound3 hPowLe8 hFinal20 k K _ _ _ _ t P ht hfin hP s
  rw [hFinal20 hPowLe8 hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (regular_iff_mul_poly_div_uniformizer hD hProdAux hConstBound3 ht hfin hP hO hπ s).1 hreg
  · have hPAux : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, inv_not_mem_of_valuation_lt_one2 hPAux hO.2.2⟩
    exact (regular_iff_mul_poly_div_uniformizer hD hProdAux hConstBound3 ht hfin hP hO hπ s).2 (h π hπ)

end ArithmeticCore.forAllCurveFunctionFields

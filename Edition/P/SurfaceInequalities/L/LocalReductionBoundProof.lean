/- Reading edition
Proves the local reduction Wronskian bound from scheme inputs and a further hypothesis by
analysing a place of small valuation and its reduction data.
-/

import P.SurfaceInequalities.S.SmoothStalksFromNodalCharts
import P.SurfaceInequalities.L.LocalHeightBoundFromMass
import P.SurfaceInequalities.I.IntegralModelAssembly
import P.SurfaceInequalities.S.ScaledLevelEstimatesAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

open Polynomial in
theorem local_reduction_bound_proof (k : SchemeInputs) (c : FunctionFieldInputs) (hS : EquivariantFiltrationPair.DualisingSmoothnessCriterion) : LocalReductionWronskianBound := by
  intro F K _ _ _ _ _ _ C j hjSpec X l μ q v hg ⟨t, ht⟩ hv q0 hBoundedDef hq hM
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra F K := ((algebraMap Qbar K).comp (algebraMap F Qbar)).toAlgebra
  have _ : IsScalarTower F C.field K := IsScalarTower.of_algebraMap_eq fun a => (hjSpec.1 a).symm
  have _ : IsScalarTower F Qbar K := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hj : ∀ a, algebraMap C.field K a = j a := fun a => rfl
  let δ : Derivation F C.field K := (X.D.restrictScalars F).compAlgebraMap C.field
  have hδ : ∀ a, δ a = X.D (j a) := fun a => rfl
  have hDeltaOne : δ t = 1 := by rw [hδ, ht, X.hD]
  have hTranscT : Transcendental F t := by
    intro halg
    have hint : IsIntegral F t := halg.isIntegral
    have hsep : (minpoly F t).Separable := (minpoly.irreducible hint).separable
    have h0 := congrArg δ (minpoly.aeval F t)
    rw [Derivation.map_aeval, map_zero, hDeltaOne] at h0
    have h1 : aeval t (derivative (minpoly F t)) = 0 := by
      have h2 : j (aeval t (derivative (minpoly F t))) = 0 := by
        rw [← hj, ← mul_one (algebraMap C.field K _), ← Algebra.smul_def]; exact h0
      exact (map_eq_zero_iff j j.injective).1 h2
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F t) h1
  obtain ⟨d, hdt, hdSpec, -⟩ := transcendental_pluriform_reduction_proof k F C t hTranscT
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    have h := congrArg δ.liftKaehlerDifferential (hdSpec a)
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hDeltaOne, Algebra.smul_def, mul_one] at h
    rw [hj, ← hδ]; exact h
  set O := (l.maximalIdeal.valuation F).valuationSubring with hO
  have hMemO : ∀ a, a ∈ O ↔ l a ≤ 1 := by
    intro a
    rw [hO, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
      FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  have hONeTop : O ≠ ⊤ := by
    intro hT
    obtain ⟨π, hπ⟩ := (l.maximalIdeal).valuation_exists_uniformizer F
    have hmem : π⁻¹ ∈ O := hT ▸ ValuationSubring.mem_top _
    rw [hO, Valuation.mem_valuationSubring_iff, map_inv₀, hπ] at hmem
    exact absurd hmem (by simp)
  have hd : d ≠ 0 := by
    intro h0; rw [h0, Derivation.zero_apply] at hdt; exact zero_ne_one hdt
  have := (dvr_finite_residue F O hONeTop).1
  obtain ⟨n, B, θ, hA, hN⟩ :=
    toImportedCharts k (model_conclusion_of_inputs k dvr_finite_residue (derivation_quotient_reduction_proof k) (smooth_prime_has_derivation_proof k) pullback_model_points (affine_chart_reduction_proof k)) hS hONeTop hd hM
  exact local_height_bound_of_independent_mass dvr_finite_residue (extension_height_bound_proof k dvr_finite_residue) (rounding_balance_identity k c).varietyBounds
    (adapted_integrality_reduction_proof dvr_finite_residue minimal_prime_valuation (frame_descent_reduction_proof k) valuation_extension_proof) F C.field (k.curveFieldComparison F C).1 K X d hjSpec.2 ⟨t, ht⟩ hXD l O n B θ μ q v
    hONeTop hd hg hMemO hv q0 hBoundedDef hq hA hN

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

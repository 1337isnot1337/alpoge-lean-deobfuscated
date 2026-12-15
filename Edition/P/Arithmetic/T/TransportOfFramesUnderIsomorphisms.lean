/- Reading edition
Shows a field isomorphism of curve function fields transports derivations, valuations,
canonical orders and residues of quadratic differentials between frames, establishing the
isomorphism transport input.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

namespace IsoTransport

variable {L K K' : Type} [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K']

def conj (φ : K ≃ₐ[L] K') (D : Derivation L K' K') : Derivation L K K :=
  Derivation.mk' (φ.symm.toLinearMap ∘ₗ (D : K' →ₗ[L] K') ∘ₗ φ.toLinearMap) fun f g => by
    simp [Derivation.leibniz, smul_eq_mul]

theorem conj_apply2 (φ : K ≃ₐ[L] K') (D : Derivation L K' K') (f : K) :
    conj φ D f = φ.symm (D (φ f)) := rfl

theorem derivative_chain_rule (hC : FunctionFieldInputs) [IsCurveFunctionField L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K')
    (f : K) : X'.D (φ f) = φ (X.D f) * X'.D (φ X.x) := by
  have h := DFunLike.congr_fun (hC.valInv L K X.D (conj φ X'.D) X.x X.hD) f
  rw [Derivation.smul_apply, smul_eq_mul, conj_apply2, conj_apply2] at h
  have h2 := congrArg φ h
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

theorem derivative_apply_ne_zero (hC : FunctionFieldInputs) [IsCurveFunctionField L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K') :
    X'.D (φ X.x) ≠ 0 := by
  intro h
  have := derivative_chain_rule hC X X' φ (φ.symm X'.x)
  rw [AlgEquiv.apply_symm_apply, X'.hD, h, mul_zero] at this
  exact one_ne_zero this

theorem translateWitt (hC : FunctionFieldInputs) [IsCurveFunctionField L K] (φ : K ≃ₐ[L] K') (P : Place5 L K) (f : K) :
    (P.mapPlace ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).order3 (φ f) = P.order3 f ∧
    (P.mapPlace ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).val (φ f) = P.val f :=
  hC.inertiaBase L K K' ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem transport_order_val (hC : FunctionFieldInputs) [IsCurveFunctionField L K] [IsCurveFunctionField L K'] (X : Frame L K) (X' : Frame L K')
    (φ : K ≃ₐ[L] K') (P : Place5 L K) (P' : Place5 L K')
    (hPreserve4 : ∀ f, P'.order3 (φ f) = P.order3 f ∧ P'.val (φ f) = P.val f) :
    (∀ q, q ≠ 0 → P'.order3 (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.order3 q + 2 * X.K P) ∧
    ∀ q, P.OrderAtLeast3 (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.uniformizer5 / X'.D P'.uniformizer5) ^ 2) =
        P.val (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) := by
  have hM := hC.existence3
  have hc := derivative_apply_ne_zero hC X X' φ
  have hinj : ∀ f : K, f ≠ 0 → φ f ≠ 0 := fun f hf h => hf (φ.injective (h.trans (map_zero φ).symm))
  have hz := P.order_uniformizer hC.valNeZero
  have hDiffNe := P.uniformizer_ne_zero4 hC.valNeZero
  obtain ⟨hDz, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
  have hu : P'.order3 (φ P.uniformizer5) = 1 := (hPreserve4 _).1.trans hz
  obtain ⟨hDzPrime, hK'⟩ := X'.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P' hu
  have hPullback := derivative_chain_rule hC X X' φ P.uniformizer5
  have hDerivOrder : P'.order3 (X'.D (φ P.uniformizer5)) = P.order3 (X.D P.uniformizer5) + P'.order3 (X'.D (φ X.x)) := by
    rw [hPullback, hM L K' P' _ _ (hinj _ hDz) hc, (hPreserve4 _).1]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hM L K' P' _ _ (hinj q hq) (pow_ne_zero 2 hc), P'.order_pow18 hM hc, (hPreserve4 q).1, hK', hDerivOrder, hK]
    push_cast; ring
  · by_cases hqZero10 : q = 0
    · subst hqZero10
      simp only [map_zero, zero_mul]
      have := (hPreserve4 0).2
      rwa [map_zero] at this
    have hz' := P'.order_uniformizer hC.valNeZero
    have hCoordDiff := P'.uniformizer_ne_zero4 hC.valNeZero
    obtain ⟨hDzAux, hKCompat⟩ := X'.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P' hz'
    have hu0 : φ P.uniformizer5 ≠ 0 := hinj _ hDiffNe
    have hPhiDNe : φ (X.D P.uniformizer5) ≠ 0 := hinj _ hDz
    have ha0 : X'.D P'.uniformizer5 / P'.uniformizer5 ≠ 0 := div_ne_zero hDzAux hCoordDiff
    obtain ⟨r, hr⟩ : ∃ r, r = X'.D P'.uniformizer5 / P'.uniformizer5 * φ P.uniformizer5 / X'.D (φ P.uniformizer5) := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (mul_ne_zero ha0 hu0) hDzPrime
    have hOrderZero : P'.order3 r = 0 := by
      rw [hr, P'.order_div9 hM (mul_ne_zero ha0 hu0) hDzPrime, hM L K' P' _ _ ha0 hu0,
        P'.order_div9 hM hDzAux hCoordDiff, hz', hu]
      linarith [hK', hKCompat]
    have hOrderEq := hC.dualCount L K' X' P' P'.uniformizer5 hCoordDiff
    rw [hz', Int.cast_one] at hOrderEq
    have hTail : P'.OrderAtLeast3 (-(X'.K P') - 1) (X'.D P'.uniformizer5 / P'.uniformizer5) := by
      rw [P'.upperTail_iff_of_ne_zero ha0, P'.order_div9 hM hDzAux hCoordDiff, hz', hKCompat]
      linarith
    have hTailPhi := hC.basisBound L K' X' P' (φ P.uniformizer5) _ hu hTail
    have hValOne : P'.val r = 1 := by rw [hr, ← hTailPhi, hOrderEq]
    have hRelEq : φ q * X'.D (φ X.x) ^ 2 * (P'.uniformizer5 / X'.D P'.uniformizer5) ^ 2 =
        φ (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) * (r⁻¹) ^ 2 := by
      rw [hr, map_mul, map_pow, map_div₀, hPullback]
      field_simp
    have hw : P.OrderAtLeast3 0 (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) := by
      have h1 : (P.uniformizer5 / X.D P.uniformizer5) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hDiffNe hDz)
      rw [P.upperTail_iff_of_ne_zero (mul_ne_zero hqZero10 h1), hM L K P _ _ hqZero10 h1, P.order_pow18 hM (div_ne_zero hDiffNe hDz),
        P.order_div9 hM hDiffNe hDz, hz]
      rw [P.upperTail_iff_of_ne_zero hqZero10] at hq
      push_cast
      linarith [hK]
    have hw' : P'.OrderAtLeast3 0 (φ (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2)) := by
      rcases hw with h | h
      · left; rw [h, map_zero]
      · right; rw [(hPreserve4 _).1]; exact h
    have hInvOrder : P'.OrderAtLeast3 0 r⁻¹ := Or.inr (by rw [P'.valuation_order_inv hM hr0, hOrderZero]; simp)
    have hri : P'.OrderAtLeast3 0 (r⁻¹ ^ 2) := by
      right; rw [P'.order_pow18 hM (inv_ne_zero hr0), P'.valuation_order_inv hM hr0, hOrderZero]; simp
    rw [hRelEq, P'.val_mul50 hM hC.dualSpan hC.valZero hC.valMul hw' hri, (hPreserve4 _).2,
      P'.val_pow2 hC hInvOrder 2, P'.val_inv23 hC hr0 hOrderZero, hValOne]
    simp

end IsoTransport

theorem function_field_iso_input_holds : FrameTransportImplication := by
  intro hC L K K' _ _ _ _ _ _ _ X X' φ
  exact ⟨IsoTransport.derivative_apply_ne_zero hC X X' φ, IsoTransport.derivative_chain_rule hC X X' φ, fun P P' hP =>
    IsoTransport.transport_order_val hC X X' φ P P' (by subst hP; exact IsoTransport.translateWitt hC φ P)⟩

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

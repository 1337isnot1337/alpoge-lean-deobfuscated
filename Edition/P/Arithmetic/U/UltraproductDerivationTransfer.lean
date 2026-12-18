/- Reading edition
Transfers derivations and approximation data through an ultraproduct of function fields,
using quotient compatibility of the ultraproduct map and rescaling identities, to derive
the ultraproduct transfer hypothesis.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.P.PointValuesUnitsAndUltraproducts

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module IntermediateField Filter KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly Localization5

namespace UltraproductDerivationTransfer

theorem ultraproduct_div {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : IsUltraproductMap 𝒰 ℓ) (a b : ∀ k, L k) : ℓ a / ℓ b = ℓ (a / b) := by
  by_cases z : ℓ b = 0
  · rw [z, div_zero, eq_comm, h.2]
    exact ((h.2 b).1 z).mono fun k e => by rw [Pi.div_apply, e, div_zero]
  · rw [div_eq_iff z, ← map_mul, PointValuesAndUnits.ultraproduct_eq_iff_eventually_eq h]
    rw [h.2, ← Ultrafilter.eventually_not] at z
    exact z.mono fun k e => (div_mul_cancel₀ _ e).symm

theorem exists_derivation_factor {K Ω : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω]
    (δ : Derivation K Ω Ω) (M : IntermediateField K Ω) [hasGraphSizeBound K M] (t : M) (tt : Transcendental K t) :
    ∃ d : Derivation K M M, ∀ z : M, δ z = δ t * d z := by
  have f2 := finite_dimensional_over_parameter tt
  have bij := (copy_family_assembly.hExtension12 K M ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton M _ (D K M t)) bij
  refine ⟨ε.symm.toLinearMap.compDer (D K M), fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap M).liftKaehlerDifferential (ε.apply_symm_apply (D K M z))
  rw [show ∀ c, ε c = c • D K M t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

theorem div_pow_mul_div_eq_scaled {Ω : Type} [Field Ω] {μ ν v c a b : Ω} {k : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) :
    (v / c) ^ k * b / a = (μ * v / c) ^ k * (ν * b) / (μ ^ k * ν * a) := by
  rw [← mul_div_mul_left ((v / c) ^ k * b) a (mul_ne_zero (pow_ne_zero k m) n), mul_div_assoc μ, mul_pow]
  ring

end UltraproductDerivationTransfer

open UltraproductDerivationTransfer PointValuesAndUnits in
theorem derivationTransfer_of_systemLift (h : WithSystemLift) : CurveHeightHypotheses.ultraproductDerivationTransfer := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M Φ d S core top
  obtain ⟨δ, hδ⟩ := h.existsDelta 𝒰 E L K Ω e ℓ he hl hψ d
  obtain ⟨T, lim, hLimSpec, hTLast⟩ := h.limitTransfer 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨O, u, N, hOpenMem, hO⟩ := h.smoothNeighborhood Φ _ T.smooth
  obtain ⟨x, x1, x0, -, s, hAdjoinLe, hDeltaLe⟩ := hO K Ω δ T hOpenMem
  obtain ⟨x, rfl⟩ := hl.1 x
  have xM : ℓ x ∈ M := core.bounded N x (by
    filter_upwards [(lim.1 O).1 hOpenMem, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, hyFirst, y2, hyThird, -⟩ := hO _ _ _ (S n) a
    obtain rfl := hasValueAt_unique2 b hyFirst
    rw [degree_pole_divisor_eq_finrank (h.traceRestriction _ _ _ _ y2).1, Nat.cast_le]
    exact (hyThird (top n)).2)
  have := core.fn
  obtain ⟨d₀, hd⟩ := exists_derivation_factor δ M ⟨_, xM⟩
    ((transcendental_algebraMap_iff (algebraMap M Ω).injective).1 (h.traceRestriction K Ω δ _ x0).1)
  have sM : (s : Set Ω) ⊆ M := fun z hz => core.closed z ((hDeltaLe z hz).ringHom_of_comp_eq
    (inclusion (adjoin_simple_le_iff.2 xM)).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨R, ν, n0, hRingSpec, hValSpec⟩ := h.valuationData4 K Ω Φ δ T M d₀ _ (hAdjoinLe.trans (adjoin_le_iff.2 sM)) hd
  refine ⟨d₀, R, fun i => ⟨?_, fun j v c v' c' hvEq hc => ?_⟩⟩
  · rw [Ultrafilter.eventually_not, ← hl.2, ← hLimSpec, hRingSpec]
    simp [x0, n0]
  · push_cast
    rw [div_pow_mul_div_eq_scaled x0 n0, ← hd, ← hRingSpec, ← hValSpec, hLimSpec, hTLast, hvEq, hc, hδ, ultraproduct_div hl, ← map_pow, ← map_mul, ultraproduct_div hl]
    rfl

end ArithmeticCore.Pipeline.CurveHeightHypotheses

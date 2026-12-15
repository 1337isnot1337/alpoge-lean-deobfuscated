/- Reading edition
Computes a Cartier-type operator on rescaled monomial expressions to recover a
coefficient, and proves a bound placing powers of a primitive element times a multiplier
into products of coordinate spans.
-/

import P.AdditionalResults.M.ModPReductionAndFiberPowerSteps
import P.AdditionalResults.C.CartierOperatorFrameReduction
import P.AdditionalResults.C.CartierOperatorChangeOfCoordinates
import P.AdditionalResults.W.WronskianDeterminantPowerCertificates
import P.AdditionalResults.M.MonomialExpansionAndSubmodulePowerBounds

set_option autoImplicit false
namespace UniformBounds2.GeneralTypeDescentAndProducts
open Submodule Set UniformBounds2.AnalyticRelationPropagationProof
open scoped Pointwise

theorem val {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {q : ℕ} {C C₁ : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b) {u : κ → R} {φ : Ω → R}
    (mixRows : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0) (hWeightShift3 : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {ω : R}
    (hMulOmega : ∀ g, C₁ (g * ω) = C g * ω) (w0 : ω ≠ 0) {P : MvPolynomial κ Ω} (l : P.totalDegree < q + 1) {β : κ →₀ ℕ} (m : β ∈ P.support) (f : R) (c : Ω) :
    C₁ (c • (P.coeff β)⁻¹ • ((f / ω) ^ (q + 1) * (MvPolynomial.aeval u P * (∏ b, u b ^ (q - β b)) * ω))) = φ c * f := by
  rw [smul_smul, ← mul_smul_comm, hWeightShift3, ← smul_mul_assoc, hMulOmega, smul_aeval_mul_prod_pow_eq_sum, map_sum, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [Finset.prod_congr rfl fun b _ => congrArg (u b ^ ·) (Nat.add_sub_cancel' (exponent_le_of_totalDegree_lt l m b)), top mixRows, inv_mul_cancel_right₀ (MvPolynomial.mem_support_iff.1 m),
      mul_left_comm, div_mul_cancel₀ _ w0]
  · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ne
    exact agreeOff lin mixRows _ (fun b => γ b + (q - β b)) b (add_sub_mod_ne (exponent_le_of_totalDegree_lt l m' b) (exponent_le_of_totalDegree_lt l m b) hb)

theorem cartier_trace_bound_proof : UniformBounds2.CharPOperatorInitBound := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M n b l N x s X e h θ d m c a q j J mkLabeled tr d0 m0 ha hq hBound hl H
  obtain ⟨C₀, h₀⟩ := DerivationHeights.Frame2.exists_cartier_operator p k Ω _ _ _ hp f₀
  have segre_closed_of_polynomial_maps := DerivationHeights.Frame2.segre_closed_of_polynomial_maps p k R _ _ _ hp fr C
  obtain ⟨Q, eq⟩ : ∃ Q, Q = m * (c * a + 1) * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  obtain ⟨-, ch, hLabel⟩ := mkLabeled
  have E : span Ω {θ ^ a} * toFamily2 Ω s * toFamily2 Ω x ^ a ≤ span Ω ({θ ^ a} * range s * range (X ^ (l + 2)) * ((toFamily2 Ω x ^ N :) : Set R)) := by
    rw [← span_mul_span, ← span_mul_span, ← span_mul_span, span_eq, mul_assoc (span Ω {θ ^ a} * span Ω (range s))]
    exact mul_le_mul' le_rfl (ha ▸ hLabel)
  have hRangeSubSpan : ∀ {z}, z ∈ range x → z ∈ toFamily2 Ω x := fun z => subset_span z
  have hThetaSpanLe : span Ω {θ} * toFamily2 Ω x ≤ toFamily2 Ω s ^ c := by
    rw [toFamily2, span_mul_span, span_le]
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact tr i
  intro f hf
  refine lead hC.lin (fun f m₀ => ?_) f (E hf)
  obtain ⟨_, m₁, v, mv, rfl⟩ := Set.mem_mul.1 m₀
  obtain ⟨_, m₂, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m₁
  obtain ⟨_, m₃, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.1 m₂
  rw [mem_singleton_iff.1 m₃]
  obtain ⟨-, measurableSpace, hIsFormula, o, s0, weightedMonomial, hPt⟩ := ch i
  obtain ⟨P, γ, A, B, mγ, lt, hB, hA, hFrameSpec⟩ := H i
  have hBinaryDet : DerivationHeights.Frame2.base_scale_input D (Sum.elim (algebraMap Ω R ∘ t) (h i)) = (Matrix.of fun a c => D (.inr a) (h i c)).det :=
    det_eq_of_inl_identity (Matrix.of fun a b => D a (Sum.elim (algebraMap Ω R ∘ t) (h i) b)) fun a b => fr.dual a (.inl b)
  have w0 := (div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (hPt.symm.trans_ne s0)))).1
  obtain ⟨C', hC', hMulOmega⟩ := segre_closed_of_polynomial_maps _ hC (hBinaryDet.trans_ne w0)
  rw [hBinaryDet] at hMulOmega
  have hMonomialMem : X i ^ l * ∏ j, e i j ∈ toFamily2 Ω x ^ l := by
    simpa [Finset.prod_mul_distrib] using pm Finset.univ (fun j => X i * e i j) (fun _ => 1) fun j => hRangeSubSpan (hIsFormula j)
  have hProdPowSplit : (∏ b, h i b ^ (Q - γ b)) * ∏ b, h i b ^ γ b = (∏ b, h i b) ^ Q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (exponent_le_of_totalDegree_lt lt mγ b)]
  exact ⟨_, smul_mem _ (P.coeff γ)⁻¹ (power_mem_span_product hThetaSpanLe d0 m0 ha eq hBound hl hB hA (subset_span ⟨z, rfl⟩) (hRangeSubSpan measurableSpace) hMonomialMem (hRangeSubSpan (weightedMonomial z)) mv s0 hPt hProdPowSplit hFrameSpec), fun c =>
    (val hC'.lin (DerivationHeights.Frame2.mixRows h₀ hC') hC.lin hMulOmega w0 lt mγ _ c).trans (congrArg (· * _) (top (DerivationHeights.Frame2.mixRows h₀ hC) c).symm)⟩
end UniformBounds2.GeneralTypeDescentAndProducts

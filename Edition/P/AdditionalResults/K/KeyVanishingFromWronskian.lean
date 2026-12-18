/- Reading edition
Expresses a Wronskian along extra derivations as a leading power times a Jacobian of
ratios, then derives the key vanishing statement from it.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.C.CartierOperatorFrameReduction
import P.AdditionalResults.C.CartierOperatorChangeOfCoordinates
import P.AdditionalResults.W.WronskianDeterminantPowerCertificates

set_option autoImplicit false
namespace UniformBounds2.AnalyticRelationPropagationProof
open Submodule Set
open scoped Pointwise

theorem wronskian_eq_pow_mul_jacobian {k R τ κ : Type} [Field k] [Field R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → R) (D : τ ⊕ κ → Derivation k R R)
    (h : ∀ a b, D a (t b) = if a = .inl b then 1 else 0) (f : Option κ → R) (n0 : f none ≠ 0) :
    wronskian9 (D <| .inr ·) f = f none ^ (Fintype.card κ + 1) * DerivationHeights.Frame2.base_scale_input D (Sum.elim t fun b => f (some b) / f none) :=
  (wronskian_det_eq_pow_mul_ratio_det (fun a => D (.inr a)) f n0).trans (congrArg (_ * ·) (det_eq_of_inl_identity (Matrix.of fun a b => D a (Sum.elim t (fun b => f (some b) / f none) b)) h).symm)

theorem change_support_weight_bound : UniformBounds2.PrimeReductionKey := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M x θ e N a m l j J d hCert2 ha hm hq hBound hN _ hl H
  obtain ⟨C₀, h₀⟩ := DerivationHeights.Frame2.exists_cartier_operator p k Ω _ _ _ hp f₀
  have segre_closed_of_polynomial_maps := DerivationHeights.Frame2.segre_closed_of_polynomial_maps p k R _ _ _ hp fr C
  obtain ⟨q, eq⟩ : ∃ q, q = m * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  have E : SubFamily Ω (D <| .inr ·) x θ a 1 = span Ω {θ ^ a} * HasUniformBound Ω (D <| .inr ·) x * toFamily2 Ω x := by
    rw [SubFamily, pow_one, show a - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one]
  have E' : span Ω {θ ^ a} * HasUniformBound Ω (D <| .inr ·) x * toFamily2 Ω x = span Ω ({θ ^ a} * range (fun I : Option κ → Fin M => wronskian9 (D <| .inr ·) (x ∘ I)) * range x) := by
    rw [← span_mul_span, ← span_mul_span]; rfl
  intro h hh
  rw [E, E'] at hh
  rw [E]
  refine lead hC.lin (fun h m => ?_) h hh
  obtain ⟨_, m', _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m
  obtain ⟨_, m'', _, ⟨I, rfl⟩, rfl⟩ := Set.mem_mul.1 m'
  rw [mem_singleton_iff.1 m'']
  by_cases w0 : wronskian9 (D <| .inr ·) (x ∘ I) = 0
  · exact ⟨0, zero_mem _, fun c => by rw [smul_zero, map_zero]; exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left (mul_eq_zero_of_right _ w0) _)).symm⟩
  obtain ⟨l', lt, d', md', P, P0, hP, hPEq⟩ := H I w0
  have n0 : (x ∘ I) none ≠ 0 := head_ne_zero_of_wronskian_ne_zero (fun a => D (.inr a)) (x ∘ I) w0
  have hDual := wronskian_eq_pow_mul_jacobian (algebraMap Ω R ∘ t) D (fun a b => fr.dual a (.inl b)) (x ∘ I) n0
  obtain ⟨C', hC', hCNe⟩ := segre_closed_of_polynomial_maps _ hC (right_ne_zero_of_mul fun z => w0 (hDual.trans z))
  have hMemSpan : ∀ i, x i ∈ toFamily2 Ω x := fun i => subset_span ⟨i, rfl⟩
  have hCert := hCert2.cert
  rw [add_assoc] at hCert
  exact exists_mem_submodule_pow_map_smul_eq hC'.lin (DerivationHeights.Frame2.mixRows h₀ hC') hC.lin (top (DerivationHeights.Frame2.mixRows h₀ hC)) hCNe hCert ha hm eq hBound hN hl (fun b => (mul_div_cancel₀ _ n0).symm) (fun b => hMemSpan _) (hMemSpan i)
    (subset_span ⟨I, rfl⟩) hDual lt md' P0 hP hPEq
end UniformBounds2.AnalyticRelationPropagationProof

/- Reading edition
Shows that point-count hypotheses on coefficient families are preserved when every family
is pushed through a field homomorphism, and assembles six imported framework inputs into a
downstream statement.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.S.SpecializationAndFieldTransferLemmas

set_option autoImplicit false
namespace UniformPoints2.FieldTransfer
open MvPolynomial
theorem pointCountHypotheses_map {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K} (h : AdmissibleData2 m κ ξ η f) :
    AdmissibleData2 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f) := ⟨h.1, h.2.1, (map_ne_zero φ).2 h.2.2.1, fun o => ⟨(Sum.comp_elim φ κ (η ∘ .inr)).subst (motive := fun y => SmoothHypersurfaces2.Vojta.HasBoundedAlgebraicRelation C y (φ (η o))) (boundedAnnihilating_map φ (h.2.2.2.1 o).1),
      (Sum.comp_elim φ κ ξ).subst (motive := fun y => SmoothHypersurfaces2.Vojta.HasBoundedRationalExpression C y (φ (η o))) (boundedRational_map φ (h.2.2.2.1 o).2)⟩, fun o => (Sum.comp_elim φ κ η).subst (motive := fun y => SmoothHypersurfaces2.Vojta.HasBoundedRationalExpression C y (φ (f o))) (boundedRational_map φ (h.2.2.2.2 o))⟩
theorem snd (computable_limit_approximation : UniformPoints2.computableHasPrimrecApprox) (homogeneous_height_comparison2 : UniformPoints2.LangDescends) (lq : UniformPoints2.existsComputableBoundRationals) (field_embedding_transfer_of_growth : UniformPoints2.blockCoordinatesCharacterize) (exists_finite_generators3 : UniformPoints2.boundedObjectsDescend) (encoded_witness_gives_chart : UniformPoints2.encodedWitnessGivesChart) : UniformPoints2.HeightBoundsForLinearRelations := fun qs => by
  obtain ⟨E, hE, lq⟩ := lq
  obtain ⟨R, kl⟩ := computable_limit_approximation E hE
  refine (qs E R kl).imp fun c h => ⟨h.1, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f ⟨φ⟩ l hl Ω _ _ ρ e p g => ?_⟩
  let χ : K →+* ℂ := φ.comp j
  let ψ : k →+* ℂ := χ.comp (algebraMap k K)
  have hPsiEq : ψ = φ.comp (algebraMap k L) := RingHom.ext fun a => congrArg φ (j.commutes a)
  have H : AdmissibleData2 m (ψ ∘ κ) (φ ∘ ξ) (χ ∘ η) (χ ∘ f) := by
    rw [hPsiEq]
    exact pointCountHypotheses_map φ hl.2.2.2.1
  obtain ⟨n, ln, o⟩ := h.2 σ m C N s r _ (ψ ∘ ρ ∘ e) _ _ _ H l
  have hElimComp : Sum.elim (ψ ∘ κ) (pre (ψ ∘ ρ ∘ e) n) = ψ ∘ Sum.elim κ (pre (ρ ∘ e) n) := (Sum.comp_elim ψ κ (pre (ρ ∘ e) n)).symm
  have hPointMapEq : ∀ i, point2 N (ψ ∘ κ) (ψ ∘ ρ ∘ e) i = ψ ∘ point2 N κ (ρ ∘ e) i := fun i => funext fun _ => by simp only [point2, Function.comp, map_sum, map_mul]
  have cf := (exists_finite_generators3 k K χ _ (Sum.elim κ (pre (ρ ∘ e) n))).2
  have e0 := fun x Q => eval_map_comp_eq_zero_iff (ι := Fin N) ψ (ψ := ψ) (RingHom.comp_id ψ).symm x Q
  simp only [PointCountAlternatives, hElimComp, hPointMapEq] at o
  obtain ⟨A, a, b, o⟩ | ⟨u, o⟩ | ⟨P, b, o⟩ | ⟨b, -, a, o⟩ := o
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [hl.2.2.1.eq_zero_of_aeval_eq_zero Q ((eval_map_comp_eq_zero_iff χ rfl _ Q).1 ((congrArg (eval · _) (funext fun i => map_div₀ χ _ _)).trans o)), map_zero]
  · exact (hl.2.2.2.2 u (encoded_witness_gives_chart k K χ _ _ s r η n m (f u) hl.1 hl.2.1 o)).elim
  · obtain ⟨Q, d, rfl⟩ := (cf _).1 n P b
    obtain ⟨a, i, -, o⟩ | ⟨a, o⟩ := o
    · exact (o ((e0 _ Q).2 (g i ((eval_map_comp_eq_zero_iff φ hPsiEq ξ Q).1 a)))).elim
    · exact ⟨n, ln, Q, fun z => a ((eval_map_comp_eq_zero_iff φ hPsiEq ξ Q).2 z), d, fun i w => (e0 _ Q).1 (o i w)⟩
  · rw [((kl.2 b).1 n).resolve_left a] at o
    exact ((field_embedding_transfer_of_growth E Ω ℂ (ψ.comp ρ) e).1 b n o (homogeneous_height_comparison2 E Ω ℚ (fun S => (p S).map fun f => f.toRingHom.toRatAlgHom) lq)).elim
end UniformPoints2.FieldTransfer

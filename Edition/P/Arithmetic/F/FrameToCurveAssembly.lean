/- Reading edition
Lifts each frame over a function field to a curve structure using finite generator data,
then combines this with further witnesses to derive a combined statement about scaled
points.
-/

import P.Arithmetic.F.FinitelyGeneratedFieldModels
import P.Arithmetic.V.VariantStatementsForWeightedFamilies

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

theorem frame_lifts_to_curve (ad : NormMeanDegreeAxioms) : ExistsWeightedCopyFamily := by
  intro L Ω F _ _ _ _ _ _ t ht X
  obtain ⟨S, hx, hS⟩ := curve2.FiniteFieldModel2.exists_finset_mem_and_adjoin_eq_top Ω F X.x
  obtain ⟨s, hs⟩ := curve2.FiniteFieldModel2.exists_fixing_finset_lift Ω F S hS
  have lv := (ad.mean L Ω t ht).level ⟨⊥, inferInstance⟩
  obtain ⟨N, -, hN, -⟩ := lv s
  choose j hCompat71 hFix22 using fun γ : Ω ≃ₐ[N.1] Ω => hs γ.toRingEquiv fun c hc => γ.commutes ⟨c, hN c hc⟩
  have fin : ∀ f : F, ∃ u : Finset Ω, ∀ a a' : F ≃+* F, (∀ z ∈ S, a z = a' z) →
      (∀ c ∈ u, a (algebraMap Ω F c) = a' (algebraMap Ω F c)) → a f = a' f := fun f => by
    induction (hS ▸ IntermediateField.mem_top : f ∈ _) using IntermediateField.adjoin_induction with
    | mem z hz => exact ⟨∅, fun _ _ h _ => h z hz⟩
    | algebraMap c => exact ⟨{c}, fun _ _ _ h => h c (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hWitness⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_add, map_add, hu a a' h fun c hc => h' c (by simp [hc]), hWitness a a' h fun c hc => h' c (by simp [hc])]⟩
    | inv x _ hx => exact hx.imp fun u hu a a' h h' => by rw [map_inv₀, map_inv₀, hu a a' h h']
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hWitness⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_mul, map_mul, hu a a' h fun c hc => h' c (by simp [hc]), hWitness a a' h fun c hc => h' c (by simp [hc])]⟩
  choose u hu using fin
  refine ⟨⟨N, X, MonoidHom.mk' j fun γ γ' => RingEquiv.ext fun f => hu f _ _ (fun z hz => ?_) fun c _ => ?_, hCompat71,
    fun γ => hFix22 γ _ hx, fun f => ?_⟩, rfl⟩
  · rw [RingAut.mul_apply, hFix22 _ z hz, hFix22 _ z hz, hFix22 _ z hz]
  · rw [RingAut.mul_apply, hCompat71, hCompat71, hCompat71]
    rfl
  · obtain ⟨N', -, h, -⟩ := lv (u f)
    exact ⟨N', fun γ hγ => hu f (j γ) 1 (hFix22 γ) fun c hc => (hCompat71 γ c).trans (congrArg _ (hγ c (h c hc)))⟩

theorem curve_witness_from_frame (h : ExistsWeightedCopyFamily) (s : SplitModelsExist) (c : TransitivityStatement) : ExistsGaussianRayModel := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b
  obtain ⟨C, rfl⟩ := h L Ω F t ht X
  obtain ⟨S, M, hM, hB, -⟩ := s L Ω F t ht hg C b
  exact ⟨S, M, hM, hB, c L Ω F t ht hg C.X b S M hM⟩

end ArithmeticCore.ValuedFunctionFields

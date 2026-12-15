/- Reading edition
Proves that every sequence of base automorphisms lifting to a genus at least two function
field admits compatible scalar extensions along which the sequence hits suitable values
infinitely often.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.A.AutomorphismTwistedDerivations
import P.Arithmetic.U.UltrapowerFieldEmbeddings

namespace ArithmeticCore.ValuedFunctionFields.curve2

open ArithmeticCore.ValuedFunctionFields ValuedField2 IntermediateField

theorem transfer_sequence_limit_holds : InfiniteOrbitStep := by
  intro L Ω F _ _ _ _ hC hg σ hσ
  choose τ hτ using hσ
  obtain ⟨x, hx, -⟩ := hC.exists_transcendental5
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.valMul2 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have : FiniteDimensional Ω (X.R 3 0) := L.finiteDim Ω F _
  let b := Module.finBasis Ω (X.R 3 0)
  have hrep : ∀ v ∈ X.R 3 0, ∃ c : Fin (Module.finrank Ω (X.R 3 0)) → Ω,
      v = ∑ k, algebraMap Ω F (c k) * (b k : F) := by
    intro v hvMem
    refine ⟨b.repr ⟨v, hvMem⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, hvMem⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at this
    exact this.symm
  have hτi : ∀ n c, (τ n).symm (algebraMap Ω F c) = algebraMap Ω F ((σ n).symm c) := fun n c => by
    apply (τ n).injective
    simp [hτ]
  have hTransfer := fun n => automorphism_twist_frame_conditions L X (σ n).toRingEquiv (τ n) (hτ n)
  have algebraic_of_fiber_relation := fun n => automorphism_twist_frame_conditions L X (σ n).toRingEquiv.symm (τ n).symm (hτi n)
  have hValRatio : ∀ (ρ : F ≃+* F) (d q q' : F), d ≠ 0 → q' ≠ 0 →
      ρ (q / q') = (ρ q * d ^ 3) / (ρ q' * d ^ 3) := fun ρ d q q' hd hq' => by
    rw [map_div₀, mul_div_mul_right _ _ (pow_ne_zero 3 hd)]
  have hT := L.weightAux Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  let ρ : ultrapower Ω →+* ultrapower F := ultraMap fun _ => algebraMap Ω F
  let : Algebra (ultrapower Ω) (AlgebraicClosure (ultrapower F)) :=
    ((algebraMap (ultrapower F) (AlgebraicClosure (ultrapower F))).comp ρ).toAlgebra
  let lift : AlgebraicClosure (ultrapower Ω) →ₐ[ultrapower Ω] AlgebraicClosure (ultrapower F) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (ultrapower Ω)) (AlgebraicClosure (ultrapower F)) := lift.toRingHom.toAlgebra
  have : IsScalarTower (ultrapower Ω) (AlgebraicClosure (ultrapower Ω)) (AlgebraicClosure (ultrapower F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (lift.commutes a).symm
  let κ : ultrapower Ω →+* AlgebraicClosure (ultrapower Ω) := algebraMap _ _
  let G : ultrapower F →+* AlgebraicClosure (ultrapower F) := algebraMap _ _
  have hG : ∀ w, G (ultraMap (fun _ => algebraMap Ω F) w) =
      algebraMap (AlgebraicClosure (ultrapower Ω)) (AlgebraicClosure (ultrapower F)) (κ w) :=
    fun w => (lift.commutes w).symm
  let closureEmbed : F →+* AlgebraicClosure (ultrapower F) := G.comp (constantGerm F)
  let tauEmbedding : F →+* AlgebraicClosure (ultrapower F) := G.comp ((ultraMap fun n => (τ n).toRingHom).comp (constantGerm F))
  have hEmbedApply : ∀ f, closureEmbed f = G ((fun _ => f : ℕ → F) : ultrapower F) := fun f => rfl
  have hTauEmbeddingApply : ∀ f, tauEmbedding f = G ((fun n => τ n f : ℕ → F) : ultrapower F) := fun f => rfl
  set S := adjoin (AlgebraicClosure (ultrapower Ω)) (Set.range closureEmbed) with hS
  set S' := adjoin (AlgebraicClosure (ultrapower Ω)) (Set.range tauEmbedding) with hS'
  have hTauEmbeddingMem : ∀ f, tauEmbedding f ∈ S := by
    refine map_mem_of_adjoin_eq_top _ hT tauEmbedding S (fun c => ?_) ?_
    · rw [hTauEmbeddingApply]
      have e1 : (fun n => τ n (algebraMap Ω F c) : ℕ → F) =
          fun n => algebraMap Ω F (σ n c) := funext fun n => hτ n c
      rw [e1, ← ultraMap_coe, hG]
      exact S.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', hDenomNe17, rfl⟩
      have e1 : (fun n => τ n (q / q') : ℕ → F) = fun n =>
          (τ n q * X.D (τ n X.x) ^ 3) / (τ n q' * X.D (τ n X.x) ^ 3) :=
        funext fun n => hValRatio (τ n) _ q q' (hTransfer n).1 hDenomNe17
      rw [hTauEmbeddingApply, e1, coe_div2, map_div₀]
      have hb : ∀ k, G ((fun _ => RingHom.id F (b k : F)) : ℕ → F) ∈ S :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S.div_mem
        (map_germ_mem_of_pointwise_span (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((hTransfer n).2 q hq))
        (map_germ_mem_of_pointwise_span (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((hTransfer n).2 q' hq'))
  have hImageMemPrime : ∀ f, closureEmbed f ∈ S' := by
    refine map_mem_of_adjoin_eq_top _ hT closureEmbed S' (fun c => ?_) ?_
    · have h1 := hG ((fun _ => c : ℕ → Ω) : ultrapower Ω)
      rw [ultraMap_coe] at h1
      rw [hEmbedApply, h1]
      exact S'.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', hDenomNe17, rfl⟩
      have e1 : (fun _ => q / q' : ℕ → F) = fun n =>
          τ n ((τ n).symm q * X.D ((τ n).symm X.x) ^ 3) /
            τ n ((τ n).symm q' * X.D ((τ n).symm X.x) ^ 3) := by
        funext n
        rw [← map_div₀, ← hValRatio (τ n).symm _ q q' (algebraic_of_fiber_relation n).1 hDenomNe17, RingEquiv.apply_symm_apply]
      rw [hEmbedApply, e1, coe_div2, map_div₀]
      have hb : ∀ k, G ((fun n => (τ n).toRingHom (b k : F)) : ℕ → F) ∈ S' :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S'.div_mem
        (map_germ_mem_of_pointwise_span (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((algebraic_of_fiber_relation n).2 q hq))
        (map_germ_mem_of_pointwise_span (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((algebraic_of_fiber_relation n).2 q' hq'))
  have hAdjoinEq : S' = S := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact hTauEmbeddingMem f))
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact hImageMemPrime f))
  let j : F →+* S := closureEmbed.codRestrict S fun f => subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* S := tauEmbedding.codRestrict S hTauEmbeddingMem
  let algebraMap_C_eq : Algebra ℂ (AlgebraicClosure (ultrapower Ω)) :=
    (κ.comp ((constantGerm Ω).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] AlgebraicClosure (ultrapower Ω) :=
    { toRingHom := κ.comp (constantGerm Ω), commutes' := fun c => rfl }
  let e : Ω →ₐ[ℂ] AlgebraicClosure (ultrapower Ω) :=
    { toRingHom := κ.comp ((ultraMap fun n => (σ n).toRingEquiv.toRingHom).comp (constantGerm Ω))
      commutes' := fun c => by
        show κ ((fun n => σ n (algebraMap ℂ Ω c) : ℕ → Ω) : ultrapower Ω) =
          κ ((fun _ => algebraMap ℂ Ω c : ℕ → Ω) : ultrapower Ω)
        simp only [AlgEquiv.commutes] }
  have hTranscSeq : ∀ t : ℕ → F, (∀ n, Transcendental Ω (t n)) →
      Transcendental (AlgebraicClosure (ultrapower Ω)) (G (t : ultrapower F)) := fun t ht =>
    (Algebra.IsAlgebraic.transcendental_iff (ultrapower Ω) (AlgebraicClosure (ultrapower Ω))).mp
      (germ_transcendental_of_forall G rfl t ht)
  refine ⟨AlgebraicClosure (ultrapower Ω), S, inferInstance, inferInstance, algebraMap_C_eq, inferInstance,
    inferInstance, i, e, j, j', ⟨fun a => Subtype.ext (hG (constantGerm Ω a)), adjoin_range_eq_top_of_adjoin_coe_range S j rfl,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp (hTranscSeq _ fun _ => hx)⟩⟩,
    ⟨fun a => Subtype.ext ?_, adjoin_range_eq_top_of_adjoin_coe_range S j' hAdjoinEq,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp
        (hTranscSeq _ fun n => transcendental_map_semilinear_equiv (σ n).toRingEquiv (τ n) (hτ n) hx)⟩⟩, ?_⟩
  · show tauEmbedding (algebraMap Ω F a) = _
    rw [hTauEmbeddingApply, show (fun n => τ n (algebraMap Ω F a) : ℕ → F) = fun n => algebraMap Ω F (σ n a)
      from funext fun n => hτ n a]
    exact hG ((fun n => σ n a : ℕ → Ω) : ultrapower Ω)
  · intro μ μ' h
    exact infinite_of_coe_eq (a := fun n => σ n μ) (b := fun _ => μ') (κ.injective h)

end ArithmeticCore.ValuedFunctionFields.curve2

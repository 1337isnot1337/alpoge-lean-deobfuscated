/- Reading edition
Shows that the algebra map on product fields induced by equivariant basis changes, which
permutes indices and applies component isomorphisms, is bijective. This is used to prove
the specialization step.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

namespace SpecializationAux

def basisChangeAlgHom {L : Type} [Field L] {S : NodalConfiguration L} (I : S.ComponentEquiv S) : (∀ i, S.K i) →ₐ[L] (∀ i, S.K i) :=
  Pi.algHom L S.K fun i => (I.φ i).symm.toAlgHom.comp (Pi.evalAlgHom L S.K (I.π i))

theorem pi_reindex_alg_hom_bijective {L : Type} [Field L] {S : NodalConfiguration L} (I : S.ComponentEquiv S) : Function.Bijective (basisChangeAlgHom I) := by
  refine ⟨fun f g h => funext fun j => ?_, fun g => ⟨I.π.piCongrLeft S.K fun i => I.φ i (g i), funext fun i => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := I.π.surjective j
    exact (I.φ i).symm.injective (congrFun h i)
  · exact (I.φ i).symm_apply_eq.2 (Equiv.piCongrLeft_apply_apply S.K I.π (fun i => I.φ i (g i)) i)

end SpecializationAux

theorem specialization_step_holds2 : EquivariantReductionImplication := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk γ hγ
  choose σ hσ using hk γ hγ
  have hinj : Function.Injective σ := fun i i' h =>
    hm.inj (Valuation.ext fun f => by rw [← hσ i, h, hσ i'])
  obtain ⟨I, hISpec, hAlphaLe, hOneLeC2, hScaledC2Le, hCubicLe, hBlockDvd, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (galoisTransport C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm)
    (.ofBijective σ hinj.bijective_of_finite) hσ
  have hVInvariant : ∀ i f, M.v (I.π i) (C.ρ γ f) = M.v i f := hISpec ▸ hσ
  let G : GraphAutomorphism S := ⟨I, (AlgEquiv.ofBijective _ (SpecializationAux.pi_reindex_alg_hom_bijective I)).symm, .ofBijective _ hBlockDvd, fun f i => by
    have := congrFun ((AlgEquiv.ofBijective _ (SpecializationAux.pi_reindex_alg_hom_bijective I)).apply_symm_apply f) i
    exact (I.φ i).symm_apply_eq.1 this, fun _ => rfl, hOneLeC2⟩
  refine ⟨G, fun k => ?_, hCubicLe⟩
  have hρ : ∀ (k : ℕ) f, (galoisTransport C (γ ^ (k + 1))).σ f = C.ρ γ ((galoisTransport C (γ ^ k)).σ f) := fun k f => by
    change C.ρ _ f = (C.ρ γ * C.ρ (γ ^ k)) f
    rw [← map_mul, pow_succ']
  have h0 : (galoisTransport C (γ ^ 0)).σ = 1 := by
    change C.ρ _ = 1
    rw [pow_zero, map_one]
  induction k with
  | zero =>
    refine ⟨fun i f => by rw [h0]; rfl, fun i i' f y hi _ hy => ?_, fun β x => ?_⟩
    · obtain rfl : i = i' := hi
      rw [h0]
      exact hy
    · have : x.mapPlace (galoisTransport C (γ ^ 0)) = x := Place5.ext_of_ring_eq (by
        ext a
        change (galoisTransport C (γ ^ 0)).σ.symm a ∈ x.R ↔ _
        rw [h0]
        rfl)
      rw [this]
      rfl
  | succ k ih =>
    refine ⟨fun i f => ?_, fun i i' f y hi hf hy => ?_, fun β x => ?_⟩
    · rw [hρ, pow_succ', Equiv.Perm.mul_apply, ← ih.v i f]
      exact hVInvariant _ _
    · rw [pow_succ', Equiv.Perm.mul_apply] at hi
      subst hi
      rw [hρ, pow_succ', AlgEquiv.mul_apply]
      refine (G.map _ _).trans ?_
      rw [ih.red i _ f y rfl hf hy]
      exact (hAlphaLe _ _ ((ih.v i f).trans_le hf)).symm
    · have : x.mapPlace (galoisTransport C (γ ^ (k + 1))) = (x.mapPlace (galoisTransport C (γ ^ k))).mapPlace (galoisTransport C γ) :=
        Place5.ext_of_ring_eq (by
          ext a
          obtain ⟨a, rfl⟩ := (galoisTransport C (γ ^ (k + 1))).σ.surjective a
          change (galoisTransport C (γ ^ (k + 1))).σ.symm _ ∈ x.R ↔ (galoisTransport C (γ ^ k)).σ.symm ((C.ρ γ).symm _) ∈ x.R
          rw [RingEquiv.symm_apply_apply, hρ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      rw [this, pow_succ', Equiv.Perm.mul_apply, ← ih.cls β x]
      exact hScaledC2Le _ _

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

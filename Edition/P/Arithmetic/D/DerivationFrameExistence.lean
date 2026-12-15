/- Reading edition
Turns an integer derivation that kills constants into a k-linear derivation, then uses
transcendence and finiteness of a nonconstant element to establish the existence of a
derivation frame.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

open IntermediateField

private theorem adjoin_gen_eq_top4 {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    adjoin k {AdjoinSimple.gen k x} = (⊤ : IntermediateField k (adjoin k {x})) :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private noncomputable def toConstantLinearDerivation {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Derivation ℤ F F) (hA : ∀ c : k, A (algebraMap k F c) = 0) : Derivation k F F where
  toFun := A
  map_add' := A.map_add
  map_smul' c f := by
    rw [Algebra.smul_def, A.leibniz, hA, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

theorem frame_existence : FrameExistenceStep3 := by
  intro hStepSpec hAlg hAlgAux k F _ _ _ hC x hx
  obtain ⟨hxTransc, hfin⟩ := hStepSpec k F x hx
  have := hC.charZero3
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic (adjoin k {x}) F := Algebra.IsAlgebraic.of_finite _ _
  have hGenTransc : Transcendental k (AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (A := F) (adjoin k {x}).val.injective).mp hxTransc
  obtain ⟨A₀, hAZero2, hAZeroSpec⟩ := hAlgAux k (adjoin k {x}) (AdjoinSimple.gen k x) hGenTransc
    (adjoin_gen_eq_top4 x) 0 1
  obtain ⟨A, hA, -⟩ := hAlg (adjoin k {x}) F A₀
  have hScalarVanish : ∀ c : k, A (algebraMap k F c) = 0 := by
    intro c
    have h := hA (algebraMap k (adjoin k {x}) c)
    rw [hAZero2, Derivation.zero_apply, map_zero, map_zero] at h
    rw [← h, ← IsScalarTower.algebraMap_apply]
  refine ⟨toConstantLinearDerivation A hScalarVanish, ?_⟩
  change A x = 1
  have h := hA (AdjoinSimple.gen k x)
  rw [hAZeroSpec, map_one] at h
  exact h

end ArithmeticCore.ValuedFunctionFields

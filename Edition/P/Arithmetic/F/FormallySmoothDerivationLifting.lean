/- Reading edition
Constructs the square-zero extension ring homomorphism from a derivation and applies
formal smoothness to lift integer derivations along formally smooth algebra maps.
-/

module

public import P.Arithmetic.L.LocalAndAffineFrameStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2

namespace FormallySmoothDerivationExtend

def derivationToTrivSqZeroExt {A R : Type} [CommRing A] [CommRing R] [Algebra A R] (d : Derivation ℤ A A) :
    A →+* TrivSqZeroExt R R where
  toFun a := TrivSqZeroExt.inl (algebraMap A R a) + TrivSqZeroExt.inr (algebraMap A R (d a))
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        Derivation.leibniz, smul_eq_mul, map_add, map_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_zero, zero_add]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp
      simp only [Algebra.smul_def, mul_one]

end FormallySmoothDerivationExtend

open FormallySmoothDerivationExtend in
theorem formally_smooth_derivation_extend : FormallySmoothDerivationExtend := by
  intro A R _ _ _ _ d
  let _ : Algebra A (TrivSqZeroExt R R) := (derivationToTrivSqZeroExt d).toAlgebra
  let g : TrivSqZeroExt R R →ₐ[A] R :=
    { toFun := TrivSqZeroExt.fst
      map_one' := rfl
      map_mul' := fun x y => by simp
      map_zero' := rfl
      map_add' := fun x y => rfl
      commutes' := fun a => by simp [RingHom.algebraMap_toAlgebra, derivationToTrivSqZeroExt] }
  have hsurj : Function.Surjective g := fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : TrivSqZeroExt R R →+* R)) := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    rw [pow_two, Ideal.mul_le]
    intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx', hy']
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A R) g hsurj hnil
  have hσ : ∀ x, (σ x).fst = x := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A R) g hsurj hnil x
  let D : R →+ R := AddMonoidHom.mk' (fun x => (σ x).snd) fun x y => by
    rw [map_add]
    rfl
  refine ⟨Derivation.mk' D.toIntLinearMap fun x y => ?_, fun a => ?_⟩
  · change (σ (x * y)).snd = x • (σ y).snd + y • (σ x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hσ, hσ]
    simp
    ring
  · change (σ (algebraMap A R a)).snd = _
    rw [σ.commutes]
    simp [RingHom.algebraMap_toAlgebra, derivationToTrivSqZeroExt]
    simp only [Algebra.smul_def, mul_one]

end ArithmeticCore.Complete2

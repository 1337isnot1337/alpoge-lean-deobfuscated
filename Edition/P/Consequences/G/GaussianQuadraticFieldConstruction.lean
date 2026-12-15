/- Reading edition
Proves that X² + 1 is irreducible over ℚ and constructs a quadratic number field with an
automorphism negating a square root of −1.
-/

module
public import P.Consequences.R.RationalDistanceHeightAndOutlierReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.AuxiliaryLemmas

open Polynomial Module

private theorem irreducible_X_sq_add_one_rat : Irreducible (X ^ 2 + C 1 : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  have : x ^ 2 + 1 = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

theorem exists_gaussian_quadratic_field : GaussianQuadraticFieldExists := by
  set f : ℚ[X] := X ^ 2 + C 1 with hf
  have : Fact (Irreducible f) := ⟨irreducible_X_sq_add_one_rat⟩
  let pb := AdjoinRoot.powerBasis irreducible_X_sq_add_one_rat.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot f) := pb.finite
  have : NumberField (AdjoinRoot f) := ⟨⟩
  have hRootSq : AdjoinRoot.root f ^ 2 = -1 := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, map_one, eval₂_add, eval₂_X_pow, eval₂_one] at this
    exact eq_neg_of_add_eq_zero_left this
  let σ : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (AdjoinRoot.of f) (-AdjoinRoot.root f) (by simp [hf, hRootSq])
  have hσ : σ (AdjoinRoot.root f) = -AdjoinRoot.root f := AdjoinRoot.lift_root _
  have hSigmaInvol : σ.comp σ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change σ (σ (AdjoinRoot.mk f (C a))) = AdjoinRoot.mk f (C a)
      simp only [AdjoinRoot.mk_C, σ, AdjoinRoot.lift_of]
    · change σ (σ (AdjoinRoot.mk f X)) = AdjoinRoot.mk f X
      rw [AdjoinRoot.mk_X, hσ, map_neg, hσ, neg_neg]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, ?_,
    (RingEquiv.ofRingHom σ σ hSigmaInvol hSigmaInvol).toRatAlgEquiv, AdjoinRoot.root f, hRootSq, hσ⟩
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_add_C]

end ArithmeticResults.AuxiliaryLemmas

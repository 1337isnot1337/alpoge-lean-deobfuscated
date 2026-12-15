/- Reading edition
Shows theta constants and generator values lie in the presentation ring, which contains
the theta algebra, and bounds transcendence degrees of the ring and its integer quotient
by the number of chart indices.
-/

module
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomialsPart2
public import P.AbelianHeights.T.ThetaChartTransformationInvariance
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Cardinal

variable {g M : ℕ}

namespace NormalThetaPresentation

variable (P : NormalThetaPresentation g M)

private theorem thetaFraction_mem_jacobian_image (a : ThetaCharacteristic g M) : thetaFraction M a ∈ thetaJacobianAlgebraImage g M :=
  Subalgebra.mem_map.mpr ⟨thetaGenerator M a, theta_constant_mem_jacobian_algebra M a, rfl⟩

private theorem eval_int_poly_mem_theta_algebra (p : MvPolynomial (ThetaCharacteristic g M) ℤ) :
    eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M) p ∈ thetaJacobianAlgebraImage g M := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p a hp => simpa using mul_mem hp (thetaFraction_mem_jacobian_image a)

private theorem generator_isIntegral (i : P.PresentationVariable2) : IsIntegral (thetaJacobianAlgebraImage g M) (P.generator4 i) := by
  cases i with
  | inl a => exact isIntegral_algebraMap (x := (⟨thetaFraction M a, thetaFraction_mem_jacobian_image a⟩ : thetaJacobianAlgebraImage g M))
  | inr y =>
    obtain ⟨q, hq, hQEval⟩ := P.integral y
    let φ := (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)).codRestrict (thetaJacobianAlgebraImage g M)
      eval_int_poly_mem_theta_algebra
    refine ⟨q.map φ, hq.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hQEval

private theorem aeval_mem_ring (G : MvPolynomial P.PresentationVariable2 ℤ) : aeval P.generator4 G ∈ P.ring := by
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

private theorem theta_algebra_le_ring : thetaJacobianAlgebraImage g M ≤ P.ring := P.containsSubalgebra

end NormalThetaPresentation

theorem NormalThetaPresentation.trdeg_ring_le (hTraceEq12 : thetaJacobianTrdegBound g M) (P : NormalThetaPresentation g M) :
    Algebra.trdeg ℚ P.ring ≤ Fintype.card (ExtendedSymmetricIndex g) := by
  set S := thetaJacobianAlgebraImage g M
  have hSK : Function.Injective (IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)) :=
    IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
  have hS : Algebra.trdeg ℚ S = Algebra.trdeg ℚ (thetaJacobianAlgebra g M) :=
    (Subalgebra.equivMapOfInjective _ _ hSK).symm.trdeg_eq
  let _ : Algebra S P.ring := (Subalgebra.inclusion P.theta_algebra_le_ring).toRingHom.toAlgebra
  have : IsScalarTower ℚ S P.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S P.ring :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective _)
  let v : P.ring →ₐ[S] FunctionField3 g := { P.ring.val.toRingHom with commutes' := fun _ => rfl }
  have : FaithfulSMul ℚ S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℚ S).injective
  have : Algebra.IsAlgebraic S P.ring := by
    refine ⟨fun x => (IsIntegral.isAlgebraic ?_)⟩
    refine (isIntegral_algHom_iff v Subtype.val_injective).mp ?_
    have hle : P.ring ≤ (integralClosure S (FunctionField3 g)).restrictScalars ℚ :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr P.generator_isIntegral)
    exact hle x.2
  rw [← trdeg_add_eq ℚ S (A := P.ring), trdeg_eq_zero (R := S) (A := P.ring), add_zero, hS]
  exact hTraceEq12

theorem NormalThetaPresentation.trdeg_quotient_le (hTraceEq12 : thetaJacobianTrdegBound g M) (P : NormalThetaPresentation g M) :
    Algebra.trdeg ℤ (MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2) ≤ Fintype.card (ExtendedSymmetricIndex g) := by
  refine (ciSup_le' fun s => ?_).trans (P.trdeg_ring_le hTraceEq12)
  let f : (MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2) →ₐ[ℤ] FunctionField3 g :=
    Ideal.kerLiftAlg (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g)
  have hfi : Function.Injective f := Ideal.kerLiftAlg_injective _
  let x : s.1 → MvPolynomial P.PresentationVariable2 ℤ ⧸ P.relationIdeal2 := Subtype.val
  have hf : AlgebraicIndependent ℤ (f ∘ x) := s.2.map' hfi
  have hmem : ∀ r, f r ∈ P.ring := by
    rintro ⟨G⟩
    exact P.aeval_mem_ring G
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hq : AlgebraicIndependent ℚ (f ∘ x) := hf.extendScalars ℚ
  exact (AlgebraicIndependent.of_comp P.ring.val
    (x := fun i : s.1 => (⟨f i, hmem i⟩ : P.ring)) hq).cardinalMk_le_trdeg

end ArithmeticCore.AbelianHeights2

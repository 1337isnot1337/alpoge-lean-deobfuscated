/- Reading edition
Evaluates integer relation polynomials at a root of unity and theta values, showing the
coefficients annihilate theta constants and express symmetrized products of first theta
derivatives through second derivatives.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.AbelianHeights.T.ThetaDerivationsAndGradientSpans
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFrameLift

open MvPolynomial ArithmeticCore.AbelianHeights2 ArithmeticCore.HeightUnderFieldExtension Matrix Complex

variable {g M : ℕ}

theorem map_aeval_int24 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_weighted_homogeneous_scale2 {σ A : Type} [CommRing A] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w d) (κ : A) (x : σ → A) :
    aeval (fun l => κ ^ w l * x l) P = κ ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, w i * m i = d := by
    rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hw]
  ring

private theorem ext_of_value_eq2 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : holomorphicAlgebra U}
    (h : ∀ x, holomorphicAlgebra.value2 x F = holomorphicAlgebra.value2 x G) : F = G :=
  Subtype.ext (funext h)

def relationCoeffValue (R : ThetaCharacteristic g M → EvenChar g M → EvenChar g M → ThetaCharacteristic g M →
    MvPolynomial (Option (ThetaCharacteristic g M)) ℤ) (a : ThetaCharacteristic g M) (e e' : EvenChar g M)
    (c : ThetaCharacteristic g M) : ThetaFiberFractionField g :=
  aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M)) (baseThetaDerivative 0 M))
    (R a e e' c)

theorem relation_coeffs_annihilate_and_express_hessian {s : ℕ} {R : ThetaCharacteristic g M → EvenChar g M → EvenChar g M →
    ThetaCharacteristic g M → MvPolynomial (Option (ThetaCharacteristic g M)) ℤ} (hR : IsGradientRelationFamily s R)
    (a : ThetaCharacteristic g M) (e e' : EvenChar g M) :
    ∑ c, relationCoeffValue R a e e' c * baseThetaDerivative 0 M c = 0 ∧
      ∀ j k, (2 : ThetaFiberFractionField g) ^ g * baseThetaDerivative 0 M a ^ 2 *
        (baseThetaDerivative {j} M e.1 * baseThetaDerivative {k} M e'.1 + baseThetaDerivative {k} M e.1 * baseThetaDerivative {j} M e'.1) =
          ∑ c, relationCoeffValue R a e e' c * baseThetaDerivative {j, k} M c := by
  let evalMap : ThetaCharacteristic g M → SiegelChartAlgebra g := fun c =>
    aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)) (derivedThetaFunction 0 M))
      (R a e e' c)
  have hρ : ∀ c, relationCoeffValue R a e e' c = baseToFiberField g (evalMap c) := by
    intro c
    rw [relationCoeffValue, show baseToFiberField g (evalMap c) = (baseToFiberField g).toRingHom (evalMap c) from rfl]
    dsimp only [evalMap]
    erw [map_aeval_int24]
    congr 2
    funext o
    cases o with
    | none => exact ((baseToFiberField g).commutes _).symm
    | some b => rfl
  have hEval : ∀ (x : siegelChartOpen g) c, holomorphicAlgebra.value2 x (evalMap c) =
      aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) (thetaConstant M (symmetricMatrixOfCoordinates x.1)))
        (R a e e' c) := by
    intro x c
    rw [show holomorphicAlgebra.value2 x (evalMap c) = (holomorphicAlgebra.value2 x).toRingHom (evalMap c) from rfl]
    dsimp only [evalMap]
    erw [map_aeval_int24]
    congr 2
    funext o
    cases o with
    | none => exact (holomorphicAlgebra.value2 x).commutes _
    | some b =>
      show weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates x.1) 0 b = thetaConstant M (symmetricMatrixOfCoordinates x.1) b
      rw [thetaConstant, theta_eq_weightedTheta_zero]
  have hEvalMul : ∀ (x : siegelChartOpen g) (s' : Multiset (Fin g)) (b : ThetaCharacteristic g M),
      holomorphicAlgebra.value2 x (derivedThetaFunction s' M b) = weightedThetaSeries2 s' M (symmetricMatrixOfCoordinates x.1) 0 b := fun _ _ _ => rfl
  obtain ⟨-, H⟩ := hR a e e'
  constructor
  · have key : ∑ c, evalMap c * derivedThetaFunction 0 M c = 0 := by
      refine ext_of_value_eq2 fun x => ?_
      simp only [map_sum, map_mul, map_zero, hEval, hEvalMul]
      have h := (H _ x.2).1
      simp only [thetaConstant, theta_eq_weightedTheta_zero] at h ⊢
      exact h
    have := congrArg (baseToFiberField g) key
    simp only [map_sum, map_mul, map_zero] at this
    simp only [hρ]
    exact this
  · intro j k
    have key : (2 : SiegelChartAlgebra g) ^ g * derivedThetaFunction 0 M a ^ 2 *
        (derivedThetaFunction {j} M e.1 * derivedThetaFunction {k} M e'.1 + derivedThetaFunction {k} M e.1 * derivedThetaFunction {j} M e'.1) =
          ∑ c, evalMap c * derivedThetaFunction {j, k} M c := by
      refine ext_of_value_eq2 fun x => ?_
      simp only [map_sum, map_mul, map_add, map_pow, map_ofNat, hEval, hEvalMul]
      have h := (H _ x.2).2 j k
      simp only [thetaConstant, theta_eq_weightedTheta_zero, thetaGradient2] at h ⊢
      exact h
    have := congrArg (baseToFiberField g) key
    simp only [map_sum, map_mul, map_add, map_pow, map_ofNat] at this
    simp only [hρ]
    exact this

theorem relation_family_expresses_partner_form {s : ℕ} {R : ThetaCharacteristic g M → EvenChar g M →
    EvenChar g M → ThetaCharacteristic g M → MvPolynomial (Option (ThetaCharacteristic g M)) ℤ}
    (hR : IsGradientRelationFamily s R) (a : ThetaCharacteristic g M) (e e' : EvenChar g M) :
    ((2 : ThetaFiberFractionField g) ^ g * baseToFiberField g (thetaGenerator M a) ^ 2) • (baseScaleInFiber g • baseThetaGradientPairVector M e.1 e'.1) =
      ∑ c, aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M))
        fun b => baseToFiberField g (thetaGenerator M b)) (R a e e' c) • thetaConstantGradient M c := by
  obtain ⟨H0, H2⟩ := relation_coeffs_annihilate_and_express_hessian hR a e e'
  have hhom : ∀ c, aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M))
      fun b => baseToFiberField g (thetaGenerator M b)) (R a e e' c) = baseScaleInFiber g ^ 3 * relationCoeffValue R a e e' c := by
    intro c
    rw [relationCoeffValue, ← aeval_weighted_homogeneous_scale2 ((hR a e e').1 c).2]
    congr 2
    funext o
    cases o with
    | none => simp
    | some b => simp [theta_constant_eq_scale_mul_deriv]
  simp only [hhom]
  simp only [theta_constant_eq_scale_mul_deriv]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [baseThetaGradientPairVector, Option.elim_none, mul_zero, theta_constant_gradient_none]
    have h' : ∑ c, baseScaleInFiber g ^ 3 * relationCoeffValue R a e e' c * baseThetaDerivative 0 M c = 0 := by
      rw [← mul_zero (baseScaleInFiber g ^ 3), ← H0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h', mul_zero]
  | some p =>
    simp only [baseThetaGradientPairVector, Option.elim_some, theta_constant_gradient_some]
    have := congrArg (baseScaleInFiber g ^ 4 * twoPiIInFiber g * ·) (H2 p.1.1 p.1.2)
    simp only [Finset.mul_sum] at this
    convert this using 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFrameLift

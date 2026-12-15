/- Reading edition
Builds derivations of the function field dual to the frame theta coordinates that preserve
the generator field, using that derivation-stable subfields absorb algebraic elements.
-/

module
public import P.AbelianHeights.T.ThetaGeneratorsAndWeights
import P.Arithmetic.J.JacobianCriterionForHolomorphicFunctions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aeval_mem_of_le {F : Type*} [Field F] {K L : Subfield F} (hKL : K ≤ L) (q : Polynomial K)
    {x : F} (hx : x ∈ L) : Polynomial.aeval x q ∈ L := by
  rw [Polynomial.aeval_eq_sum_range]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact L.mul_mem (hKL (q.coeff i).2) (L.pow_mem hx i)

private theorem derivation_mem_of_isAlgebraic {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (D : Derivation ℚ F F) {K L : Subfield F} (hKL : K ≤ L) (hD : ∀ y ∈ K, D y ∈ L) {x : F} (hxL : x ∈ L)
    (hx : IsAlgebraic K x) : D x ∈ L := by
  classical
  have key : ∀ q : Polynomial K,
      D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have h : D (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * D x =
          (D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x) +
            (D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x) := by
        simp only [map_add]
        ring
      rw [h]
      exact L.add_mem hp hq
    | monomial n c =>
      have h : D (Polynomial.aeval x (Polynomial.monomial n c)) -
          Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n c)) * D x =
            x ^ n * D (algebraMap K F c) := by
        simp only [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
          Polynomial.derivative_monomial, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [h]
      exact L.mul_mem (L.pow_mem hxL n) (hD _ c.2)
  have hint : IsIntegral K x := hx.isIntegral
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hp : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hd := hsep.aeval_derivative_ne_zero hp
  have h1 := key (minpoly K x)
  rw [hp, map_zero, zero_sub] at h1
  have h2 := L.neg_mem h1
  rw [neg_neg] at h2
  have h3 := L.mul_mem (L.inv_mem (aeval_mem_of_le hKL (Polynomial.derivative (minpoly K x)) hxL)) h2
  rwa [inv_mul_cancel_left₀ hd] at h3

private def derivationClosedSubfield {F : Type*} [Field F] [Algebra ℚ F] (D : Derivation ℚ F F) (L : Subfield F) :
    Subfield F where
  carrier := {y | y ∈ L ∧ D y ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨L.one_mem, by rw [Derivation.map_one_eq_zero]; exact L.zero_mem⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [map_add]; exact L.add_mem ha.2 hb.2⟩
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha.1 hb.2) (L.mul_mem hb.1 ha.2)⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, by rw [map_neg]; exact L.neg_mem ha.2⟩
  inv_mem' a ha := ⟨L.inv_mem ha.1, by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact L.mul_mem (L.neg_mem (L.pow_mem (L.inv_mem ha.1) 2)) ha.2⟩

private theorem algebraic_over_frame_closure (hTraceEq12 : thetaJacobianTrdegBound g M) {f : Frame g M}
    (hf : frameJacobianForm M f ≠ 0) {y : FunctionField3 g} (hy : y ∈ thetaJacobianAlgebraImage g M) :
    IsAlgebraic (Subfield.closure (Set.range fun i => thetaFraction (g := g) M (f i))) y := by
  classical
  set θ : ExtendedSymmetricIndex g → FunctionField3 g := fun i => thetaFraction M (f i) with hθ
  have hNeZero : HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (fun s => thetaGenerator (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [frameJacobianForm, normalizedJacobian, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (siegelChartOpen g : Set (ExtendedSymmetricIndex g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_siegel_coords hx hy ha hb hab
  have hR : AlgebraicIndependent ℚ fun s => thetaGenerator (g := g) M (f s) :=
    (HeightUnderFieldExtension.holomorphicAlgebra.algebraic_independent_of_jacobian_ne hconv.isPreconnected hNeZero).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  have hF : AlgebraicIndependent ℚ θ :=
    hR.map' (f := IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g))
      (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hy
  have hNotTranscendental : ¬ Transcendental (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g) r) := by
    rw [← hF.option_iff_transcendental]
    intro hind
    let w : Option (ExtendedSymmetricIndex g) → thetaJacobianAlgebra g M := fun o =>
      o.elim ⟨r, hr⟩ fun s => ⟨thetaGenerator M (f s), theta_constant_mem_jacobian_algebra M _⟩
    have hw : AlgebraicIndependent ℚ w := by
      refine AlgebraicIndependent.of_comp
        ((IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)).comp (thetaJacobianAlgebra g M).val) ?_
      convert hind using 1
      funext o
      cases o <;> rfl
    have h1 := hw.cardinalMk_le_trdeg.trans hTraceEq12
    rw [Cardinal.mk_fintype, Fintype.card_option] at h1
    norm_cast at h1
    omega
  obtain ⟨p, hp0, hpx⟩ : IsAlgebraic (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g) r) := not_not.1 hNotTranscendental
  set K0 := Subfield.closure (Set.range θ)
  have hle : ∀ z ∈ Algebra.adjoin ℚ (Set.range θ), z ∈ K0 := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Subfield.subset_closure hz
    | algebraMap q =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem K0 q
    | add _ _ _ _ h1 h2 => exact K0.add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact K0.mul_mem h1 h2
  let i : Algebra.adjoin ℚ (Set.range θ) →+* K0 :=
    (algebraMap (Algebra.adjoin ℚ (Set.range θ)) (FunctionField3 g)).codRestrict K0 fun s => hle _ s.2
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨p.map i, (Polynomial.map_ne_zero_iff hi).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K0 (FunctionField3 g)).comp i = algebraMap (Algebra.adjoin ℚ (Set.range θ)) (FunctionField3 g) :=
    RingHom.ext fun _ => rfl
  rw [hcomp, ← Polynomial.aeval_def, hpx]

private theorem generator_mem_integralSubalgebra (o : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕
    (Fin g → ThetaCharacteristic g M))) : thetaGenerator2 g M o ∈ thetaJacobianAlgebraImage g M := by
  refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
  rcases o with _ | a | f | E
  · exact twist_root_mem_jacobian_algebra M
  · exact theta_constant_mem_jacobian_algebra M a
  · exact frame_jacobian_form_mem_algebra M f
  · exact scaled_gradient_mem_jacobian_algebra M E

theorem exists_dual_derivations5 (hTraceEq12 : thetaJacobianTrdegBound g M) {f : Frame g M} (hf : frameJacobianForm M f ≠ 0) :
    ∃ D : ExtendedSymmetricIndex g → Derivation ℚ (FunctionField3 g) (FunctionField3 g),
      (∀ i j, D i (thetaFraction M (f j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ x ∈ thetaGeneratorField g M, D i x ∈ thetaGeneratorField g M) ∧
      ∀ t, ∀ x ∈ thetaGeneratorField g M, normalizedChartDerivation t x = ∑ i, normalizedChartDerivation t (thetaFraction M (f i)) * D i x := by
  classical
  set θ : ExtendedSymmetricIndex g → FunctionField3 g := fun i => thetaFraction M (f i) with hθ
  have : CharZero (FunctionField3 g) := charZero_of_injective_algebraMap (algebraMap ℚ (FunctionField3 g)).injective
  obtain ⟨A, hA⟩ : ∃ A : Matrix (ExtendedSymmetricIndex g) (ExtendedSymmetricIndex g) (FunctionField3 g),
      A = Matrix.of fun t i => normalizedChartDerivation t (θ i) := ⟨_, rfl⟩
  have hAEntry2 : ∀ t i, A t i = normalizedChartDerivation t (θ i) := fun t i => by rw [hA, Matrix.of_apply]
  have hDetEq : A.det = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f) := by
    rw [hA]
    exact det_chart_derivations_eq_jacobian fun s => thetaGenerator M (f s)
  have hunit : IsUnit A.det := by
    rw [hDetEq]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))).2 hf).isUnit
  have hInvMul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hMulInv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let D : ExtendedSymmetricIndex g → Derivation ℚ (FunctionField3 g) (FunctionField3 g) := fun i =>
    ∑ t, A⁻¹ i t • normalizedChartDerivation t
  have hD : ∀ i x, D i x = ∑ t, A⁻¹ i t * normalizedChartDerivation t x := fun i x => by
    simp only [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hDualBasis : ∀ i j, D i (θ j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hInvMul i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hD, ← h]
    simp only [hAEntry2]
  refine ⟨D, hDualBasis, fun i => ?_, fun t x _ => ?_⟩
  · set L := thetaGeneratorField g M
    have hThetaMem : ∀ j, θ j ∈ L := fun j => Subfield.subset_closure ⟨some (Sum.inl (f j)), rfl⟩
    have hK0 : Subfield.closure (Set.range θ) ≤ derivationClosedSubfield (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨hThetaMem j, ?_⟩
      rw [hDualBasis]
      split_ifs
      exacts [L.one_mem, L.zero_mem]
    have hT : L ≤ derivationClosedSubfield (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨o, rfl⟩
      have hxL : thetaGenerator2 g M o ∈ L := Subfield.subset_closure ⟨o, rfl⟩
      exact ⟨hxL, derivation_mem_of_isAlgebraic (D i) (fun y hy => (hK0 hy).1) (fun y hy => (hK0 hy).2) hxL
        (algebraic_over_frame_closure hTraceEq12 hf (generator_mem_integralSubalgebra o))⟩
    exact fun x hx => (hT hx).2
  · calc normalizedChartDerivation t x = ∑ s, (A * A⁻¹) t s * normalizedChartDerivation s x := by
          rw [hMulInv]
          simp [Matrix.one_apply]
      _ = ∑ i, normalizedChartDerivation t (θ i) * D i x := by
          simp only [Matrix.mul_apply, hD, Finset.mul_sum, Finset.sum_mul, mul_assoc, hAEntry2]
          exact Finset.sum_comm

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

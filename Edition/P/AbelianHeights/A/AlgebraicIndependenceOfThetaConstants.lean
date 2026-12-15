/- Reading edition
Proves frame theta coordinates together with suitable theta functions are algebraically
independent over ℚ, via nonvanishing of a Jacobian determinant evaluated at the period
matrix τ = i·I.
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

private theorem derivation_holomorphic_zero (o : Option (Fin g)) (G : SiegelChartAlgebra g) :
    HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr o) 1) (basePullback g G) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine HeightUnderFieldExtension.holomorphicAlgebra.directional_derivation_eq_line_deriv _ _
    (F := fun y => HeightUnderFieldExtension.holomorphicAlgebra.extend2 G fun s => y (.inl s))
    (fun y => (HeightUnderFieldExtension.holomorphicAlgebra.extend_apply2 G ⟨fun s => y.1 (.inl s), y.2⟩).symm) x ?_
  have h : (fun t : ℂ => HeightUnderFieldExtension.holomorphicAlgebra.extend2 G fun s =>
      (x.1 + t • (Pi.single (.inr o) 1 : ExtendedChartIndex g → ℂ)) (.inl s)) =
      fun _ => HeightUnderFieldExtension.holomorphicAlgebra.extend2 G fun s => x.1 (.inl s) := by
    funext t
    congr 1
    funext s
    simp
  rw [h]
  exact hasDerivAt_const _ _

private theorem derivation_theta_none (c : ThetaCharacteristic g M) :
    HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr none) 1) (scaledThetaGenerator M c) =
      scaledWeightedTheta 0 M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  refine HeightUnderFieldExtension.holomorphicAlgebra.directional_derivation_eq_line_deriv _ _
    (F := fun y => y (.inr none) *
      weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c)
    (fun _ => rfl) x ?_
  have h : (fun t : ℂ => (x.1 + t • (Pi.single (.inr none) 1 : ExtendedChartIndex g → ℂ)) (.inr none) *
      weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun s => (x.1 + t • (Pi.single (.inr none) 1 : ExtendedChartIndex g → ℂ)) (.inl s))
        ((1 : ℂ) • fun i => (x.1 + t • (Pi.single (.inr none) 1 : ExtendedChartIndex g → ℂ)) (.inr (some i))) c) =
      fun t => (x.1 (.inr none) + t) * (scaledWeightedTheta 0 M 1 c).1 x := by
    funext t
    simp
    exact Or.inl (by show _ = weightedThetaSeries2 0 M _ ((1 : ℂ) • _) c; rw [one_smul])
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_add (x.1 (.inr none))).mul_const ((scaledWeightedTheta 0 M 1 c).1 x)

private theorem derivation_theta_some (j : Fin g) (c : ThetaCharacteristic g M) :
    HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr (some j)) 1) (scaledThetaGenerator M c) =
      (2 * Real.pi * Complex.I : ℂ) • (fiberScaleCoord g * scaledWeightedTheta {j} M 1 c) := by
  have h : normalizedCoordinateDerivation j (scaledThetaGenerator M c) = fiberScaleCoord g * scaledWeightedTheta {j} M 1 c := by
    rw [scaledThetaGenerator, Derivation.leibniz, fiber_deriv_scaledWeightedTheta, fiber_deriv_fiberScaleCoord, smul_zero,
      add_zero, smul_eq_mul, Multiset.cons_zero]
  rw [← h, normalizedCoordinateDerivation, Derivation.smul_apply, smul_smul, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private theorem restrict_constant_eq : restrictToChart g (fiberScaleCoord g) = scaleCoordinate2 g :=
  Subtype.ext (funext fun _ => rfl)

private theorem restrict_theta_derivative (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) :
    restrictToChart g (scaledWeightedTheta s M 1 c) = derivedThetaFunction s M c := by
  refine Subtype.ext (funext fun x => ?_)
  show weightedThetaSeries2 s M (symmetricMatrixOfCoordinates fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c = weightedThetaSeries2 s M (symmetricMatrixOfCoordinates x.1) 0 c
  rw [one_smul]
  rfl

private def zeroContactDerivationFrame (hM : 0 < M) : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

private theorem thetaDeriv_zero_char_apply (hM : 0 < M) (s : Multiset (Fin g)) (x : siegelChartOpen g) :
    (derivedThetaFunction s M (zeroContactDerivationFrame (g := g) hM)).1 x = weightedShiftedThetaSum s (symmetricMatrixOfCoordinates x.1) 0 0 := by
  show weightedShiftedThetaSum s _ (fun j => (((⟨0, hM⟩ : Fin M) : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + (((⟨0, hM⟩ : Fin M) : ℕ) : ℂ) / M) = _
  congr 1 <;> funext j <;> simp

private theorem odd_thetaDeriv_zero_char_eq_zero (hM : 0 < M) (j : Fin g) :
    derivedThetaFunction {j} M (zeroContactDerivationFrame (g := g) hM) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [thetaDeriv_zero_char_apply]
  have h := derivedTheta_neg {j} (symmetricMatrixOfCoordinates x.1) 0 0
  rw [neg_zero, neg_zero, Multiset.card_singleton, pow_one, neg_one_mul] at h
  show _ = (0 : ℂ)
  linear_combination h / 2

private theorem source_siegel_I_smul_one3 : sourceSiegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul Complex.I, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem thetaTerm_identity_period (u : Fin g → ℝ) :
    thetaExpTerm (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 u =
      ((Real.exp (-Real.pi * ∑ j, u j ^ 2) : ℝ) : ℂ) := by
  rw [thetaExpTerm, Complex.ofReal_exp]
  congr 1
  have hMulVecI : Matrix.mulVec (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun j => (u j : ℂ)) = fun j => Complex.I * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hMulVecI]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (Real.pi * (u j : ℂ) ^ 2) * Complex.I_sq

private theorem thetaNull_identity_ne_zero :
    weightedShiftedThetaSum 0 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 ≠ 0 := by
  set r : (Fin g → ℤ) → ℝ := fun n => Real.exp (-Real.pi * ∑ j, ((n j : ℝ) + (0 : Fin g → ℝ) j) ^ 2) with hr
  have hThetaTerm : ∀ n : Fin g → ℤ, multisetMonomial 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) *
      thetaExpTerm (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) =
      ((r n : ℝ) : ℂ) := fun n => by
    rw [thetaTerm_identity_period]
    simp [multisetMonomial, hr]
  have hs : Summable r := (summable_norm_weighted_term 0 source_siegel_I_smul_one3 0 0).congr fun n => by
    rw [hThetaTerm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos : 0 < ∑' n, r n := hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [weightedShiftedThetaSum]
  simp_rw [hThetaTerm]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hpos.ne'

private theorem zero_char_theta_ne_zero (hM : 0 < M) :
    derivedThetaFunction 0 M (zeroContactDerivationFrame (g := g) hM) ≠ 0 := by
  obtain ⟨x, hx, -⟩ := exists_siegelChart_point (source_siegel_I_smul_one3 (g := g)) 1
  intro h0
  have h := congrArg (fun F : SiegelChartAlgebra g => F.1 x) h0
  rw [thetaDeriv_zero_char_apply, hx] at h
  exact thetaNull_identity_ne_zero h

private theorem det_option_block_triangular {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix (Option n) (Option n) R) (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} n) A]
  have hA : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} n) (Equiv.optionEquivSumPUnit.{0, 0} n) A =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, h]
  rw [hA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => A none none)]
  simp only [Matrix.of_apply]
  ring

private def extendedCharacteristic (hM : 0 < M) (E : Fin g → ThetaCharacteristic g M) (o : Option (Fin g)) :
    ThetaCharacteristic g M :=
  o.elim (zeroContactDerivationFrame hM) E

private def jacobianFamily (hM : 0 < M) (f : Frame g M) (E : Fin g → ThetaCharacteristic g M) :
    ExtendedChartIndex g → ExtendedChartAlgebra g :=
  Sum.elim (fun s => basePullback g (thetaGenerator M (f s))) fun o => scaledThetaGenerator M (extendedCharacteristic hM E o)

private theorem jacobian_det_ne_zero4 (hM : 0 < M) {f : Frame g M} (hf : frameJacobianForm M f ≠ 0)
    {E : Fin g → ThetaCharacteristic g M} (hE : scaledGradientDet M E ≠ 0) :
    HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (jacobianFamily hM f E) ≠ 0 := by
  classical
  set J := Matrix.of fun s t : ExtendedChartIndex g =>
    HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single t 1) (jacobianFamily hM f E s) with hIndexJ
  have h12 : J.toBlocks₁₂ = 0 := by
    ext s o
    simp [J, Matrix.toBlocks₁₂, jacobianFamily, derivation_holomorphic_zero]
  have hBlock11 : J.toBlocks₁₁ = (basePullback g).mapMatrix (Matrix.of fun s t : ExtendedSymmetricIndex g =>
      HeightUnderFieldExtension.holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M (f s))) := by
    exact Matrix.ext fun s t => base_deriv_basePullback t _
  have hJacDet : HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (jacobianFamily hM f E) =
      basePullback g (HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 fun s => thetaGenerator M (f s)) * J.toBlocks₂₂.det := by
    show J.det = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, hBlock11, ← AlgHom.map_det]
    rfl
  have hbase : HeightUnderFieldExtension.holomorphicAlgebra.jacobianDet6 (fun s => thetaGenerator M (f s)) ≠ 0 := fun h1 => hf (by
    simp [frameJacobianForm, normalizedJacobian, h1])
  obtain ⟨hκ, hG⟩ : scaleCoordinate2 g ^ (g + 2) ≠ 0 ∧
      (Matrix.of fun i j => derivedThetaFunction {j} M (E i)).det ≠ 0 := by
    rw [scaledGradientDet] at hE
    exact ⟨left_ne_zero_of_mul hE, right_ne_zero_of_mul hE⟩
  have hN : (restrictToChart g).mapMatrix J.toBlocks₂₂ = Matrix.of fun o o' : Option (Fin g) =>
      o'.elim (derivedThetaFunction 0 M (extendedCharacteristic hM E o)) fun j =>
        (2 * Real.pi * Complex.I : ℂ) • (scaleCoordinate2 g * derivedThetaFunction {j} M (extendedCharacteristic hM E o)) := by
    ext o o'
    rcases o' with _ | j
    · simp [J, Matrix.toBlocks₂₂, jacobianFamily, derivation_theta_none, restrict_theta_derivative]
    · simp [J, Matrix.toBlocks₂₂, jacobianFamily, derivation_theta_some, restrict_theta_derivative,
        restrict_constant_eq]
  have hDetNe : restrictToChart g J.toBlocks₂₂.det ≠ 0 := by
    rw [AlgHom.map_det, hN, det_option_block_triangular _ fun j => by
      simp [extendedCharacteristic, odd_thetaDeriv_zero_char_eq_zero]]
    have hsub : (Matrix.of fun o o' : Option (Fin g) =>
        o'.elim (derivedThetaFunction 0 M (extendedCharacteristic hM E o)) fun j =>
          (2 * Real.pi * Complex.I : ℂ) • (scaleCoordinate2 g * derivedThetaFunction {j} M (extendedCharacteristic hM E o))).submatrix
          some some = (algebraMap ℂ (SiegelChartAlgebra g) (2 * Real.pi * Complex.I) * scaleCoordinate2 g) •
        Matrix.of fun i j => derivedThetaFunction {j} M (E i) := by
      ext i j
      simp [extendedCharacteristic, Algebra.smul_def, mul_assoc]
    rw [hsub, Matrix.det_smul]
    refine mul_ne_zero (zero_char_theta_ne_zero hM) (mul_ne_zero (pow_ne_zero _ ?_) hG)
    refine mul_ne_zero ?_ (fun h => hκ (by rw [h, zero_pow (by omega)]))
    exact (map_ne_zero_iff _ (algebraMap ℂ (SiegelChartAlgebra g)).injective).2 Complex.two_pi_I_ne_zero
  rw [hJacDet]
  refine mul_ne_zero ((map_ne_zero_iff _ basePullback_injective).2 hbase) fun h => hDetNe ?_
  rw [h, map_zero]

private theorem domain_isPreconnected : IsPreconnected (extendedChartOpen g : Set (ExtendedChartIndex g → ℂ)) :=
  (show Convex ℝ (extendedChartOpen g : Set (ExtendedChartIndex g → ℂ)) from
    fun _ hx _ hy _ _ ha hb hab => convex_siegel_coords hx hy ha hb hab).isPreconnected

theorem exists_algebraicIndependent_thetas (hM : 0 < M) {f : Frame g M} (hf : frameJacobianForm M f ≠ 0)
    {E : Fin g → ThetaCharacteristic g M} (hE : scaledGradientDet M E ≠ 0) : ∃ c : Fin (g + 1) → ThetaCharacteristic g M,
    AlgebraicIndependent ℚ
      (Sum.elim (fun i => baseFractionToFiberField g (thetaFraction M (f i))) fun j => fiberTheta M (c j)) := by
  classical
  refine ⟨fun k => extendedCharacteristic hM E (finSuccEquiv g k), ?_⟩
  have hC : AlgebraicIndependent ℂ (jacobianFamily hM f E) :=
    HeightUnderFieldExtension.holomorphicAlgebra.algebraic_independent_of_jacobian_ne domain_isPreconnected
      (jacobian_det_ne_zero4 hM hf hE)
  have hF := (hC.map' (f := IsScalarTower.toAlgHom ℂ (ExtendedChartAlgebra g) (ThetaFiberFractionField g))
    (IsFractionRing.injective _ _)).restrictScalars (R := ℚ) (algebraMap ℚ ℂ).injective
  have hc := hF.comp (Sum.map id (finSuccEquiv g))
    (Sum.map_injective.2 ⟨Function.injective_id, (finSuccEquiv g).injective⟩)
  convert hc using 1
  funext i
  rcases i with i | k
  · exact IsFractionRing.lift_algebraMap (g := (baseToFiberField g).toRingHom) base_to_fiber_field_injective _
  · rfl

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

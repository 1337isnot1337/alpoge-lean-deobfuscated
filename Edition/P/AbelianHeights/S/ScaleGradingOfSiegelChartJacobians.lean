/- Reading edition
Establishes scale homogeneity for theta constants, gradient determinants and normalized
Jacobians, and proves that a vanishing sum of distinct homogeneous degrees vanishes
componentwise.
-/

module
public import P.AbelianHeights.T.ThetaJacobianAlgebraProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

theorem is_homogeneous_in_scale_zero (d : ℕ) : isHomogeneousInScale d (0 : SiegelChartAlgebra g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem isHomogeneousInScale.add {d : ℕ} {F G : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (hG : isHomogeneousInScale d G) :
    isHomogeneousInScale d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem isHomogeneousInScale.mul {d e : ℕ} {F G : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (hG : isHomogeneousInScale e G) :
    isHomogeneousInScale (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem isHomogeneousInScale.smul {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (c : ℂ) :
    isHomogeneousInScale d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem is_homogeneous_in_scale_const (c : ℂ) : isHomogeneousInScale 0 (algebraMap ℂ (SiegelChartAlgebra g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem scale_coordinate_homogeneous : isHomogeneousInScale 1 (scaleCoordinate2 g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem scaled_theta_constant_homogeneous (M : ℕ) (c : ThetaCharacteristic g M) : isHomogeneousInScale 1 (thetaGenerator M c) := by
  refine ⟨fun τ => thetaConstant M τ c, fun x => ?_⟩
  rw [scaledThetaConstant_apply, pow_one]

theorem scaled_gradient_det_homogeneous (M : ℕ) (E : Fin g → ThetaCharacteristic g M) :
    isHomogeneousInScale (g + 2) (scaledGradientDet M E) := by
  exact ⟨fun τ => gradientThetaDet M τ E, scaledGradientDet_apply M E⟩

private def reducedChartScale (κ : ℂ) : ExtendedSymmetricIndex g → ℂ := fun o => o.elim κ fun _ => 1

private theorem extend_scale_of_homogeneous {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (κ : ℂ) {z : ExtendedSymmetricIndex g → ℂ}
    (hz : z ∈ siegelChartOpen g) :
    holomorphicAlgebra.extend2 F (reducedChartScale κ * z) = κ ^ d * holomorphicAlgebra.extend2 F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : symmetricMatrixOfCoordinates (reducedChartScale κ * z) = symmetricMatrixOfCoordinates z := by
    simp [symmetricMatrixOfCoordinates, reducedChartScale]
  have hz' : reducedChartScale κ * z ∈ siegelChartOpen g := by
    show sourceSiegel (symmetricMatrixOfCoordinates (reducedChartScale κ * z))
    rw [hm]
    exact hz
  rw [holomorphicAlgebra.extend_apply2 F ⟨_, hz'⟩ |>.trans (hf _), holomorphicAlgebra.extend_apply2 F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, reducedChartScale, Option.elim_none, mul_pow]
  ring

private theorem partial_deriv_scale_of_homogeneous {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : siegelChartOpen g) (hxy : ∀ o, x.1 o = reducedChartScale κ o * y.1 o) (t : ExtendedSymmetricIndex g) :
    (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) F).1 x =
      κ ^ d * ((reducedChartScale κ t)⁻¹ * (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : reducedChartScale κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : ExtendedSymmetricIndex g → ℂ := (reducedChartScale κ t)⁻¹ • Pi.single t 1 with hvDef
  have hLineEq : ∀ u : ℂ, x.1 + u • Pi.single t 1 = reducedChartScale κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, hvDef, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (holomorphicAlgebra.extend2 F) (fderiv ℂ (holomorphicAlgebra.extend2 F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (holomorphicAlgebra.differentiable_at_extend F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (siegelChartOpen g : Set (ExtendedSymmetricIndex g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (siegelChartOpen g).isOpen.mem_nhds y.2
  refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ F (F := holomorphicAlgebra.extend2 F)
    (fun z => (holomorphicAlgebra.extend_apply2 F z).symm) x ?_
  rw [holomorphicAlgebra.directional_derivation_apply2]
  have hValEq14 : fderiv ℂ (holomorphicAlgebra.extend2 F) y.1 v =
      (reducedChartScale κ t)⁻¹ * fderiv ℂ (holomorphicAlgebra.extend2 F) y.1 (Pi.single t 1) := by
    rw [hvDef, map_smul, smul_eq_mul]
  rw [← hValEq14]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [hLineEq u, extend_scale_of_homogeneous hF κ hu]

private theorem jacobian_det_scale_of_homogeneous {F : ExtendedSymmetricIndex g → SiegelChartAlgebra g} {d : ExtendedSymmetricIndex g → ℕ}
    (h : ∀ s, isHomogeneousInScale (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : siegelChartOpen g)
    (hxy : ∀ o, x.1 o = reducedChartScale κ o * y.1 o) :
    (holomorphicAlgebra.jacobianDet6 F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (holomorphicAlgebra.jacobianDet6 F).1 y := by
  have hValEq14 : ∀ z : siegelChartOpen g, (holomorphicAlgebra.jacobianDet6 F).1 z =
      (Matrix.of fun s t => (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (holomorphicAlgebra.value2 z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (reducedChartScale κ t)⁻¹ *
        (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, partial_deriv_scale_of_homogeneous (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (reducedChartScale κ t)⁻¹)
    (Matrix.of fun s t => (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [hValEq14, hValEq14, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [reducedChartScale]
  ring

theorem normalized_jacobian_homogeneous {F : ExtendedSymmetricIndex g → SiegelChartAlgebra g} {d : ExtendedSymmetricIndex g → ℕ}
    (h : ∀ s, isHomogeneousInScale (d s) (F s)) : isHomogeneousInScale (∑ s, d s + 2 * g + 2) (normalizedJacobian F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (SymmetricIndex g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : siegelChartOpen g, symmetricMatrixOfCoordinates y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (SymmetricIndex g))⁻¹ * (holomorphicAlgebra.jacobianDet6 F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  have hEvalEq : ∀ G : SiegelChartAlgebra g, G.1 x = holomorphicAlgebra.value2 x G := fun _ => rfl
  have hκ : holomorphicAlgebra.value2 x (scaleCoordinate2 g) = x.1 none := rfl
  rw [hEvalEq, normalizedJacobian, map_smul, map_mul, map_pow, hκ, ← hEvalEq, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : siegelChartOpen g, symmetricMatrixOfCoordinates y.1 = symmetricMatrixOfCoordinates x.1 ∧ y.1 none = 1 := exists_siegelChart_point hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [jacobian_det_scale_of_homogeneous h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, reducedChartScale]
  | some p =>
    have := congrFun (symmetricMatrixOfCoords_injective hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem homogeneous_terms_zero_of_sum_zero {D : ℕ} {G : ℕ → SiegelChartAlgebra g} (h : ∀ d, isHomogeneousInScale d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (symmetricMatrixOfCoordinates x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, hzEq⟩ := exists_siegelChart_point hx κ
    have hCongr := congrArg (fun F : SiegelChartAlgebra g => holomorphicAlgebra.value2 z F) hs
    simp only [map_sum, map_zero] at hCongr
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← hCongr]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, hzEq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end ArithmeticCore.AbelianHeights2

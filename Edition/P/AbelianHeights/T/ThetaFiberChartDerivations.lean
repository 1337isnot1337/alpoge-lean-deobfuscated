/- Reading edition
Builds derivations on the theta fiber fraction field compatible with chart coordinate
derivatives, and uses a Cramer-type determinant contraction to produce a derivation
mapping theta ratios into the chart algebra.
-/

module
public import P.AbelianHeights.T.ThetaDerivationsAndGradientSpans
public import P.Arithmetic.C.CofactorDerivationsAndChartJacobians

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]

def logDerivFiberTheta (a₀ : ThetaCharacteristic g M) (j : Fin g) : ThetaFiberFractionField g :=
  fiberFieldDerivation j (fiberTheta M a₀) / fiberTheta M a₀

def chartDerivation (a₀ : ThetaCharacteristic g M) (t : ExtendedSymmetricIndex g) : Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g) :=
  t.elim (baseFieldDerivation none) fun p => baseFieldDerivation (some p) - twoPiIInFiber g •
    (logDerivFiberTheta a₀ p.1.1 • fiberFieldDerivation p.1.2 + logDerivFiberTheta a₀ p.1.2 • fiberFieldDerivation p.1.1)

theorem chartDerivation_baseToFiber (a₀ : ThetaCharacteristic g M) (t : ExtendedSymmetricIndex g) (F : SiegelChartAlgebra g) :
    chartDerivation a₀ t (baseToFiberField g F) =
      baseToFiberField g (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) F) := by
  cases t with
  | none => exact base_deriv_base_to_fiber none F
  | some p =>
    simp only [chartDerivation, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      fiber_deriv_base_to_fiber_eq_zero, smul_zero, add_zero, sub_zero, base_deriv_base_to_fiber]

private theorem derivation_div2 (D : Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g)) (u : ThetaFiberFractionField g)
    {w : ThetaFiberFractionField g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, sq_mul_deriv_div D u hw]

theorem chartDerivation_thetaRatio (a₀ a : ThetaCharacteristic g M) (t : ExtendedSymmetricIndex g) :
    chartDerivation a₀ t (fiberTheta M a / fiberTheta M a₀) =
      ((fiberThetaDerivative 0 M a₀ ^ 2)⁻¹ • ((baseScaleInFiber g)⁻¹ • fiberThetaPairVector M a a₀) -
        (fiberThetaDerivative 0 M a / fiberThetaDerivative 0 M a₀ / fiberThetaDerivative 0 M a₀ ^ 2) •
          ((baseScaleInFiber g)⁻¹ • fiberThetaPairVector M a₀ a₀)) t := by
  have hw := fiber_theta_derivative_zero_ne_zero a₀
  have hκ := base_scale_in_fiber_ne_zero (g := g)
  simp only [fiber_theta_eq_derivative_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [chartDerivation, fiberThetaPairVector, Option.elim_none]
    rw [derivation_div2 _ _ hw, base_scale_deriv_fiber_theta_eq_zero, base_scale_deriv_fiber_theta_eq_zero]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : ThetaCharacteristic g M), fiberFieldDerivation j (fiberThetaDerivative 0 M e) = fiberThetaDerivative {j} M e :=
      fun j e => fiber_deriv_fiber_theta_derivative j 0 e
    have h2 : ∀ e : ThetaCharacteristic g M, baseFieldDerivation (some p) (fiberThetaDerivative 0 M e) =
        twoPiIInFiber g * fiberThetaDerivative {p.1.1, p.1.2} M e := fun e => base_period_deriv_fiber_theta p 0 e
    simp only [chartDerivation, fiberThetaPairVector, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, logDerivFiberTheta, fiber_theta_eq_derivative_zero]
    rw [derivation_div2 _ _ hw, derivation_div2 _ _ hw, derivation_div2 _ _ hw, h1, h1, h1, h1, h2, h2, fiberThetaSecondDifference,
      fiberThetaSecondDifference]
    field_simp
    ring

def normalizedOddPowerImage (g : ℕ) : ThetaFiberFractionField g :=
  baseToFiberField g (((2 * Real.pi * I) ^ Fintype.card (SymmetricIndex g))⁻¹ • scaleCoordinate2 g ^ (2 * g + 3))

def reducedChartFrameMatrix (f : Frame g M) : Matrix (ExtendedSymmetricIndex g) (ExtendedSymmetricIndex g) (ThetaFiberFractionField g) :=
  Matrix.of fun s t => thetaConstantGradient M (f s) t

def cramerContraction (f : Frame g M) (i : ExtendedSymmetricIndex g) (v : ExtendedSymmetricIndex g → ThetaFiberFractionField g) : ThetaFiberFractionField g :=
  ∑ t, normalizedOddPowerImage g * ((reducedChartFrameMatrix f).updateRow i (Pi.single t 1)).det * v t

theorem cramerContraction_eq_det (f : Frame g M) (i : ExtendedSymmetricIndex g) (v : ExtendedSymmetricIndex g → ThetaFiberFractionField g) :
    cramerContraction f i v = normalizedOddPowerImage g * ((reducedChartFrameMatrix f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : ExtendedSymmetricIndex g → ThetaFiberFractionField g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    cramerContraction, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem cramerContraction_add (f : Frame g M) (i : ExtendedSymmetricIndex g) (v w : ExtendedSymmetricIndex g → ThetaFiberFractionField g) :
    cramerContraction f i (v + w) = cramerContraction f i v + cramerContraction f i w := by
  simp only [cramerContraction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cramerContraction_sub (f : Frame g M) (i : ExtendedSymmetricIndex g) (v w : ExtendedSymmetricIndex g → ThetaFiberFractionField g) :
    cramerContraction f i (v - w) = cramerContraction f i v - cramerContraction f i w := by
  simp only [cramerContraction, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cramerContraction_smul (f : Frame g M) (i : ExtendedSymmetricIndex g) (u : ThetaFiberFractionField g) (v : ExtendedSymmetricIndex g → ThetaFiberFractionField g) :
    cramerContraction f i (u • v) = u * cramerContraction f i v := by
  simp only [cramerContraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem cramerContraction_derivatives (f : Frame g M) (i : ExtendedSymmetricIndex g) (F : SiegelChartAlgebra g) :
    cramerContraction f i (fun t => baseToFiberField g (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) F)) =
      baseToFiberField g (normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : ExtendedSymmetricIndex g => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1)
      (Function.update (fun s => thetaGenerator M (f s)) i F s)) =
      (Matrix.of fun s t : ExtendedSymmetricIndex g => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M (f s))).updateRow
        i fun t => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [cramerContraction_eq_det, normalizedJacobian, holomorphicAlgebra.jacobianDet6, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem cramerContraction_gradient (f : Frame g M) (i : ExtendedSymmetricIndex g) (e : ThetaCharacteristic g M) :
    cramerContraction f i (thetaConstantGradient M e) = baseToFiberField g (frameJacobianForm M (Function.update f i e)) := by
  have h : Function.update (fun s => thetaGenerator M (f s)) i (thetaGenerator M e) =
      fun s => thetaGenerator M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [frameJacobianForm, ← h, ← cramerContraction_derivatives]
  rfl

theorem cramerContraction_mem_chart (hW : ∀ f : Frame g M, baseToFiberField g (frameJacobianForm M f) ∈
      (algebraMap B (ThetaFiberFractionField g)).range) (f : Frame g M) (i : ExtendedSymmetricIndex g) {a₀ : ThetaCharacteristic g M}
    {v : ExtendedSymmetricIndex g → ThetaFiberFractionField g} (hWitness : v ∈ thetaGradientSpan M B) :
    cramerContraction f i v ∈ chart2 B (fiberTheta M) a₀ := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [cramerContraction_gradient, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [cramerContraction]
  | add x y _ _ hx hy =>
    rw [cramerContraction_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (ThetaFiberFractionField g) b x, cramerContraction_smul]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem cramerContraction_smul_mem_chart (hW : ∀ f : Frame g M, baseToFiberField g (frameJacobianForm M f) ∈
      (algebraMap B (ThetaFiberFractionField g)).range) (f : Frame g M) (i : ExtendedSymmetricIndex g) {a₀ : ThetaCharacteristic g M}
    {u : ThetaFiberFractionField g} (hu : ∀ a b, u * fiberThetaDerivative 0 M a * fiberThetaDerivative 0 M b ∈ chart2 B (fiberTheta M) a₀)
    {v : ExtendedSymmetricIndex g → ThetaFiberFractionField g} (hWitness : v ∈ fiberProductGradientSpan M B) :
    cramerContraction f i (u • v) ∈ chart2 B (fiberTheta M) a₀ := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, cramerContraction_smul, ← mul_assoc]
    exact mul_mem (hu a b) (cramerContraction_mem_chart hW f i hw)
  | zero =>
    simp [cramerContraction]
  | add x y _ _ hx hy =>
    rw [smul_add, cramerContraction_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (ThetaFiberFractionField g) b, cramerContraction_smul]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem ThetaCoefficientRingData.exists_derivation_chart_integral {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : ThetaCoefficientRingData g M c B)
    (hW : ∀ f : Frame g M, baseToFiberField g (frameJacobianForm M f) ∈ (algebraMap B (ThetaFiberFractionField g)).range)
    (f : Frame g M) (i : ExtendedSymmetricIndex g) (a₀ : ThetaCharacteristic g M) :
    ∃ E : Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g),
      (∀ F : SiegelChartAlgebra g, E (baseToFiberField g F) =
        baseToFiberField g (normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i F))) ∧
      ∀ a, E (fiberTheta M a / fiberTheta M a₀) ∈ chart2 B (fiberTheta M) a₀ := by
  let E : Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g) :=
    ∑ t, (normalizedOddPowerImage g * ((reducedChartFrameMatrix f).updateRow i (Pi.single t 1)).det) • chartDerivation a₀ t
  have hE : ∀ x, E x = cramerContraction f i fun t => chartDerivation a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← cramerContraction_derivatives]
    simp only [chartDerivation_baseToFiber]
  · have hw := fiber_theta_derivative_zero_ne_zero a₀
    have hmem : ∀ r, fiberThetaDerivative 0 M r / fiberThetaDerivative 0 M a₀ ∈ chart2 B (fiberTheta M) a₀ :=
      fun r => coord_div_coord_mem_chart (fiberTheta M) r a₀
    rw [hE]
    simp only [chartDerivation_thetaRatio]
    rw [show (fun t => ((fiberThetaDerivative 0 M a₀ ^ 2)⁻¹ • ((baseScaleInFiber g)⁻¹ • fiberThetaPairVector M a a₀) -
        (fiberThetaDerivative 0 M a / fiberThetaDerivative 0 M a₀ / fiberThetaDerivative 0 M a₀ ^ 2) •
          ((baseScaleInFiber g)⁻¹ • fiberThetaPairVector M a₀ a₀)) t) = _ from rfl, cramerContraction_sub]
    refine sub_mem (cramerContraction_smul_mem_chart hW f i (fun r q => ?_) (T.inv_scaled_fiber_pair_mem_prod_span hM h2 a a₀))
      (cramerContraction_smul_mem_chart hW f i (fun r q => ?_) (T.inv_scaled_fiber_pair_mem_prod_span hM h2 a₀ a₀))
    · rw [show (fiberThetaDerivative 0 M a₀ ^ 2)⁻¹ * fiberThetaDerivative 0 M r * fiberThetaDerivative 0 M q =
          fiberThetaDerivative 0 M r / fiberThetaDerivative 0 M a₀ * (fiberThetaDerivative 0 M q / fiberThetaDerivative 0 M a₀) by
        field_simp]
      exact mul_mem (hmem r) (hmem q)
    · rw [show fiberThetaDerivative 0 M a / fiberThetaDerivative 0 M a₀ / fiberThetaDerivative 0 M a₀ ^ 2 * fiberThetaDerivative 0 M r *
          fiberThetaDerivative 0 M q = fiberThetaDerivative 0 M a / fiberThetaDerivative 0 M a₀ *
            (fiberThetaDerivative 0 M r / fiberThetaDerivative 0 M a₀) * (fiberThetaDerivative 0 M q / fiberThetaDerivative 0 M a₀) by
        field_simp]
      exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

end ArithmeticCore.AbelianHeights2

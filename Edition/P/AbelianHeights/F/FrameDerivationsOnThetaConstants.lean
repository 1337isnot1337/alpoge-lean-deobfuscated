/- Reading edition
Defines frame derivations via Cramer-type determinants, computes them on theta constants
and frame products, relates them to a border matrix bilinear form, and shows how they
change with the base characteristic.
-/

module
public import P.AbelianHeights.T.ThetaFiberChartDerivations
public import P.AbelianHeights.S.SmoothChartsOfThetaCoordinateRings

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFrameLift

open ArithmeticCore.AbelianHeights2 ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence Matrix Complex

variable {g M : ℕ}

def scaledCofactor2 (f : Frame g M) (i t : ExtendedSymmetricIndex g) : ThetaFiberFractionField g :=
  normalizedOddPowerImage g * ((reducedChartFrameMatrix f).updateRow i (Pi.single t 1)).det

def frameDerivation2 (f : Frame g M) (i : ExtendedSymmetricIndex g) (a₀ : ThetaCharacteristic g M) :
    Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g) :=
  ∑ t, scaledCofactor2 f i t • chartDerivation a₀ t

theorem frameCombination_eq_sum (f : Frame g M) (i : ExtendedSymmetricIndex g) (v : ExtendedSymmetricIndex g → ThetaFiberFractionField g) :
    cramerContraction f i v = ∑ t, scaledCofactor2 f i t * v t := rfl

theorem frameDerivation_apply2 (f : Frame g M) (i : ExtendedSymmetricIndex g) (a₀ : ThetaCharacteristic g M) (x : ThetaFiberFractionField g) :
    frameDerivation2 f i a₀ x = cramerContraction f i fun t => chartDerivation a₀ t x := by
  rw [show frameDerivation2 f i a₀ x = Derivation.coeFnAddMonoidHom (frameDerivation2 f i a₀) x from rfl, frameDerivation2, map_sum,
    Finset.sum_apply]
  rfl

theorem frameDerivation_thetaProduct (f : Frame g M) (i : ExtendedSymmetricIndex g) (a₀ : ThetaCharacteristic g M) (F : SiegelChartAlgebra g) :
    frameDerivation2 f i a₀ (baseToFiberField g F) =
      baseToFiberField g (normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i F)) := by
  rw [frameDerivation_apply2, ← cramerContraction_derivatives]
  simp only [chartDerivation_baseToFiber]

theorem frameDerivation_thetaConstant (f : Frame g M) (i : ExtendedSymmetricIndex g) (a₀ e : ThetaCharacteristic g M) :
    frameDerivation2 f i a₀ (baseToFiberField g (thetaGenerator M e)) = cramerContraction f i (thetaConstantGradient M e) := by
  rw [frameDerivation_apply2]
  simp only [chartDerivation_baseToFiber]
  rfl

theorem frameDerivation_frame_eq_ite (f : Frame g M) (i j : ExtendedSymmetricIndex g) (a₀ : ThetaCharacteristic g M) :
    frameDerivation2 f i a₀ (baseToFiberField g (thetaGenerator M (f j))) =
      if i = j then baseToFiberField g (frameJacobianForm M f) else 0 := by
  rw [frameDerivation_thetaProduct]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self]
    rfl
  · rw [frameDet_repeated_eq_zero f hij, map_zero]

theorem frameDerivation_ratio_mem_chart {c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : ThetaCoefficientRingData g M c B)
    (hW : ∀ f : Frame g M, baseToFiberField g (frameJacobianForm M f) ∈ (algebraMap B (ThetaFiberFractionField g)).range)
    (f : Frame g M) (i : ExtendedSymmetricIndex g) (a₀ a : ThetaCharacteristic g M) :
    frameDerivation2 f i a₀ (fiberTheta M a / fiberTheta M a₀) ∈ chart2 B (fiberTheta M) a₀ := by
  have hw := fiber_theta_derivative_zero_ne_zero a₀
  have hmem : ∀ r, fiberThetaDerivative 0 M r / fiberThetaDerivative 0 M a₀ ∈ chart2 B (fiberTheta M) a₀ :=
    fun r => coord_div_coord_mem_chart (fiberTheta M) r a₀
  rw [frameDerivation_apply2]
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

theorem frameCombination_mem_range {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (hW : ∀ f : Frame g M, baseToFiberField g (frameJacobianForm M f) ∈ (algebraMap B (ThetaFiberFractionField g)).range)
    (f : Frame g M) (i : ExtendedSymmetricIndex g) {v : ExtendedSymmetricIndex g → ThetaFiberFractionField g} (hWitness : v ∈ thetaGradientSpan M B) :
    cramerContraction f i v ∈ (algebraMap B (ThetaFiberFractionField g)).range := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    rw [cramerContraction_gradient]
    exact hW _
  | zero =>
    simp [cramerContraction]
  | add x y _ _ hx hy =>
    rw [cramerContraction_add]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (ThetaFiberFractionField g) b x, cramerContraction_smul]
    exact mul_mem ⟨b, rfl⟩ hx

def symmetricCofactorMatrix (f : Frame g M) (i : ExtendedSymmetricIndex g) : Matrix (Fin g) (Fin g) (ThetaFiberFractionField g) :=
  Matrix.of fun j l => twoPiIInFiber g * ∑ p : SymmetricIndex g, scaledCofactor2 f i (some p) *
    ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0))

private theorem sum_transposed_indicator_mul {X : Fin g → Fin g → ThetaFiberFractionField g} (a b : Fin g) :
    ∑ j, ∑ l, (if a = l ∧ b = j then (1 : ThetaFiberFractionField g) else 0) * X j l = X b a := by
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, eq_comm]

theorem sum_borderMatrix_mul (f : Frame g M) (i : ExtendedSymmetricIndex g) (X : Fin g → Fin g → ThetaFiberFractionField g) :
    ∑ j, ∑ l, symmetricCofactorMatrix f i j l * X j l =
      twoPiIInFiber g * ∑ p : SymmetricIndex g, scaledCofactor2 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
  have h : ∀ j l, symmetricCofactorMatrix f i j l * X j l = twoPiIInFiber g * ∑ p : SymmetricIndex g, scaledCofactor2 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) := by
    intro j l
    simp only [symmetricCofactorMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ p : SymmetricIndex g, ∑ j, ∑ l, scaledCofactor2 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) =
        scaledCofactor2 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_transposed_indicator_mul, sum_transposed_indicator_mul]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun p _ => key p]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem dotProduct_borderMatrix_mulVec (f : Frame g M) (i : ExtendedSymmetricIndex g) (u w : Fin g → ThetaFiberFractionField g) :
    u ⬝ᵥ symmetricCofactorMatrix f i *ᵥ w =
      twoPiIInFiber g * ∑ p : SymmetricIndex g, scaledCofactor2 f i (some p) * (u p.1.2 * w p.1.1 + u p.1.1 * w p.1.2) := by
  rw [← sum_borderMatrix_mul f i (fun j l => u j * w l)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem gradientCoord_eq_mul (e : ThetaCharacteristic g M) (j : Fin g) :
    scaledThetaGradientEntry M e j = baseScaleInFiber g * baseThetaDerivative {j} M e :=
  map_mul _ _ _

theorem gradient_borderMatrix_pairing (f : Frame g M) (i : ExtendedSymmetricIndex g) (e e' : ThetaCharacteristic g M) :
    scaledThetaGradientEntry M e ⬝ᵥ symmetricCofactorMatrix f i *ᵥ scaledThetaGradientEntry M e' =
      cramerContraction f i (baseScaleInFiber g • baseThetaGradientPairVector M e e') := by
  rw [dotProduct_borderMatrix_mulVec, frameCombination_eq_sum, Fintype.sum_option, Finset.mul_sum]
  simp only [Pi.smul_apply, baseThetaGradientPairVector, Option.elim_none, Option.elim_some, smul_zero, mul_zero, zero_add,
    smul_eq_mul, gradientCoord_eq_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem derivation_div2 (D : Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g)) (u : ThetaFiberFractionField g)
    {w : ThetaFiberFractionField g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, sq_mul_deriv_div D u hw]

theorem log_deriv_theta_ratio (c c₀ : ThetaCharacteristic g M) (l : Fin g) :
    fiberFieldDerivation l (fiberTheta M c / fiberTheta M c₀) /
        (fiberTheta M c / fiberTheta M c₀) =
      logDerivFiberTheta c l - logDerivFiberTheta c₀ l := by
  have h1 := fiber_theta_ne_zero M c
  have h2 := fiber_theta_ne_zero M c₀
  rw [derivation_div2 _ _ h2, logDerivFiberTheta, logDerivFiberTheta]
  field_simp

theorem frameDerivation_change_base (f : Frame g M) (i : ExtendedSymmetricIndex g) (c c₀ : ThetaCharacteristic g M) (z : ThetaFiberFractionField g) :
    frameDerivation2 f i c z = frameDerivation2 f i c₀ z - ∑ j, ∑ l, symmetricCofactorMatrix f i j l *
      (fiberFieldDerivation l (fiberTheta M c / fiberTheta M c₀) /
        (fiberTheta M c / fiberTheta M c₀) * fiberFieldDerivation j z) := by
  rw [sum_borderMatrix_mul, frameDerivation_apply2, frameDerivation_apply2, frameCombination_eq_sum, frameCombination_eq_sum,
    Fintype.sum_option, Fintype.sum_option]
  simp only [chartDerivation, Option.elim_none, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, log_deriv_theta_ratio]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFrameLift

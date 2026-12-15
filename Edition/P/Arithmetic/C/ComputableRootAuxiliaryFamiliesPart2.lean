/- Reading edition
Combines explicit elimination certificates and auxiliary existence results with
computability of both parameter bounds, including the specialization to three roots.
-/

import P.Arithmetic.A.AuxiliaryFamilyFromMatrixCertificatesPart2
import P.Arithmetic.M.MovingCoordinatesAsMatrixActionPart3
import P.Arithmetic.M.MovingDerivativeParameterExponentPart3
import P.Arithmetic.W.WittIndexWeightConversionPart3
import P.Arithmetic.R.RootConstraintsFromMatrixAuxiliariesPart3
import P.Arithmetic.D.DerivativeStabilityOfRootConstraintsPart3
import P.Arithmetic.E.ExactWeightRootConstraintExtractionPart3
import P.Arithmetic.B.BoundedRootPolynomialFromStabilityPart2
import P.Arithmetic.A.AuxiliaryParameterPowerInequalitiesPart3
import P.Arithmetic.P.PrimitiveRecursiveAuxiliaryBoundsPart2
import P.Arithmetic.U.UniformPowerFourMassEstimatePart2
import P.Arithmetic.W.WittMatrixAuxiliarySpecializationPart2
import P.Elimination.W.WittGridEliminationAndCertificatesPart2

namespace ArithmeticCore.Gadget.LocalCertificateExistence

theorem bounded_certificate_of_large_weight (m N : ℕ) (hN : 2 * m + 3 ≤ N) : BoundedDerivativeIdealCertificate m N ((N + 1) ^ (4 * m + 2)) := by
  have le : PolynomialElimination.certificateDegreeBound 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := PolynomialElimination.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem auxiliary_polynomial_family_exists (q : ℕ) : auxiliaryPolynomialFamilyExists q (rootAuxiliaryOffset q) (certificateDepth q) (certificateSizeBound q) :=
  auxiliary_family_exists_of_components (matrix_to_root_auxiliary_existence (exponent_bound_of_action_formula moving_coordinates_action_formula) index_weight_eq_slot_weight_div) (auxiliaryToBoundedConclusion_holds root_constraint_derivative_stability exists_exact_weight_root_component)
    (fun q l => ArithmeticCore.E.LocalCertificateExistence.Induction2.matrix_auxiliary_of_mass_gap 2 q _ _ l
      (ArithmeticCore.E.LocalCertificateExistence.Induction2.uniform_power_four_mass_gap 2 (q + 1) (firstPowerExponent q) (secondPowerExponent q) (auxiliary_power_bounds2 q).1 (auxiliary_power_bounds2 q).2 l))
    bounded_certificate_of_large_weight q

theorem computable_certificate_depth (q : ℕ) : Computable (certificateDepth q) := (computable_auxiliary_bounds q).1

theorem computable_parameter_elimination_bound (q : ℕ) : Computable (certificateSizeBound q) := (computable_auxiliary_bounds q).2

theorem computable_root_auxiliary_family_three :
    Computable (certificateDepth 3) ∧ Computable (certificateSizeBound 3) ∧ auxiliaryPolynomialFamilyExists 3 (rootAuxiliaryOffset 3) (certificateDepth 3) (certificateSizeBound 3) :=
  ⟨computable_certificate_depth 3, computable_parameter_elimination_bound 3, auxiliary_polynomial_family_exists 3⟩

end ArithmeticCore.Gadget.LocalCertificateExistence

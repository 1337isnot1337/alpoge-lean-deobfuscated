/- Reading edition
Uses a diagonal equalizer construction to obtain a number field model with the prescribed
period matrix and a map compatible with the given homomorphism.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.AdditionalResults.A.AbelianModelPeriodPresentation
set_option autoImplicit false

theorem CanonicalHeights2.P.exists_model_with_given_periods : CanonicalHeights2.ArithmeticPeriodModelExists := by
  intro K _ A e ε g Ω j hε t
  obtain ⟨M, i, X, π, h1, h2, h3⟩ := diagonalEqualizer.stepFiber.exists_ab_presentation_eq_period t hε
  exact ⟨M, i, X, π, h2, h1, h3⟩

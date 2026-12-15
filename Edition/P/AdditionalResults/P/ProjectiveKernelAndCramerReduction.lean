/- Reading edition
Combines a kernel annihilation result with Cramer’s rule and other components of the
supplied hypotheses to derive the projective variety conclusion.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.D.DerivationDeterminantChartBounds
import P.Varieties.D.DerivationJacobianDensityBounds

set_option autoImplicit false

theorem ProjectiveVarieties2.B.SolutionBounds.is_mollifier : ProjectiveVarieties2.B.SolutionBounds.ChartVanishingTransfer := by
  intro k L A _ _ _ _ _ _ σ P β j z φ w h1 h2 z0 baseIndicator h Q hQSpec
  obtain ⟨s, f, f1, f2⟩ := ProjectiveVarieties2.JacobianDensityBounds.exists_homogeneous_clearing h1 h2 Q
  exact (mul_eq_zero.1 ((f2 ℂ _ w baseIndicator).trans (h f _ f1 ((f2 L _ z z0).symm.trans (mul_eq_zero_of_left hQSpec _))))).resolve_right (pow_ne_zero _ baseIndicator)

theorem ProjectiveVarieties2.B.projective_result_of_kernel_and_cramer : ProjectiveVarieties2.B.ImportedFoundations → ProjectiveVarieties2.B.ArchimedeanBoundFromValuations → ProjectiveVarieties2.B.reembeddingSphereBound := fun o => ProjectiveVarieties2.B.SolutionBounds.jacobian_density_bound o.hLocalModel o.latticeInput o.eq_zero_of_bounded_coefficients o.patchData o.cramer ProjectiveVarieties2.B.SolutionBounds.is_mollifier

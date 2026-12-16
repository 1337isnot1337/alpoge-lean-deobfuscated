/- Reading edition
Studies coordinate charts of an abelian variety, showing differential spans lie in support
sets, rational coordinates exist and are unique up to scaling, and normalized heights
equal log height over degree.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.AdditionalResults.A.AbelianEnumerationCorollaryTransfer
import P.Periods.R.RationalTorsionReductionToThetaSystems
import P.Periods.A.ArithmeticThetaUniformization
import P.Periods.G.GenusOneThetaModelsFromDenseOrbits

namespace PeriodLatticeRealization.ConcreteEstimates.CanonicalHeightExists

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module CategoryTheory AlgebraicGeometry ArithmeticThetaSystem Filter MonObj
open NumberFieldHeights4 (Ground2 AbelianVariety2)
open NumberFieldHeights4.AbelianVariety2

variable {K : Ground2} {A : AbelianVariety2 K} {m : ℕ}

theorem exists_finite_affine_chart_cover [NumberField K] (A : AbelianVariety2 K) : ∃ m, Nonempty (A.importedCharts m) := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, h⟩ := theta_uniformization_exists.2 K A.toEnumerationVariety.toAbelianVarietyData ε
  obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
  exact ⟨m, ⟨⟨X.toChartAtlas.1, X.toChartAtlas.2, X.toChartAtlas.3, X.toChartAtlas.4, X.toChartAtlas.5, X.toChartAtlas.6, X.toChartAtlas.7, X.toChartAtlas.8⟩⟩⟩

theorem differential_span_subset (P : A.rationalPoints2) : zpowRange P ⊆ maps2 P := by
  rintro _ ⟨j, rfl⟩
  have := A.proper
  have := A.integral
  have : IsCommMonObj A.toGrp.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  refine ⟨(𝟙 A.toGrp) ^ j, ?_⟩
  show P ≫ ((𝟙 A.toGrp) ^ j).hom.hom = P ^ j
  rw [Grp.Hom.hom_hom_zpow, GrpObj.comp_zpow]
  rfl

def toProjectiveCoordCover5 (X : A.importedCharts m) : ProjectiveCoordCover A.X (Fin m) := ⟨X.1, X.2, X.3, X.4, X.5, X.6, X.7, X.8⟩

theorem rational_coords_proportional {X : A.importedCharts m} {P : A.rationalPoints2} {y y' : Fin m → K}
    (hy : X.RationalCoordinates P y) (hy' : X.RationalCoordinates P y') : ∃ c : K, c ≠ 0 ∧ y = c • y' := by
  obtain ⟨j, h₁, h₂, h₃⟩ := hy'
  obtain ⟨i, g₁, g₂, g₃⟩ := hy
  have hRel : (toProjectiveCoordCover5 X).FieldInequalityAt P.left y := ⟨i, g₁, g₂.isUnit, g₃⟩
  obtain ⟨u, e⟩ := ProjectiveCoordCover.FieldInequalityAt.chart2 (toProjectiveCoordCover5 X) hRel j
  have unit := u.1 h₁
  refine ⟨y j / y' j, div_ne_zero unit.ne_zero h₂, funext fun l => ?_⟩
  rw [e unit l, Pi.smul_apply, smul_eq_mul, h₃ l, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ h₂]
  rfl

theorem exists_rational_coords (X : A.importedCharts m) (P : A.rationalPoints2) : ∃ y, X.RationalCoordinates P y := by
  obtain ⟨y, j, h₁, h₂, h₃⟩ := (toProjectiveCoordCover5 X).exists_coords_of_local_ring P.left
  exact ⟨y, j, h₁, h₂.ne_zero, h₃⟩

theorem normalizedHeight_eq_logHeight_div [NumberField K] (X : A.importedCharts m) {P : A.rationalPoints2} {y : Fin m → K}
    (hy : X.RationalCoordinates P y) : X.heightBound16 P = logHeight y / finrank ℚ K := by
  have : {t | ∃ y', X.RationalCoordinates P y' ∧ t = logHeight y' / finrank ℚ K} = {logHeight y / finrank ℚ K} := by
    ext t
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨c, c₀, rfl⟩ := rational_coords_proportional hy' hy
      rw [Set.mem_singleton_iff, logHeight_smul_eq_logHeight _ c₀]
    · rintro rfl
      exact ⟨y, hy, rfl⟩
  rw [importedCharts.heightBound16, this, csInf_singleton]

theorem exists_dense_point : NumberFieldHeights4.ExistsAbelianVarietyOfDim 1 fun A => ∃ P : A.rationalPoints2, IsDense (zpowRange P) := by
  obtain ⟨K, _, A, σ, m, X, P, hP⟩ := exists_genus_one_theta_model 16 (by decide) dvd_rfl
  refine ⟨K, ‹_›, ⟨Grp.mk A.X, A.proper, A.integral⟩, X.dim_eq, P.hom, fun O hO => ?_⟩
  obtain ⟨j, hj⟩ := hP O hO
  refine ⟨_, ⟨(j : ℤ), rfl⟩, ?_⟩
  show ⊤ ≤ (P.hom ^ (j : ℤ)).left ⁻¹ᵁ O
  rw [zpow_natCast]
  exact hj

end PeriodLatticeRealization.ConcreteEstimates.CanonicalHeightExists

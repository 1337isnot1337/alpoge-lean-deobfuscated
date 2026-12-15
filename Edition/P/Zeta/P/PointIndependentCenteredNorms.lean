/- Reading edition
Shows admissible coprime points are nonzero in ℚ², and that the norm of the centered
generic fiber of the support filtration does not depend on which admissible point is used.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.S.SaturatedFiltrationLocalPairing
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.PointIndependentNorms

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem admissible_point_cast_ne_zero {k : ℕ} {ν : Fin k → ℤ} {q : ℤ × ℤ} (hq : admissiblePoint ν q) :
    (((q.1 : ℚ), (q.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
  intro h
  have h1 : (q.1 : ℚ) = 0 := congrArg Prod.fst h
  have h2 : (q.2 : ℚ) = 0 := congrArg Prod.snd h
  have e1 : q.1 = 0 := by exact_mod_cast h1
  have e2 : q.2 = 0 := by exact_mod_cast h2
  have := hq.1
  rw [e1, e2] at this
  simp at this

theorem centered_fiber_norm_indep_point {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt otherPt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) (hOtherPt : admissiblePoint ν otherPt)
    (t : ℝ≥0) (R : ℕ) (z : Fin k → StructuralData w Γ) (X : SampleDomain → Γ) :
    norm2 ((truncatedChartData hν t R z X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2 =
      norm2 ((truncatedChartData hν t R z X).supportFiltration.eval2 ((otherPt.1 : ℚ), (otherPt.2 : ℚ))).center2 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  set D := truncatedChartData hν t R z X
  have s1 := Filtration2.normOf_truncation_sq hm (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have s2 := Filtration2.normOf_truncation_sq hm (D.supportFiltration.eval2 ((otherPt.1 : ℚ), (otherPt.2 : ℚ)))
  rw [← LocalModels.SaturatedFiltration.generic_self_eq_fiber_norm_sq _ (admissible_point_cast_ne_zero hCoeffBound15), LocalModels.Data2.supportFiltration_degree_eq_sum D (admissible_point_cast_ne_zero hCoeffBound15)] at s1
  rw [← LocalModels.SaturatedFiltration.generic_self_eq_fiber_norm_sq _ (admissible_point_cast_ne_zero hOtherPt), LocalModels.Data2.supportFiltration_degree_eq_sum D (admissible_point_cast_ne_zero hOtherPt)] at s2
  have hsq : norm2 (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2 ^ 2 =
      norm2 (D.supportFiltration.eval2 ((otherPt.1 : ℚ), (otherPt.2 : ℚ))).center2 ^ 2 := by rw [s1, s2]
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 hsq

end ZetaTheory.WeightedStepFiberCompatibility.PointIndependentNorms

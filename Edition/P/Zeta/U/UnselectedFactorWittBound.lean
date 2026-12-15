/- Reading edition
Shows that when a graded family satisfies the Witt-type input bounds with radius R and
offset o, its unselected factor norm is at most R + o.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.R.RationalPointNormRadius

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.UnselectedFactorBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ]

theorem unselectedFactor_le_of_wittInputs {y : StructuralData w Γ} {R D o : ℝ} (hR : 0 ≤ R) (ho : 0 ≤ o) (h : HasUniformPathApproximation y R D o) :
    familyNorm y ≤ R + o := by
  classical
  by_cases hX : ∃ X : SampleDomain → Γ, Uniform2 X
  · obtain ⟨X, hXSpec⟩ := hX
    obtain ⟨y', hy', hd⟩ := h X hXSpec
    have hn : norm2 y' ≤ R := norm_from_zero_le_of_is_rat w hR hy'
    have ht : norm2 (y.Y X) ≤ dist (y.Y X) y' + norm2 y' := dist_triangle _ _ _
    rw [unselectedFactor_eq_normFromZero y X hXSpec]
    rw [dist_comm] at hd
    linarith
  · have h0 : familyNorm y = 0 := by
      unfold familyNorm
      exact dite_eq_right_iff.mpr fun h' => absurd h' hX
    rw [h0]
    linarith

end ZetaTheory.DefectVanishesOn.UnselectedFactorBounds

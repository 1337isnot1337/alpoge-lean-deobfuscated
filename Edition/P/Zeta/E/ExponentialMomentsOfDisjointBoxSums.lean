/- Reading edition
Factors the exponential moment of a finite box sum into component moments for bounded
finite basic filtrations generated on pairwise disjoint supports.
-/

module

public import P.Zeta.P.PathApproximationStability
import P.Zeta.G.GeneratedStepsAndMomentFactorization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.RationalReplication.DisjointSupport2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem exp_moment_box_sum_eq_prod {N : ℕ} {J : Fin N → Finset CoordSlot} (hIndexJ : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} {R : ℝ} (hu : ∀ i, w.A.isFiniteBasic (u i)) (hR : ∀ i, IsBoundedBy (u i) R)
    (hw : ∀ i a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(coneSum Finset.univ u).extendedGroupLaw = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).extendedGroupLaw := by
  have h := (GeneratedStepProducts.foldr_box_generated_finite_exp_moment hIndexJ hu hw s Finset.univ.toList (Finset.nodup_toList _)).2.2
  rw [Finset.prod_map_toList] at h
  exact h

end ZetaTheory.RationalReplication.DisjointSupport2

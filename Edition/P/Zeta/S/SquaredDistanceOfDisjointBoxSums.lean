/- Reading edition
Proves that squared distance between box sums of centered filtrations on pairwise disjoint
supports equals the sum of the component squared distances.
-/

module

public import P.Zeta.P.PathApproximationStability
public import P.ZeroEstimates.D.DisjointSupportBoxSumApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.RationalReplication.DisjointSupport2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem dist_sq_box_sum_eq_sum_dist_sq {σ : Type} [Fintype σ] {J : σ → Finset CoordSlot}
    (hIndexJ : Pairwise fun i j => Disjoint (J i) (J j)) {x x' : σ → w.A.M.F}
    (hx : ∀ i, SupportedOn (J i) (x i) ∧ (x i).mean2 = 0) (hx' : ∀ i, SupportedOn (J i) (x' i) ∧ (x' i).mean2 = 0) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  classical
  have h := ZeroEstimates.dist_sq_foldr_disjoint_blocks J x x' (fun i => (hx i).1) (fun i => (hx' i).1) (fun i => (hx i).2)
    (fun i => (hx' i).2) Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => hIndexJ hac)
  rw [← Finset.sum_map_toList]
  exact h

end ZetaTheory.RationalReplication.DisjointSupport2

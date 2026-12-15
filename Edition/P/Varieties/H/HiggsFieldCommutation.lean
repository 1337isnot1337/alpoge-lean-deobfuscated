/- Reading edition
Combines holomorphic smoothness, spectral projector facts, filtration projector
derivatives and projector frames to prove that the Higgs field components along a family
commute.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.O.OrthogonalProjectionSums
set_option autoImplicit false
namespace ProjectiveVarieties2.OperatorModel
open Filter Topology
theorem derived_of_frame_laws : HolomorphicContDiff → SpectralProjectorFacts → FiltrationProjectorDeriv → ProjectorHolomorphicFrame → HiggsFieldCommute := by
  intro analyticSums combinedVecInl fd normalizedCubic B _ _ _ A _ _ _ n O N θ θ' m s hs v w
  have L := fun t (ht : t ∈ O) => (combinedVecInl A n (N t)).2.2.1 (m.hasSl2Weights_sumNumberOp t ht)
  have W := fun t (ht : t ∈ O) u => (L t ht).2.2.2.2.2.2.1 _ (m.wt t ht u).1
  choose G _ g1 g2 using fun k => normalizedCubic B A O (fun t => partialProjectorSum n k (N t)) θ θ' m.isOpen (fun t ht => JacobianTransfer.sum_range_mul_sum_range_of_le (L t ht).1 le_rfl) (fd B A n O N θ θ' m k) s hs
  have d : ∀ k u, fderiv ℂ (G (k + 1)) s u = θ s u * prob n k (N s) := fun k u => (g1 (k + 1) u).trans (JacobianTransfer.one_sub_sum_mul_mul_sum (L s hs).1 (W s hs u).1 (W s hs u).2.1 k)
  have c : ∀ k, ContDiffAt ℂ 2 (G k) s := fun k => by
    obtain ⟨U, h, o, b⟩ := eventually_nhds_iff.1 (g2 k)
    exact ((analyticSums B A (G k) U o fun t ht => (h t ht).1.differentiableWithinAt).contDiffAt (o.mem_nhds b)).of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have q : ∀ k u u', θ s u * prob n (k + 1) (N s) * (θ s u' * prob n k (N s)) = θ s u * θ s u' * prob n k (N s) := fun k u u' => by
    rw [mul_assoc, ← mul_assoc (prob n (k + 1) (N s)), (W s hs u').2.1 k, mul_assoc, (L s hs).1, if_pos rfl, mul_assoc]
  have e : ∀ k, θ s v * θ s w * prob n k (N s) = θ s w * θ s v * prob n k (N s) := fun k => by
    rw [← q, ← q, ← d, ← d, ← d, ← d]
    refine JacobianTransfer.sym (c _) (g2 _).self_of_nhds.1 ?_ v w
    filter_upwards [m.isOpen.mem_nhds hs, g2 (k + 1), g2 (k + 1 + 1)] with t ht a b u
    have x : partialProjectorSum n (k + 1 + 1) (N t) * fderiv ℂ (G (k + 1)) t u = fderiv ℂ (G (k + 1)) t u :=
      JacobianTransfer.sum_range_succ_mul_eq_self (L t ht).1 (W t ht u).1 (W t ht u).2.1 (k + 1) a.2.2.1 (a.2.2.2.2.2 u)
    exact (congrArg (G (k + 1 + 1) t * ·) x).symm.trans (((mul_assoc _ _ _).symm.trans (congrArg (· * _) b.2.1)).trans x)
  have o : ∑ j ∈ Finset.range (n + 1), prob n j (N s) = 1 := (L s hs).2.2.1
  show θ s v * θ s w = θ s w * θ s v
  rw [← mul_one (θ s v * θ s w), ← mul_one (θ s w * θ s v), ← o, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => e k
end ProjectiveVarieties2.OperatorModel

/- Reading edition
Shows that controlled approximation with a cancelling comparison family bounds interpolant
norms and transfers to interpolation under norm equality and suitable point conditions.
-/

module

public import P.PrimeCoordinates.A.AsymptoticTransferOfFibreInterpolation

public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine

import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone

variable {p : ℕ} [Fact p.Prime]

theorem fibre_interp_norm_le_and_control {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Ξ targetElement : M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, Filtration2.CancelsOnSteps Ξ targetElement (y v)) (h : ∀ v ∈ C, ControlledApprox Ξ (x v) (y v)) (s) :
    norm2 (fibreInterp p C x s) ≤ norm2 (fibreInterp p C y s) ∧
      (norm2 (fibreInterp p C y s) ≤ norm2 (fibreInterp p C x s) → 3 ≤ C.card → s ∉ C →
        ControlledApprox Ξ (fibreInterp p C x s) (fibreInterp p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := exists_asymptotic_fibre_transfer Ξ
  have hgx : fibreInterp p C (fun v => d.toFiltration3 (x v)) s = fibreInterp p C (fun v => d.toFiltration3 (y v)) s :=
    projective_op_congr (fun v hVMem => dist_eq_zero.mp ((asymptotic_dist_eq_map_dist hd _ _).symm.trans (h v hVMem))) s
  have hfy := hcomm C y s (gram_fibre_interp_eq_sum hOpposite6 hy s).le
  have hny : norm2 (fibreInterp p C (fun v => d.toFiltration3 (x v)) s) = norm2 (fibreInterp p C y s) := by
    rw [hgx, ← hfy, FiniteRankModel.DimensionPreservingMap.normOf_transfer]
  refine ⟨(norm_support_fiber_le_of_map p _ _ _ d _).trans hny.le, fun heq h3 hs => ?_⟩
  have hfx : d.toFiltration3 (fibreInterp p C x s) = fibreInterp p C (fun v => d.toFiltration3 (x v)) s :=
    map_fiber_eq_of_norm_le p _ _ d (by rwa [Finset.card_map]) (by simpa using hs) (hny.le.trans heq)
  unfold ControlledApprox
  rw [asymptotic_dist_eq_map_dist hd, hfx, hgx, ← hfy, dist_self]

end AuxiliaryTheory.PrimeCoordinates

/- Reading edition
Constructs dimension-preserving maps with asymptotically compatible filtrations that
commute with fibre interpolation under a Gram inequality, including an equivariant version
for invariant filtrations.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

import P.PrimeCoordinates.F.FibreInterpolationPushforward

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

theorem exists_equivariant_fibre_transfer (a : GroupAction2 Γ M) (V : M.F) (h : ∀ g, a.toFiltration3 g V = V) :
    ∃ (N : FiniteRankModel.{0} (PrimeFieldClosure p)) (d : FiniteRankModel.DimensionPreservingMap M N) (V' : N.F) (b : GroupAction2 Γ N), FiniteRankModel.AsymptoticCompatibility d V V' ∧
      (∀ g, b.toFiltration3 g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
        (b.hom g).app ι (d.inducedMap ι S) = d.inducedMap ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        pairing2 V (fibreInterp p C z s) ≤ ∑ v ∈ C, pairing2 V (z v) →
          d.toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => d.toFiltration3 (z v)) s :=
  let ⟨D, _, N, U, V', b, hD, H⟩ := FiniteRankModel.exists_equivariant_flag_ultralimit M V (LimitRepresentation.toF a) h
  ⟨N, _, V', LimitRepresentation.ofF b, H.2.1, H.2.2.2.1, fun g ι _ S => (H.2.2.1 g ι S).symm,
    fun C z s hs =>
    flag_pushforward_support_fiber_limit p _ _ _ D U hD (LimitRepresentation.sum_projective_image C z (pairing2 V) ▸ hs)⟩

theorem exists_asymptotic_fibre_transfer (V : M.F) :
    ∃ (N : FiniteRankModel.{0} (PrimeFieldClosure p)) (d : FiniteRankModel.DimensionPreservingMap M N) (V' : N.F), FiniteRankModel.AsymptoticCompatibility d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        pairing2 V (fibreInterp p C z s) ≤ ∑ v ∈ C, pairing2 V (z v) →
          d.toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => d.toFiltration3 (z v)) s :=
  let ⟨N, d, V', _, h⟩ :=
    exists_equivariant_fibre_transfer (LimitRepresentation.ofF (FiniteRankModel.GroupAction2.triv Unit _)) V fun _ => rfl
  ⟨N, d, V', h.1, h.2.2.2⟩

end AuxiliaryTheory.PrimeCoordinates

/- Reading edition
Derives a coordinate decomposition of the star operation from compatible sum certificates
and strengthens scaled order bounds between compatible extremal filtration pairs under
saturation assumptions.
-/

module

public import P.PrimeCoordinates.C.CrossPairingOfEquivariantFiltrationPairs
import P.PrimeCoordinates.S.ScaledPairingBoundSaturation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace EquivariantFiltrationPair
variable [IsAlgClosed K] (hM : M.mass2 = 1) {X G L P R T T' W : EquivariantFiltrationPair a}
include hM
theorem star_eq_add_of_orthogonal_certificates (hL : L.IsExtremal) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0}
    (hT : Le T (C • L)) (hT' : Le T' (C • L)) (hc : Compatible3 T T') (h0 : pairing4 T T' = 0)
    (hW : IsCompatibleSum (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : IsCompatibleSum ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (embed2 p s) = T.coordinateSetoid s ⊞₂ T'.coordinateSetoid s :=
  AbcCriteria.star_eq_add_of_orthogonal_certificates hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem le_of_smul_le_of_saturated_extremals (hR : R.IsExtremal) (hP : P.IsExtremal) (h : Compatible3 P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : EquivariantFiltrationPair a, IsCompatibleSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ IsExtremalWitness Y Q ∧
      Compatible3 P Q ∧ Compatible3 R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  AbcCriteria.le_of_smul_le_of_saturated_extremals hM hR hP h sat hθ hle
end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates

/- Reading edition
Defines incident lines through a vector of the coordinate space and interpolation of
projective-point families into Frobenius projective filtrations over the prime field. Also
builds a graded jet construction for equivariant filtration pairs.
-/

module

public import P.PrimeCoordinates.S.StepFiberDefectData
public import P.PrimeCoordinates.P.PrimePowerCellsAndJetAveraging

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
open EquivariantFiltrationPair
def incidentLine (v : CoordSpace p) : OnePoint (ZMod p) → CoordSpace p
  | OnePoint.infty => embedVector succEmbedding v
  | (s : ZMod p) => e p 0 + s • embedVector succEmbedding v
open Classical in
def primeFieldInterp (z : OnePoint (ZMod p) → M.F) : FrobeniusProjectiveFiltration p M :=
  projectiveLimit p (Finset.univ.map (embed2 p)) fun v => z (Function.invFun (embed2 p) v)
def EquivariantFiltrationPair.gradedPencilPoint (X : EquivariantFiltrationPair a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : CoordSpace p) : M.F :=
  (primeFieldInterp fun s => X.F (incidentLine v s)).gradedJetSpace j (0 : K) (primePowerCell p X.of_equiv2 j θ ϱ)

end AuxiliaryTheory.PrimeCoordinates

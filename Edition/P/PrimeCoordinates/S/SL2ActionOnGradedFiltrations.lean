/- Reading edition
Extends an integer grading with shift and unipotent operators and an SL₂(K) representation
matching them, then defines filtrations moved by Weyl or unipotent elements and a binomial
coefficient sequence in K.
-/

module

public import P.PrimeCoordinates.I.IntegerGradingsAndOppositeFiltrations
public import P.PrimeCoordinates.S.SpecialLinearTwoGeneratorsAndRelations
public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure GradedSL2Data (M : FiniteRankModel.{0} K) extends IntegerGrading M where
  U : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  V : ℕ → M.toSubmoduleModel.endomorphismAlgebra
  u : K → M.toSubmoduleModel.endomorphismAlgebra
  v : K → M.toSubmoduleModel.endomorphismAlgebra
  U_zero : U 0 = 1
  map_zero6 : V 0 = 1
  pi_mul_U : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  commute2 : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  uBlock : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  upper_triangular : ∀ α i j, j < i → π i * u α * π j = 0
  vBlock : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  vUpperZero : ∀ β i j, i < j → π i * v β * π j = 0
  uAdd : ∀ α β, u (α + β) = u α * u β
  vAdd : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toIntegerGrading.upperTail i).mapEnd (u 1) = (toIntegerGrading.lowerTail (-i)).mapEnd (v 1)
def GradedSL2Data.BoundedTensorSublattice (S : GradedSL2Data M) (T : M.Sub Unit) : Prop := (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T
structure SL2GradedModel (M : FiniteRankModel.{0} K) extends GradedSL2Data M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleModel.endomorphismAlgebraˣ
  rhoUpper : ∀ α, (ρ (lowerUnipotent α)).1 = u α
  rhoLower : ∀ β, (ρ (upperUnipotent β)).1 = v β
  rhoDiag : ∀ t : Kˣ, (ρ (diagonalTorus t)).1 = toIntegerGrading.subst_computed_inputs fun i => (t : K) ^ (-2 * i - 1)
def weylOrUnipotent (s : OnePoint K) : SpecialLinearGroup (Fin 2) K := s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ lowerUnipotent
def SL2GradedModel.pointFiltration (S : SL2GradedModel M) (s : OnePoint K) : M.F := unitAction (S.ρ (weylOrUnipotent s)) S.toIntegerGrading.filtration
def binomialSequence (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K := fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end AuxiliaryTheory.PrimeCoordinates

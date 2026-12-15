/- Reading edition
Defines the shifted jet subspace in q coordinates. It is the image of a 2R-coordinate
subspace under multiplication by Xᵏ, joined with the zero filtration step at k + 2R.
-/

module
public import P.Zeta.B.BlockFloorReparametrization

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison.Preliminaries

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def shiftedJetSpace (q radius8 k : ℕ) (A : M.Sub (Fin (2 * radius8))) : M.Sub (Fin q) :=
  A.map (multMatrix ((X : K[X]) ^ k) (2 * radius8) q) ⊔ (shiftedJetFiltration (0 : M.F) q).step ((k + 2 * radius8 : ℕ) : ℝ)

end ZetaTheory.Probabilistic.JetComparison.Preliminaries

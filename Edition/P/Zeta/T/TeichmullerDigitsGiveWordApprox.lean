/- Reading edition
Defines the implication that Teichmüller expansions modulo prime powers yield
approximation of Witt coordinate vectors by Teichmüller word sums, packaged as a single
proposition for later assembly.
-/

module

public import P.Zeta.T.TeichmullerExpansionStatement
public import P.Zeta.O.OrbitLineLemmaStatements

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex

def WordApproximationOfTeichmullerDigits : Prop := teichmullerExpansionModPow → WordApproximationAwayFromOrigin

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex

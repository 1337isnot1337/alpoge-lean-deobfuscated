/- Reading edition
Defines the set of three weight levels in the projective line over ZMod p attached to
auxiliary nodes, and an index map sending a point to its matching node label.
-/

module
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import P.Zeta.B.BinomialShellPointDefinitions

@[expose] public section

noncomputable section

namespace ZetaTheory.Filter

open ZetaTheory.ProjectiveLineShells

open Classical in
def nodeLevels (p : ℕ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)

open Classical in
def nodeIndex (p : ℕ) (x : OnePoint (ZMod p)) : Fin 3 :=
  if x = IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 0) then 0 else if x = IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 1) then 1 else 2

end ZetaTheory.Filter

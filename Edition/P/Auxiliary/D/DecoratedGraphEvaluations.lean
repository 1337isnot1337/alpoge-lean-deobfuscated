/- Reading edition
Defines Decoration (finite nonempty label types, maps, and rational weights) over
PlanarGrowthData, auxFibers, and weightedLabelSum contracting GradedTensor over
consistent labelings. Also defines nodeEntropy, componentEntropy, and extendedPositions.
-/

module

public import P.Auxiliary.F.FinitePlanarGrowthConfigurations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure Decoration (D : PlanarGrowthData B) (Z W : Type) : Type 1 where
  ExtendedLabel : Type
  Db : Type
  Dc : D.J → Type
  [fintypeExtendedLabel : Fintype ExtendedLabel]
  [decidableEqExtendedLabel : DecidableEq ExtendedLabel]
  [nonemptyExtendedLabel : Nonempty ExtendedLabel]
  [fintypeDb : Fintype Db]
  [decidableEqDb : DecidableEq Db]
  [nonemptyDb : Nonempty Db]
  [fintypeDc : ∀ j, Fintype (Dc j)]
  [nonemptyDc : ∀ j, Nonempty (Dc j)]
  u : B → ExtendedLabel → Z → W
  θ : B → ExtendedLabel → Z → ℚ
  η : ∀ j, ExtendedLabel → Dc j → Db → ℚ

attribute [instance] Decoration.fintypeExtendedLabel Decoration.decidableEqExtendedLabel Decoration.nonemptyExtendedLabel Decoration.fintypeDb
    Decoration.decidableEqDb Decoration.nonemptyDb Decoration.fintypeDc
  Decoration.nonemptyDc

namespace Decoration
variable {D : PlanarGrowthData B} (t : Decoration D Z W)

def nodeEntropy (b : B) : ℝ := Real.log (Fintype.card t.ExtendedLabel) * halfSupportIntegral2 (D.nodePoints b) +
  Real.log (Fintype.card t.Db) * ∑ j with D.segmentNode j = b, D.segmentLength j

@[reducible] def auxFibers : D.A ⊕ D.J ⊕ D.J → Type := sumFamily (fun _ => t.ExtendedLabel) (sumFamily t.Dc fun _ => t.Db)

def weightedLabelSum (T : GradedTensor B Z W V X) (x : ∀ p, sumFamily X t.auxFibers p) : ℚ :=
  ∑ l : B → t.ExtendedLabel, if ∀ a, D.indexOf a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.segmentNode j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.weightedContraction (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def componentEntropy (i : D.C) : ℝ := Real.log (Fintype.card t.ExtendedLabel) * D.clusterWeight i +
  ∑ j with D.component3 j = i, D.segmentLength j * (Real.log (Fintype.card t.Db) - Real.log (Fintype.card (t.Dc j)))

end Decoration

def PlanarGrowthData.extendedPositions (D : PlanarGrowthData B) (y : V → EuclideanPlane) : V ⊕ D.A ⊕ D.J ⊕ D.J → EuclideanPlane :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.selectedPoint j)) D.position2))

end AuxiliaryTheory.PlanarValuation

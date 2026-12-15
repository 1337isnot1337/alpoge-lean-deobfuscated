/- Reading edition
Defines a curve existence condition for sufficiently large finite sets, a level bound
after transforming the first block, and an assembly condition for the secondary branch.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum
variable (F : ℕ → ℕ) (S : Scheme2)
def SmallPointCounting : Prop := On2 S 6 fun _ M a _ R => ∀ (l : a.B.L a.r) V (T : Finset (a.B.P a.r)),
  GrowthBounds.IsCutOutByHomogeneousEquations (a.B.X a.r) (stateAt (MixedShimura2.co M) ((S.C a.B.D).θ M)) Set.univ R V →
  (∀ p ∈ T, ZilberPink3.JordanSl2Decomposition p.1 ∧ PureShimuraBounds2.LevelFunction a.B.D R p.2 ∧ IsAdmissibleExtension l p ∧ p ∈ V) → F R < T.card →
    ∃ x : ℂ → a.B.P a.r, LocalModelGrowth x ∧ x 0 ∈ T ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ V ∧ IsAdmissibleExtension l (x t)
def firstBlockLevelBound : Prop := ∀ g r (B : MixedDatum g) R, g ≤ R → IsBoundedContext B R → ∀ x : B.P r, ZilberPink3.JordanSl2Decomposition x.1 → PureShimuraBounds2.LevelFunction B.D R x.2 → PureShimuraBounds2.LevelFunction B.E (GrowthBounds.E 9 R) (B.flipFirstBlock x)
def secondaryBranchAssembly : Prop := ZilberPinkAssembly SmallPointCounting LiftedRelationBounds
end ShimuraComponentBounds

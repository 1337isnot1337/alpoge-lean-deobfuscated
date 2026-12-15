/- Reading edition
States that suitable congruence levels admit separating automorphic coordinate vectors of
controlled growth whose ratios at special points are algebraic, and records the hypotheses
implying this.
-/

import P.PureShimura.Z.ZilberPinkReductionStatements
import P.PureShimura.A.AtypicalSetsAndArithmeticStructure
import P.PureShimura.F.FiniteSiegelCellCover

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open PureShimura2.EntrywiseAnalyticAt (Control)

def RationalImageAndCanonicalHeightBound : Prop := ∀ (D : Datum2) Γ (M : ℕ), 0 < M → D.level2 M ≤ Γ → Γ ≤ D.level2 1 → ∃ (r k : ℕ) (u : Vec2 D.n ℝ → Fin r → ℂ),
  SeparatingFamily D Γ k u ∧ (∀ i, Control D k fun y => u y i) ∧ ∀ y, D.IsSpecialPoint y → ∀ i j, IsAlgebraic ℚ (u y i / u y j)
def UniformizationReduction : Prop := Environment → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → H.ThetaRatioExponentialBounds → F.InertiaFiniteness → Nonempty Scheme2 → RationalImageAndCanonicalHeightBound

end PureShimura2.FiniteCoords

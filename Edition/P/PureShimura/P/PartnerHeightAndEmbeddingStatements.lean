/- Reading edition
States a polynomial bound on partner subspace heights in terms of generating heights, and
the existence of separating automorphic coordinate embeddings, together with their
reductions from auxiliary inputs.
-/

import P.PureShimura.Z.ZilberPinkReductionStatements
import P.PureShimura.A.AtypicalSetsAndArithmeticStructure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open PureShimura2.HasLocalProductExpansion
open PureShimura2.EntrywiseAnalyticAt (Control)

def PartnerRowSpanBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ U y X, D.IsAdmissibleExtension U y → D.hFinMod U y ≤ D.sd y → LinearGroup.SpannedByBounded U X → LinearGroup.SpannedByBounded (D.partner y) ((X + 2) ^ c)
def PartnerHeightReduction : Prop := F.SpecialLieStructure → F.SubvarietyBasicProperties → F.MinimalLieDomainProperties → F.BlockLieProducts → LinearGroup.BoundedSymplecticDiagonalization → LinearGroup.BlockStatementFamily → PartnerRowSpanBound
def ExistsSeparatingModularForms : Prop := ∀ (D : Datum2) Γ, IsArithmeticSubgroup D.L D.y₀ Γ →
  ∃ (r k : ℕ) (u : Vec2 D.n ℝ → Fin r → ℂ), SeparatingFamily D Γ k u ∧ ∀ i, Control D k fun y => u y i
def EmbeddingCoordinatesReduction : Prop := Environment → PoincareSeriesConvergence → ExistsSeparatingModularForms

end PureShimura2.FiniteCoords

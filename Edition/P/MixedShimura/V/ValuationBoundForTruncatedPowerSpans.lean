/- Reading edition
States that one exponent e bounds the valuation of truncated power-span values by
B^(e(n²+1)) under integrality, nonvanishing and coefficient-size hypotheses.
-/

import P.MixedShimura.T.ThetaGaloisLevelStructureStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2)

def TruncatedSpanValuationBound : Prop := ∃ e : ℕ, ∀ g r M (c₀ : LayeredIndex g M), 64 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r, ∀ (O : ValuationSubring ℂ)
  (B : O.ValueGroup), MixedShimura2.co M T (none, c₀) ≠ 0 → O.valuation 2 = 1 → 1 ≤ B → (∀ c, F.embed2 (MixedShimura2.co M) (none, c₀) T c ∈ O) →
  (∃ U, isCoveringSet U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.embed2 (MixedShimura2.co M) (none, c₀) T c)) → ∀ (L n : ℕ) (a : AuxVar2 (g + r)), 0 < L →
  ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n → O.valuation (hom_isSaturated_mono L c₀ T a) ≤ B ^ (e * (n ^ 2 + 1))
end MixedShimura2.Special2

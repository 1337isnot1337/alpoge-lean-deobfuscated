/- Reading edition
Derives the level bound statement for the iterated growth function from a uniform height
bound, assuming explicit scheme hypotheses and the general level bound statement.
-/

import P.SpecialSubvarieties.R.RowScheduleBoundStatements
import P.SpecialSubvarieties.Z.ZilberPinkReductionStatements
import P.Shimura.C.CountingPlacesReductions

set_option autoImplicit false
namespace ShimuraComponentBounds.R
open PureShimura2 PureShimuraBounds2 PureShimuraBounds2.Setup6
theorem level_bound_of_inputs (isActiveSlot : ∀ (S : Scheme2) D, H.PowerValuesCommuteWithCells (S.C D)) (exists_bounded_level_three_parameter : PureShimuraBounds2.H.ExistsAlgebraicThetaGenerator) (radius2 : SpecialRowScheduleBound) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {S : Scheme2}
    (h : ∀ D R, isBoundedDatum D R → PureShimuraBounds2.H.Support2 S D (F R)) : HeightGapAlternative (hxPolar F) S := fun D R s a a2 y y' k _ ξ p q => by
  have i := h D R s
  have hLowerBound := i.hDist7.hundred_le_lam
  have u : F R ≤ A 20 (F R) := standardProductBasis le_rfl
  obtain ⟨ζ, al, z, e, m, b, scaleChain⟩ := exists_bounded_level_three_parameter D _ _ hLowerBound i.r i.cl i.scaleChain
  obtain ⟨c, l, w⟩ := flipFirstBlock (i := 380) (radius2 S D ζ _ m ⟨i.hDist7.up u, z, ⟨hundred_le_lam hLowerBound, i.r.trans u, al, PureShimuraBounds2.H.boundedThetaChartEquations_mono i.cl u⟩, relativeMass i.zero_add_shift_eq_mixed_add_zero, relativeMass i.exists_scheme_bound_of_orthogonality, e⟩
    (isActiveSlot S D) (b.trans u) (relativeMass scaleChain))
  have := pow_le_pow_right₀ (one_le_two.trans a2) (l.trans (nat_le_iterate_of_bound g (by decide)))
  exact (w a a2 y y' k ξ p q).imp (H.U.small_mono31 · this) (MixedShimura3.R.C.mono_of_imp_of_le · (fun _ => id) (add_le_add le_rfl this))
end ShimuraComponentBounds.R

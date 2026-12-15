/- Reading edition
Bounds entries of adjoint matrices for bounded data and shows a product of two data
bounded by R is bounded by twice R.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.DomainPointBounds
open Matrix PureShimura2 PureShimura2.L PureShimura2.LinearGroup PureShimuraBounds2 PureShimuraBounds2.K
open PureShimuraBounds2.ValuationMatrixBounds (bounded_datum_mono2 bounded_coords_mono2)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : Datum2}
theorem ad_single2 (k) : ad D.L ℤ (Pi.single k 1) = D.L.c k := by
  simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
theorem abs_ad_single_le {κ : Type} [DecidableEq κ] (s : isBoundedDatum D R) {f : Fin D.n → κ} (i : f.Injective) (k p q) :
    |ad D.L ℤ ((Pi.single k 1 : κ → ℤ) ∘ f) p q| ≤ R := by
  obtain ⟨l, rfl⟩ | n := em (∃ l, f l = k)
  · rw [show (Pi.single (f l) 1 : κ → ℤ) ∘ f = Pi.single l 1 from funext fun j => by simp [Pi.single_apply, i.eq_iff], ad_single2]
    exact s.2.1.2 l p q
  · rw [show (Pi.single k 1 : κ → ℤ) ∘ f = 0 from funext fun j => by simp [not_exists.1 n j], ad_zero]
    exact Int.natCast_nonneg R
theorem bounded_product_datum3 {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : IsProductDatum e) (a : isBoundedDatum D R) (b : isBoundedDatum D' R) : isBoundedDatum E (R + R) := by
  have l := Nat.le_add_right R R
  refine ⟨a.1.trans l, ⟨le_trans (by simpa using (Fintype.card_congr e).ge) (add_le_add a.2.1.1 b.2.1.1), fun k p q => ?_⟩, fun y => ?_⟩
  · have := h.1 ℤ ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inl) ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inr)
    rw [show prob e _ _ = (Pi.single k 1 : _ → ℤ) from funext (e.surjective.forall.2 (by rintro (i | i) <;> simp [prob]))] at this
    rw [← ad_single2, this]
    have u := abs_ad_single_le (bounded_datum_mono2 a l) (e.injective.comp Sum.inl_injective) k
    have v := abs_ad_single_le (bounded_datum_mono2 b l) (e.injective.comp Sum.inr_injective) k
    obtain ⟨p | p, rfl⟩ := e.surjective p <;> obtain ⟨q | q, rfl⟩ := e.surjective q <;>
      simp only [LinearGroup.shiftedVertexProduct, reindex_apply, submatrix_apply, e.symm_apply_apply]
    exacts [u p q, Int.natCast_nonneg _, Int.natCast_nonneg _, v p q]
  · change flagWeightsSatisfy _ (E.y₀ y.1)
    rw [h.2.2, prob, Function.comp_apply]
    obtain i | i := e.symm y.1
    exacts [bounded_coords_mono2 a.2.2 l (i, ()), bounded_coords_mono2 b.2.2 l (i, ())]
end ShimuraComponentBounds.DomainPointBounds

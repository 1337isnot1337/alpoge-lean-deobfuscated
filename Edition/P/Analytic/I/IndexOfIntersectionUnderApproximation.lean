/- Reading edition
Shows that when every family of elements can be simultaneously approximated modulo the
subgroups, the index of their intersection in a commutative group equals the product of
the individual indices.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem index_iInf_eq_prod {G ι : Type*} [CommGroup G] (s : Finset ι) (H : ι → Subgroup G)
    (hsurj : ∀ g : ι → G, ∃ x : G, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i) :
    (⨅ i ∈ s, H i).index = ∏ i ∈ s, (H i).index := by
  classical
  let φ : G →* ((i : s) → G ⧸ H i) := MonoidHom.pi (fun i => QuotientGroup.mk' (H i))
  have hKerEqInf : φ.ker = ⨅ i ∈ s, H i := by
    ext x
    simp only [MonoidHom.mem_ker, φ, funext_iff, MonoidHom.pi_apply, Pi.one_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_iInf, Subtype.forall]
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (fun i => if h : i ∈ s then (y ⟨i, h⟩).out else 1)
    refine ⟨x, funext fun i => ?_⟩
    have h1 := hx i.1 i.2
    rw [dite_cond_eq_true (eq_true i.2)] at h1
    have e : (QuotientGroup.mk x : G ⧸ H i) =
        QuotientGroup.mk (x * ((y ⟨i.1, i.2⟩).out)⁻¹) * QuotientGroup.mk ((y ⟨i.1, i.2⟩).out) := by
      rw [← QuotientGroup.mk_mul, inv_mul_cancel_right]
    show (QuotientGroup.mk x : G ⧸ H i) = y i
    rw [e, (QuotientGroup.eq_one_iff _).2 h1, one_mul]
    exact Quotient.out_eq _
  rw [← hKerEqInf, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hs).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort s (fun i => Nat.card (G ⧸ H i))

end NormIndex

end RayNormReciprocity

end Deduction2

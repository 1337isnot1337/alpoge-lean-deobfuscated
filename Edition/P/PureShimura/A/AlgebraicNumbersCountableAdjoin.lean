/- Reading edition
Shows the algebraic numbers are countable and that algebraicity over an adjoined rational
algebra transfers to any subfield containing the adjoined set.
-/

import P.PureShimura.T.ThetaHeightBoundStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Z.SizeAtMost2
open Matrix MvPolynomial Filter Topology PureShimura2.H
open Siegel2.F (AlgNumbers embed2)
open MixedShimura2 (IsAlgebraicUltralimit)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
theorem countable_algebraicNumbers : Countable AlgNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
theorem isAlgebraic_of_adjoin_subset {s : Set ℂ} {F : Subfield ℂ} (hs : s ⊆ F) {t : ℂ} (h : IsAlgebraic (Algebra.adjoin ℚ s) t) : IsAlgebraic F t := by
  have q : ∀ q : ℚ, algebraMap ℚ ℂ q ∈ F := fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem F q
  have le : Algebra.adjoin ℚ s ≤ (F.toIntermediateField q).toSubalgebra := Algebra.adjoin_le hs
  exact h.ringHom_of_comp_eq ((algebraMap (Algebra.adjoin ℚ s) ℂ).codRestrict F fun a => le a.2) (RingHom.id ℂ)
    (fun a b e => Subtype.ext (congrArg (fun x : F => (x : ℂ)) e)) (RingHom.ext fun _ => rfl)

end PureShimura2.Z.SizeAtMost2

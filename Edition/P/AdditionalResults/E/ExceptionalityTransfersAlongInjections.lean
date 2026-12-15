/- Reading edition
Shows that the exceptional property of a coordinate family transfers to a larger family
whenever the smaller family embeds injectively into it with matching values.
-/

import P.AdditionalResults.E.EffectiveAlgebraicAndHeightConditions
set_option autoImplicit false

namespace SupplementaryConsequences.B.Counting5
open MvPolynomial SupplementaryConditions ArithmeticCore.V.Vojta
open Fintype (card)

theorem reindex2 {σ τ F : Type} [CommRing F] {e : ℕ} {s : σ → F} {t : τ → F} (f : σ → τ) (i : Function.Injective f) (k : ∀ a, t (f a) = s a) :
    Exceptional2 e s → Exceptional2 e t := fun ⟨H, a, b, c⟩ =>
  ⟨rename f H, (map_ne_zero_iff _ (rename_injective f i)).2 a, (shiftedVertexProduct σ τ e e H H).2.2.2.2.2.2.2.2.2.1 b f, by
    rw [aeval_rename, show t ∘ f = s from funext k, c]⟩

end SupplementaryConsequences.B.Counting5

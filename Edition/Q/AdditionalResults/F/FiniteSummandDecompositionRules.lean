/- Reading edition
Reindexes a Fintype sum of r terms satisfying P into IsSumOf P r F in an AddCommMonoid
and combines IsSumOf P r F with IsSumOf P s G into IsSumOf P (r + s) (F + G).
-/

module
public import Q.AdditionalResults.E.EqualityTensorDistances

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma IsSumOf.of_fintype_sum {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : IsSumOf P r F :=
  ⟨fun i => t ((Fintype.equivFinOfCardEq hr).symm i), fun _ => h _, by
    rw [hF, Equiv.sum_comp]⟩
lemma IsSumOf.add {r s F G} (h : IsSumOf P r F) (h' : IsSumOf P s G) : IsSumOf P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h; obtain ⟨u, hu, rfl⟩ := h'
  exact IsSumOf.of_fintype_sum (Sum.elim t u) (by rintro (i | i); exacts [ht i, hu i]) (by simp) (by simp)
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : FiniteTensor K V → ℝ}

end TensorRestrictions

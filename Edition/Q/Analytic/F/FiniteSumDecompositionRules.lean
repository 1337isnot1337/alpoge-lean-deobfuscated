/- Reading edition
Constructs fixed-length sum decompositions from arbitrary finite index sets and combines
two decompositions by adding their lengths.
-/

module
public import Q.Analytic.T.TripleEqualityTensorDistances

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

section
variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β] {P : α → Prop} {Q : β → Prop}
lemma IsSumOf.of_dist_le2 {ι : Type} [Fintype ι] (t : ι → α) (h : ∀ i, P (t i)) {r F}
    (hr : Fintype.card ι = r) (hF : F = ∑ i, t i) : IsSumOf P r F :=
  ⟨t ∘ (Fintype.equivFinOfCardEq hr).symm, fun _ => h _,
    hF.trans (Equiv.sum_comp _ t).symm⟩
lemma IsSumOf.add {r s F G} (h : IsSumOf P r F) (h' : IsSumOf P s G) : IsSumOf P (r + s) (F + G) := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact IsSumOf.of_dist_le2 (Sum.elim t u) (Sum.rec ht hu) (by simp)
    (Fintype.sum_sum_type (Sum.elim t u)).symm
end

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : FiniteTensor K V → ℝ}

end TensorRestrictions

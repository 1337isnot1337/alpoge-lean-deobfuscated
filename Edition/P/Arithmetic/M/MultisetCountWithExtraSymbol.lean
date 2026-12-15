/- Reading edition
Counts multisets of size n on m ordinary symbols and one additional symbol using the
binomial coefficient choosing m from n + m.
-/

import P.Arithmetic.D.DependencyChainOfStatements

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

theorem multiset_card_with_extra_symbol : MonomialCountStep := by
  intro m n
  classical
  have hc : Fintype.card (Sym (Option (Fin m)) n) = (n + m).choose m := by
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
      show m + 1 + n - 1 = n + m by omega]
    exact Nat.choose_symm_add
  let e : Fin ((n + m).choose m) ≃ Sym (Option (Fin m)) n := (Fintype.equivFinOfCardEq hc).symm
  have hsum : ∀ s : Sym (Option (Fin m)) n,
      (s : Multiset (Option (Fin m))).count none + ∑ j, (s : Multiset (Option (Fin m))).count (some j) = n := by
    intro s
    have h1 := Multiset.sum_count_eq_card (s := Finset.univ) (m := (s : Multiset (Option (Fin m))))
      (fun a _ => Finset.mem_univ a)
    rw [Fintype.sum_option] at h1
    rw [h1]; exact s.2
  refine ⟨fun i => Finsupp.equivFunOnFinite.symm
    (fun j => ((e i : Sym (Option (Fin m)) n) : Multiset (Option (Fin m))).count (some j)), ?_, ?_⟩
  · intro i i' h
    have h' : ∀ j, ((e i : Sym _ n) : Multiset (Option (Fin m))).count (some j) =
        ((e i' : Sym _ n) : Multiset (Option (Fin m))).count (some j) := fun j => by
      have := DFunLike.congr_fun h j; simpa using this
    apply e.injective
    apply Sym.coe_injective
    ext a
    cases a with
    | some j => exact h' j
    | none =>
      have s1 := hsum (e i); have s2 := hsum (e i')
      have : ∑ j, ((e i : Sym _ n) : Multiset (Option (Fin m))).count (some j) =
          ∑ j, ((e i' : Sym _ n) : Multiset (Option (Fin m))).count (some j) := Finset.sum_congr rfl fun j _ => h' j
      omega
  · intro i
    have := hsum (e i)
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    omega

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

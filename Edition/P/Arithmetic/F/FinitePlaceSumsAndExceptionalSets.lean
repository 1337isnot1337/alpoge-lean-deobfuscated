/- Reading edition
Reduces restricted finitely supported sums to finite sums, proves nonnegativity of place
log norms, and enlarges proper closed sets to contain divisor supports.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.MainInequalityConsequencesReduction
open TopologicalSpace Variety2

theorem exists_finset_restricted_finsum {α : Type*} {l : α → ℝ} (hl : l.support.Finite)
    (p : α → Prop) :
    ∃ T : Finset α, (∀ w ∈ T, p w) ∧ ∑ᶠ (w : α) (_ : p w), l w = ∑ w ∈ T, l w := by
  classical
  refine ⟨hl.toFinset.filter p, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hl.toFinset.filter p)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [finsum_eq_if, (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Function.mem_support, finsum_eq_if] at hw
    split_ifs at hw with hp
    · simp [hp, hw]
    · exact absurd rfl hw

theorem logNorm_nonneg2 {F : Type} [Field F] [NumberField F] (w : IndexSet F) : 0 ≤ w.logNorm2 := by
  cases w with
  | inl v => simp [IndexSet.logNorm2]
  | inr v => exact Real.log_natCast_nonneg _

theorem exists_proper_closed_superset_support (hU : GenericProperClosedFacts) {k : Type} [Field k] {V : Variety2 k}
    (D : V.Divisor2) (Z : Closeds V.X) (hDataZ : Z ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ Z ≤ Z' ∧ D.support2 ⊆ Z' := by
  obtain ⟨-, hsupp, hunion⟩ := hU k V
  obtain ⟨Z₁, hFirst2, hs⟩ := hsupp D
  obtain ⟨Z', hZ', hle⟩ :=
    hunion Bool (fun b => if b then Z else Z₁) (by intro b; cases b <;> simpa)
  exact ⟨Z', hZ', by simpa using hle true,
    hs.trans (by simpa using SetLike.coe_subset_coe.2 (hle false))⟩

end ArithmeticCore.Complete2.MainInequalityConsequencesReduction

import Statements.SkolemPositivity

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SkolemSigns

open SkolemPositivity.Arithmetic.Roth.Subspace SkolemPositivity.Arithmetic.Roth.Positivity

/-- A Boolean is `false` exactly when it is not `true`. -/
theorem bool_false_iff (b : Bool) : b = false ↔ ¬ b = true := by
  cases b <;> simp

/-- A sequence is eventually nonnegative iff it has finitely many negative terms. -/
theorem eventually_nonneg_iff_finite (u : ℕ → ℤ) :
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) ↔ {m | u m < 0}.Finite := by
  rw [Filter.eventually_atTop]
  constructor
  · -- Each negative index lies below the threshold `N`, so inside `range N`.
    rintro ⟨N, hN⟩
    refine (Finset.range N).finite_toSet.subset ?_
    intro m hm
    have hm' : u m < 0 := hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact absurd (hN m (by omega)) (not_le.mpr hm')
  · -- A finite set of naturals has an upper bound `B`. Past `B` no term is negative.
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    refine ⟨B + 1, fun m hm => ?_⟩
    by_contra h
    have hle : m ≤ B := hB (show m ∈ {i | u i < 0} from not_le.mp h)
    omega

/-- The two supplied computable tests separate the three sign classes of
order ≤ 5 list recurrences. -/
theorem classification (sk : SkolemPositivity.Statement) :
    ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
      ∀ a init : List ℤ, IsRecList a init → a.length ≤ 5 →
        ((f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m) ∧
        ((f (a, init) = false ∧ g (a, init) = true) ↔
            ({m | listRecurrence a init m < 0}.Finite ∧ ∃ m, listRecurrence a init m < 0)) ∧
        (g (a, init) = false ↔ {m | listRecurrence a init m < 0}.Infinite)) := by
  -- The only input taken from `sk` is the order-five component.
  have h5 := sk.2.2.2.2.2.2.1
  obtain ⟨f, g, hf, hg, h⟩ := h5
  refine ⟨f, g, hf, hg, fun a init hrec hlen => ?_⟩
  obtain ⟨hfi, hgi⟩ := h a init hrec hlen
  -- `g` accepts exactly when the negative set is finite.
  have hgfin : g (a, init) = true ↔ {m | listRecurrence a init m < 0}.Finite :=
    hgi.trans (eventually_nonneg_iff_finite _)
  -- `f` rejects exactly when some term is negative.
  have hfneg : f (a, init) = false ↔ ∃ m, listRecurrence a init m < 0 := by
    simp only [bool_false_iff, hfi, not_forall, not_le]
  refine ⟨hfi, ?_, ?_⟩
  · -- Middle class: `f` rejects and `g` accepts.
    rw [hfneg, hgfin]
    exact and_comm
  · -- Last class: `g` rejects, and `Set.Infinite` is by definition `¬ Set.Finite`.
    exact (bool_false_iff _).trans (not_congr hgfin)

end SkolemSigns

end

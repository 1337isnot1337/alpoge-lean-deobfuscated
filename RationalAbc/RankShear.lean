import RationalAbc.LocalRanks

/-!
# Shearing a pair of labels

Each Witt coordinate β carries two entries. A shear adds a multiple of
the second to the first, leaving the second unchanged. Negating the
multiplier therefore supplies a preimage for every prescribed pair.
The same operation on functions is the shift used for a residue family.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary.Selection

-- Project 11 · P.M38138 · lines 23–25
def shearLabels {ι : Type} (dep : ι → ℕ) {A M : Type} [SMul A M] [Add M]
    (y : ι → A) (E : Label dep → M) : Label dep → M
  | (β, false) => E (β, false) + y (slotOf β) • E (β, true)
  | (β, true) => E (β, true)

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

-- Project 11 · P.M17587 · lines 12–22
def shearMap {A : Type} [CommRing A] (y : ι → A) : (Label dep → A) →+ (Label dep → A) where
  toFun := shearLabels dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [shearLabels]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [shearLabels, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

-- Project 11 · P.M17587 · lines 24–28
theorem shearMap_surjective {A : Type} [CommRing A] (y : ι → A) :
    Function.Surjective (shearMap (dep := dep) y) := fun v =>
  ⟨shearLabels dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [shearMap, shearLabels]⟩

end Frames

-- Project 11 · P.M17587 · line 35
-- This lets the coordinate's own level index a vector of n weights.
theorem depthOf_lt {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (hd : ∀ l, dep l ≤ n) (β : WittCoordIdx dep) : depthOf β < n :=
  lt_of_lt_of_le β.2 (hd _)

/-- Applying the shear independently at each outcome gives the residue shift. -/
theorem shearMap_apply_shift {ι Ω : Type} {dep : ι → ℕ} {N : ℕ} (y : ι → ZMod N)
    (E : Label dep → Ω → ZMod N) (ω : Ω) :
    shearMap (dep := dep) y (fun i => E i ω) = fun i => shift dep y E i ω := by
  funext ⟨β, b⟩
  cases b <;> rfl

end RationalAbcReading.Preliminary.Selection

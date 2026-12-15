/- Reading edition
Uses polynomial splitting to show that every embedding of the algebraic numbers into ℂ
contains every complex number algebraic over ℚ in its range.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace Transcendence.K

open Complex ComplexConjugate
open AbelianVarietyArithmetic
variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
namespace AlgebraicNumberEmbeddings

theorem exists_preimage_of_isAlgebraic2 (ι : AlgNumbers →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ AlgNumbers))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end AlgebraicNumberEmbeddings

open AlgebraicNumberEmbeddings
end Transcendence.K

/- Reading edition
Selects k elements from at least 4k positive natural numbers so that the fourth power of
their product does not exceed the full product.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open Finset

theorem exists_subset_prod_pow_four_le : SmallProductSubsetSelection := by
  intro s k
  induction k generalizing s with
  | zero =>
    intro _ hs
    exact ⟨∅, empty_subset _, rfl, by simpa using Finset.one_le_prod hs⟩
  | succ k ih =>
    intro hcard hs
    have hSNonempty : s.Nonempty := card_pos.1 (by omega)
    have ha : s.min' hSNonempty ∈ s := min'_mem s hSNonempty
    have hle : ∀ p ∈ s, s.min' hSNonempty ≤ p := fun p hp => min'_le s p hp
    obtain ⟨t, hTSub, htc⟩ := exists_subset_card_eq (s := s.erase (s.min' hSNonempty)) (n := 3)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨v, hvs, hvc, hvp⟩ := ih ((s.erase (s.min' hSNonempty)) \ t)
      (by rw [card_sdiff_of_subset hTSub, card_erase_of_mem ha]; omega)
      (fun p hp => hs p (mem_of_mem_erase (mem_sdiff.1 hp).1))
    have hav : s.min' hSNonempty ∉ v := fun h => by simpa using (mem_sdiff.1 (hvs h)).1
    refine ⟨insert (s.min' hSNonempty) v, insert_subset ha
      (hvs.trans (sdiff_subset.trans (erase_subset _ _))), by rw [card_insert_of_notMem hav, hvc], ?_⟩
    have h3 : s.min' hSNonempty ^ 3 ≤ ∏ p ∈ t, p := by
      calc s.min' hSNonempty ^ 3 = ∏ _p ∈ t, s.min' hSNonempty := by simp [htc]
        _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => hle p (mem_of_mem_erase (hTSub hp))
    rw [prod_insert hav, mul_pow, ← mul_prod_erase s _ ha, ← prod_sdiff hTSub]
    calc s.min' hSNonempty ^ 4 * (∏ p ∈ v, p) ^ 4
        ≤ s.min' hSNonempty * (s.min' hSNonempty ^ 3 * ∏ p ∈ (s.erase (s.min' hSNonempty)) \ t, p) := by
          rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_left _ hvp
      _ ≤ s.min' hSNonempty * ((∏ p ∈ (s.erase (s.min' hSNonempty)) \ t, p) * ∏ p ∈ t, p) := by
          rw [mul_comm (∏ p ∈ (s.erase (s.min' hSNonempty)) \ t, p)]; gcongr

end ArithmeticCore.ExplicitTowerInstances

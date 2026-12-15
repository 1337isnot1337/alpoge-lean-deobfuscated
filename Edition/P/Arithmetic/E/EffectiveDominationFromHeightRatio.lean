/- Reading edition
Derives from the positive multiple statement that whenever P − N dominates ε·H in every
pairing, some multiple of P − N minus H lies in the ordering.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem difference_dominates_of_ratio : RestrictedHomCompositionReduction := by
  intro key G _ C hCone r l X w P hP N hN H hH ε hε hs
  have co := w.toAdditiveConePair
  obtain ⟨τ, hτ, h⟩ := key r
  obtain ⟨u, hu⟩ := exists_nat_ge (2 * τ / ε)
  have hu0 : 0 < u := by exact_mod_cast (show 0 < 2 * τ / ε by positivity).trans_le hu
  rw [div_le_iff₀ hε] at hu
  obtain ⟨c, hc⟩ := w.dom H hH N hN
  obtain ⟨d, hd⟩ := w.dom H hH X w.mem
  have hSub := co.nsmul_mem_ordering (co.sub hH)
  have hl : ∀ A ∈ C, ∀ B ∈ C, ∀ b : ℕ, 0 < b → l A (b • B) = b * l A B := fun A hA B hB b hb => by
    simpa using w.hom A hA B hB 1 b one_pos hb
  have step : ∀ j : ℕ, (∃ n : ℕ, (n + 1) • (u • (P - N) + j • H - H) ∈ hCone) → ∃ n : ℕ, n • (P - N) - H ∈ hCone := by
    intro j
    induction j with
    | zero => exact fun ⟨n, hn⟩ => ⟨(n + 1) * u, by convert co.add_mem5 _ hn _ (hSub n) using 1; module⟩
    | succ j ih =>
      rintro ⟨n, hn⟩
      have m1 := co.nsmul_mem_of_pos hP hu0
      have hSmulMem := co.nsmul_mem_of_pos hH j.succ_pos
      obtain ⟨m, hm, h1⟩ := h G C hCone l X w _ (co.add_closed _ m1 _ hSmulMem) _ (co.nsmul_mem_of_pos hN hu0) _ (co.nsmul_mem_of_pos hH two_pos)
        ((n + 1) * (d + 1)) (by positivity) (by
          convert co.add_mem5 _ (co.add_mem5 _ (co.nsmul_mem_ordering hn (d + 1)) _ hd) _ (hSub (n * (d + 1) + 1)) using 1
          rw [Nat.succ_eq_add_one]; module) fun A hA => by
          rw [w.add A hA _ m1 _ hSmulMem, hl A hA P hP u hu0, hl A hA N hN u hu0, hl A hA H hH 2 two_pos]
          have := mul_le_mul_of_nonneg_left (hs A hA) u.cast_nonneg
          have := mul_le_mul_of_nonneg_right hu (w.pos A hA H hH).le
          have := w.pos A hA _ hSmulMem
          push_cast
          linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact ih ⟨m, by convert h1 using 2; rw [Nat.succ_eq_add_one]; module⟩
  exact step (u * c + 1) ⟨0, by convert co.nsmul_mem_ordering (co.add_mem5 _ hc _ (co.sub hP)) u using 1; module⟩

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

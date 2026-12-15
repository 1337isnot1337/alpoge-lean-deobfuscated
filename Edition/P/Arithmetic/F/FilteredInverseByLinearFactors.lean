/- Reading edition
Constructs a polynomial inverse modulo a product of linear factors from inverses at their
roots, bounding its filtration level by r times the combined input weights.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

theorem filtered_inverse_of_pointwise_units : polyLawsImplyFilteredInverse := by
  intro hLemma hAuxLemma k A _ _ _ F α s b ν Q r e e' hr hQ hν hAllMem6
  obtain ⟨hmono, -, hmul⟩ := hLemma k A F
  have hC := (hAuxLemma k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ polynomialLevel F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν hAllMem6
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => hAllMem6 j (Finset.mem_insert_of_mem hj))
      have hCi := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) hCi)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV hCi) hQ)
      · have hDvd : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [hAllMem6 i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul hDvd hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν hAllMem6
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference

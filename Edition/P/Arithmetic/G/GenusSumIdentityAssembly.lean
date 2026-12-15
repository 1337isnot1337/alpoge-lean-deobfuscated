/- Reading edition
Rewrites the sum of 2g minus 2 over the component function fields and combines it with
coefficient and local hypotheses to obtain a global degree inequality.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem genus_sum_identity_assembly : ShiftChainGenusStep := by
  intro hBase hL hP hG L Ω F _ _ _ _ _ _ b S V hb hV X B f hT
  have e : ∑ i, (2 * (genus2 L (S.K i) : ℤ) - 2) = 2 * ∑ i, (genus2 L (S.K i) : ℤ) - 2 * S.n := by
    simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
  have lc := hL L Ω F b S V hb hV X B f
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨R, h0, hR, h1, h2⟩ := hP L Ω F b S V hb hV X B f β hT hβ
    have h3 := hG L Ω F b S V hb hV f R hT.full hR
    refine (lc β hT hβ).2 (not_lt.1 fun h => ?_)
    have := Finset.sum_lt_sum (fun γ hγ => (lc γ hT (hR.1 γ hγ)).1) ⟨β, h0, h⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    omega
  · obtain ⟨i⟩ := S.pos
    obtain ⟨P, hP', -⟩ := ((hBase L Ω F b S V hb hV f hT.full).fibre 0).2 i
    obtain ⟨R, -, hR, h1, h2⟩ := hP L Ω F b S V hb hV X B f _ hT hP'
    have := Finset.sum_le_sum fun γ hγ => (lc γ hT (hR.1 γ hγ)).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    exact ⟨R, hR, by omega⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

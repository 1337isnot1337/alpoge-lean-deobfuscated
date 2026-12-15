/- Reading edition
Combines degree, sections, and canonical divisor estimates to prove the Riemann–Roch step
for curve function fields over algebraically closed fields of characteristic zero.
-/

import P.Arithmetic.C.CanonicalDivisorDimension

namespace ArithmeticCore.ValuedFunctionFields

theorem riemann_roch_step : RiemannRochStep2 := by
  intro hR1 hRTwo hRThree hN hI hL hC k F _ _ _ _ Φ E
  obtain ⟨γ, hγ⟩ := hR1 k F
  have h0 := (hγ 0).2
  rw [hRTwo k F Φ 0, sub_zero, finrank_riemann_roch_space_zero hN hI hC] at h0
  have hd : (0 : Divisor2 k F).indexWeight = 0 := by unfold Divisor2.indexWeight; simp
  rw [hd] at h0
  have hg : (genus2 k F : ℤ) = γ := by
    unfold genus2
    rw [hRThree k F Φ]
    push_cast at h0
    linarith
  have hE := (hγ E).2
  rw [hRTwo k F Φ E] at hE
  rw [hg]
  exact hE

end ArithmeticCore.ValuedFunctionFields

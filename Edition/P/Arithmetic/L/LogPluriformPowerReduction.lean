/- Reading edition
Combines logarithmic coefficient algebraicity with differential, wedge and decomposition
hypotheses to derive the stated reduction for nonzero tensor powers.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

theorem log_power_reduction_of_algebraicity : logPowerDependenceStep := by
  intro hEAux hWNeZero hExistsSigma hInput L K _ _ _ _ p m ω f hX hTorusMulJ hHolomorphicLog hind
  have : CharZero L := (algebraMap L ℂ).charZero
  have hf0NeZero : f 0 ≠ 0 := by
    intro h
    apply hTorusMulJ
    simp [scaledTensorPower, h]
  rcases m with _ | m
  · have h1 := hWNeZero L K p ω (f (Fin.succ 0)) (hHolomorphicLog _)
    have h0 := hWNeZero L K p ω (f 0) (hHolomorphicLog 0)
    have hq : IsAlgebraic L (f (Fin.succ 0) / f 0) := by
      rw [div_eq_mul_inv]
      exact h1.mul h0.inv
    exact hind.transcendental 0 hq
  · obtain ⟨t, c, y, rfl⟩ := (hEAux L K p).1 ω
    have hs : ∀ i : Fin (p + 1),
        wedgeSum L c (fun a => (Fin.cons (f i.succ / f 0) (y a) : Fin (p + 1) → K)) = 0 := by
      intro i
      refine hExistsSigma L K p (m + 1) t c y (f 0) (f i.succ / f 0) hX hf0NeZero
        (fun O hO => ⟨hHolomorphicLog 0 O hO, ?_⟩)
      rw [div_mul_cancel₀ _ hf0NeZero]
      exact hHolomorphicLog i.succ O hO
    have hz := (hInput L K p t c y hX).2 _ hind hs
    apply hTorusMulJ
    simp only [scaledTensorPower, hz]
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, smul_zero]

end ArithmeticCore.imports

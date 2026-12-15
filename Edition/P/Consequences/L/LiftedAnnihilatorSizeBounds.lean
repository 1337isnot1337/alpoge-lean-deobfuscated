/- Reading edition
Shows that the lifted growth function dominates both the explicit polynomial degree bound
and the exponential coefficient bound for annihilating products.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement
open ArithmeticCore.V.Vojta

theorem degree_and_power_bounds_of_iterated_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g : ℕ) :
    g * (16 * g ^ 3) ≤ G' g ∧ 2 ^ (g * (16 * g ^ 3) + g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) ≤ G' g := by
  obtain ⟨-, -, -, hmono, hBounded2, hGrowth, -, -, hComp2, -⟩ := growth_closure_properties_hold G hIndexJ.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (hGrowth g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (hBounded2 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (hBounded2 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have h6 := hBounded2 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have hProduct2 := hBounded2 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := hBounded2 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) hProduct2.2.1
  have hAuxBound := hBounded2 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have hGrowthEstimate2 := hBounded2 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up h6.2.1 (by norm_num)) hAuxBound.2.1
  have hAux2 := (hBounded2 9 g _ _ hGrowthEstimate2.1 hGrowthEstimate2.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (hComp2 1 (by norm_num) g).trans (by simpa using hIndexJ.2 g)
  exact ⟨(up h6.2.1 (by norm_num)).trans hJ', (up hAux2 (by norm_num)).trans hJ'⟩

end ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement

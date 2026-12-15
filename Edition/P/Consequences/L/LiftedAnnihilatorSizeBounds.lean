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
  obtain ⟨-, -, -, hmono, hBounded, hBoundAux, -, -, hComp, -⟩ := growth_closure_properties_hold G hIndexJ.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (hBoundAux g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (hBounded 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (hBounded 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have hStep5 := hBounded 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have hStep6 := hBounded 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := hBounded 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) hStep6.2.1
  have hStep7 := hBounded 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have hStep8 := hBounded 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up hStep5.2.1 (by norm_num)) hStep7.2.1
  have hStep9 := (hBounded 9 g _ _ hStep8.1 hStep8.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (hComp 1 (by norm_num) g).trans (by simpa using hIndexJ.2 g)
  exact ⟨(up hStep5.2.1 (by norm_num)).trans hJ', (up hStep9 (by norm_num)).trans hJ'⟩

end ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement

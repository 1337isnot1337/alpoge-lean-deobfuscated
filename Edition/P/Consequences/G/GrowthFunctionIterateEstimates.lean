/- Reading edition
Proves that the 99-fold iterate of a growth function at n + r dominates three explicit
polynomial and exponential expressions built from smaller values of the function, for n at
least 3.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2

theorem growth_iterate_bounds {G : ℕ → ℕ} (hG : Good G) {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    n * G (2 * n + r + 6) + 2 * n + 4 ≤ G^[99] (n + r) ∧
    G n ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ G^[99] (n + r) ∧
    2 * (2 * n + r + 7) * G n + n + 1 ≤ G^[99] (n + r) := by
  obtain ⟨-, -, -, hmono, hBounded, -⟩ := growth_closure_properties_hold G hG
  obtain ⟨b, hb⟩ : ∃ b, b = n + r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * n + r + 7 := ⟨_, rfl⟩
  rw [← hb, ← ha]
  have hGLe : G (2 * n + r + 6) ≤ G a := hG.1 (by omega)
  have up : ∀ {x : ℕ} (i j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b :=
    fun i j hx hij => hx.trans (hmono i j b b hij le_rfl)
  have hnIterZero : n ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hsq : 2 * b + 7 ≤ (b + 2) ^ 2 := by nlinarith
  have haIterOne : a ≤ G^[1] b := by
    rw [Function.iterate_one]
    calc a ≤ 2 * b + 7 := by omega
      _ ≤ (b + 2) ^ 2 := hsq
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  have hGnIterThree : G n ≤ G^[3] b := up 1 3 (hBounded 0 b n n hnIterZero hnIterZero).2.2.2.2.2 (by omega)
  have haIterThree : a ≤ G^[3] b := up 1 3 haIterOne (by omega)
  have hn3 : n ≤ G^[3] b := up 0 3 hnIterZero (by omega)
  have hGaIterThree : G a ≤ G^[3] b := up 2 3 (hBounded 1 b a a haIterOne haIterOne).2.2.2.2.2 (by omega)
  have hTwoAIterFour : 2 * a ≤ G^[4] b := by rw [two_mul]; exact (hBounded 3 b a a haIterThree haIterThree).1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : n * G a ≤ G^[4] b := (hBounded 3 b n _ hn3 hGaIterThree).2.1
    have h2 : n * G a + a ≤ G^[5] b := (hBounded 4 b _ a h1 (up 3 4 haIterThree (by omega))).1
    calc n * G (2 * n + r + 6) + 2 * n + 4 ≤ n * G a + a := by
          have := Nat.mul_le_mul_left n hGLe; omega
      _ ≤ G^[5] b := h2
      _ ≤ G^[99] b := up 5 99 le_rfl (by omega)
  · have h1 : G n ^ (2 * a) ≤ G^[5] b := (hBounded 4 b _ _ (up 3 4 hGnIterThree (by omega)) hTwoAIterFour).2.2.1
    have h2 : G n ^ (2 * a) * n ≤ G^[6] b := (hBounded 5 b _ _ h1 (up 3 5 hn3 (by omega))).2.1
    have h3 : G n ^ (2 * a) * n * (2 * a) ≤ G^[7] b := (hBounded 6 b _ _ h2 (up 4 6 hTwoAIterFour (by omega))).2.1
    have h4 : a * G a ≤ G^[4] b := (hBounded 3 b _ _ haIterThree hGaIterThree).2.1
    have h5 : 2 * (a * G a) ≤ G^[5] b := by rw [two_mul]; exact (hBounded 4 b _ _ h4 h4).1
    have hPowIterSeven : 2 ^ (2 * (a * G a)) ≤ G^[7] b := up 6 7 (hBounded 5 b _ _ h5 h5).2.2.2.1 (by omega)
    have h7 : G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) ≤ G^[8] b := (hBounded 7 b _ _ h3 hPowIterSeven).2.1
    have hThreePowLe : 3 ^ (a * G a) ≤ 2 ^ (2 * (a * G a)) := by
      rw [pow_mul (2 : ℕ) 2 (a * G a)]; exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _
    calc G n ^ (2 * a) * n * 16 * 3 ^ (a * G a)
        ≤ G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) := by
          gcongr; omega
      _ ≤ G^[8] b := h7
      _ ≤ G^[99] b := up 8 99 le_rfl (by omega)
  · have h1 : 2 * a * G n ≤ G^[5] b := (hBounded 4 b _ _ hTwoAIterFour (up 3 4 hGnIterThree (by omega))).2.1
    have h2 : 2 * a * G n + a ≤ G^[6] b := (hBounded 5 b _ _ h1 (up 3 5 haIterThree (by omega))).1
    calc 2 * a * G n + n + 1 ≤ 2 * a * G n + a := by omega
      _ ≤ G^[6] b := h2
      _ ≤ G^[99] b := up 6 99 le_rfl (by omega)

end ArithmeticResults.Integral

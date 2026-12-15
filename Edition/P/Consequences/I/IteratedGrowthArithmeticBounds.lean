/- Reading edition
Combines two iterated growth-function lift bounds with an elementary power inequality to
absorb a polynomial-power parameter bound into shifted single-step upper bounds.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SpecializationStatement
open ArithmeticCore.V.Vojta

private theorem iterate_le_lift_of_le {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨hGrowth, hj⟩ := hIndexJ
  obtain ⟨-, -, -, hmono, -, -, -, -, hClosureProp, -⟩ := ArithmeticCore.V.Vojta.growth_closure_properties_hold G hGrowth
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump2 G b' := hClosureProp 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem iteratedLift_bound_and_shift {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') {g m g₁ d : ℕ}
    (hg₁ : g₁ ≤ (g + 2) ^ (g + 6)) (hm : G^[30] m ≤ G' g₁) : G m ≤ G'' g ∧ G (m + d) ≤ G'' (g + d) := by
  have hG := hIndexJ.1
  have hG' := hJ'.1
  have hPowLeIter4 : (g + 2) ^ (g + 6) ≤ G^[4] g := by
    have a3 : g + 6 ≤ G^[3] g := hG.val_add_le (hG.le_growth_iterate 2 g) (le_trans (by norm_num) (hG.thousand_le_iterate g))
    exact hG.twice_pow_le (le_trans (by omega) a3) a3
  have hGg1Le : G' g₁ ≤ G'^[2] g :=
    hG'.1 (hg₁.trans (hPowLeIter4.trans (iterate_le_lift_of_le hIndexJ (by norm_num) le_rfl)))
  have hGLeIter30 : G m ≤ G^[30] m := hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  constructor
  · calc G m ≤ G^[30] m := hGLeIter30
      _ ≤ G' g₁ := hm
      _ ≤ G'^[2] g := hGg1Le
      _ ≤ G'' g := iterate_le_lift_of_le hJ' (by norm_num) le_rfl
  · have hm' : m ≤ G'^[2] (g + d) :=
      ((hG.le_growth_iterate 30 m).trans (hm.trans hGg1Le)).trans (hG'.iterate_growth_le_tower le_rfl (by omega))
    have hd : d ≤ G'^[2] (g + d) := le_trans (by omega) (hG'.le_growth_iterate 2 (g + d))
    have hs : m + d ≤ G'^[3] (g + d) := hG'.val_add_le hm' hd
    calc G (m + d) ≤ G' (m + d) := iterate_le_lift_of_le (c := 1) hIndexJ (by norm_num) le_rfl
      _ ≤ G' (G'^[3] (g + d)) := hG'.1 hs
      _ = G'^[4] (g + d) := (Function.iterate_succ_apply' G' 3 _).symm
      _ ≤ G'' (g + d) := iterate_le_lift_of_le hJ' (by norm_num) le_rfl

theorem param_sum_le_pow_add_six {a p r g n : ℕ} (h : a + r + p ≤ g) (hn : n ≤ (a + p * ((r + 1) * (r + 1))) * (g + 1) ^ (r + 1)) :
    n + g + (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 6) := by
  have hr : r + 1 ≤ g + 1 := by omega
  have h₁ : a + p * ((r + 1) * (r + 1)) ≤ (g + 2) ^ 3 := by
    have : p * ((r + 1) * (r + 1)) ≤ g * ((g + 1) * (g + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr hr)
    nlinarith
  have h₂ : (g + 1) ^ (r + 1) ≤ (g + 2) ^ (g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hr)
  have hX : n ≤ (g + 2) ^ (g + 4) :=
    hn.trans ((Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by rw [← pow_add]; ring_nf)))
  have hg : g ≤ (g + 2) ^ (g + 4) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
  have hY : (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hPowSplit : (g + 2) ^ (g + 6) = (g + 2) ^ 2 * (g + 2) ^ (g + 4) := by rw [← pow_add]; ring_nf
  have h₄ : 4 ≤ (g + 2) ^ 2 := by nlinarith
  rw [hPowSplit]
  nlinarith

end ArithmeticResults.LogCotangent2.SpecializationStatement

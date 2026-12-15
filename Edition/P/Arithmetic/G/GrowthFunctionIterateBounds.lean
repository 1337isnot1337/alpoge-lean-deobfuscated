/- Reading edition
Records elementary inequalities showing the eighth iterate of a growth function dominates
the parameter sums, and that a lifted growth function dominates the associated factorial
and nested iterates.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open ArithmeticCore.V.Vojta

variable {G G' : ℕ → ℕ}

theorem growth_iterate_dominates_params (hG : Good G) {g n M t : ℕ} (hn : n ≤ g) (hM : M ≤ g) (ht : t ≤ g) :
    n + M + 2 * t + t ^ n + 2 ≤ G^[8] g := by
  have h0 : ∀ {x : ℕ}, x ≤ g → x ≤ G^[0] g := fun hx => hx
  have hPowBound8 : t ^ n ≤ G^[1] g := hG.twice_pow_le (h0 ht) (h0 hn)
  have htwo : 2 ≤ G^[1] g := by
    have := hG.add_two_le_growth g
    rw [Function.iterate_one]
    omega
  have hMBound7 : n + M ≤ G^[2] g :=
    hG.val_add_le (hG.up (h0 hn) (by norm_num)) (hG.up (h0 hM) (by norm_num))
  have h2t : 2 * t ≤ G^[2] g := hG.val_prod_le_add htwo (hG.up (h0 ht) (by norm_num))
  have hs₁ : n + M + 2 * t ≤ G^[3] g := hG.val_add_le hMBound7 h2t
  have hs₂ : t ^ n + 2 ≤ G^[3] g := hG.val_add_le (hG.up hPowBound8 (by norm_num)) (hG.up htwo (by norm_num))
  have hs : n + M + 2 * t + (t ^ n + 2) ≤ G^[4] g := hG.val_add_le hs₁ hs₂
  have := hG.up hs (j := 8) (by norm_num)
  omega

theorem lift_bounds_factorial_iterate (hL : Lift G G') {g n t c : ℕ} (hn : n ≤ g) (ht : t ≤ g)
    (hc : c ≤ t ^ n) :
    c + (G (G^[8] g)).factorial ≤ G' g ∧ G (G (G^[8] g)) ≤ G' g ∧ G (G^[8] g) ≤ G' g ∧
      G^[8] g ≤ G (G^[8] g) ∧ 0 < G (G^[8] g) := by
  have hG := hL.1
  have hA : G (G^[8] g) ≤ G^[9] g := (Function.iterate_succ_apply' G 8 g).ge
  have hGLePow : G (G (G^[8] g)) ≤ G^[10] g := hG.growth_le_step hA
  have hPowBound8 : t ^ n ≤ G^[1] g := hG.twice_pow_le (i := 0) ht hn
  have hc' : c ≤ G^[10] g := hG.up (hc.trans hPowBound8) (by norm_num)
  have hfac : (G (G^[8] g)).factorial ≤ G^[10] g := hG.factorial_le_growth hA
  refine ⟨hL.le (hG.val_add_le hc' hfac) (by norm_num), hL.le hGLePow (by norm_num), hL.le hA (by norm_num),
    (hG.lowerTail _).le, lt_of_le_of_lt (Nat.zero_le _) (hG.lowerTail _)⟩

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer

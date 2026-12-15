/- Reading edition
Defines selectionBound k = 2^((k+2)^80) and proves it dominates the enlarged explicit growth
parameter, establishing uniformIntegerVanishing and ExistsSelectionBound. Also proves
monotonicity, primitive recursiveness, and TowerBelow bounds at levels h+1 and h+6.
-/

import P.Arithmetic.E.ExplicitAbcAndPrimeSelection
import P.ExplicitBounds.T.TowerArithmeticBounds
import P.PrimeSelection.U.UniformSelectionStatement

namespace ArithBounds
open ArithmeticCore ArithmeticCore.E

def selectionBound (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem enlarged_growth_le_selectionBound {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth k s n k ≤ selectionBound k := by
  have le_cube : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (PrimeBounds.enlarged_growth_le_two_pow (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
      h₁)).trans_eq (by ring)

theorem uniformIntegerVanishing_selectionBound : uniformIntegerVanishing selectionBound :=
  fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (PrimeBounds.uniform_selection ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (enlarged_growth_le_selectionBound hn hnk hs) (enlarged_growth_le_selectionBound hn hnk hs)

theorem existsSelectionBound_holds : UniformSelection.Core.ExistsSelectionBound := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, uniformIntegerVanishing_selectionBound ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem selectionBound_monotone : Monotone selectionBound := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem selectionBound_primrec : Primrec selectionBound :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem selectionBound_towerBelow {h y k : ℕ} (hy : 20 ≤ y) (hk : TowerArith.TowerBelow h y 0 k) :
    TowerArith.TowerBelow (h + 1) y 130 (selectionBound k) :=
  ((hk.add (TowerArith.tower_bound_of_le_two_pow_twenty hy 2)).pow 80).exp.mono (by decide)

theorem selectionBound_towerBelow_add_six {h y k : ℕ} (hy : 20 ≤ y) (hk : TowerArith.TowerBelow h y 0 k) :
    TowerArith.TowerBelow (h + 6) y 130 (selectionBound k) :=
  (selectionBound_towerBelow hy hk).up.up.up.up.up

end ArithBounds

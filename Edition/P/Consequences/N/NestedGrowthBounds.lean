/- Reading edition
Defines an explicit coordinate height bound in terms of N, c and g, and shows that an
iterated growth function dominates it together with related quantities.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticResults.LogCotangent2.AdjoinDiscriminantStatement
open ArithmeticCore.V.Vojta

def discriminantFactorBound (N c g : ℕ) : ℕ := N ^ 2 * 2 ^ N * ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ N

theorem adjoin_discr_bounds_le_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {g n m c : ℕ} (hm : m ≤ (g + 1) ^ g)
    (hc : c ≤ ((g + 1) ^ g) ^ 2 * g) :
    (g + 1) ^ g ≤ G' g ∧ m ≤ G' (g + n) ∧ n * m * discriminantFactorBound (n * m) c g ≤ G' (g + n) := by
  have hG := hIndexJ.1
  have hL : Lift G G' := IteratedLift.lift (i := 0) hIndexJ
  obtain ⟨b, hb⟩ : ∃ b, g + n = b := ⟨_, rfl⟩
  rw [hb]
  have h0 : (g + 1) ^ g ≤ G^[1] g := by
    have a1 : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    have a2 : (g + 2) ^ g ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact a1.trans (a2.trans (hG.2 g))
  have hPowBound8 : (g + 1) ^ g ≤ G^[1] b := h0.trans (hG.iterate_growth_le_tower (i := 1) (j := 1) (b := g) (b' := b) le_rfl (by omega))
  have hg1 : g ≤ G^[1] b := (by omega : g ≤ b).trans (hG.le_growth_iterate 1 b)
  have hn1 : n ≤ G^[1] b := (by omega : n ≤ b).trans (hG.le_growth_iterate 1 b)
  have h2 : 2 ≤ G^[1] b := (by omega : 2 ≤ b + 2).trans (hG.add_two_le_growth b)
  have h1 : 1 ≤ G^[1] b := by omega
  have hm1 : m ≤ G^[1] b := hm.trans hPowBound8
  have hN : n * m ≤ G^[2] b := hG.val_prod_le_add hn1 hm1
  have hHalfBound : ((g + 1) ^ g) ^ 2 ≤ G^[2] b := hG.twice_pow_le hPowBound8 h2
  have hc3 : c ≤ G^[3] b := hc.trans (hG.val_prod_le_add hHalfBound (hG.up hg1 (by norm_num)))
  have hcFour : c + 1 ≤ G^[4] b := hG.val_add_le hc3 (hG.up h1 (by norm_num))
  have hcg : (c + 1) ^ g ≤ G^[5] b := hG.twice_pow_le hcFour (hG.up hg1 (by norm_num))
  have hg2 : g + 1 ≤ G^[2] b := hG.val_add_le hg1 h1
  have h2g : 2 ^ (g + 1) ≤ G^[3] b := hG.two_pow_le_growth hg2
  have hSixthIterBound : (g + 1) * (c + 1) ^ g ≤ G^[6] b := hG.val_prod_le_add (hG.up hg2 (by norm_num)) hcg
  have hTupleAux : (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) ≤ G^[7] b := hG.val_prod_le_add hSixthIterBound (hG.up h2g (by norm_num))
  have hN2 : (n * m) ^ 2 ≤ G^[3] b := hG.twice_pow_le hN (hG.up h2 (by norm_num))
  have hTwoPowBound : 2 ^ (n * m) ≤ G^[3] b := hG.two_pow_le_growth hN
  have hAFour : (n * m) ^ 2 * 2 ^ (n * m) ≤ G^[4] b := hG.val_prod_le_add hN2 hTwoPowBound
  have hBN : ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ (n * m) ≤ G^[8] b := hG.twice_pow_le hTupleAux (hG.up hN (by norm_num))
  have hSizeBound41 : discriminantFactorBound (n * m) c g ≤ G^[9] b := hG.val_prod_le_add (hG.up hAFour (by norm_num)) hBN
  have hT : n * m * discriminantFactorBound (n * m) c g ≤ G^[10] b := hG.val_prod_le_add (hG.up hN (by norm_num)) hSizeBound41
  exact ⟨hL.le h0 (by norm_num), hL.le hm1 (by norm_num), hL.le hT (by norm_num)⟩

end ArithmeticResults.LogCotangent2.AdjoinDiscriminantStatement

/- Reading edition
Establishes inequalities comparing auxiliary growth functions, their iterates and a
combinatorial counting expression with a single lifted growth function.
-/

module
public import P.Consequences.R.RelationPolynomialIteratedBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace RelationPolynomialBounds
open MvPolynomial ArithmeticCore.V.Vojta

theorem bounds2 {G G' : ℕ → ℕ} (h : IteratedLift 1 G G') (g : ℕ) :
    g ≤ G g ∧ G (G g) ≤ tripleGrowth G g ∧ 1 ≤ tripleGrowth G g ∧ g ≤ auxiliarySizeBound G g * g + tripleGrowth G g ∧
      G (G g) ≤ auxiliarySizeBound G g * g + tripleGrowth G g ∧ auxiliarySizeBound G g * g + tripleGrowth G g ≤ relationSizeBound G g ∧
      relationSizeBound G g ≤ nextStageBound G g ∧ auxiliarySizeBound G g ≤ combinedStageBound G g ∧ 2 * nextStageBound G g ≤ combinedStageBound G g ∧
      G (G g) ≤ combinedStageBound G g ∧ finalRelationBound G g ≤ G' g ∧ 2 * combinedStageBound G g ≤ G' g ∧
      (auxiliarySizeBound G g + 1) ^ g * (2 * combinedStageBound G g + 1) ^ g + 1 ≤ G' g := by
  have hG := h.1
  have hL : Lift G G' := IteratedLift.lift (i := 0) h
  have k : 1000 ≤ G^[2] g := hG.thousand_le_iterate g
  have c : ∀ {n i : ℕ}, n ≤ 1000 → 2 ≤ i → n ≤ G^[i] g := fun hn hi =>
    (hn.trans k).trans (hG.iterate_growth_le_tower hi le_rfl)
  have l1 : g < G g := hG.lowerTail g
  have hGgLt : G g < G (G g) := hG.lowerTail _
  have hGGLtModel : G (G g) < tripleGrowth G g := hG.lowerTail _
  have hModelLtRadical : auxiliarySizeBound G g * g + tripleGrowth G g < relationSizeBound G g := hG.lowerTail _
  have hRadicalLtNext : relationSizeBound G g < nextStageBound G g := hG.lowerTail _
  have hPowGe : 2 * nextStageBound G g + 1 ≤ (2 * nextStageBound G g + 1) ^ (nextStageBound G g + 1) :=
    Nat.le_self_pow (by omega) _
  have hPowLtCombined : (2 * nextStageBound G g + 1) ^ (nextStageBound G g + 1) < combinedStageBound G g := by
    unfold combinedStageBound coefficientGrowthBound
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hG.lowerTail _)
  have hHomogLeSum : auxiliarySizeBound G g ≤ auxiliarySizeBound G g * g + tripleGrowth G g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [auxiliarySizeBound, pow_zero, mul_zero, zero_add]
      omega
    · have := Nat.le_mul_of_pos_right (auxiliarySizeBound G g) hg
      omega
  have d3 : tripleGrowth G g ≤ G^[3] g := le_rfl
  have hHomogIter : auxiliarySizeBound G g ≤ G^[4] g := hG.twice_pow_le d3 (hG.le_growth_iterate 3 g)
  have hProdIter : auxiliarySizeBound G g * g ≤ G^[5] g := hG.val_prod_le_add hHomogIter (hG.le_growth_iterate 4 g)
  have hSumIter : auxiliarySizeBound G g * g + tripleGrowth G g ≤ G^[6] g := hG.val_add_le hProdIter (hG.up d3 (by norm_num))
  have hRadicalIter : relationSizeBound G g ≤ G^[7] g := hG.growth_le_step hSumIter
  have hNextIter : nextStageBound G g ≤ G^[8] g := hG.growth_le_step hRadicalIter
  have hTwoNextIter : 2 * nextStageBound G g ≤ G^[9] g := hG.val_prod_le_add (c (n := 2) (i := 8) (by norm_num) (by norm_num)) hNextIter
  have hTwoNextSuccIter : 2 * nextStageBound G g + 1 ≤ G^[10] g := hG.val_add_le hTwoNextIter (c (n := 1) (i := 9) (by norm_num) (by norm_num))
  have hNextSuccIter : nextStageBound G g + 1 ≤ G^[10] g :=
    hG.up (hG.val_add_le hNextIter (c (n := 1) (i := 8) (by norm_num) (by norm_num))) (by norm_num)
  have p11 : (2 * nextStageBound G g + 1) ^ (nextStageBound G g + 1) ≤ G^[11] g := hG.twice_pow_le hTwoNextSuccIter hNextSuccIter
  have hTwicePowIter : 2 * (2 * nextStageBound G g + 1) ^ (nextStageBound G g + 1) ≤ G^[12] g :=
    hG.val_prod_le_add (c (n := 2) (i := 11) (by norm_num) (by norm_num)) p11
  have hTwicePowAddIter : 2 * (2 * nextStageBound G g + 1) ^ (nextStageBound G g + 1) + 2 ≤ G^[13] g :=
    hG.val_add_le hTwicePowIter (c (n := 2) (i := 12) (by norm_num) (by norm_num))
  have hGPowSum : G (2 * (2 * nextStageBound G g + 1) ^ (nextStageBound G g + 1) + 2) +
      (2 * nextStageBound G g + 1) ^ (nextStageBound G g + 1) ≤ G^[15] g :=
    hG.val_add_le (hG.growth_le_step hTwicePowAddIter) (hG.up p11 (by norm_num))
  have hBaseIterateBound2 : combinedStageBound G g ≤ G^[16] g := hG.growth_le_step hGPowSum
  have hCombinedAddIter : combinedStageBound G g + 2 ≤ G^[17] g := hG.val_add_le hBaseIterateBound2 (c (n := 2) (i := 16) (by norm_num) (by norm_num))
  have hAddFourBound : combinedStageBound G g + 4 ≤ G^[17] g := hG.val_add_le hBaseIterateBound2 (c (n := 4) (i := 16) (by norm_num) (by norm_num))
  have hPowerIterateBound : finalRelationBound G g ≤ G^[19] g := hG.growth_le_step (hG.twice_pow_le hCombinedAddIter hAddFourBound)
  have hTwiceCombinedIter : 2 * combinedStageBound G g ≤ G^[17] g := hG.val_prod_le_add (c (n := 2) (i := 16) (by norm_num) (by norm_num)) hBaseIterateBound2
  have hDoubleAddOneBound : 2 * combinedStageBound G g + 1 ≤ G^[18] g := hG.val_add_le hTwiceCombinedIter (c (n := 1) (i := 17) (by norm_num) (by norm_num))
  have hSuccIterateBound : auxiliarySizeBound G g + 1 ≤ G^[17] g :=
    hG.up (hG.val_add_le hHomogIter (c (n := 1) (i := 4) (by norm_num) (by norm_num))) (by norm_num)
  have hSuccPowBound : (auxiliarySizeBound G g + 1) ^ g ≤ G^[19] g := hG.up (hG.twice_pow_le hSuccIterateBound (hG.le_growth_iterate 17 g)) (by norm_num)
  have hDoubleSuccPowBound : (2 * combinedStageBound G g + 1) ^ g ≤ G^[19] g := hG.twice_pow_le hDoubleAddOneBound (hG.le_growth_iterate 18 g)
  have hFinalIter : (auxiliarySizeBound G g + 1) ^ g * (2 * combinedStageBound G g + 1) ^ g + 1 ≤ G^[21] g :=
    hG.val_add_le (hG.val_prod_le_add hSuccPowBound hDoubleSuccPowBound) (c (n := 1) (i := 20) (by norm_num) (by norm_num))
  refine ⟨l1.le, hGGLtModel.le, by omega, by omega, by omega, hModelLtRadical.le, hRadicalLtNext.le, by omega, by omega, by omega,
    hL.le hPowerIterateBound (by norm_num), hL.le hTwiceCombinedIter (by norm_num), hL.le hFinalIter (by norm_num)⟩

end RelationPolynomialBounds
end ArithmeticResults.LogCotangent2

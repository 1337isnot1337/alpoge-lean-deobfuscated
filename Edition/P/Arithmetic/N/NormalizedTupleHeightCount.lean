/- Reading edition
Bounds the number of normalized tuples of bounded logarithmic height by counting possible
coordinates and controlling the resulting power by 99 growth iterations.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.E.ExplicitBoundedHeightElementCount

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights

open NumberField Height Module ArithmeticCore.V.Vojta

namespace LiftedNormalizedPointCount

theorem log_height_coord_le_of_first_eq_one {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (y : Fin (n + 1) → F) (hy : y 0 = 1) (i : Fin (n + 1)) : logHeight₁ (y i) ≤ logHeight y := by
  rw [logHeight₁_eq_logHeight]
  have h : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    ext j
    fin_cases j <;> simp [hy]
  rw [h]
  exact logHeight_comp_le _ _

theorem tuple_count_le_iterate {G : ℕ → ℕ} (hG : Good G) {g d b M : ℕ} (hd : d ≤ g) (hb : b ≤ g)
    (hM : M ≤ g) :
    (3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d) ^ (M + 1) ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, hBounded, hGrowthAux, -⟩ := growth_closure_properties_hold G hG
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun h hij =>
    h.trans (hmono _ _ g g hij le_rfl)
  have base : ∀ {x}, x ≤ g → x ≤ G^[3] g := fun h => up (i := 0) h (by norm_num)
  have const : ∀ {x}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun h => h.trans (hGrowthAux g)
  have hThreePowBLe : 3 ^ b ≤ G^[4] g := (hBounded 3 g 3 b (const (by norm_num)) (base hb)).2.2.1
  have hTwoPowDLe : 2 ^ d ≤ G^[4] g := (hBounded 3 g d d (base hd) (base hd)).2.2.2.1
  have hBMulDLe : b * d ≤ G^[4] g := (hBounded 3 g b d (base hb) (base hd)).2.1
  have hPowNineBound : 9 ^ (b * d) ≤ G^[5] g :=
    (hBounded 4 g 9 (b * d) (up (const (by norm_num)) (by norm_num)) hBMulDLe).2.2.1
  have hPowProductLe : 2 ^ d * 9 ^ (b * d) ≤ G^[6] g := (hBounded 5 g _ _ (up hTwoPowDLe (by norm_num)) hPowNineBound).2.1
  have htwo : 2 * (2 ^ d * 9 ^ (b * d)) ≤ G^[7] g :=
    (hBounded 6 g 2 _ (up (const (by norm_num)) (by norm_num)) hPowProductLe).2.1
  have hTwiceProductAddOneLe : 2 * (2 ^ d * 9 ^ (b * d)) + 1 ≤ G^[8] g :=
    (hBounded 7 g _ 1 htwo (up (const (by norm_num)) (by norm_num))).1
  have hDAddOneLe : d + 1 ≤ G^[8] g := up (hBounded 3 g d 1 (base hd) (const (by norm_num))).1 (by norm_num)
  have hFinalPowerLe : (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[9] g := (hBounded 8 g _ _ hTwiceProductAddOneLe hDAddOneLe).2.2.1
  have hmul : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[10] g :=
    (hBounded 9 g _ _ (up hThreePowBLe (by norm_num)) hFinalPowerLe).2.1
  have hN : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d ≤ G^[11] g :=
    (hBounded 10 g _ _ hmul (up (base hd) (by norm_num))).2.1
  have hM1 : M + 1 ≤ G^[11] g := up (hBounded 3 g M 1 (base hM) (const (by norm_num))).1 (by norm_num)
  exact up (hBounded 11 g _ _ hN hM1).2.2.1 (by norm_num)

end LiftedNormalizedPointCount

open LiftedNormalizedPointCount in
theorem lifted_normalized_point_count : LiftedNormalizedPointCount := by
  intro G G' hGG' g M F _ _ hF
  classical
  obtain ⟨T, hT, hcard⟩ := exists_finite_height_cover_with_bound F g
  have hsub : {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g} ⊆
      ↑(Fintype.piFinset fun _ : Fin (M + 1) => T) :=
    fun y hy => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
      hT ((log_height_coord_le_of_first_eq_one y hy.1 i).trans hy.2)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hle := (Nat.pow_le_pow_left hcard (M + 1)).trans
    ((tuple_count_le_iterate hGG'.1 (by omega) le_rfl (by omega)).trans (hGG'.2 g))
  exact_mod_cast hle

end ArithmeticCore.EffectiveHeights

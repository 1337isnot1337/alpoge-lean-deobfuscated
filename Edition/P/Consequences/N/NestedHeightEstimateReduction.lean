/- Reading edition
Combines four nested inequalities into an explicit linear bound and absorbs its
coefficients into iterated growth functions.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open ArithmeticCore.V.Vojta

namespace NestedHeightBounds

theorem linear_bound_of_four_estimates {c D Y U V L k y e n a d R : ℝ} (hc : 0 ≤ c) (hD : 1 ≤ D) (hk : 0 ≤ k) (he : 0 ≤ e) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hR : 0 ≤ R) (hy : 0 ≤ y) (hY : d * Y ≤ k * (c + d * R) + y * D)
    (hU : U ≤ a * k * (1 + Y)) (hV : V ≤ n * k * (1 + U)) (hL : L ≤ e * d * V) :
    L ≤ e * n * k * a * k * k * c +
      (e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R + e * n * k * a * k * y) * D := by
  have hak : 0 ≤ a * k := mul_nonneg ha hk
  have hnk : 0 ≤ n * k := mul_nonneg hn hk
  have h2 : d * U ≤ a * k * (d + (k * (c + d * R) + y * D)) := calc
    d * U ≤ d * (a * k * (1 + Y)) := mul_le_mul_of_nonneg_left hU hd
    _ = a * k * (d + d * Y) := by ring
    _ ≤ a * k * (d + (k * (c + d * R) + y * D)) := by gcongr
  have h3 : d * V ≤ n * k * (d + a * k * (d + (k * (c + d * R) + y * D))) := calc
    d * V ≤ d * (n * k * (1 + U)) := mul_le_mul_of_nonneg_left hV hd
    _ = n * k * (d + d * U) := by ring
    _ ≤ n * k * (d + a * k * (d + (k * (c + d * R) + y * D))) := by gcongr
  have hP : 0 ≤ e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R := by positivity
  calc L ≤ e * (d * V) := by rw [← mul_assoc]; exact hL
    _ ≤ e * (n * k * (d + a * k * (d + (k * (c + d * R) + y * D)))) := mul_le_mul_of_nonneg_left h3 he
    _ = e * n * k * a * k * k * c + ((e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R) +
        e * n * k * a * k * y * D) := by ring
    _ ≤ e * n * k * a * k * k * c + ((e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R) * D +
        e * n * k * a * k * y * D) := by gcongr; exact le_mul_of_one_le_right hP hD
    _ = _ := by ring

end NestedHeightBounds

theorem nested_bound_of_iterated_lifts {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') {g m : ℕ}
    (hm : G^[50] m ≤ G' g) {d : ℕ} {c D Y U V L : ℝ} (hc : 0 ≤ c) (hD : 1 ≤ D) {e a n R : ℕ}
    (he : e ≤ G^[10] m) (ha : a ≤ G^[10] m) (hn : n ≤ G^[10] m) (hR : 0 < R) (hR' : R ≤ G^[10] m)
    (hY : (d : ℝ) * Y ≤ (G^[10] m : ℝ) * (c + d * Real.log R) + (G (G^[10] m + d) : ℝ) * D)
    (hU : U ≤ (a : ℝ) * (G^[10] m : ℝ) * (1 + Y)) (hV : V ≤ (n : ℝ) * (G^[10] m : ℝ) * (1 + U))
    (hL : L ≤ (e : ℝ) * d * V) : L ≤ (G'' g : ℝ) * c + (G'' (g + d) : ℝ) * D := by
  have hG := hIndexJ.1
  have hG' := hJ'.1
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.le_jump x).trans (hIndexJ.2 x)
  have hGLe12 : ∀ x, G' x ≤ G'' x := fun x => (hG'.le_jump x).trans (hJ'.2 x)
  have hlog : Real.log (R : ℝ) ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hY' : (d : ℝ) * Y ≤ (G^[10] m : ℝ) * (c + d * R) + (G (G^[10] m + d) : ℝ) * D :=
    hY.trans (by gcongr)
  have key := NestedHeightBounds.linear_bound_of_four_estimates hc hD (Nat.cast_nonneg _) (Nat.cast_nonneg e) (Nat.cast_nonneg n)
    (Nat.cast_nonneg a) (Nat.cast_nonneg d) (Nat.cast_nonneg R) (Nat.cast_nonneg _) hY' hU hV hL
  obtain ⟨K, hHeightPos3⟩ : ∃ K, K = G^[10] m := ⟨_, rfl⟩
  rw [← hHeightPos3] at key he ha hn hR'
  have hK : 1000 ≤ K := hHeightPos3 ▸ (hG.thousand_le_iterate m).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hA : e * n * K * a * K * K ≤ G'' g := calc
    e * n * K * a * K * K ≤ K * K * K * K * K * K := by gcongr
    _ = K ^ 6 := by ring
    _ ≤ K ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[10 + 1] m := hG.twice_pow_le (hHeightPos3 ▸ le_rfl) (hHeightPos3 ▸ le_rfl)
    _ ≤ G^[50] m := hG.iterate_growth_le_tower (by norm_num) le_rfl
    _ ≤ G' g := hm
    _ ≤ G'' g := hGLe12 g
  set b := g + d
  have hK1 : K ≤ G'^[1] b := calc
    K ≤ G^[50] m := hHeightPos3 ▸ hG.iterate_growth_le_tower (by norm_num) le_rfl
    _ ≤ G' g := hm
    _ ≤ G'^[1] b := hG'.1 (by omega)
  have hBasicBound : d ≤ G'^[1] b := (by omega : d ≤ b).trans (hG'.le_growth_iterate 1 b)
  have hYBound : G (K + d) ≤ G'^[2 + 1] b := (hGG' _).trans (hG'.growth_le_step (hG'.val_add_le hK1 hBasicBound))
  set M := G'^[3] b
  have hM1 : 1000 ≤ M := (hG'.thousand_le_iterate b).trans (hG'.iterate_growth_le_tower (by norm_num) le_rfl)
  have hKM : K ≤ M := hG'.up hK1 (by norm_num)
  have hShiftLe : d ≤ M := hG'.up hBasicBound (by norm_num)
  have hSmallBound3 : e ≤ M := he.trans hKM
  have hMBound7 : n ≤ M := hn.trans hKM
  have haM : a ≤ M := ha.trans hKM
  have hSqrtBound2 : R ≤ M := hR'.trans hKM
  have hyAux4 : G (K + d) ≤ M := hYBound
  have hB : e * n * K * d + e * n * K * a * K * d + e * n * K * a * K * K * d * R + e * n * K * a * K * G (K + d) ≤
      G'' b := calc
    _ ≤ M * M * M * M + M * M * M * M * M * M + M * M * M * M * M * M * M * M + M * M * M * M * M * M := by
      gcongr
    _ = M ^ 4 + M ^ 6 + M ^ 8 + M ^ 6 := by ring
    _ ≤ M ^ 8 + M ^ 8 + M ^ 8 + M ^ 8 := by
      have h4 : M ^ 4 ≤ M ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h6 : M ^ 6 ≤ M ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    _ = 4 * M ^ 8 := by ring
    _ ≤ M * M ^ 8 := Nat.mul_le_mul_right _ (by omega)
    _ = M ^ 9 := by ring
    _ ≤ M ^ M := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G'^[3 + 1] b := hG'.twice_pow_le le_rfl le_rfl
    _ ≤ jump2 G' b := hG'.iterate_le_jump ((by omega : 4 ≤ b + 99).trans (hG'.add_le_iterate 99 b))
    _ ≤ G'' b := hJ'.2 b
  refine key.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hc
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith)

end ArithmeticResults.LogCotangent2.CosetListReduction

/- Reading edition
Proves a transfer step that combines a small-height existence result with lifted growth
bounds, deriving a new quantitative statement from a previous one.
-/

import P.Vojta.E.ExplicitUnitAdjustment
import P.Vojta.L.LogHouseAndIdealElementBounds

namespace ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.V.QuotientClosure
open Fintype (card)

theorem small_height_transfer_step : residueToUnitAdjustment := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg hC4
  obtain ⟨⟨hmono, hPowBound8⟩, CanMatch⟩ := hGG'
  have hGrowthLe3 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (hPowBound8 b)
  have auxiliaryBlockCompatibility : id ≤ G := fun b => (Nat.le_add_right b 2).trans (hGrowthLe3 b)
  have hgLe : g + 2 ≤ G g := hGrowthLe3 g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hPowBound8 (G g)
    nlinarith
  have hNG : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := hPowBound8 _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := CanMatch g
  have third_joint_of_generation_and_bounds : d ≤ g := by omega
  have hGH2 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgLe
  refine ⟨(5 * G g) ^ 5, hNG, exists_bounded_norm_linear_combination period_height_bounds hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast third_joint_of_generation_and_bounds
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono third_joint_of_generation_and_bounds
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end ArithmeticCore.V.Vojta.TransferCertificate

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
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg hAux
  obtain ⟨⟨hmono, hPowLe⟩, hCanMatch⟩ := hGG'
  have hAddTwoLe : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (hPowLe b)
  have hIdLe : id ≤ G := fun b => (Nat.le_add_right b 2).trans (hAddTwoLe b)
  have hgAddTwo : g + 2 ≤ G g := hAddTwoLe g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hPowLe (G g)
    nlinarith
  have hPowFiveLe : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := hPowLe _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le hIdLe 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := hCanMatch g
  have hdLeg : d ≤ g := by omega
  have hgRealLe : (g : ℝ) + 2 ≤ G g := by exact_mod_cast hgAddTwo
  refine ⟨(5 * G g) ^ 5, hPowFiveLe, exists_bounded_norm_linear_combination period_height_bounds hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast hdLeg
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono hdLeg
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end ArithmeticCore.V.Vojta.TransferCertificate

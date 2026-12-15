/- Reading edition
Recovers a point from its cross ratio with three distinct reference points and bounds its
height in terms of their heights and the cross ratio height.
-/

module

public import P.Consequences.C.CrossRatioSmallHeightCover
import P.Consequences.N.NormalizedNumberFieldHeights

public section

namespace ArithmeticResults.HyperellipticHeights

open StatementData ArithmeticResults.ConjugateSquareBounds

private lemma eq_of_cross_ratio {K : Type} [Field K] {a b c z : K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hInput5 : z ≠ c) :
    z = c + (c - b) / (crossRatio2 a b c z * ((a - b) / (a - c)) - 1) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have haLeC : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hRepresentation : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hcAux5 : z - c ≠ 0 := sub_ne_zero.mpr hInput5
  have hw : crossRatio2 a b c z * ((a - b) / (a - c)) - 1 = (c - b) / (z - c) := by
    unfold crossRatio2
    field_simp
    ring
  rw [hw, div_div_cancel₀ hRepresentation]
  ring

theorem height_le_cross_ratio_height : CrossRatioHeightBound := by
  intro K _ _ a b c z hab hac hbc hInput5
  set w := crossRatio2 a b c z
  set v := w * ((a - b) / (a - c))
  have hWitness := ht_mul_le w ((a - b) / (a - c))
  have hd := ht_div_le (a - b) (a - c)
  have hv1 : ht (v - 1) ≤ ht v + Real.log 2 := by
    simpa [ht_one] using ht_sub_le4 v 1
  have hq : ht ((c - b) / (v - 1)) ≤ ht (c - b) + ht (v - 1) := ht_div_le _ _
  have hz : ht z ≤ ht c + ht ((c - b) / (v - 1)) + Real.log 2 := by
    rw [eq_of_cross_ratio hab hac hbc hInput5]
    exact ht_add_le _ _
  have hab' := ht_sub_le4 a b
  have haLeC := ht_sub_le4 a c
  have hRepresentation := ht_sub_le4 c b
  have ha := ht_nonneg a
  have hb := ht_nonneg b
  have hc := ht_nonneg c
  have hlog := Real.log_two_lt_d9
  linarith

end ArithmeticResults.HyperellipticHeights

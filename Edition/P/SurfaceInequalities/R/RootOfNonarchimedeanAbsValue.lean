/- Reading edition
Shows a positive real power of a nonarchimedean absolute value is again an absolute value.
Taking the inverse exponent recovers an absolute value matching a finite place.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

namespace finite_place_normalization

def rpowAbsoluteValue (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) (s : ℝ) (hs : 0 < s) :
    AbsoluteValue Qbar ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (v.nonneg x) (v.nonneg y)
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    have h1 : v (x + y) ^ s ≤ (max (v x) (v y)) ^ s :=
      Real.rpow_le_rpow (v.nonneg _) (hWitness x y) hs.le
    have h2 : (max (v x) (v y)) ^ s ≤ v x ^ s + v y ^ s := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (v.nonneg x) s]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (v.nonneg y) s]
    exact h1.trans h2

theorem rpowAbsoluteValue_apply (v : AbsoluteValue Qbar ℝ) (hWitness : IsNonarchimedean v) (s : ℝ) (hs : 0 < s)
    (x : Qbar) : rpowAbsoluteValue v hWitness s hs x = v x ^ s := rfl

end finite_place_normalization

theorem finite_place_normalization : FinitePlaceNormalization2 := by
  intro F _ _ _ v l hA
  obtain ⟨hWitness, t, ht, hAt⟩ := hA
  refine ⟨finite_place_normalization.rpowAbsoluteValue v hWitness t⁻¹ (inv_pos.mpr ht), fun a => ?_, fun a => ?_⟩
  · rw [finite_place_normalization.rpowAbsoluteValue_apply, hAt a]
    exact Real.rpow_rpow_inv (AbsoluteValue.nonneg _ a) ht.ne'
  · rw [finite_place_normalization.rpowAbsoluteValue_apply]
    conv_lhs => rw [← Real.one_rpow t⁻¹]
    exact Real.rpow_le_rpow_iff (v.nonneg a) zero_le_one (inv_pos.mpr ht)

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

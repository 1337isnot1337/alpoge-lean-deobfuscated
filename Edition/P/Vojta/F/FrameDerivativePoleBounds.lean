/- Reading edition
Shows a frame coordinate X.x is neither constant nor zero. At each place, chooses a
uniformizer z and a derivation normalized on z that factors the frame derivation, with
X.K P equal to minus the place order of X.D z. Bounds the pole part of the canonical
divisor by twice the pole part of X.x (so X.K P < 0 forces a pole of X.x), and, for
nonzero f with X.D f nonzero, the pole part of X.D f by the positive part of X.K P plus
twice the pole part of f. Note: the input fields valMul2 and existence3 do not state
valuation multiplication or an existence claim here; the first supplies the normalized
derivation and the second rewrites the order of a product as a sum of orders. The name
upper_tail_zero_deriv_of_uniformizer overstates its conclusion, which is a disjunction.
-/

import P.Vojta.D.DerivationsAndPlaceOrders

noncomputable section
namespace ArithmeticCore.Vojta.DivisorSpaces
open ValuedFunctionFields PoleDegree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)

omit [IsCurveFunctionField k K] in
theorem frame_x_ne_const (X : Frame k K) : ∀ c : k, X.x ≠ algebraMap k K c := by
  intro c h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

omit [IsCurveFunctionField k K] in
theorem frame_x_ne_zero (X : Frame k K) : X.x ≠ 0 := by
  have := frame_x_ne_const X 0
  rwa [map_zero] at this

include L

theorem exists_local_uniformizer_derivation (X : Frame k K) (P : Place5 k K) : ∃ (z : K) (derivD : Derivation k K K),
    P.order3 z = 1 ∧ derivD z = 1 ∧ (∀ f, X.D f = X.D z * derivD f) ∧ X.K P = -P.order3 (X.D z) := by
  obtain ⟨z, hz⟩ := L.valNeZero k K P
  obtain ⟨derivD, hDz⟩ := L.valMul2 k K z (ne_const_of_order_one L hz)
  refine ⟨z, derivD, hz, hDz, fun f => ?_, L.valSub2 k K X P z hz⟩
  have h := L.valInv k K derivD X.D z hDz
  conv_lhs => rw [h]
  rw [Derivation.smul_apply, smul_eq_mul]

theorem ord_one2 (P : Place5 k K) : P.order3 (1 : K) = 0 := by
  have := L.valZero k K P 1 one_ne_zero
  rwa [map_one] at this

theorem canonical_pole_bound (X : Frame k K) (P : Place5 k K) :
    max 0 (-X.K P) ≤ 2 * max 0 (-P.order3 X.x) ∧ (X.K P < 0 → P.order3 X.x < 0) := by
  obtain ⟨z, derivD, hz, hDz, hDerivFactor, hK⟩ := exists_local_uniformizer_derivation L X P
  have h1 : X.D z * derivD X.x = 1 := by rw [← hDerivFactor]; exact X.hD
  have ha : X.D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : derivD X.x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := L.existence3 k K P _ _ ha hb
  rw [h1, ord_one2 L] at h2
  have hx := frame_x_ne_zero X
  by_cases h0 : 0 ≤ P.order3 X.x
  · have h3 := upper_tail_zero_deriv_of_uniformizer L hz derivD hDz (Or.inr h0 : P.OrderAtLeast3 0 X.x)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun h => absurd h (by omega)⟩
    simp only [max_def]; split_ifs <;> omega
  · have h3 := deriv_ge_order_sub_one L hz derivD hDz hx
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun _ => by omega⟩
    simp only [max_def]; split_ifs <;> omega

theorem deriv_pole_bound (X : Frame k K) (P : Place5 k K) {f : K} (hf : f ≠ 0) (hD : X.D f ≠ 0) :
    max 0 (-P.order3 (X.D f)) ≤ max 0 (X.K P) + 2 * max 0 (-P.order3 f) := by
  obtain ⟨z, derivD, hz, hDz, hDerivFactor, hK⟩ := exists_local_uniformizer_derivation L X P
  rw [hDerivFactor] at hD ⊢
  have ha : X.D z ≠ 0 := (mul_ne_zero_iff.mp hD).1
  have hb : derivD f ≠ 0 := (mul_ne_zero_iff.mp hD).2
  rw [L.existence3 k K P _ _ ha hb]
  by_cases h0 : 0 ≤ P.order3 f
  · have h3 := upper_tail_zero_deriv_of_uniformizer L hz derivD hDz (Or.inr h0 : P.OrderAtLeast3 0 f)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega
  · have h3 := deriv_ge_order_sub_one L hz derivD hDz hf
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega

end ArithmeticCore.Vojta.DivisorSpaces

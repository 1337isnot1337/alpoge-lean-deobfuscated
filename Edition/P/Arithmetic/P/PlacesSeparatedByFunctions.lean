/- Reading edition
Shows a discrete valuation ring contained in a proper valuation subring equals it, then
uses this to prove distinct places are separated by some function.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

private theorem dvr_eq_of_le_ne_top {K : Type} [Field K] {R S : ValuationSubring K}
    (hR : IsDiscreteValuationRing R) (hS : S ≠ ⊤) (h : R ≤ S) : R = S := by
  have hbot : ∀ (I : Ideal R) [I.IsPrime], I = ⊥ → R.ofPrime I = ⊤ := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_bot R
  have hmax : ∀ (I : Ideal R) [I.IsPrime], I = IsLocalRing.maximalIdeal R → R.ofPrime I = R := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_top R
  have hIdealNe : R.idealOfLE S h ≠ ⊥ := by
    intro h0
    apply hS
    rw [← ValuationSubring.ofPrime_idealOfLE R S h]
    exact hbot _ h0
  have hm : (R.idealOfLE S h).IsMaximal := IsPrime.to_maximal_ideal hIdealNe
  rw [← ValuationSubring.ofPrime_idealOfLE R S h]
  exact (hmax _ (IsLocalRing.eq_maximalIdeal hm)).symm

theorem places_separated_step : UniformizerOrderCriterion := by
  intro hD hM hR k F _ _ _ _ P Q hPQ
  have hle : ¬ Q.R ≤ P.R := fun h =>
    hPQ (Place5.ext_of_valuation_subring_eq (dvr_eq_of_le_ne_top (hD k F Q) P.ne_top h).symm)
  obtain ⟨b, hbMem, hbNotMem⟩ := SetLike.not_le_iff_exists.mp hle
  have hbNeZero : b ≠ 0 := fun h => hbNotMem (h ▸ P.R.zero_mem)
  have hPb : P.order3 b < 0 := by
    have h1 : ¬ P.OrderAtLeast3 0 b := fun h => hbNotMem ((hR k F P b).mpr h)
    unfold Place5.OrderAtLeast3 at h1
    push Not at h1
    exact h1.2
  have hQb : 0 ≤ Q.order3 b := ((hR k F Q b).mp hbMem).resolve_left hbNeZero
  refine ⟨b⁻¹, inv_ne_zero hbNeZero, ?_, ?_⟩
  · rw [P.valuation_order_inv hM hbNeZero]
    omega
  · rw [Q.valuation_order_inv hM hbNeZero]
    omega

end ArithmeticCore.ValuedFunctionFields

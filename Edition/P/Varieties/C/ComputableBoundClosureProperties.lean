/- Reading edition
Establishes closure properties of computable bounding functions, using that sums and
products of computable functions are computable, to obtain the required computable growth
estimates.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.A.AbsoluteValueProductExpansionBounds
set_option autoImplicit false

namespace ProjectiveVarieties2.E
open ProductExpansionNormBounds

theorem computable_bound_closure : DirectionsIncluded → ArithmeticToolkit → NonarchFrameBound := fun _ e => by
  have ad := fun {f g} a b => ((e.addClosure f g).2 a b).1
  have mu := fun {f g} a b => ((e.addClosure f g).2 a b).2.1
  have hProj := fun {f g} a b => ((e.addClosure f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)), mu ((e.addClosure _ _).2 i i).2.2.2
    (mu (hProj (ad i (.const 1)) i) (ad (mu (mu i i) (hProj (ad (ad i i) (.const 2)) i)) (.const 1))), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  intro k T p q h m K _ _ y τ z t π w v hAuxInput o s _ hV
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have nm := pow_mul_le_factorial_mul_of_sum_le s
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = c at d nm ⊢
  have hW0LeOne : w 0 ≤ 1 := by simp
  refine ⟨fun hHeightBound50 Λ hLatticeMem hl => ⟨fun hw => ?_, fun hw => ?_⟩, fun hHeightBound50 hw c1 hy hl => ?_⟩
  · obtain ⟨j, hj⟩ := (e.valuationCriterion _ _ K k h _ _ _ w hHeightBound50 fun _ => hW0LeOne).2 hw
    refine (weighted_product_le (hV j) (fun L => (one_mul _).symm.trans_le (mul_le_of_le_mul_invOrOne (Nat.cast_nonneg _) (hj (o, L) hW0LeOne))) hl).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hLatticeMem) m))
    rw [Fintype.card_unique]
    exact_mod_cast nm
  · obtain ⟨j, hj⟩ := (e.valuationCriterion _ _ K k h _ _ _ w hHeightBound50 fun _ => hW0LeOne).1 hw
    rw [← mul_assoc]
    refine nonarch_weighted_product_le hw (hV j) (zero_le_one.trans hLatticeMem) (fun L => ?_) fun i l => .inr (hl i l)
    rw [mul_assoc, map_mul]
    exact mul_le_of_le_mul_invOrOne zero_le_one (((nonarch_le_of_dvd hw d).trans (hj (o, L) hW0LeOne)).trans_eq (one_mul _).symm)
  · obtain ⟨j, hj⟩ := (e.valuationCriterion _ _ K k h _ _ _ w hHeightBound50 hy).1 hw
    have one := fun u => (c1.ge.trans (nonarch_le_of_dvd hw d)).trans (hj u hW0LeOne)
    refine (nonarch_weighted_product_le hw (hV j) zero_le_one (fun L => (one_mul _).symm.trans_le
      (mul_le_of_le_mul_invOrOne zero_le_one ((one (.inl (o, L))).trans_eq (one_mul _).symm))) fun i l => ?_).trans_eq (one_pow m)
    refine or_iff_not_imp_left.2 fun n => hl i l ?_
    have a : 1 ≤ w (guardByZero (t j l) (z l)) := one (.inr (.inl l))
    have b : 1 ≤ w (guardByZero (t j l) (z l)⁻¹) := one (.inr (.inr l))
    simp only [guardByZero, n, if_false, map_inv₀] at a b
    exact le_antisymm ((one_le_inv₀ (one_pos.trans_le a)).1 b) a

end ProjectiveVarieties2.E

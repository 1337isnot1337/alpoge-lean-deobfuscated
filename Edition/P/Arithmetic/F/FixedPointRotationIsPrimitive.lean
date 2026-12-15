/- Reading edition
Proves that a finite-order automorphism fixing a place acts on its uniformizer by a
primitive root of unity of exact order, using that a trivial rotation forces the
automorphism to be the identity.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

namespace MonodromyProof

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem nonempty_frame6 (hC : FunctionFieldInputs) : Nonempty (Frame L K) := by
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := L) (F := K)
  obtain ⟨D, hD⟩ := hC.valMul2 L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem fixed_and_multiplier_pow (hGroupAction2 : PullbackActionLaws) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : Place5 L K) (hP : act2 ψ P = P) (n : ℕ) :
    act2 (ψ ^ n) P = P ∧ localMultiplier (ψ ^ n) P = localMultiplier ψ P ^ n := by
  obtain ⟨h1, -, hm⟩ := hGroupAction2 L K X
  have hfix : ∀ n : ℕ, act2 (ψ ^ n) P = P := fun n => by
    rw [((hm ψ ψ).2.2.1 n).1]; exact Function.iterate_fixed hP n
  refine ⟨hfix n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (h1 P).2
  | succ n ih =>
    rw [pow_succ', ((hm ψ (ψ ^ n)).2.2.2.2.2.2 P hP).2.2 (hfix n), ih, pow_succ']

theorem eq_one_of_fixed_multiplier_one (hC : FunctionFieldInputs) (hGroupAction2 : PullbackActionLaws) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : Place5 L K)
    (hfin : IsOfFinOrder ψ) (hP : act2 ψ P = P) (hr : localMultiplier ψ P = 1) : ψ = 1 := by
  have := IsCurveFunctionField.charZero3 (k := L) (F := K)
  obtain ⟨-, -, hm⟩ := hGroupAction2 L K X
  by_contra hNonzero
  obtain ⟨f, hf⟩ : ∃ f, ψ f ≠ f := not_forall.1 fun h => hNonzero (AlgEquiv.ext h)
  have h0 : ψ f - f ≠ 0 := sub_ne_zero.2 hf
  have hm0 : 0 < orderOf ψ := hfin.orderOf_pos
  have hsum : ∑ i ∈ range (orderOf ψ), (ψ ^ i) (ψ f - f) = 0 := by
    have h1 : ∀ i, (ψ ^ i) (ψ f - f) = (ψ ^ (i + 1)) f - (ψ ^ i) f := fun i => by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => (ψ ^ i) f),
      pow_orderOf_eq_one, pow_zero, AlgEquiv.one_apply, sub_self]
  have hu : ∀ i, P.OrderAtLeast3 1 ((ψ ^ i) (ψ f - f) / (ψ f - f) - 1) := by
    intro i
    obtain ⟨hfx, hri⟩ := fixed_and_multiplier_pow hGroupAction2 X ψ P hP i
    obtain ⟨ho, hOrbit⟩ := ((hm (ψ ^ i) 1).2.2.2.2.2.2 P hfx).1 _ h0
    rw [hri, hr, one_pow, one_zpow] at hOrbit
    have hg : P.OrderAtLeast3 0 ((ψ ^ i) (ψ f - f) / (ψ f - f)) := Or.inr ho.symm.le
    have h2 := P.sub_val_upperTail hC.valMul hg
    rwa [hOrbit, map_one] at h2
  have hSumEq := P.bounded_sum27 hC.dualSpan (range (orderOf ψ)) 1 _ fun i _ => hu i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, zero_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at hSumEq
  have h5 : (-(orderOf ψ : L)) = 0 :=
    P.eq_zero_of_const_upperTail_one hC.valZero (by rw [map_neg, map_natCast]; exact hSumEq)
  have hOrderZero : (orderOf ψ : L) = 0 := neg_eq_zero.1 h5
  exact hm0.ne' (by exact_mod_cast hOrderZero)

end MonodromyProof

theorem monodromy_primitive_root_holds : MonodromyGoal := by
  intro hC hGroupAction2 L K _ _ _ _ φ P hfin hP
  obtain ⟨X⟩ := MonodromyProof.nonempty_frame6 (L := L) (K := K) hC
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← (MonodromyProof.fixed_and_multiplier_pow hGroupAction2 X φ P hP _).2, pow_orderOf_eq_one]
    exact ((hGroupAction2 L K X).1 P).2
  · rw [← (MonodromyProof.fixed_and_multiplier_pow hGroupAction2 X φ P hP l).2] at hl
    exact orderOf_dvd_of_pow_eq_one
      (MonodromyProof.eq_one_of_fixed_multiplier_one hC hGroupAction2 X (φ ^ l) P hfin.pow (MonodromyProof.fixed_and_multiplier_pow hGroupAction2 X φ P hP l).1 hl)

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

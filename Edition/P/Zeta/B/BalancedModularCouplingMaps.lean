/- Reading edition
Defines a piecewise modular coupling map and its coordinatewise tuple version, proves
constant fiber cardinality and balancedness, and evaluates coordinate reduction on integer
lifts along a basis.
-/

module
public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.ZeroEstimates.B.BalancedDigitSplittingAndLifts
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.BalancedCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.KernelSplitting

section ModularArith
variable {q m : ℕ} [NeZero q] [NeZero m]

def encodeOrFallback (p : (ZMod m × Fin (q / m)) × ZMod q) : ZMod q :=
  if p.2.val < q / m * m then combineDigit p.1 else p.2

theorem card_fiber_eq_div_mul (c : ZMod q) :
    Fintype.card {p // encodeOrFallback (q := q) (m := m) p = c} = q / m * m := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
  have hT : ∀ y : ZMod q, (∑ s : ZMod m × Fin (q / m), if encodeOrFallback (s, y) = c then 1 else 0) =
      (if y.val < q / m * m then (if c.val < q / m * m then 1 else 0) else 0) +
        (if y = c then (if c.val < q / m * m then 0 else q / m * m) else 0) := by
    intro y
    by_cases h : y.val < q / m * m
    · have hyc : y = c → c.val < q / m * m := fun e => e ▸ h
      simp only [encodeOrFallback, h, ite_true]
      by_cases hc : c.val < q / m * m
      · have hs : ∀ s : ZMod m × Fin (q / m),
            (combineDigit s = c) ↔ (((c.val : ZMod m), (⟨c.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hc⟩ :
              Fin (q / m))) = s) :=
          fun s => eq_comm.trans (split_eq_iff_eq_combine hc s).symm
        simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc]
        split_ifs <;> simp
      · have hs : ∀ s : ZMod m × Fin (q / m), combineDigit s ≠ c := by
          rintro s rfl; exact hc (by rw [val_combineDigit]; exact combineDigit_lt s)
        have hYNeC : y ≠ c := fun e => hc (e ▸ h)
        simp [hs, hc, hYNeC]
    · simp only [encodeOrFallback, h, ite_false]
      by_cases hyc : y = c
      · subst hyc
        simp only [h, ite_false, ite_true, zero_add]
        simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp [hyc]
  rw [Finset.sum_congr rfl fun y _ => hT y, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true]
  by_cases hc : c.val < q / m * m
  · simp only [hc, ite_true, Finset.sum_boole, Nat.cast_id, add_zero]
    have hl : (Finset.univ.filter fun y : ZMod q => y.val < q / m * m).card = q / m * m := by
      rw [← Fintype.card_subtype]; exact card_lowRange
    simpa using hl
  · simp [hc]

def tupleCouplingMap {D : Type} (p : (D → ZMod m × Fin (q / m)) × (D → ZMod q)) : D → ZMod q :=
  fun j => encodeOrFallback (p.1 j, p.2 j)

theorem tupleCouplingMap_isBalanced {D : Type} [Fintype D] [DecidableEq D] : isBalancedMap (tupleCouplingMap (q := q) (m := m) (D := D)) := by
  intro c
  let e : {p // tupleCouplingMap (q := q) (m := m) p = c} ≃
      ((j : D) → {r : (ZMod m × Fin (q / m)) × ZMod q // encodeOrFallback r = c j}) :=
    { toFun := fun p j => ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
      invFun := fun r => ⟨(fun j => (r j).1.1, fun j => (r j).1.2), funext fun j => (r j).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_fiber_eq_div_mul, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow, ← mul_pow]
  ring

end ModularArith

theorem coordReduce_integerLift2 {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) (a : ℕ) {q : ℕ}
    (x : ResidueVector D q) : coordReduce b a (lift2 b x) = fun j => (((x j).val : ℕ) : ZMod a) := by
  funext j
  simp only [coordReduce, ZeroEstimates.Field.lift2, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp

end ZetaTheory.ZeroDensityData2.BalancedCoupling

end

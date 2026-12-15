/- Reading edition
Decomposes the integer lift of a residue tuple modulo a product into the lift of its low
residues plus the first factor times the lift of its high residues.
-/

module
public import P.ZeroEstimates.M.MixedRadixResidueSplitting

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.Quantitative2.GoodPointAssembly
open AuxiliaryTheory PrimeCoordinates ZeroEstimates.Field

theorem integerLift_eq_low_add_mul_high {O : Type} [CommRing O] {D : Type} [Fintype D] {targetModulus v' q : ℕ} [NeZero targetModulus] [NeZero v']
    [NeZero q] (hq : q = targetModulus * v') (b : Module.Basis D ℤ O) (x : ResidueVector D q) :
    lift2 b x = lift2 b (reduceCoords targetModulus x) + (targetModulus : O) * lift2 b (highResidues targetModulus v' x) := by
  classical
  simp only [lift2, reduceCoords, highResidues, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlt : (x c).val / targetModulus < v' := by
    have h1 : (x c).val < targetModulus * v' := lt_of_lt_of_eq (ZMod.val_lt (x c)) hq
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_neZero targetModulus)]
    exact lt_of_lt_of_eq h1 (mul_comm _ _)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hn : (((x c).val : ℕ) : O) = (((x c).val % targetModulus : ℕ) : O) + (targetModulus : O) * (((x c).val / targetModulus : ℕ) : O) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  simp only [zsmul_eq_mul, Int.cast_natCast]
  rw [hn]
  ring

end ZeroEstimates.Field.Quantitative2.GoodPointAssembly

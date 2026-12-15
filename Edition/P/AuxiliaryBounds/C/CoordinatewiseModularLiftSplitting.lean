/- Reading edition
Splits modular coordinate vectors into independent remainders and quotients under
nondegeneracy and expresses their integer lift as the remainder lift plus a basis
correction.
-/

module
public import P.AuxiliaryBounds.M.ModularDigitSplittingAndOrthogonality
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.R.ResidueApproximationOfLatticeDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.PrimeCoordinates.FiniteProbability ZeroEstimates.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def remainderQuotientEquiv (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : ResidueVector D (Ω * v) ≃ ResidueVector D Ω × (D → Fin v) where
  toFun x := (fun j => (ZeroEstimates.remainderQuotientEquiv Ω v (x j)).1, fun j => (ZeroEstimates.remainderQuotientEquiv Ω v (x j)).2)
  invFun p := fun j => (ZeroEstimates.remainderQuotientEquiv Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem quotient_val_eq_cell_code (x : ResidueVector D (Ω * v)) (j : D) :
    ((remainderQuotientEquiv D Ω v x).2 j).val = coordinateQuotient2 Ω x j := rfl

theorem nondegenerate_indep_remainder_quotient {X : SampleDomain → ResidueVector D (Ω * v)} (hX : Uniform2 X) :
    Uniform2 (fun ω => (remainderQuotientEquiv D Ω v (X ω)).1) ∧ Uniform2 (fun ω => (remainderQuotientEquiv D Ω v (X ω)).2) ∧
      Indep (fun ω => (remainderQuotientEquiv D Ω v (X ω)).1) (fun ω => (remainderQuotientEquiv D Ω v (X ω)).2) :=
  nondegenerate_pair_iff.mp (nondegenerate_comp_equiv hX (remainderQuotientEquiv D Ω v))

theorem integer_lift_eq_remainder_add_sum {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : ResidueVector D (Ω * v)) :
    lift2 b x = lift2 b (remainderQuotientEquiv D Ω v x).1 + ∑ c, (((Ω * ((remainderQuotientEquiv D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold lift2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_smul]
  congr 1
  show (((x c).val : ℕ) : ℤ) = (((((x c).val % Ω : ℕ) : ZMod Ω).val : ℕ) : ℤ) + ((Ω * ((x c).val / Ω) : ℕ) : ℤ)
  rw [ZMod.val_natCast, Nat.mod_mod]
  exact_mod_cast (Nat.mod_add_div _ _).symm

end Cube

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem gram_partition_cone_eq_zero (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Γ : Type} {Z : SampleDomain → Γ} (hIndepPairZ : Indep E Z) :
    pairing2 (partitionValue (w.A.res P) Z) (w.toBase5.cone2 P n a E) = 0 :=
  w.toBase5.gram_partition_cone_eq_zero P ha hE hIndepPairZ

end Setup2

end ZeroEstimates.Field.Quantitative2

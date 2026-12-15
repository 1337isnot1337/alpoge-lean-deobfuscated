/- Reading edition
Factors the top modulus into complementary prime powers and proves that the lifted matrix
construction reduces to the prescribed matrix action.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.R.ResidueFamilyShearTransform

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli.DigitEncoding

theorem cast_val_eq_castHom_of_dvd {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) a := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem prime_pow_dvd_top (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r ∣ E.top :=
  pow_dvd_pow _ hr

theorem top_eq_prime_pow_mul_complement (E : ZeroDensityData2 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.top = E.P ^ r * E.complementModulus r := by
  unfold ZeroDensityData2.top ZeroDensityData2.complementModulus
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem lifted_matrix_reduction_eq (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {copyCount3 multiplicity2 : ι → ℕ} [∀ i, NeZero (copyCount3 i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i))
    (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ copyCount3 i) (i : ι) :
    E.upper_companion r (shiftByMatrix E G (hGApprox E G r D H) (fun l => subCastVal (X l) (D l)) i) = E.matrixCombine G r X i := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [ShearTransform.reduction_apply_eq_nat_cast, cast_val_eq_castHom_of_dvd (prime_pow_dvd_top E hr)]
  simp only [shiftByMatrix, hGApprox, subCastVal, map_add, map_sum, map_mul, map_intCast, Nat.cast_add, Nat.cast_mul]
  simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx : ∀ l, ((((X l o j - (((D l o j).val : ℕ) : ZMod (copyCount3 l))).val : ℕ) : ZMod (E.P ^ r))) =
      E.upper_companion r (X l) o j - E.upper_companion r (D l) o j := by
    intro l
    rw [cast_val_eq_castHom_of_dvd (hX l), map_sub, map_natCast, ShearTransform.reduction_apply_eq_nat_cast, ShearTransform.reduction_apply_eq_nat_cast,
      cast_val_eq_castHom_of_dvd (hX l)]
  simp only [hx, ZeroDensityData2.matrixCombine, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Moduli.DigitEncoding

end ZetaTheory.ZeroDensityData2

end

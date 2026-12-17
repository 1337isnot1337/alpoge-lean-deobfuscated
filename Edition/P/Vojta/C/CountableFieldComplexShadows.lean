/- Reading edition
For a field `L` with `#L ≤ ℵ₀`, `card_closure_eq_complex` shows
`#(AlgebraicClosureOfRationalFunctions L) = #ℂ`, where `AlgebraicClosureOfRationalFunctions
L` is the algebraic closure of the fraction field of `MvPolynomial ℂ L`, the polynomial ring
over ℂ in variables indexed by the countable type `L`. A helper lemma shows evaluation of an
integer polynomial commutes with applying a ring homomorphism to the values.
`exists_complex_shadow` then shows that for a countable index type and a characteristic-zero
field, every tuple admits a complex tuple with `MutuallyComparable` integer polynomial
relations.
-/

import P.Vojta.A.AlgebraicTransferOfInterleavedSolutions
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
noncomputable section
namespace ArithmeticCore.Vojta
namespace ComplexShadow
open MvPolynomial Cardinal

abbrev AlgebraicClosureOfRationalFunctions (L : Type) [Field L] : Type := AlgebraicClosure (FractionRing (MvPolynomial ℂ L))

theorem card_closure_eq_complex (L : Type) [Field L] (hL : #L ≤ ℵ₀) : #(AlgebraicClosureOfRationalFunctions L) = #ℂ := by
  have hC : ℵ₀ ≤ #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_le_continuum
  have hA : #(MvPolynomial ℂ L) ≤ #ℂ := by
    refine MvPolynomial.cardinalMk_le_max.trans ?_
    exact sup_le (sup_le (hL.trans hC) le_rfl) hC
  have hF : #(FractionRing (MvPolynomial ℂ L)) ≤ #ℂ := by
    have hs := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ℂ L))
      (S := FractionRing (MvPolynomial ℂ L))
    refine (Cardinal.mk_le_of_surjective hs).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    refine (mul_le_mul' hA ((Cardinal.mk_subtype_le _).trans hA)).trans ?_
    rw [Cardinal.mul_eq_self hC]
  have hle : #(AlgebraicClosureOfRationalFunctions L) ≤ #ℂ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing (MvPolynomial ℂ L)) (AlgebraicClosureOfRationalFunctions L)).trans (max_le hF hC)
  have hComplexCardLe : #ℂ ≤ #(AlgebraicClosureOfRationalFunctions L) := by
    refine Cardinal.mk_le_of_injective (f := fun c : ℂ => algebraMap (FractionRing (MvPolynomial ℂ L)) (AlgebraicClosureOfRationalFunctions L)
      (algebraMap (MvPolynomial ℂ L) _ (X c))) ?_
    intro a b h
    exact MvPolynomial.X_injective (IsFractionRing.injective _ (FractionRing (MvPolynomial ℂ L))
      ((algebraMap _ (AlgebraicClosureOfRationalFunctions L)).injective h))
  exact le_antisymm hle hComplexCardLe

theorem map_aeval_int {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : ι → R) (p : MvPolynomial ι ℤ) :
    f (aeval a p) = aeval (fun i => f (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem exists_complex_shadow (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) :
    ∃ x' : ι → ℂ, MutuallyComparable x x' := by
  have hL : #(IntermediateField.adjoin ℚ (Set.range x)) ≤ ℵ₀ := by
    have : Countable (Set.range x) := (Set.countable_range x).to_subtype
    refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans ?_
    exact sup_le (sup_le Cardinal.mkRat.le Cardinal.mk_le_aleph0) le_rfl
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let j : L →+* AlgebraicClosureOfRationalFunctions L := (algebraMap (FractionRing (MvPolynomial ℂ L)) (AlgebraicClosureOfRationalFunctions L)).comp
    ((algebraMap (MvPolynomial ℂ L) (FractionRing (MvPolynomial ℂ L))).comp C)
  have : CharZero (AlgebraicClosureOfRationalFunctions L) := ⟨fun a b h => by
    have h1 : j (a : L) = j (b : L) := by simpa only [map_natCast] using h
    have h2 := congrArg (fun z : L => (z : k)) (j.injective h1)
    simpa using h2⟩
  have hcard := card_closure_eq_complex L hL
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := AlgebraicClosureOfRationalFunctions L) (L := ℂ)
    (by rw [hcard, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) (Cardinal.eq.mp hcard)
  let σ : L →+* ℂ := e.toRingHom.comp j
  let a : ι → L := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨fun i => σ (a i), fun p => ?_⟩
  have e1 : ((aeval a p : L) : k) = aeval x p := map_aeval_int (IntermediateField.val L).toRingHom a p
  rw [← e1, ← map_aeval_int σ, map_eq_zero_iff σ σ.injective, ZeroMemClass.coe_eq_zero]

end ComplexShadow
end ArithmeticCore.Vojta

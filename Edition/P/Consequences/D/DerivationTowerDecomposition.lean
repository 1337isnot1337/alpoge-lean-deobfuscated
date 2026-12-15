/- Reading edition
Decomposes any derivation on a field extension tower along a finite transcendence basis of
the intermediate field into lifted derivations from the intermediate field plus a relative
vertical derivation.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialDescentStatement

private theorem derivation_finset_sum_apply {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (t : Finset ι) (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem exists_deriv_decomp_over_basis {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] [CharZero E] {m : ℕ} {y : Fin m → C} (hy : IsTranscendenceBasis E y)
    (D : Derivation E K K) :
    ∃ (Dc : Fin m → Derivation E C C) (Datum2 : Fin m → Derivation E K K) (v : Derivation C K K),
      (∀ i f, Datum2 i (algebraMap C K f) = algebraMap C K (Dc i f)) ∧
        ∀ x, D x = ∑ i, D (algebraMap C K (y i)) * Datum2 i x + v x := by
  classical
  choose Dc hDAux2 using fun i : Fin m => FieldDerivations.exists_derivation_of_independent (K := C) hy.1
    fun j => if i = j then (1 : C) else 0
  choose Datum2 hDNe using fun i => FieldDerivations.exists_derivation_extension (K := K) (Dc i)
  set D_one_pos : Derivation E K K := D - ∑ i, D (algebraMap C K (y i)) • Datum2 i with hD0
  have hCompZero : ∀ j, D_one_pos.compAlgebraMap C (y j) = 0 := by
    intro j
    simp [hD0, Derivation.compAlgebraMap_apply, derivation_finset_sum_apply, hDNe, hDAux2]
  have hConstantsZero : ∀ f, D_one_pos (algebraMap C K f) = 0 := fun f => by
    have := FieldDerivations.derivation_zero_of_algebraic_adjoin (D_one_pos.compAlgebraMap C) (S := Set.range y)
      (by rintro _ ⟨j, rfl⟩; exact hCompZero j) (hy.isAlgebraic_field.isAlgebraic f)
    simpa [Derivation.compAlgebraMap_apply] using this
  obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes D_one_pos hConstantsZero
  refine ⟨Dc, Datum2, v, hDNe, fun x => ?_⟩
  rw [hWitness, hD0]
  simp [Derivation.coe_sub, derivation_finset_sum_apply, smul_eq_mul]

end ArithmeticResults.LogCotangent2.DifferentialDescentStatement

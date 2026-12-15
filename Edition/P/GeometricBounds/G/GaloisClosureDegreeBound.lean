/- Reading edition
Shows that adjoining a finite root-closed set of algebraic elements of degree at most s
yields a finite Galois extension of degree at most s to the power of the set size.
-/

import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone.GaloisAdjoinBounds
open MvPolynomial Module ArithmeticCore.V.Vojta CombinedExplicitBoundsForm IntermediateField

private theorem finrank_adjoin_insert_le {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (S : Set Ω)
    [FiniteDimensional F (adjoin F S)] (a : Ω) (ha : IsIntegral F a) :
    finrank F (adjoin F (insert a S)) ≤ finrank F (adjoin F S) * (minpoly F a).natDegree := by
  have hK : IsIntegral (adjoin F S) a := ha.tower_top
  have : FiniteDimensional (adjoin F S) (adjoin (adjoin F S) {a}) := adjoin.finiteDimensional hK
  have : Module.Free (adjoin F S) (adjoin (adjoin F S) {a}) := Module.Free.of_divisionRing _ _
  have h1 : adjoin F (insert a S) = (adjoin (adjoin F S) {a}).restrictScalars F := by
    rw [adjoin_adjoin_left, Set.union_singleton]
  rw [h1]
  have h2 : finrank F ((adjoin (adjoin F S) {a}).restrictScalars F) =
      finrank F (adjoin F S) * finrank (adjoin F S) (adjoin (adjoin F S) {a}) :=
    (Module.finrank_mul_finrank F (adjoin F S) (adjoin (adjoin F S) {a})).symm
  rw [h2]
  apply Nat.mul_le_mul_left
  rw [adjoin.finrank hK]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F (adjoin F S) a)
      (Polynomial.map_ne_zero (minpoly.ne_zero ha)) |>.trans (Polynomial.natDegree_map_le)

private theorem finite_dimensional_adjoin_and_finrank_le {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (s : ℕ) (V : Set Ω)
    (hV : V.Finite) (hint : ∀ v ∈ V, IsIntegral F v ∧ (minpoly F v).natDegree ≤ s) :
    FiniteDimensional F (adjoin F V) ∧ finrank F (adjoin F V) ≤ s ^ V.ncard := by
  induction V, hV using Set.Finite.induction_on with
  | empty => rw [adjoin_empty]; exact ⟨inferInstance, by simp⟩
  | @insert a S haS hS ih =>
    obtain ⟨hfin, hle⟩ := ih fun v hWitness => hint v (Set.mem_insert_of_mem a hWitness)
    obtain ⟨ha, hDegLe90⟩ := hint a (Set.mem_insert a S)
    have : Finite (insert a S : Set Ω) := (hS.insert a).to_subtype
    refine ⟨finiteDimensional_adjoin fun v hWitness => (hint v hWitness).1, ?_⟩
    rw [Set.ncard_insert_of_notMem haS hS, pow_succ]
    exact (finrank_adjoin_insert_le S a ha).trans (Nat.mul_le_mul hle hDegLe90)

theorem adjoin_root_closed_galois_finrank_le {F Ω : Type} [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (V : Set Ω) (hV : V.Finite) (s : ℕ)
    (hAlgebraic35 : ∀ v ∈ V, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ V) :
    FiniteDimensional F (IntermediateField.adjoin F V) ∧ IsGalois F (IntermediateField.adjoin F V) ∧
      finrank F (IntermediateField.adjoin F V) ≤ s ^ V.ncard := by
  have hint : ∀ v ∈ V, IsIntegral F v := fun v hWitness => by
    obtain ⟨q, hq, -, hqv, -⟩ := hAlgebraic35 v hWitness
    exact (isAlgebraic_iff_isIntegral).1 ⟨q, hq, hqv⟩
  obtain ⟨hfin, hle⟩ := finite_dimensional_adjoin_and_finrank_le s V hV fun v hWitness => by
    obtain ⟨q, hq, hDegLe90, hqv, -⟩ := hAlgebraic35 v hWitness
    exact ⟨hint v hWitness, (Polynomial.natDegree_le_of_dvd (minpoly.dvd F v hqv) hq).trans hDegLe90⟩
  refine ⟨hfin, ?_, hle⟩
  classical
  set p : Polynomial F := ∏ v ∈ hV.toFinset, minpoly F v with hp
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun v hWitness => minpoly.ne_zero (hint v (hV.mem_toFinset.1 hWitness))
  have hRootSet : p.rootSet Ω = V := by
    ext y
    rw [Polynomial.mem_rootSet_of_ne hp0, hp, map_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨v, hWitness, hyv⟩
      obtain ⟨q, -, -, hqv, hqSpec⟩ := hAlgebraic35 v (hV.mem_toFinset.1 hWitness)
      exact hqSpec y (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd F v hqv) hyv)
    · intro hy
      exact ⟨y, hV.mem_toFinset.2 hy, minpoly.aeval F y⟩
  have hsplit : (p.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hsplit
  have : Normal F (adjoin F (p.rootSet Ω)) := Normal.of_isSplittingField p
  rw [← hRootSet]
  have : FiniteDimensional F (adjoin F (p.rootSet Ω)) := by rw [hRootSet]; exact hfin
  have : Algebra.IsSeparable F (adjoin F (p.rootSet Ω)) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

end ArithmeticCore.MilnorWood2.Cone.GaloisAdjoinBounds

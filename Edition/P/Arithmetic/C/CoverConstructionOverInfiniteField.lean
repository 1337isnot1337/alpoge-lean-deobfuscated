/- Reading edition
Proves the cover statement by first showing the constant field is infinite and then
building the required covering data from additive bounds and homogenized monic relations.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem cover_construction_holds : SectionProductStep := by
  intro cl hK k F _ _ _ _ X A B M hAddBound hbase hHomogMonic f hf
  have hinf : Infinite k := by
    have := (‹IsCurveFunctionField k F›).charZero3
    exact Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Infinite (Place5 k F) := cl.liftExt k F
  obtain ⟨P0⟩ : Nonempty (Place5 k F) := inferInstance
  obtain ⟨s, hsMem, hs0, -⟩ := hbase P0
  have hsA := hAddBound hsMem
  have hFinite : {P : Place5 k F | P.order3 s + A P ≠ 0}.Finite := by
    refine ((cl.finiteSupport2 k F s hs0).union A.support.finite_toSet).subset fun P hP => ?_
    simp only [Set.mem_setOf_eq] at hP
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h
    obtain ⟨h1, h2⟩ := h
    exact hP (by omega)
  let p : Option (Place5 k F) → Submodule k M := fun i =>
    i.elim ⊥ fun P => (riemannRochSpace2 k (A - Finsupp.single P 1)).comap M.subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (_ | P)
    · intro h
      have hmem : (⟨s, hsMem⟩ : M) ∈ p none := by
        rw [h]
        exact Submodule.mem_top
      change (⟨s, hsMem⟩ : M) ∈ (⊥ : Submodule k M) at hmem
      rw [Submodule.mem_bot] at hmem
      exact hs0 (congrArg Subtype.val hmem)
    · intro h
      obtain ⟨s', hsPrimeMem3, hsPrimeNe, hsPrimeSpec⟩ := hbase P
      have hmem : (⟨s', hsPrimeMem3⟩ : M) ∈ p (some P) := by
        rw [h]
        exact Submodule.mem_top
      change s' ∈ riemannRochSpace2 k (A - Finsupp.single P 1) at hmem
      rw [cl.spaceMono] at hmem
      have h1 := (P.upperTail_iff_of_ne_zero hsPrimeNe).1 (hmem P)
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h1
      omega
  have hcard : (((insert none (hFinite.toFinset.map Function.Embedding.some)).card : ℕ) : ℕ∞) < ENat.card k := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.coe_lt_top _
  obtain ⟨t, -, ht⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt _ p hp hcard)
  have ht' : ∀ i ∈ insert none (hFinite.toFinset.map Function.Embedding.some), t ∉ p i :=
    fun i hi hti => ht (Set.mem_iUnion₂.2 ⟨i, hi, hti⟩)
  have htNe : (t : F) ≠ 0 := by
    intro h0
    apply ht' none (Finset.mem_insert_self _ _)
    change t ∈ (⊥ : Submodule k M)
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  have htA := hAddBound t.2
  have hEitherZero : ∀ P : Place5 k F, P.order3 s + A P = 0 ∨ P.order3 (t : F) + A P = 0 := by
    intro P
    by_cases hP : P.order3 s + A P = 0
    · exact Or.inl hP
    right
    have hPMem : P ∈ hFinite.toFinset := hFinite.mem_toFinset.2 hP
    have hn : (t : F) ∉ riemannRochSpace2 k (A - Finsupp.single P 1) := fun hmem => ht' (some P)
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hPMem)) hmem
    rw [cl.spaceMono] at hn
    obtain ⟨Q, hQ⟩ := not_forall.1 hn
    have htAEq := htA
    rw [cl.spaceMono] at htAEq
    have hQP : Q = P := by
      by_contra hNonzero
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm hNonzero] using htAEq Q
    subst hQP
    have h1 := (Q.upperTail_iff_of_ne_zero htNe).1 (htAEq Q)
    have h2 : ¬ (-((A - Finsupp.single Q 1 : Divisor2 k F) Q) ≤ Q.order3 (t : F)) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  obtain ⟨u, hu, v, hvMem, rfl⟩ := cl.diffWeights k F A B s t hsA htA hs0 htNe hEitherZero hHomogMonic f hf
  exact Submodule.add_mem _ (Submodule.mul_mem_mul hsMem hu) (Submodule.mul_mem_mul t.2 hvMem)

end ArithmeticCore.ValuedFunctionFields.riemannRoch

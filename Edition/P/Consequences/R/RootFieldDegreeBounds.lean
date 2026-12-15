/- Reading edition
Bounds the degree of fields obtained by adjoining roots of polynomials, giving a factorial
bound for all roots, and combines a twelfth-root adjunction with cubic roots to obtain a
factor 72 bound.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open Polynomial Module

namespace CubicRootFieldBound

theorem exists_root_field_degree_bound (M : IntermediateField ℚ AlgebraicNumbers2) [FiniteDimensional ℚ M]
    (g : AlgebraicNumbers2[X]) (hg : g ≠ 0) (hc : ∀ i, g.coeff i ∈ M) (r : AlgebraicNumbers2) (hr : g.IsRoot r) :
    ∃ M' : IntermediateField ℚ AlgebraicNumbers2, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ g.natDegree * finrank ℚ M ∧ r ∈ M' := by
  obtain ⟨g', hg'⟩ : g ∈ Polynomial.lifts (algebraMap M AlgebraicNumbers2) :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hc n⟩, rfl⟩
  have hMapEq12 : map (algebraMap M AlgebraicNumbers2) g' = g := hg'
  have hdeg : g'.natDegree = g.natDegree := by
    rw [← hMapEq12, natDegree_map_eq_of_injective (algebraMap M AlgebraicNumbers2).injective]
  have hgZero : g' ≠ 0 := by rintro rfl; exact hg (by simp [← hMapEq12])
  have hRoot5 : aeval r g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hMapEq12]; exact hr
  have hint : IsIntegral M r := (show IsAlgebraic M r from ⟨g', hgZero, hRoot5⟩).isIntegral
  set E := IntermediateField.adjoin M ({r} : Set AlgebraicNumbers2) with hE
  have hFinDim4 : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ M E
  refine ⟨E.restrictScalars ℚ, fun x hx => ?_, hfin, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact E.algebraMap_mem ⟨x, hx⟩
  · have hVanish : Module.Free M E := Module.Free.of_divisionRing M E
    have hmul : finrank ℚ M * finrank M E = finrank ℚ E := Module.finrank_mul_finrank ℚ M E
    have hle : finrank M E ≤ g.natDegree := by
      rw [hE, IntermediateField.adjoin.finrank hint, ← hdeg]
      exact natDegree_le_of_dvd (minpoly.dvd M r hRoot5) hgZero
    calc finrank ℚ (E.restrictScalars ℚ) = finrank ℚ E := rfl
      _ = finrank ℚ M * finrank M E := hmul.symm
      _ ≤ g.natDegree * finrank ℚ M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
  · exact IntermediateField.mem_adjoin_simple_self M r

theorem splitting_field_factorial_bound (n : ℕ) : ∀ (M : IntermediateField ℚ AlgebraicNumbers2) [FiniteDimensional ℚ M]
    (f : AlgebraicNumbers2[X]), f ≠ 0 → f.natDegree ≤ n → (∀ i, f.coeff i ∈ M) →
    ∃ M' : IntermediateField ℚ AlgebraicNumbers2, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ n.factorial * finrank ℚ M ∧ ∀ r, f.IsRoot r → r ∈ M' := by
  induction n with
  | zero =>
    intro M _ f hf hn _
    refine ⟨M, le_rfl, inferInstance, by simp, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hn)] at hr hf
    exact absurd (by simpa using hr) (by simpa using hf)
  | succ n ih =>
    intro M _ f hf hn hc
    by_cases hRoot5 : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := hRoot5
      obtain ⟨M₁, hM₁, hFinSupp, hDegreeAux, hr₁⟩ := exists_root_field_degree_bound M f hf hc r hr
      set q := f /ₘ (X - C r) with hq
      have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
      have hqPos2 : q ≠ 0 := by rintro h; rw [h, mul_zero] at hfq; exact hf hfq.symm
      have hqDeg : q.natDegree ≤ n := by
        rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
      have hqc : ∀ i, q.coeff i ∈ M₁ := fun i => by
        rw [hq, coeff_divByMonic_X_sub_C]
        exact sum_mem fun j _ => mul_mem (pow_mem hr₁ _) (hM₁ (hc j))
      obtain ⟨M₂, hM₂, hFinite9, hTotalDegLe2, hM2Spec2⟩ := ih M₁ q hqPos2 hqDeg hqc
      refine ⟨M₂, hM₁.trans hM₂, hFinite9, ?_, fun s hs => ?_⟩
      · calc finrank ℚ M₂ ≤ n.factorial * finrank ℚ M₁ := hTotalDegLe2
          _ ≤ n.factorial * ((n + 1) * finrank ℚ M) :=
            Nat.mul_le_mul_left _ (hDegreeAux.trans (Nat.mul_le_mul_right _ hn))
          _ = (n + 1).factorial * finrank ℚ M := by rw [Nat.factorial_succ]; ring
      · rw [← hfq, IsRoot, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at hs
        rcases hs with rfl | hs
        · exact hM₂ hr₁
        · exact hM2Spec2 s hs
    · push Not at hRoot5
      exact ⟨M, le_rfl, inferInstance,
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _), fun r hr => absurd hr (hRoot5 r)⟩

end CubicRootFieldBound

open CubicRootFieldBound in
theorem cubic_root_field_bound_holds : CubicRootFieldBound := by
  intro K δ f _ hδ hf hdeg hc
  have hg : (X ^ 12 - C (δ ^ 12) : AlgebraicNumbers2[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have hSign5 : ∀ i, (X ^ 12 - C (δ ^ 12) : AlgebraicNumbers2[X]).coeff i ∈ K := fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp [hδ, sub_mem, one_mem, zero_mem]
  have hgr : (X ^ 12 - C (δ ^ 12) : AlgebraicNumbers2[X]).IsRoot δ := by simp
  obtain ⟨K₁, hK₁, hFinSupp, hDegreeAux, hδ₁⟩ := exists_root_field_degree_bound K _ hg hSign5 δ hgr
  rw [natDegree_X_pow_sub_C] at hDegreeAux
  obtain ⟨L, hL, hFinDim, hRankL, hroots⟩ := splitting_field_factorial_bound 3 K₁ f hf hdeg fun i => hK₁ (hc i)
  refine ⟨L, hK₁.trans hL, hFinDim, ?_, hL hδ₁, hroots⟩
  calc finrank ℚ L ≤ Nat.factorial 3 * finrank ℚ K₁ := hRankL
    _ ≤ 6 * (12 * finrank ℚ K) := Nat.mul_le_mul (by decide) hDegreeAux
    _ = 72 * finrank ℚ K := by ring

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

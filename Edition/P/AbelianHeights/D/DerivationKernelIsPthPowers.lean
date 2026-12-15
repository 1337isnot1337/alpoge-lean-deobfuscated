/- Reading edition
Defines the constant subfield of a derivation and proves, using a p-basis with dual
derivations, that an element killed by all derivations is a p-th power.
-/

module
public import P.AbelianHeights.R.ResidueReductionStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
open Polynomial

namespace derivationKernelIsPthPowers

variable {κ : Type} [Field κ]

def derivationConstants4 (D : Derivation ℤ κ κ) : Subfield κ where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by simp_all [Set.mem_setOf_eq, Derivation.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all [Set.mem_setOf_eq]
  zero_mem' := D.map_zero
  neg_mem' {a} ha := by simp_all [Set.mem_setOf_eq]
  inv_mem' x hx := by simp_all [Set.mem_setOf_eq, Derivation.leibniz_inv]

theorem derivation_aeval_of_vanishes_on_subfield2 (D : Derivation ℤ κ κ) (K : Subfield κ) (hK : ∀ a ∈ K, D a = 0) (z : κ) (q : K[X]) :
    D (aeval z q) = aeval z (derivative q) * D z := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, hq, hr, add_mul]
  | monomial n a =>
    have ha : D (algebraMap K κ a) = 0 := hK _ a.2
    rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, ha, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

end derivationKernelIsPthPowers

open derivationKernelIsPthPowers in
public theorem derivation_kernel_eq_pth_powers : derivationKernelIsPthPowers := by
  intro κ _ p _ _ g t D hD hgen x hx
  set pthPowers : Set κ := Set.range fun y : κ => y ^ p
  have hp : p.Prime := Fact.out
  have hDerivVanish : ∀ j, ∀ z ∈ pthPowers, D j z = 0 := by
    rintro j _ ⟨y, rfl⟩
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have key : ∀ s : Finset (Fin g), ∀ z ∈ Subfield.closure (pthPowers ∪ t '' s), (∀ k ∈ s, D k z = 0) →
      ∃ y, y ^ p = z := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro z hz _
      simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hz
      have hle : Subfield.closure pthPowers ≤ (frobenius κ p).fieldRange :=
        Subfield.closure_le.2 (by rintro _ ⟨y, rfl⟩; exact ⟨y, by rw [frobenius_def]⟩)
      obtain ⟨y, hy⟩ := hle hz
      exact ⟨y, by rw [← hy, frobenius_def]⟩
    · intro j s hj ih z hz hZMem
      set K := Subfield.closure (pthPowers ∪ t '' s)
      have hDerivZeroOnK : ∀ a ∈ K, D j a = 0 := by
        have hle : K ≤ derivationConstants4 (D j) := Subfield.closure_le.2 (by
          rintro _ (h | ⟨k, hk, rfl⟩)
          · exact hDerivVanish j _ h
          · show D j (t k) = 0
            rw [hD, if_neg (by rintro rfl; exact hj (Finset.mem_coe.1 hk))])
        exact fun a ha => hle ha
      have hTNotMem : t j ∉ K := fun h => by simpa [hD] using hDerivZeroOnK _ h
      have hTPowMem : t j ^ p ∈ K := Subfield.subset_closure (Or.inl ⟨t j, rfl⟩)
      set a : K := ⟨t j ^ p, hTPowMem⟩
      have hirr : Irreducible (X ^ p - C a : K[X]) := X_pow_sub_C_irreducible_of_prime hp fun b hb => hTNotMem (by
        have hb' : (b : κ) ^ p = t j ^ p := by simpa [a] using congrArg Subtype.val hb
        have h0 : ((b : κ) - t j) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
        rw [← sub_eq_zero.1 ((pow_eq_zero_iff hp.ne_zero).1 h0)]
        exact b.2)
      have hMonic : (X ^ p - C a : K[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
      have hRoot : aeval (t j) (X ^ p - C a : K[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, aeval_C]
        exact sub_self _
      have hMinpolyEq : X ^ p - C a = minpoly K (t j) := minpoly.eq_of_irreducible_of_monic hirr hRoot hMonic
      have hint : IsIntegral K (t j) := ⟨_, hMonic, by rwa [← aeval_def]⟩
      have hDegreeP : (minpoly K (t j)).natDegree = p := by rw [← hMinpolyEq, natDegree_X_pow_sub_C]
      have hZAdjoin : z ∈ IntermediateField.adjoin K {t j} := by
        have hle : Subfield.closure (pthPowers ∪ t '' ↑(insert j s)) ≤ (IntermediateField.adjoin K {t j}).toSubfield :=
          Subfield.closure_le.2 (by
            rintro _ (h | ⟨k, hk, rfl⟩)
            · exact IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Or.inl h)⟩ : K)
            · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hk) with rfl | hk
              · exact IntermediateField.mem_adjoin_simple_self K _
              · exact IntermediateField.algebraMap_mem _
                  (⟨_, Subfield.subset_closure (Or.inr ⟨k, Finset.mem_coe.2 hk, rfl⟩)⟩ : K))
        exact hle hz
      obtain ⟨f, hFDegree, hf⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨z, hZAdjoin⟩
      have hzf : z = aeval (t j) f := by
        have := congrArg Subtype.val hf
        simpa [IntermediateField.AdjoinSimple.coe_aeval_gen_apply] using this
      rw [IntermediateField.adjoin.powerBasis_dim, hDegreeP] at hFDegree
      have hDerivRoot : aeval (t j) (derivative f) = 0 := by
        have := hZMem j (Finset.mem_insert_self j s)
        rwa [hzf, derivation_aeval_of_vanishes_on_subfield2 (D j) K hDerivZeroOnK, hD, if_pos rfl, mul_one] at this
      have hDerivZero : derivative f = 0 := by
        by_contra hNonzero
        have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K (t j) hNonzero hDerivRoot)
        have h2 := natDegree_derivative_le f
        rw [hDegreeP] at h1
        omega
      have hcoeff : ∀ N, 0 < N → f.coeff N = 0 := by
        intro N hN
        by_cases hNLt2 : N < p
        · have h1 : (derivative f).coeff (N - 1) = 0 := by rw [hDerivZero, coeff_zero]
          rw [coeff_derivative, Nat.sub_add_cancel hN] at h1
          have hN' : ((N - 1 : ℕ) : K) + 1 = (N : K) := by rw [Nat.cast_pred hN, sub_add_cancel]
          rw [hN'] at h1
          rcases mul_eq_zero.1 h1 with h | h
          · exact h
          · exfalso
            have hk : (N : κ) = 0 := by rw [← map_natCast (algebraMap K κ) N, h, map_zero]
            exact hNLt2.not_ge (Nat.le_of_dvd hN ((CharP.cast_eq_zero_iff κ p N).1 hk))
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hfC : f = C (f.coeff 0) :=
        eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN => hcoeff N hN)
      have hZMemK : z ∈ K := by
        rw [hzf, hfC, aeval_C]
        exact (f.coeff 0).2
      exact ih z hZMemK fun k hk => hZMem k (Finset.mem_insert_of_mem hk)
  have hXClosure : x ∈ Subfield.closure (pthPowers ∪ t '' ↑(Finset.univ : Finset (Fin g))) := by
    rw [Finset.coe_univ, Set.image_univ, hgen]
    exact Subfield.mem_top x
  exact key Finset.univ x hXClosure fun k _ => hx k

end ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange

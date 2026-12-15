/- Reading edition
Shows that primes avoiding the field discriminant yield irreducible shifted cyclotomic
polynomials and automorphisms realizing every coprime power of a primitive root.
-/

module
public import P.Consequences.E.ExplicitFullGaloisImageCriteria

@[expose] public section

namespace ArithmeticResults

open NumberField Polynomial

namespace UnramifiedCyclotomic

section Cyclotomic

variable {F : Type} [Field F] [NumberField F]

theorem exists_prime_above_not_mem_sq (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F) :
    ∃ P : Ideal (𝓞 F), P.IsPrime ∧ (p : 𝓞 F) ∈ P ∧ (p : 𝓞 F) ∉ P ^ 2 := by
  have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpPrimeInt.ne_zero).mpr hpPrimeInt).isMaximal (by simpa using hpPrimeInt.ne_zero)
  obtain ⟨P, hPMaximal, hLiesOver6⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hmem : (p : 𝓞 F) ∈ P := by
    have h1 : (p : ℤ) ∈ P.under ℤ := hLiesOver6.over ▸ Ideal.mem_span_singleton_self _
    rw [Ideal.mem_under] at h1
    simpa using h1
  have hunr : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hpPrimeInt).mp hd P hPMaximal.isPrime (by simpa using hmem)
  have he : (Ideal.span {(p : ℤ)}).ramificationIdx' P = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _
      (by simpa [Ideal.span_singleton_eq_bot] using hpPrimeInt.ne_zero)]
    exact P.ramificationIdx_eq_one ℤ
  refine ⟨P, hPMaximal.isPrime, hmem, fun hsq => ?_⟩
  have hMapEq12 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≤ P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    simpa using hsq
  exact (Ideal.ramificationIdx'_ne_one_iff (hMapEq12.trans (Ideal.pow_le_self two_ne_zero))).mpr hMapEq12 he

theorem shifted_cyclotomic_irreducible (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F) :
    Irreducible ((cyclotomic p F).comp (X + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hmem, hsq⟩ := exists_prime_above_not_mem_sq p hp hd
  have hCyclotomicShiftMonic : ((cyclotomic p ℤ).comp (X + 1)).Monic :=
    (cyclotomic.monic p ℤ).comp (monic_X_add_C 1) (by simp)
  set f : (𝓞 F)[X] := ((cyclotomic p ℤ).comp (X + 1)).map (Int.castRingHom (𝓞 F)) with hf
  have hmonic : f.Monic := hCyclotomicShiftMonic.map _
  have hE := cyclotomic_comp_X_add_one_isEisensteinAt p
  have hdeg : f.natDegree = ((cyclotomic p ℤ).comp (X + 1)).natDegree := hCyclotomicShiftMonic.natDegree_map _
  have hirr : Irreducible f := by
    refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    · intro n hn
      rw [Polynomial.coe_lt_degree, hdeg] at hn
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hE.mem hn)
      rw [hf, coeff_map, hc, map_mul]
      simpa using P.mul_mem_right _ hmem
    · rw [← natDegree_pos_iff_degree_pos, hdeg, natDegree_comp, natDegree_cyclotomic,
        Nat.totient_prime hp]
      have := hp.two_le
      rw [show (X + 1 : ℤ[X]).natDegree = 1 by simp]
      omega
    · rw [hf, coeff_map, coeff_zero_eq_eval_zero, eval_comp]
      simpa [eval_one_cyclotomic_prime] using hsq
  have hMapIrreducible2 := (hmonic.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hirr
  convert hMapIrreducible2 using 1
  rw [hf, Polynomial.map_map, Polynomial.map_comp]
  simp [map_cyclotomic]

theorem exists_aut_primitive_root_pow (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr F)
    {ζ : AlgebraicClosure F} (hζ : IsPrimitiveRoot ζ p) {t : ℕ} (ht : t.Coprime p) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ ^ t := by
  have hirr := shifted_cyclotomic_irreducible (F := F) p hp hd
  have hmonic : ((cyclotomic p F).comp (X + 1)).Monic :=
    (cyclotomic.monic p F).comp (monic_X_add_C 1) (by simp)
  have hRoot5 : ∀ y : AlgebraicClosure F, IsPrimitiveRoot y p →
      minpoly F (y - 1) = (cyclotomic p F).comp (X + 1) := by
    intro y hy
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonic).symm
    rw [aeval_comp]
    simp only [map_add, aeval_X, map_one, sub_add_cancel]
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hy.isRoot_cyclotomic hp.pos)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure F)).mp
    ((hRoot5 _ (hζ.pow_of_coprime t ht)).trans (hRoot5 ζ hζ).symm)
  refine ⟨σ, ?_⟩
  have h : σ (ζ - 1) = ζ ^ t - 1 := hσ
  rw [map_sub, map_one] at h
  exact sub_left_injective h

end Cyclotomic

end UnramifiedCyclotomic
end ArithmeticResults

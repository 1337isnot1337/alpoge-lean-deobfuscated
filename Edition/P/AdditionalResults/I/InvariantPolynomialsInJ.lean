/- Reading edition
Expresses invariant functions and elementary symmetric functions of modularly permuted
families as polynomials in j with explicit degree bounds and ideal membership for their
coefficients.
-/

module
public import P.AdditionalResults.I.IntegralReconstructionFromQCoefficients
public import P.AdditionalResults.E.ElementarySymmetricQExpansions
public import P.AdditionalResults.T.TranslationInvariantQExpansionDescent

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem exists_polynomial_in_j_of_invariant (I : Ideal A) {N a : ℕ} {c : ℕ → A} {f : ℍ → ℂ} (hN : 0 < N)
    (hf : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) (hc : ∀ n, c n ∈ I)
    (he : HasQExpansionWithPole N a c f) :
    ∃ P : Polynomial A, P.natDegree ≤ a / N ∧ (∀ n, P.coeff n ∈ I) ∧
      ∀ τ, f τ = Polynomial.aeval (jInvariant τ) P := by
  have he1 := he.level_one_of_translation_invariant2 hN fun τ ↦ hf _ τ
  obtain ⟨M, hM⟩ := exists_integer_matrix_for_j_expansion (a / N)
  set c' : ℕ → A := fun n ↦ c (N * n + a % N)
  refine ⟨∑ m ∈ Finset.range (a / N + 1),
    Polynomial.monomial m (∑ k ∈ Finset.range (a / N + 1), (M m k : A) * c' k), ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  · intro n
    rw [Polynomial.finsetSum_coeff]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hc _)
    · exact I.zero_mem
  · intro τ
    have hc' : HasQExpansionWithPole 1 (a / N) (fun n ↦ algebraMap A ℂ (c' n)) f := fun τ ↦ by
      simpa using he1 τ
    rw [hM f _ hf hc' τ, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Polynomial.aeval_monomial, map_sum, Finset.sum_mul]

theorem exists_esymm_polynomial_in_j (I : Ideal A) {ι : Type*} [Fintype ι] {F : ι → ℍ → ℂ}
    {N b : ℕ} {c : ι → ℕ → A} (hN : 0 < N)
    (hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm ι, ∀ i τ, F i (γ • τ) = F (π i) τ)
    (hc : ∀ i n, c i n ∈ I) (he : ∀ i, HasQExpansionWithPole N b (c i) (F i)) (k : ℕ) :
    ∃ P : Polynomial A, P.natDegree ≤ k * b / N ∧ (∀ n, P.coeff n ∈ I ^ k) ∧
      ∀ τ, (Finset.univ.val.map fun i ↦ F i τ).esymm k = Polynomial.aeval (jInvariant τ) P := by
  classical
  obtain ⟨e, heMem3, hExp⟩ := HasQExpansionWithPole.esymm_coeff_mem_ideal_pow I hc he k
  refine exists_polynomial_in_j_of_invariant (I ^ k) hN (fun γ τ ↦ ?_) heMem3 hExp
  obtain ⟨π, hπ⟩ := hF γ
  have hRewrite2 : Multiset.map π Finset.univ.val = Finset.univ.val := by
    simp
  simp only [hπ]
  rw [show (fun i ↦ F (π i) τ) = (fun i ↦ F i τ) ∘ π from rfl, ← Multiset.map_map, hRewrite2]

end ModularForm

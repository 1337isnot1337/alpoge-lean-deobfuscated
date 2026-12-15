/- Reading edition
Expresses elementary symmetric functions of families permuted by two modular actions as
polynomials in two j-values with explicit separate degree bounds and coefficients in Iᵏ.
-/

module
public import P.AdditionalResults.B.BivariatePolynomialInJInvariants
public import P.AdditionalResults.B.BivariateQExpansionSymmetricProducts
public import P.AdditionalResults.B.BivariateQExpansionLevelDescent

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem exists_esymm_bivariate_polynomial_in_j (I : Ideal A) {ι : Type*} [Fintype ι]
    {F : ι → ℍ → ℍ → ℂ} {N a b : ℕ} {c : ι → ℕ → ℕ → A} (hN : 0 < N)
    (hF : ∀ γ δ : SL(2, ℤ), ∃ π : Equiv.Perm ι, ∀ i τ σ, F i (γ • τ) (δ • σ) = F (π i) τ σ)
    (hc : ∀ i m n, c i m n ∈ I) (he : ∀ i, HasBiQExpansionWithPoles N a b (c i) (F i)) (k : ℕ) :
    ∃ P : MvPolynomial (Fin 2) A, P.degreeOf 0 ≤ k * a / N ∧ P.degreeOf 1 ≤ k * b / N ∧
      (∀ s, P.coeff s ∈ I ^ k) ∧ ∀ τ σ, (Finset.univ.val.map fun i ↦ F i τ σ).esymm k =
        MvPolynomial.aeval ![jInvariant τ, jInvariant σ] P := by
  classical
  obtain ⟨e, heMem3, hExp⟩ := HasBiQExpansionWithPoles.exists_esymm_coeffs_mem_ideal_pow I hc he k
  have key : ∀ (γ δ : SL(2, ℤ)) τ σ, (Finset.univ.val.map fun i ↦ F i (γ • τ) (δ • σ)).esymm k =
      (Finset.univ.val.map fun i ↦ F i τ σ).esymm k := by
    intro γ δ τ σ
    obtain ⟨π, hπ⟩ := hF γ δ
    have hRewrite2 : Multiset.map π Finset.univ.val = Finset.univ.val := by
      simp
    simp only [hπ]
    rw [show (fun i ↦ F (π i) τ σ) = (fun i ↦ F i τ σ) ∘ π from rfl, ← Multiset.map_map, hRewrite2]
  refine exists_bivariate_j_polynomial (I ^ k) hN (fun γ τ σ ↦ ?_) (fun γ τ σ ↦ ?_) heMem3 hExp
  · simpa using key γ 1 τ σ
  · simpa using key 1 γ τ σ

end ModularForm

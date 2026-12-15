/- Reading edition
Establishes the existence of a number field carrying a frame for a nonsingular Weierstrass
curve over a number field at any prime level.
-/

module
public import P.Consequences.F.FrickeValuesAndGaloisFrame
import P.Consequences.G.GaloisConjugationOfFrickeFunctions
import P.Consequences.A.AlgebraicityOfFrickeValues
import P.Consequences.G.GaloisFieldContainingAlgebraicValues
import P.Consequences.C.ComplexTorsionBasisWithFrickeValues
import P.Consequences.C.ComplexEmbeddingsAreConjugate

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem exists_number_field_frame {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (hΔ : W.Δ ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame3 W p L) := by
  classical
  choose τ₀ e₀ hj he hr hw using fun σ : F →+* ℂ => exists_torsion_basis_fricke_values W hΔ σ p
  have hAlgebraic21 : ∀ σ : F →+* ℂ, IsAlgebraic ℚ (modularJ (τ₀ σ)) := fun σ => by
    rw [hj σ]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (W.c₄ ^ 3 / W.Δ)).algHom σ.toRatAlgHom
  let s : Finset ℂ := insert (rootOfUnity p) (Finset.univ.image
    fun x : (F →+* ℂ) × Fin 3 × (Fin 2 → ZMod p) => frickeFunction x.2.1 p x.2.2 (τ₀ x.1))
  have hs : ∀ x ∈ s, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact rootOfUnity_isAlgebraic
    · obtain ⟨⟨σ, k, v⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact fricke_isAlgebraic k v (hAlgebraic21 σ)
  obtain ⟨L, _, _, hGalois2, ι, a₀, -, hsL⟩ :=
    exists_galois_field_containing F (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom s hs
  obtain ⟨ζ, hζ⟩ := RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_self _ _))
  have hξ : ∀ (σ : F →+* ℂ) (k : Fin 3) (v : Fin 2 → ZMod p), ∃ x : L, ι x = frickeFunction k p v (τ₀ σ) :=
    fun σ k v => RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(σ, k, v), Finset.mem_univ _, rfl⟩)))
  choose ξ hξ using hξ
  have hinv : ∀ a : F →+* L, ι (a (W.c₄ ^ 3 / W.Δ)) = modularJ (τ₀ (ι.comp a)) := fun a => (hj (ι.comp a)).symm
  have hconj : ∀ (t : L ≃ₐ[ℚ] L) (a : F →+* L), ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (t x)) ∧
        CyclotomicFrickeCompatible σ (τ₀ (ι.comp a)) (τ₀ (ι.comp ((t : L →+* L).comp a))) S := by
    intro t a
    obtain ⟨σ, hσ⟩ := complex_embeddings_conjugate ι (ι.comp (t : L →+* L))
    have h : σ (modularJ (τ₀ (ι.comp a))) = modularJ (τ₀ (ι.comp ((t : L →+* L).comp a))) := by
      rw [← hinv, ← hinv, hσ]
      rfl
    obtain ⟨S, hS⟩ := exists_galois_matrix_of_j_conj (p := p) σ _ _ h
    exact ⟨S, σ, hσ, hS⟩
  choose S σ hσ hS using hconj
  exact ⟨L, inferInstance, inferInstance, ⟨{
    ι := ι
    ζ := ζ
    τ := fun a => τ₀ (ι.comp a)
    ξ := fun a => ξ (ι.comp a)
    S := S
    twoVarietyResultProof := hGalois2
    embeds := ⟨a₀⟩
    root := hζ
    invariant := hinv
    compat12 := fun a k v => hξ _ k v
    basis := fun a => ⟨e₀ (ι.comp a), he _, hr _, hw _⟩
    conj := fun t a => ⟨σ t a, hσ t a, hS t a⟩ }⟩⟩

end ArithmeticResults.DegreeTheory

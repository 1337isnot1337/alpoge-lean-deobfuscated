/- Reading edition
Shows a rationally transcendental complex number stays transcendental over an embedded
number field and enumerates embeddings fixing it, expressing traces as sums and
characteristic polynomials as products over them.
-/

module
public import P.Arithmetic.F.FrameCharacteristicPolynomialIdentities

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}

variable (η) in
def embeddingFibre (σ : F →+* ℂ) (τ : ℂ) : Set (K →+* ℂ) := {φ | φ.comp (algebraMap F K) = σ ∧ φ η.T = τ}

variable {σ : F →+* ℂ} {τ : ℂ}

private theorem transcendental_over_embedded_field (σ : F →+* ℂ) {τ : ℂ} (hτ : Transcendental ℚ τ) :
    letI := σ.toAlgebra; Transcendental F τ := by
  let := σ.toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact (Algebra.IsAlgebraic.transcendental_iff ℚ F).mp hτ
theorem exists_embeddings_trace_charpoly (η : Frame F K) (σ : F →+* ℂ) (hτ : Transcendental ℚ τ) :
    ∃ φ : Fin η.degree3 → K →+* ℂ, Set.range φ = η.embeddingFibre σ τ ∧ ∀ u, η.IsIntegralOverParameter u →
      (η.tracePoly u).eval₂ σ τ = ∑ a, φ a u ∧
      (η.charPoly u).map (eval₂RingHom σ τ) = ∏ a, (X - C (φ a u)) := by
  classical
  let : Algebra F ℂ := σ.toAlgebra
  have hTransc : Transcendental F τ := transcendental_over_embedded_field σ hτ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let ψ : F⟮η.T⟯ →ₐ[F] ℂ := (IntermediateField.val _).comp
    ((RatFunc.algEquivOfTranscendental τ hTransc).toAlgHom.comp
      (RatFunc.algEquivOfTranscendental η.T η.transcendental).symm.toAlgHom)
  have hψ : ψ (AdjoinSimple.gen F η.T) = τ := by simp [ψ]
  have hPsiEval : ∀ Q : F[X], ψ (aeval (AdjoinSimple.gen F η.T) Q) = Q.eval₂ σ τ := by
    intro Q
    rw [← aeval_algHom_apply, hψ]
    rfl
  let : Algebra F⟮η.T⟯ ℂ := ψ.toAlgebra
  have hcard := AlgHom.card F⟮η.T⟯ K ℂ
  let e : Fin η.degree3 ≃ (K →ₐ[F⟮η.T⟯] ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a ↦ (e a : K →+* ℂ), ?_, fun u hu ↦ ⟨?_, ?_⟩⟩
  · ext φ
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨RingHom.ext fun c ↦ ?_, ?_⟩
      · change e a (algebraMap F⟮η.T⟯ K (algebraMap F F⟮η.T⟯ c)) = σ c
        rw [AlgHom.commutes]
        exact ψ.commutes c
      · change e a (algebraMap F⟮η.T⟯ K (AdjoinSimple.gen F η.T)) = τ
        rw [AlgHom.commutes]
        exact hψ
    · rintro ⟨h1, h2⟩
      let phiAlg : K →ₐ[F] ℂ := { φ with commutes' := fun c ↦ RingHom.congr_fun h1 c }
      have hχ : phiAlg.comp (IntermediateField.val _) = ψ := by
        refine IntermediateField.adjoin_algHom_ext F fun x hx ↦ ?_
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact h2.trans hψ.symm
      let φ' : K →ₐ[F⟮η.T⟯] ℂ := { φ with commutes' := fun r ↦ DFunLike.congr_fun hχ r }
      exact ⟨e.symm φ', by simp only [Equiv.apply_symm_apply]; rfl⟩
  · rw [← hPsiEval, ← hu.trace_eq_aeval_trace_poly]
    change algebraMap F⟮η.T⟯ ℂ _ = _
    rw [trace_eq_sum_embeddings ℂ]
    exact (e.sum_comp fun ρ ↦ ρ u).symm
  · have hEvalComp : eval₂RingHom σ τ = (ψ : F⟮η.T⟯ →+* ℂ).comp (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom :=
      RingHom.ext fun Q ↦ (hPsiEval Q).symm
    rw [hEvalComp, ← Polynomial.map_map, hu.map_charPoly_eq_lmul_charpoly]
    change (Algebra.lmul F⟮η.T⟯ K u).charpoly.map (algebraMap F⟮η.T⟯ ℂ) = _
    rw [charpoly_map_eq_prod_embeddings2]
    exact (e.prod_comp fun ρ ↦ X - C (ρ u)).symm

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration

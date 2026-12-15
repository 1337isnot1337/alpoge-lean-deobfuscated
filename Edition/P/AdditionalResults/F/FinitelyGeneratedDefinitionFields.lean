/- Reading edition
Shows that automorphisms fixing polynomial coefficients commute with evaluation, and that
every ideal has its coefficients algebraic over a purely transcendental field, giving a
finite field of definition.
-/

import Mathlib
import P.AdditionalResults.M.ModularZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

noncomputable section

namespace Reduction17

open MvPolynomial

theorem aeval_conj_of_fixed_coeffs {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (σ : ℂ →+* ℂ)
    (g : MvPolynomial (Fin n) K) (x : Fin n → ℂ)
    (hσ : ∀ d ∈ g.support, σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d)) :
    aeval (fun a => σ (x a)) g = σ (aeval x g) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, map_prod, hσ d hd]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]

open Classical in
def complexCoefficients {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (G : Finset (MvPolynomial (Fin n) K)) :
    Finset ℂ :=
  G.biUnion (fun g => g.support.image (fun d => algebraMap K ℂ (g.coeff d)))

theorem map_coeff_mem_complex_coefficients {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (G : Finset (MvPolynomial (Fin n) K)) (g : MvPolynomial (Fin n) K) (hg : g ∈ G)
    (d : Fin n →₀ ℕ) (hd : d ∈ g.support) : algebraMap K ℂ (g.coeff d) ∈ complexCoefficients G := by
  classical
  unfold complexCoefficients
  rw [Finset.mem_biUnion]
  exact ⟨g, hg, Finset.mem_image.2 ⟨d, hd, rfl⟩⟩

theorem exists_algebraically_independent_generators (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    ∀ s ∈ S, IsAlgebraic (DescentData t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have hUSub : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset hUSub
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun s hs => ?_⟩
  have hAdjoinEq : DescentData t = IntermediateField.adjoin ℚ u := by
    unfold DescentData
    rw [hr]
  by_cases hsMem14 : s ∈ u
  · have hmem : s ∈ DescentData t := by
      rw [hAdjoinEq]
      exact IntermediateField.subset_adjoin ℚ u hsMem14
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : DescentData t)
  · by_contra hna
    have hTransS : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [hAdjoinEq]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have hIndepInsert := hui.insert hTransS
    have hle := hu.2 ⟨hIndepInsert, Set.insert_subset (Finset.mem_coe.2 hs) hUSub⟩ (Set.subset_insert s u)
    exact hsMem14 (hle (Set.mem_insert s u))

end Reduction17

theorem finitely_generated_definition_field : FinitelyGeneratedDefinitionField := by
  intro K _ _ n p
  classical
  obtain ⟨G, hG⟩ : p.FG := IsNoetherian.noetherian p
  obtain ⟨r, t, ht, halg⟩ := Reduction17.exists_algebraically_independent_generators (Reduction17.complexCoefficients G)
  refine ⟨r, t, ht, IntermediateField.adjoin (DescentData t) (↑(Reduction17.complexCoefficients G) : Set ℂ), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  · intro σ x hx
    have hfix : ∀ g ∈ G, ∀ d ∈ g.support,
        σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d) := by
      intro g hg d hd
      have hmem : algebraMap K ℂ (g.coeff d) ∈
          IntermediateField.adjoin (DescentData t) (↑(Reduction17.complexCoefficients G) : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (Reduction17.map_coeff_mem_complex_coefficients G g hg d hd)
      exact σ.commutes (⟨_, hmem⟩ : IntermediateField.adjoin (DescentData t) (↑(Reduction17.complexCoefficients G) : Set ℂ))
    intro F hF
    have hle : p ≤ RingHom.ker (MvPolynomial.aeval (fun a => σ (x a)) :
        MvPolynomial (Fin n) K →ₐ[K] ℂ).toRingHom := by
      rw [← hG]
      refine Submodule.span_le.2 fun g hg => ?_
      have hgp : g ∈ p := by
        rw [← hG]
        exact Submodule.subset_span hg
      show MvPolynomial.aeval (fun a => σ (x a)) g = 0
      have h1 := Reduction17.aeval_conj_of_fixed_coeffs (σ : ℂ →+* ℂ) g x (hfix g hg)
      simp only [AlgHom.coe_toRingHom] at h1
      rw [h1, hx g hgp, map_zero]
    exact hle hF

end

end ModularUnlikelyIntersections.C

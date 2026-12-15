/- Reading edition
Combines monomial spanning, integrality and generation hypotheses using compatibility of
polynomial evaluation with field extensions and cancellation of nonzero scalars in spans.
-/

module
public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial IntermediateField ArithmeticResults.Curves2

private theorem algebra_map_bivariate_eval {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (φ : k[X][X]) (t y : K) :
    algebraMap K E (evalBivariate4 φ t y) = evalBivariate4 φ (algebraMap K E t) (algebraMap K E y) := by
  unfold evalBivariate4
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => (aeval_algebraMap_apply E t p).symm

private theorem mem_span_of_nonzero_mul_mem {k E : Type} [Field k] [Field E] [Algebra k E] {t b c : E}
    {s : Set E} (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) (hb : c * b ∈ Submodule.span k⟮t⟯ s) :
    b ∈ Submodule.span k⟮t⟯ s := by
  have := Submodule.smul_mem _ ((⟨c, hc⟩ : k⟮t⟯)⁻¹) hb
  rwa [Algebra.smul_def, map_inv₀, IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ hc0]
    at this

theorem quadratic_extension_reduction : DoubleCoverGenusReduction := by
  intro hSpan hint hgen n k K E _ _ _ _ _ _ _ _ G φ t y r hG hGStep hNAux7 hr hR5
  obtain ⟨hStepError, homogeneous_eq_span_variable_pow⟩ := hSpan k K E G t y _ r n hG hGStep.1 hr hR5
  set t' := algebraMap K E t
  set y' := algebraMap K E y
  set ℓ := aeval t' G.leadingCoeff
  have hGNonneg : G ≠ 0 := ne_zero_of_natDegree_gt hG.natDegree_pos
  have hℓ : ℓ ≠ 0 := fun h => hStepError ⟨_, leadingCoeff_ne_zero.2 hGNonneg, h⟩
  have ht : t' ≠ 0 := fun h => hStepError (by rw [h]; exact isAlgebraic_zero)
  have hLeadingCoeffMem2 : ℓ ∈ k⟮t'⟯ := by
    have : ℓ = algebraMap k⟮t'⟯ E (aeval (AdjoinSimple.gen k t') G.leadingCoeff) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this]
    exact Subtype.mem _
  have hRoot5 : evalBivariate4 G t' y' = 0 := by
    rw [← algebra_map_bivariate_eval, show evalBivariate4 G t y = 0 from hG.root, map_zero]
  rw [algebra_map_bivariate_eval] at hR5
  have h := hgen k E t' (Fin n × Fin 2)
    (fun p => (ℓ * y') ^ (p.1 : ℕ) * (ℓ ^ n * r) ^ (p.2 : ℕ)) (2 * n ^ 2) hStepError
    (eq_top_iff.2 <| homogeneous_eq_span_variable_pow ▸ Submodule.span_le.2 ?_)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht hGNonneg hGStep hNAux7 hRoot5 hR5 p.1.2 p.2.2).1)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht hGNonneg hGStep hNAux7 hRoot5 hR5 p.1.2 p.2.2).2)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  · rintro _ ⟨p, rfl⟩
    refine mem_span_of_nonzero_mul_mem (pow_mem hLeadingCoeffMem2 ((p.1 : ℕ) + n * p.2))
      (pow_ne_zero _ hℓ) (Submodule.subset_span ⟨p, ?_⟩)
    simp only [mul_pow, pow_add, pow_mul]
    ring

end ArithmeticResults.HyperellipticHeights

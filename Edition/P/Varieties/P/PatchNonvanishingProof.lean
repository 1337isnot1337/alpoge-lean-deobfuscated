/- Reading edition
Proves the nonvanishing statement for jet patches attached to compatible generator
families, using imported derivative and distance estimates.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.T.TripleFormNonvanishingTransfer

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.B
open TripleFormNonvanishing2

theorem patch_nonvanishing_of_imports : ImportedFoundations → reembeddingTripleNonvanishing := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hOmegaSpec _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z _ pa _
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.latticeInput k L).2.2 E).2 p τ δ hOmegaSpec.basis hOmegaSpec.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have hGVanish : ∀ j, aeval z (G' j) = 0 := fun j => (pa.exists_generic_point4.2 _ _ (pa.weightedColumnBlocks.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → Poly2 N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, hβ⟩ := pa.cover L (algebraMap E L) z ⟨pa.exists_generic_point4.1, on _ G' hGVanish⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.exists_generic_point4.1
  obtain ⟨h0, -, hω⟩ := pa.val β fun e => hβ (by rw [e, eval₂_zero])
  obtain ⟨T, hTProp, hT⟩ := exists_specialization_of_relations (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, hTProp, fun A _ _ _ G₁ P₁ _ _ hSTrans _ _ _ hGEq hAvoidance _ φ => ?_⟩
  subst hGEq hAvoidance
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, hSTrans h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [PatchPolynomials.quarterMin, PatchPolynomials.point2, quarterMin, aeval_def, eval₂_map] at hGVanish h0 hω hw
  have z0 := on _ G₁ hGVanish
  have hKillConst : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := TripleFormNonvanishing2.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (chain_of_normal _ (D (.inr u)) (hKillConst u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((tripleForm_eq_det_derivations P₁ β _ (fun u => D (.inr u)) hKillConst z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ProjectiveVarieties2.B

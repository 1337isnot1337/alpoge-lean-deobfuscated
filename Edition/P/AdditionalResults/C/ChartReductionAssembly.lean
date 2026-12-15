/- Reading edition
Combines extension, embedding and chart-structure hypotheses to prove a target statement.
It obtains two projective presentations of the group and compares them. The predicates are
undefined in this excerpt.
-/

import P.AdditionalResults.S.SemiabelianPresentationTransferCriteria

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial ArithmeticResults.LogCotangent2

theorem target_of_chart_inputs : LogPresentationFromChartInputs := by
  intro ext embeds hChart10 toImportedCharts K _ G
  obtain ⟨r, n, ρ, T, X, ψ, hρ, hRecover, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, hRhoBound2, hφ, h0, hΛ, hTest⟩ := embeds K r (Fin n) ρ hρ T hRecover G.t X
  obtain ⟨H, span, closed, hH⟩ := hChart10 K r' (Fin n') ρ' hRhoBound2 T' o e h0 ω h hΛ hTest
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.CoordinateFamily R),
      (ψ' S (T'.map f P)).toMul.left = specMap2 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨⟨c, hc, hCoord⟩, hEstimate⟩ := toImportedCharts K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, hExpAux3⟩ := hH Algebraic2
  refine ⟨r', n', c, ρ', ω, H, (ψ' Algebraic2).symm.trans eL, hRhoBound2, span, closed,
    fun o => (hΛ o).trans (hc o).symm, fun P y => ?_, fun X hX => ?_⟩
  · rw [AddEquiv.trans_apply, hExpAux3, hCoord, AddEquiv.apply_symm_apply]
    rfl
  · obtain ⟨n'', σ, hSigmaHalf, hσ⟩ := hEstimate X hX
    refine ⟨n'', σ, hSigmaHalf, fun P => ?_⟩
    have hQ := (hExpAux3 ((ψ' Algebraic2).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' Algebraic2).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' Algebraic2).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply] at key
    exact key

end AbelianSetting2.AbelianGroupModel

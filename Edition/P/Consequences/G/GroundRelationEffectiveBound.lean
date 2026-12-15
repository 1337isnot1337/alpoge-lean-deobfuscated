/- Reading edition
Reindexes bounded-size algebraicity along equivalences and proves an effective bound
statement from determination and growth hypotheses applied to a generic point.
-/

module
public import P.Consequences.N.NormalizeLogCotangentFrame
public import P.Consequences.B.BoundedCoordinateTranscendenceBasis
public import P.Consequences.G.GenericFrameDerivativeSizeBounds
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace DeriveBoundedFrameExistence
open MvPolynomial ArithmeticCore.V.Vojta

private theorem algOfSize_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize2 g y a) : AlgOfSize2 g (y ∘ e) a := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hHNonneg ?_, hErrorBound.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end DeriveBoundedFrameExistence

open MvPolynomial ArithmeticCore.V.Vojta DeriveBoundedFrameExistence in
theorem ground_relation_bound_holds : DeriveBoundedFrameExistence := by
  intro hDetermined2 G G' hG hT hGEstimate g k _ _ θ r ι _ ρ hρ ω GroundRelation hS hC hD K _ _ _ o ξ hξ
  obtain ⟨Φ₀⟩ := hDetermined2 k r ι ρ hρ ω GroundRelation hS hC K o ξ hξ
  obtain ⟨Φ, a, ha⟩ := exists_normalized_frame Φ₀
  obtain ⟨m, T, hgm, hMG, hBoundAux4, hAtomCount2⟩ := exists_bounded_coord_trans_basis hG hGEstimate hρ hD hξ
  have hmono : ∀ i ≤ 50, G^[i] m ≤ G' g := fun i hi => (iterate_mono_of_isGrowthFunction hG hi m).trans hMG
  have hgLe : g ≤ G' g := hgm.trans ((self_le_of_isGrowthFunction hG m).trans (hmono 1 (by omega)))
  haveI : IsEmpty (∅ : Finset Unit) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  let e : ((∅ : Finset Unit) ⊕ T) ≃ T := Equiv.emptySum _ _
  have hVanish : combinedParameters (fun _ : Unit => θ) ∅ ξ T = (fun t : T => ξ t) ∘ e := by
    funext x
    rcases x with x | x
    · exact isEmptyElim x
    · rfl
  refine ⟨Φ, T, ?_, ?_, ?_, ⟨a, ha⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩
  · show IntermediateField.adjoin ℚ (Set.range fun _ : Unit => θ) = ⊤
    rw [Set.range_const]
    exact hD.1
  · have hLogEq := hD.2.2.2.1
    have hgg := hD.2.2.2.2.2.1
    have h1 := two_mul_add_two_le_of_isGrowthFunction hG m
    have h2 : G m ≤ G' g := by simpa using hmono 1 (by omega)
    simp only [Fintype.card_unit]
    omega
  · intro a' b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a' b l
    let f : Option (Fin (r + 1)) → Unit ⊕ Fin (r + 1) := fun x => x.elim (Sum.inl ()) Sum.inr
    refine ⟨rename f q, Bounded2.mono hgLe (Bounded2.rename f hq), ?_⟩
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent2.specialise2
    refine congrArg (fun v => aeval v q) ?_
    funext x
    cases x <;> rfl
  · rw [hVanish]
    exact hBoundAux4.1.comp e e.injective
  · intro j
    obtain ⟨μ, hμ0, hSpan5, hRelBound4⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, (hSpan5.rename _).mono hgLe, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      exact hRelBound4
  · rw [hVanish]
    exact algOfSize_comp_equiv e ((hAtomCount2 l).mono (by simpa using hmono 0 (by omega)))
  · rw [hVanish]
    exact algOfSize_comp_equiv e ((algOfSize_derivation_apply hG hT.1 hD Φ ha hBoundAux4 hgm hAtomCount2 i l).mono (hmono 10 (by omega)))

end ArithmeticResults.LogCotangent2

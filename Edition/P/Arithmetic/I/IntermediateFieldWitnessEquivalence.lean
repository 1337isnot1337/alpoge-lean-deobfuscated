/- Reading edition
Combines restriction and transfer hypotheses to characterize an intermediate field
condition by the existence of tuples of prescribed lengths satisfying a common predicate.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

theorem trdeg_unique {L E : Type} [Field L] [Field E] [Algebra L E] {p p' : ℕ}
    (h : HasTrdeg2 L E p) (h' : HasTrdeg2 L E p') : p = p' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have := hs.cardinalMk_eq hs'
  simpa using this

theorem independent_of_coe_independent {L K : Type} [Field L] [Field K] [Algebra L K]
    {E : IntermediateField L K} {p : ℕ} {τ : Fin p → E}
    (h : AlgebraicIndependent L fun a => (τ a : K)) : AlgebraicIndependent L τ :=
  (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective).mp h

theorem field_condition_iff_exists_tuples (hD : DifferentialBasisAndEvaluation) (hDivisor3 : PluriFormAlgebraicityAndLocalBounds) (hExistence4 : RegularIntermediateModelExistence)
    (hIndependence3 : independenceBaseChange) (hTranscendence4 : LocalWeightedExpansion) (hNormalForm3 : SubfieldFormsWeightedBounded) (hSystem9 : LocalGlobalCriteriaAgree)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (Δ : WeightedEquationSystem X)
    (n : ℕ) (hΔ : IsAdmissibleSystem Δ n) (E : IntermediateField L K) (p : ℕ) (hE : Nonempty (ImportedModel L E))
    (hp : HasTrdeg2 L E p) : HasWeightedBigForms Δ E ↔ ∃ (m : ℕ) (τ : Fin p → E)
      (f : Fin (p + 1) → E), HasLocalWeightedForms Δ n m (fun i => (τ i : K)) fun i => (f i : K) := by
  constructor
  · rintro ⟨-, p', hpSpec, hp', hPowLe⟩
    obtain rfl := trdeg_unique hp hp'
    obtain ⟨Y, hY, hYSpec⟩ := hExistence4 L K X E hΔ.2.1 hE
    obtain ⟨m, ω, hω, hOmegaSpec⟩ := hPowLe Y hY
    obtain ⟨τ, hτ⟩ := hp
    have hTauSurj := ((hD L E p).2.1 τ hτ).2 m
    choose f hf using fun i => hTauSurj (ω i)
    have hOmegaEq : (fun i => scaledWedgePower L m τ (f i)) = ω := funext fun i => (hf i).symm
    refine ⟨m, τ, f, hpSpec, (hIndependence3 L K E p m τ f hτ.1).1 (hOmegaEq ▸ hω), fun i b q hq => ?_⟩
    obtain ⟨z, ι, hz⟩ := hΔ.2.2.2 b q hq
    have hi : IsWeightedBoundedForm Y (ramifiedWeight X (orbifoldWeight Δ) E) (scaledWedgePower L m τ (f i)) := by
      rw [← hf i]; exact hOmegaSpec i
    exact ⟨z, ι, hz, hTranscendence4 L K X Δ n p m E Y τ (f i) b q z ι hΔ hYSpec hτ hi hq hz⟩
  · rintro ⟨m, τ, f, hf⟩
    have hFiber10 := (hSystem9 L K X Δ n p m _ _ hΔ).1 hf
    have hind : AlgebraicIndependent L τ :=
      independent_of_coe_independent (hDivisor3 L K X Δ p m _ _ hFiber10).1
    exact ⟨hE, p, hf.1, hp, fun Y _ => ⟨m, fun i => scaledWedgePower L m τ (f i),
      (hIndependence3 L K E p m τ f hind).2 hf.2.1, hNormalForm3 L K X Δ p m E Y τ f hp hFiber10⟩⟩

theorem model_criterion_of_tuple_equivalence : WeightedCriterionStep := by
  intro hD hDivisor3 hExistence4 hIndependence3 hTranscendence4 hNormalForm3 hFiberSelection hSystem9 L K _ _ _ _ X Δ n hΔ
  have two := field_condition_iff_exists_tuples hD hDivisor3 hExistence4 hIndependence3 hTranscendence4 hNormalForm3 hSystem9 X Δ n hΔ
  refine ⟨⟨fun hs => ?_, fun hno => ?_⟩, two⟩
  · rintro ⟨p, m, τ, f, hf⟩
    have hFiber10 := (hSystem9 L K X Δ n p m τ f hΔ).1 hf
    obtain ⟨E, τ₀, f₀, hE, hc, hTauSpec, hτ, hf₀⟩ := hFiberSelection L K X Δ p m τ f hFiber10
    have e1 : (fun i => (τ₀ i : K)) = τ := funext hτ
    have e2 : (fun i => (f₀ i : K)) = f := funext hf₀
    refine hs E hc ((two E p hE ⟨τ₀, hTauSpec⟩).2 ⟨m, τ₀, f₀, ?_⟩)
    rw [e1, e2]
    exact hf
  · intro E _ hE
    obtain ⟨hEGood, p, -, hp, -⟩ := id hE
    obtain ⟨m, τ, f, h⟩ := (two E p hEGood hp).1 hE
    exact hno ⟨p, m, _, _, h⟩

end ArithmeticCore.PluriformRegularity

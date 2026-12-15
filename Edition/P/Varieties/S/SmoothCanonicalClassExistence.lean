/- Reading edition
Combines form invariance, generic descent, tangent data, analytic arcs through points and
analytic transfer to prove existence of a smooth canonical class.
-/

import P.Varieties.E.EquationAndFormLawImplications

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties2

theorem smooth_canonical_class_exists : FormLaws → NiceFormInvariance → NiceFormGenericDescent → DerivationIsMatrixAction → AnalyticArcThroughPoint → DerivativeOfSpecialization → AnalyticFieldGivesTransfer → SmoothCanonicalClassExists := by
  intro hBoundedSlope hInput gg tg fl hFiniteOrder ga s N n d a b θ tor
  obtain ⟨⟨e, -, he⟩, tb⟩ := hBoundedSlope.components3 s N d
  have hDerivBound : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) (F : MultiForm s N A) β α,
      (components3 d (derivCoeffs2 D F) β).coeff α = D (F.coeff (e β α)) := fun k A _ _ _ D F β α =>
    (he A _ β α).trans (((hBoundedSlope.linearSubst4 s N A F).2.2.2.2.2.2.2.2.2 k D).1 _)
  refine ⟨⟨fun _ _ F => IsNiceForm n d a b F, fun _ _ F h => ⟨h.isMultihomogeneous_action, h.nice.1, h.trans⟩,
    fun L _ _ F g h => (((hInput s N n d a b L F).1 h).1 g).1, fun K L _ _ _ φ F => (hInput s N n d a b K F).2 L φ,
    fun A E _ _ _ _ _ _ F h => (gg s N n d a b A E F h).imp fun u x => ⟨x.1, fun L _ φ y _ => x.2 L φ y⟩,
    fun p k E _ _ _ _ F₀ δ₀ hDelta hyp => ?_⟩, fun _ _ _ => Iff.rfl⟩
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨T₁, f₁, h₁⟩ := hBoundedSlope.auxiliaryFact N d p E _ (components3 d F₀) (fun i => components3 d (derivCoeffs2 (δ₀ i) F₀))
    (fun β => ⟨(tb E F₀ hDelta.isMultihomogeneous_action).1 β, fun i =>
      (tb E _ (((hBoundedSlope.linearSubst4 s N E F₀).2.2.2.2.2.2.2.2.2 k (δ₀ i)).2.1 d hDelta.isMultihomogeneous_action)).1 β⟩) (fun v hWitness => by
    have e1 : ∑ i, v i • components3 d (derivCoeffs2 (δ₀ i) F₀) = components3 d (derivCoeffs2 (∑ i, v i • δ₀ i) F₀) := funext fun β =>
      MvPolynomial.ext _ _ fun α => by
        rw [Finset.sum_apply, coeff_sum, hDerivBound]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (map_sum ((Pi.evalAddMonoidHom (fun _ : E => E) (F₀.coeff (e β α))).comp Derivation.coeFnAddMonoidHom) _ _).symm
        rw [Pi.smul_apply, coeff_smul, hDerivBound]
        rfl
    obtain ⟨Y, hY⟩ := tg s N n d a b k E F₀ _ hDelta (e1 ▸ hWitness)
    exact hyp v Y hY)
  obtain ⟨T₂, f₂, h₂⟩ := hBoundedSlope.hLocalModel N n d a b E _ (components3 d F₀) hDelta.nice.1
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A F δ fg hT hF hδ φ => ?_⟩
  subst hF
  have sub : ∀ x ∈ T₁ ∪ T₂, x ∈ Set.range (A.val : A →+* E) := fun x m => ⟨⟨x, hT m⟩, rfl⟩
  have c1 : quarterMin (A.val : A →+* E) (components3 d F) = components3 d (map (A.val : A →+* E) F) := funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [quarterMin, coeff_map, he, he, coeff_map]
  have c2 : ∀ i, quarterMin (A.val : A →+* E) (components3 d (derivCoeffs2 (δ i) F)) = components3 d (derivCoeffs2 (δ₀ i) (map (A.val : A →+* E) F)) := fun i =>
    funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [quarterMin, coeff_map, hDerivBound, hDerivBound, coeff_map]
      exact hδ i _
  have hRep := h₂ A _ (components3 d F) Subtype.val_injective (fun x m => sub x (.inr m)) c1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  refine Fintype.linearIndependent_iff.2 fun v hWitness => congrFun (h₁ A _ (components3 d F) (fun i => components3 d (derivCoeffs2 (δ i) F))
    Subtype.val_injective (fun x m => sub x (.inl m)) c1 c2 ℂ (φ : A →+* ℂ) v ?_)
  obtain ⟨r, Φ, hr, rfl, hΦ⟩ := fl p k A δ φ v
  obtain ⟨hDefinable, hFinOrder⟩ := hFiniteOrder s N n d a b 1 k A F _ Φ hRep Metric.isOpen_ball fun x => (hΦ x).1
  replace hFinOrder := hFinOrder p δ v 0 (fun _ => 1) fun x => (hΦ x).2
  obtain ⟨Y, hYMem, y2⟩ := tor 1 _ _ hDefinable 0 (Metric.mem_ball_self hr) (fun _ => 1) (by
    rw [directionalPairing, hFinOrder, map_sum]
    simpa only [map_smul, derivationPairing] using hWitness)
  rw [hFinOrder] at y2
  have hGen := ((hBoundedSlope.gen N A _ (components3 d F)).2.2.2 ℂ (Φ 0 : A →+* ℂ)).2.2.2 n d a b hRep
  exact ga N _ d _ _ _ Y hGen.1 hGen.2.1 hYMem y2

end ProjectiveVarieties2

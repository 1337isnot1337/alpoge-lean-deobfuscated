/- Reading edition
Argues by contradiction, using a transcendental function on the model and score bounds,
that two components over the same model satisfy a good reduction style conclusion defined
elsewhere.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem components_agree_by_contradiction : ValuationUniquenessOfReducedBounds := by
  intro _ hPairs hScoreBound hDetermined hPD M Γ Γ'
  by_contra hNonzero
  obtain ⟨t, ht, hfd⟩ := M.function.1
  obtain ⟨Z⟩ := hDetermined M Γ t ht
  obtain ⟨Z'⟩ := hDetermined M Γ' t ht
  have h1 := (hPD M Γ t Z ht).1
  have h2 := (hPD M Γ' t Z' ht).1
  let sumFamily2 : (Z.S ⊕ Z'.S) → RelativeHeightBounds M := Sum.elim (fun _ => Γ) (fun _ => Γ')
  let valRing : ∀ i, ValuationSubring (sumFamily2 i).L := fun i =>
    Sum.rec (motive := fun i => ValuationSubring (sumFamily2 i).L) (fun q => q.1) (fun q => q.1) i
  let Af : (Z.S ⊕ Z'.S) → Subalgebra M.O M.K := Sum.elim (fun q => Z.A q.1) (fun q => Z'.A q.1)
  let basePoint : ∀ i, (sumFamily2 i).V := fun i =>
    Sum.rec (motive := fun i => (sumFamily2 i).V) (fun q => Z.t q.1) (fun q => Z'.t q.1) i
  have hFamilySpec : ∀ i, IsComponentGerm (sumFamily2 i) (valRing i) (Af i) ∧ GeneratesPoleIdeal t (Af i) (basePoint i).1 := by
    rintro (q | q)
    · exact Z.germ q.1 (Z.divisor.1 q.1 q.2)
    · exact Z'.germ q.1 (Z'.divisor.1 q.1 q.2)
  have hinj : Function.Injective Af := by
    rintro (q | q) (q' | q') h
    · have e1 := (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1.image
      have e2 := (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1.image
      have : Z.A q.1 = Z.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective e1.symm))
    · exact absurd ((hPairs M Γ Γ' _ _ _ _ (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1
        (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1).2 h) hNonzero
    · exact absurd ((hPairs M Γ' Γ _ _ _ _ (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1
        (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1).2 h).symm hNonzero
    · have e1 := (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1.image
      have e2 := (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1.image
      have : Z'.A q.1 = Z'.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective e1.symm))
  have hle := hScoreBound M (Z.S ⊕ Z'.S) sumFamily2 valRing Af t (fun i => (hFamilySpec i).1) hinj ht basePoint
    (fun i => (hFamilySpec i).2)
  rw [Fintype.sum_sum_type] at hle
  have s1 : (∑ q : Z.S, valuationQuotientDimension M.residueField4 (valRing (Sum.inl q)) ((sumFamily2 (Sum.inl q)).ρ (basePoint (Sum.inl q))))
      = ∑ Q ∈ Z.S, valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)) :=
    Finset.sum_coe_sort Z.S (fun Q => valuationQuotientDimension M.residueField4 Q (Γ.ρ (Z.t Q)))
  have s2 : (∑ q : Z'.S, valuationQuotientDimension M.residueField4 (valRing (Sum.inr q)) ((sumFamily2 (Sum.inr q)).ρ (basePoint (Sum.inr q))))
      = ∑ Q ∈ Z'.S, valuationQuotientDimension M.residueField4 Q (Γ'.ρ (Z'.t Q)) :=
    Finset.sum_coe_sort Z'.S (fun Q => valuationQuotientDimension M.residueField4 Q (Γ'.ρ (Z'.t Q)))
  rw [s1, s2, h1, h2] at hle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {t}) M.K := Module.finrank_pos
  omega

end ArithmeticCore.SmoothCurveData

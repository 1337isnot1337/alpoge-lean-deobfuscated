/- Reading edition
Lifts a homogeneous cycle of a graded Laurent complex to a supported homogeneous preimage,
combining an assumed local exactness hypothesis with an assumed lifting hypothesis.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open GradedFreeComplex

private theorem exists_supported_preimage_of_cycle (hloc : SupportedExactness.{u})
    (hlift : HomogeneousSupportedLift.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B] {C : GradedFreeComplex ι B} {j : ℕ}
    {d₀ : ℤ} (hC : C.isExactAbove j d₀) {n : ℕ} {m : ℤ}
    {w : Finset ι → Fin (C.rank (j + 1)) → LaurentRing ι B} (hn : 1 ≤ n) (hw : IsCochainSupported n w)
    (hCycle2 : isCochainHomogeneous (C.degreeShift (j + 1) m) w) (hw0 : C.resolutionDiff j w = 0)
    (J : Finset ι) :
    ∃ v : Fin (C.rank (j + 2)) → LaurentRing ι B, (J.card ≠ n → v = 0) ∧
      (∀ l, NonnegExponentsOutside J (v l)) ∧ (∀ l, hasTotalDegree (C.degreeShift (j + 2) m l) (v l)) ∧
      ((C.diff (j + 1)).map (toLaurent2 ι B)).mulVec v = w J := by
  by_cases hIndexJ : J.card = n
  · obtain ⟨v, hvSupp, hWitness⟩ := hloc ι B C j d₀ hC J (Finset.card_pos.1 (by omega)) m (w J)
      (hw.hLift38 J) (hCycle2 J) (congrFun hw0 J)
    obtain ⟨v', hLiftRel2, hLiftBound3, hv'⟩ := hlift ι B C (j + 1) J m v hvSupp (hWitness ▸ hCycle2 J)
    exact ⟨v', fun h => absurd hIndexJ h, hLiftRel2, hLiftBound3, hv'.trans hWitness⟩
  · have hwZero : w J = 0 := not_imp_comm.1 (hw.card_eq J) hIndexJ
    refine ⟨0, fun _ => rfl, fun l => ?_, fun l => ?_, by simp [hwZero]⟩ <;>
      simp [NonnegExponentsOutside, hasTotalDegree]

theorem cycle_lift_of_local_exactness : CochainExactnessFromSupported := by
  intro hloc hlift ι B _ _ _ C j d₀ hC n m w hn hw hCycle2 hw0
  choose v hvNe10 hvSupp hvBound6 hWitness using exists_supported_preimage_of_cycle hloc hlift hC hn hw hCycle2 hw0
  exact ⟨v, ⟨fun J hIndexJ => not_imp_comm.1 (hvNe10 J) hIndexJ, hvSupp⟩, hvBound6, funext hWitness⟩

end ArithmeticCore.AbelianHeights2.AlgebraicTools

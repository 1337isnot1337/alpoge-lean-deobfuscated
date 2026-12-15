/- Reading edition
Shows that the Čech differential raises the subset cardinality by one while preserving
support conditions and homogeneity bounds, by locating each support exponent in an
erased-subset term.
-/

module
public import P.AbelianHeights.S.SmallIndexCechStatements

public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

private theorem mem_support_cechDiff {ι B κ : Type*} [LinearOrder ι]
    [CommRing B] {c : Finset ι → κ → LaurentRing ι B} {J : Finset ι} {l : κ} {a : ι → ℤ}
    (ha : a ∈ (cechDiff c J l).coeff.support) :
    ∃ j ∈ J, a ∈ (c (J.erase j) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha
  simp only [cechDiff, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at ha
  obtain ⟨j, hj, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact ⟨j, hj, Finsupp.mem_support_iff.2 fun h => hNonzero (by simp [h])⟩

theorem cechDiff_preserves_bounds : CechDiffBoundsSmall := by
  intro ι B κ _ _ _ n μ c
  refine ⟨fun hc => ⟨fun J hJ => ?_, fun J l a ha i hi => ?_⟩, fun hc J l a ha => ?_⟩
  · unfold cechDiff at hJ
    obtain ⟨j, hj, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
    rw [← Finset.card_erase_add_one hj, hc.card_eq _ fun h => hNonzero (by simp [h])]
  · obtain ⟨j, -, ha⟩ := mem_support_cechDiff ha
    exact hc.hLift38 _ l a ha i fun hi' => hi (Finset.mem_of_mem_erase hi')
  · obtain ⟨j, -, ha⟩ := mem_support_cechDiff ha
    exact hc _ l a ha

end ArithmeticCore.AbelianHeights2.AlgebraicTools

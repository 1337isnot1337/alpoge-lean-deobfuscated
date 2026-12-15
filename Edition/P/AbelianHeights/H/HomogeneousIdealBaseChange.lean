/- Reading edition
Shows that an ideal closed under homogeneous components is a homogeneous ideal. Deduces
that its image under a coefficient ring map is again closed under homogeneous components.
-/

module
public import P.AbelianHeights.G.GoodBaseChangeReductionSteps

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem isHomogeneous_of_homogeneousComponent_mem {ι R : Type} [CommRing R]
    {I : Ideal (MvPolynomial ι R)} (h : ∀ H ∈ I, ∀ m, homogeneousComponent m H ∈ I) :
    I.IsHomogeneous (homogeneousSubmodule ι R) := fun i r hr => by
  convert h r hr i using 1
  exact decomposition.decompose'_apply r i

theorem map_homogeneous_ideal_closed : homogeneousIdealBaseChange := by
  intro B T ι _ _ φ 𝔞 hHomog
  have hI := (isHomogeneous_of_homogeneousComponent_mem hHomog).toIdeal_homogeneousCore_eq_self
  have hMapHomog : (𝔞.map (MvPolynomial.map φ)).IsHomogeneous (homogeneousSubmodule ι T) := by
    rw [← hI]
    change (Ideal.span _).map _ |>.IsHomogeneous _
    rw [Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨_, ⟨⟨a, d, hd⟩, -, rfl⟩, rfl⟩
    exact ⟨d, (mem_homogeneousSubmodule d _).2 (((mem_homogeneousSubmodule d a).1 hd).map φ)⟩
  exact fun H hH m => homogeneousComponent_mem_of_mem hMapHomog hH m

end ArithmeticCore.AbelianHeights2.LogChartPatching

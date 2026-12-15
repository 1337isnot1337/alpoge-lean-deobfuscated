/- Reading edition
Combines lower bound, semistability, and auxiliary inputs to prove the imported height
bound criterion, using monotonicity of the degree and height conditions in the bound.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.N.NumberFieldRootExistence
set_option autoImplicit false

namespace CanonicalHeights2.P.reducesTo
open NumberField ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2

theorem indexWeight {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} {m : ImportedTopFormModel L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') : DegreeBelow2 m 𝔞 H → DegreeBelow2 m 𝔞 H' := fun ⟨I, a, b, c⟩ => ⟨I, a, b, c.trans h⟩

theorem height_bound_mono5 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {m : ImportedTopFormModel L K g} {H H' : ℝ}
    (h : H ≤ H') : formIdealHeightBound m H → formIdealHeightBound m H' := fun ⟨L₁, i, j, a, k⟩ => ⟨L₁, i, j, a, fun L' K' _ _ _ _ _ b hb => indexWeight h (k L' K' b hb)⟩

theorem heightCriterion_of_inputs (lb : faltingsHeightLeFormBound) (hSemistable2 : Semistable2.ModelDegreeBoundCriterion) (quarterMin : abelianBaseChangeExists) : ImportedHeightBoundCriterion := by
  intro K _ A H H'
  have main : ∀ {H H' : ℝ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), 1 ≤ H → (∀ w ∉ S, A.HasGoodReductionAt2 w) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
      (∀ ω : ImportedTopFormModel K A.functionField2 A.dim, ω.Regular2 → formIdealHeightBound ω H') → ImportedBelow A H := fun S h1 h2 h3 h4 h5 =>
    ⟨h1, ⟨S, h2, h3⟩, fun ω hω => ⟨height_bound_mono5 h4 (h5 ω hω), lb _ _ _ ω _ (fun x hx => by
      obtain ⟨L, _, _, _, y, hy⟩ := exists_numberField_root hx
      obtain ⟨A', ψ, c⟩ := quarterMin K L (algebraMap K L) A
      exact closure_subset2 ψ hx hy c.1 c.2.1) hω (height_bound_mono5 h4 (h5 ω hω)), fun 𝒩 h => (hSemistable2 K A ω 𝒩 hω h _).2 (height_bound_mono5 h4 (h5 ω hω))⟩⟩
  exact ⟨fun h ⟨h1, ⟨S, h2, h3⟩, h5⟩ => main S (h1.trans h) h2 (h3.trans h) h fun ω hω => (h5 ω hω).1, main⟩

end CanonicalHeights2.P.reducesTo

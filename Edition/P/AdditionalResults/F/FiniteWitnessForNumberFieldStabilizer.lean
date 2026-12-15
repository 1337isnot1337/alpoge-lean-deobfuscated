/- Reading edition
Proves that fixing a suitable finite set of algebraic numbers pointwise forces an
automorphism to fix a given number field pointwise.
-/

import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints

namespace AbelianVarietyArithmetic.GeometricPoint2

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : ComplexSubfield}

theorem exists_finset_for_field_stabilizer (M : ComplexSubfield) [NumberField M] :
    ∃ S : Finset AlgNumbers, ∀ g : RingAut AlgNumbers, (∀ a ∈ S, g a = a) → g ∈ absoluteGaloisGroup M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : AlgNumbers), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : AlgNumbers) * (b i : AlgNumbers) := by
    have := congrArg (algebraMap M AlgNumbers) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end AbelianVarietyArithmetic.GeometricPoint2

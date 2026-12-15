/- Reading edition
Packages local residue maps as linear functionals, expresses residue sums as finite sums
over places, and proves the trace pairing and derivation formulas.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields Polynomial
open scoped Classical

namespace TracePairing2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def residueFunctional2 [IsCurveFunctionField k K] (hL : residueLinear) (X : Frame k K) (y : Place5 k K) : K →ₗ[k] k where
  toFun := X.residue4 y
  map_add' f g := (hL k K X y f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul]
    exact (hL k K X y f 1 c).2

theorem reduce_integer_eq_finset_sum (X : Frame k K) (c : k) (η : K)
    (hfin : {y : Place5 k K | y.OrderAtLeast3 1 (X.x - algebraMap k K c)}.Finite) :
    fiberResidueSum X c η = ∑ y ∈ hfin.toFinset, X.residue4 y η :=
  finsum_mem_eq_finite_toFinset_sum (fun y => X.residue4 y η) hfin

end TracePairing2

open TracePairing2 in
theorem trace_pairing_proof : TracePairingStep := by
  intro hC hP hO hT hK k K _ _ _ _ X s b hB
  obtain ⟨-, -, -, hfin, -⟩ := hO k K X s b hB
  have hT' := hT k K X s b hB
  refine ⟨fun u => ?_, fun d a ha η hη => ?_⟩
  · refine ⟨∑ i, u i • ∑ y ∈ (hfin (b i)).toFinset, residueFunctional2 hC.basisData3 X y, fun η hη => ?_⟩
    rw [(hT' η hη).2.2.2 u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reduce_integer_eq_finset_sum X (b i) η (hfin (b i))]
    rfl
  · obtain ⟨hlift, θ, hθ, -⟩ := hP k K X
    obtain ⟨a', ⟨ha', haPrimeLift⟩, -⟩ := hlift d 0
    have e1 : derivationResidueSum X a η = derivationResidueSum X a' η :=
      (hθ d a ha ⟨η, hη⟩).trans (hθ d a' ha' ⟨η, hη⟩).symm
    rw [e1, hK k K X s b hB d a' ha' haPrimeLift η hη, (hT' η hη).2.2.2 (fun i => d (b i))]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val

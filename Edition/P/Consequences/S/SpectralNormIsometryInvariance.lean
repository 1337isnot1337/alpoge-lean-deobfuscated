/- Reading edition
For a complete ultrametric field, any ring automorphism of the algebraic closure lifting a
norm-preserving automorphism of the base field preserves the spectral norm.
-/

module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace ArithmeticResults


theorem spectralNorm_map_of_isometric_lift {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {sigmaK : K ≃+* K} (hiso : ∀ x, ‖sigmaK x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (sigmaK x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (sigmaK : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have hMinpolyMap := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← hMinpolyMap]
  unfold spectralValue
  congr 1
  funext n
  have hNatDegree : (Polynomial.map (sigmaK : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (sigmaK : K →+* K)) sigmaK.injective _
  simp only [spectralValueTerms, hNatDegree, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end ArithmeticResults

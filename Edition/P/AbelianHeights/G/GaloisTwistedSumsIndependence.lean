/- Reading edition
Proves that sums twisted by field automorphisms of ℂ, built from a dual pair of algebraic
numbers, remain algebraically independent, using a conjugation lemma that keeps algebraic
numbers algebraic.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Dual MvPolynomial

namespace TwistedSumIndependence

variable [Algebra AlgebraicNumbers3 ℂ]

theorem exists_algebra_map_eq (σ : ℂ ≃+* ℂ) (x : AlgebraicNumbers3) :
    ∃ c : AlgebraicNumbers3, algebraMap AlgebraicNumbers3 ℂ c = σ (algebraMap AlgebraicNumbers3 ℂ x) := by
  set z := σ (algebraMap AlgebraicNumbers3 ℂ x)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral AlgebraicNumbers3 z :=
    ((hx.map (IsScalarTower.toAlgHom ℚ AlgebraicNumbers3 ℂ)).map σ.toRingHom.toRatAlgHom).tower_top
  have hq : (minpoly AlgebraicNumbers3 z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly AlgebraicNumbers3 z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers3 (minpoly.irreducible hz)
  have hr : Polynomial.aeval z (minpoly AlgebraicNumbers3 z) = 0 := minpoly.aeval AlgebraicNumbers3 z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hr
  exact ⟨-(minpoly AlgebraicNumbers3 z).coeff 0, by rw [map_neg]; exact hr.symm⟩

end TwistedSumIndependence

public theorem twisted_sums_algIndependent : ThetaFormData := by
  intro _ L m J I R _ _ _ θ θ' T τ hd hT hτ
  classical
  choose c hc using fun (r : R) (j : J) => TwistedSumIndependence.exists_algebra_map_eq (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => TwistedSumIndependence.exists_algebra_map_eq (τ r) (θ' j)
  have hOrthonormal : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap AlgebraicNumbers3 ℂ).injective
    have hsum : algebraMap AlgebraicNumbers3 ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap AlgebraicNumbers3 ℂ (θ j)) * algebraMap AlgebraicNumbers3 ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) AlgebraicNumbers3 := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) AlgebraicNumbers3 →ₐ[AlgebraicNumbers3] MvPolynomial (R × I) AlgebraicNumbers3 :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id AlgebraicNumbers3 _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hOrthonormal]
    simp
  have hY : AlgebraicIndependent AlgebraicNumbers3 Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have hIndepMap := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert hIndepMap using 1
  ext a
  simp [Y, map_sum, hc]

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm

/- Reading edition
Constructs the cubic number field ℚ(∛28) and the projective Weierstrass curve with
coefficients (∛28, 0, 1, 0, 0) having unit discriminant Δ = 1, yielding an everywhere
good-reduction abelian variety witness.
-/

import P.AbelianHeights.G.GoodReductionAbelianVarietyStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual

open AlgebraicGeometry NumberField Neron2 AbelianVarietyArithmetic Hypotheses Torsion5

namespace ExistsGoodReductionAbelianVariety

def cbrt28 : AlgNumbers := Classical.choose (IsAlgClosed.exists_pow_nat_eq (28 : AlgNumbers) (by norm_num : 0 < 3))

theorem cbrt28_pow_three : cbrt28 ^ 3 = 28 :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (28 : AlgNumbers) (by norm_num : 0 < 3))

abbrev CubicField28 : ComplexSubfield := IntermediateField.adjoin ℚ {cbrt28}

instance : NumberField CubicField28 where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic cbrt28).isIntegral

def cbrt28Elem : CubicField28 := ⟨cbrt28, IntermediateField.mem_adjoin_simple_self ℚ cbrt28⟩

theorem cbrt28Elem_pow_three : cbrt28Elem ^ 3 = 28 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact cbrt28_pow_three.trans (map_ofNat (algebraMap CubicField28 AlgNumbers) 28).symm

def cbrt28Int : 𝓞 CubicField28 :=
  ⟨cbrt28Elem, by
    refine IsIntegral.of_pow (by norm_num : 0 < 3) ?_
    rw [cbrt28Elem_pow_three]
    have hIntegral := (28 : 𝓞 CubicField28).isIntegral_coe
    rwa [map_ofNat] at hIntegral⟩

theorem cbrt28Int_pow_three : cbrt28Int ^ 3 = 28 := by
  apply RingOfIntegers.ext
  push_cast
  exact cbrt28Elem_pow_three

def integralCurve : WeierstrassCurve.Projective (𝓞 CubicField28) := ⟨cbrt28Int, 0, 1, 0, 0⟩

theorem integralCurve_discr : integralCurve.Δ = 1 := by
  have h := cbrt28Int_pow_three
  simp only [integralCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  linear_combination h

def genericCurve : WeierstrassCurve.Projective CubicField28 :=
  integralCurve.map (algebraMap (𝓞 CubicField28) CubicField28)

instance : genericCurve.IsElliptic :=
  ⟨by rw [genericCurve, WeierstrassCurve.map_Δ, integralCurve_discr, map_one]; exact isUnit_one⟩

end ExistsGoodReductionAbelianVariety

open ExistsGoodReductionAbelianVariety in
theorem exists_good_reduction_abelian_variety : ExistsGoodReductionAbelianVariety := by
  intro hUp hProductBound hEstimates hIdealEqT exists_dim_bound hHomogeneousAux hAuxInput g
  obtain ⟨E, c, hdim, hc⟩ := exists_dim_bound hEstimates hIdealEqT CubicField28 genericCurve
  have hE : HasGoodReductionModel (⟨E.X, E.grp, E.proper, E.integral⟩ : AbelianVariety2 CubicField28) :=
    hAuxInput hHomogeneousAux CubicField28 integralCurve E c (by rw [integralCurve_discr]; exact isUnit_one)
      (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have key (n : ℕ) : ∃ B : AbelianVariety2 CubicField28, B.dim = n ∧ HasGoodReductionModel B := by
    induction n with
    | zero => exact (hProductBound CubicField28).1
    | succ n ih =>
      obtain ⟨B, hB, hBSpec⟩ := ih
      obtain ⟨C, hC, hCSpec⟩ := (hProductBound CubicField28).2 B _ hBSpec hE
      exact ⟨C, hC.trans (by rw [hB]; exact congrArg (n + ·) hdim), hCSpec⟩
  obtain ⟨A, hA, hASpec⟩ := key g
  refine ⟨CubicField28, inferInstance, A, hA, fun L _ _ a => ?_⟩
  obtain ⟨A', ψ, hψ, 𝒩, hNSpec⟩ := hUp CubicField28 L a A hASpec
  exact ⟨A', ψ, 𝒩, hψ, hNSpec⟩

end ArithmeticCore.AbelianHeights2.Dual

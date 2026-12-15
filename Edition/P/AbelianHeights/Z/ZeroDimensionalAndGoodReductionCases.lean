/- Reading edition
Handles zero-dimensional abelian varieties by producing period data and surjectivity onto
the function field, and shows good reduction holds outside a finite set of places.
-/

import P.AbelianHeights.M.ModularHypothesisChainStatements
import P.AbelianHeights.I.IntegralFunctionsAreConstants
import P.AbelianHeights.A.AbelianFunctionFieldTranscendenceDegree
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.AdditionalResults.U.UniformizationAndLatticeConsequences

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open NumberField IsDedekindDomain

namespace Small2

theorem has_period_matrix_dim_zero (K : IntermediateField ℚ AlgebraicNumbers3) (A : AbelianVariety2 K)
    (hd : A.dim = 0) : A.hasSiegelPeriodMatrix := by
  obtain ⟨c⟩ := Hypotheses.exists_uniformization_coordinates K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers3 := AlgebraicClosure.isAlgebraic ℚ
  let σ : K →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers3 →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap K AlgebraicNumbers3)
  obtain ⟨u, hu⟩ := c.exp σ
  have h0 : ∀ v : Fin A.dim → ℂ, v = 0 := fun v ↦ funext fun i ↦ absurd i.2 (by omega)
  have hImI : (Complex.I • (1 : Matrix (Fin A.dim) (Fin A.dim) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨σ, Complex.I • 1, ⟨Matrix.isSymm_one.smul _, hImI ▸ Matrix.PosDef.one⟩, c.U, c.t, u, 1,
    ⟨hu.1, hu.2, hu.3, hu.4⟩, by simp, fun v ↦ ⟨fun _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩, fun _ ↦ ?_⟩⟩
  rw [h0 v, Matrix.mulVec_zero]
  exact u.map_zero

theorem functionField_surjective_dim_zero {F : Type} [Field F] (A : AbelianVariety2 F)
    (hd : A.dim = 0) : Function.Surjective (algebraMap F A.functionField2) := by
  have h := function_field_trdeg_le_dim F A
  rw [hd, Nat.cast_zero, nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact fun x ↦ integral_mem_range_algebraMap F A x (h.isAlgebraic x).isIntegral

theorem exists_good_reduction_cofinite (K : IntermediateField ℚ AlgebraicNumbers3) [NumberField K] (A : AbelianVariety2 K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.HasGoodReductionAt2 w := by
  obtain ⟨-, S, good⟩ := PeriodLatticeRealization.goodReduction_almost_everywhere K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  exact ⟨S, fun w hw γ hγ ⟨p, _, e, above, inertia⟩ m P hm hP ↦
    good w hw ⟨γ.toRingEquiv, fun z hz ↦ hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz ↦ by simpa using inertia z hz⟩ m P
      (by simpa [AbelianVarietyGalois.placeDividesInt] using hm) hP⟩

end Small2

theorem small_cases_hold : DerivationIntegrality4 := by
  intro K _ A
  exact ⟨fun hd ↦ ⟨Small2.has_period_matrix_dim_zero K A hd,
    Small2.functionField_surjective_dim_zero A hd⟩, Small2.exists_good_reduction_cofinite K A⟩

end ArithmeticCore.AbelianHeights2.Dual

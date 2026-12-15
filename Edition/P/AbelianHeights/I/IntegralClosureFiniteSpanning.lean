/- Reading edition
Produces a bounded family of integral generator-field elements whose span over the
generator algebra contains every integral element of the generator field.
-/

module
public import P.AbelianHeights.T.ThetaGeneratorsAndWeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}
theorem exists_integral_spanning_family {G : ℕ → ℕ} (hC : BoundedIntegralClosureGenerators G) (E : IndependentParameterField) (ψ : FunctionField3 g →+* E.K) {s : ℕ}
    (hw : E.StructuralData s fun o => ψ (thetaGenerator2 g M o)) :
    ∃ z : Fin (G s) → FunctionField3 g, E.StructuralData (G s) (fun i => ψ (z i)) ∧
      (∀ i, z i ∈ thetaGeneratorField g M ∧ IsIntegral (thetaGeneratorAlgebra2 g M) (z i)) ∧
      ∀ x ∈ thetaGeneratorField g M, IsIntegral (thetaGeneratorAlgebra2 g M) x →
        x ∈ Submodule.span (thetaGeneratorAlgebra2 g M) (Set.range z) := by
  classical
  set w := fun o => ψ (thetaGenerator2 g M o)
  obtain ⟨z', hProductLe, hz', hZRel⟩ := hC E s _ w hw
  set psiAlg : FunctionField3 g →ₐ[ℚ] E.K := ψ.toRatAlgHom
  have hinj : Function.Injective ψ := ψ.injective
  have hgen : ∀ y ∈ gen w, ∃ x ∈ thetaGeneratorField g M, ψ x = y := by
    intro y hy
    have hle : (gen w).toSubfield ≤ (thetaGeneratorField g M).map ψ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · rintro _ ⟨o, rfl⟩
        exact Subfield.mem_map.2 ⟨thetaGenerator2 g M o, Subfield.subset_closure ⟨o, rfl⟩, rfl⟩
    exact Subfield.mem_map.1 (hle hy)
  have hPsiMem : ∀ r ∈ thetaGeneratorAlgebra2 g M, ψ r ∈ rationalAdjoin w := by
    have hle : thetaGeneratorAlgebra2 g M ≤ (rationalAdjoin w).comap psiAlg := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Algebra.subset_adjoin ⟨o, rfl⟩)
    exact fun r hr => hle hr
  have hSurjOn : ∀ t ∈ rationalAdjoin w, ∃ r ∈ thetaGeneratorAlgebra2 g M, ψ r = t := by
    have hle : rationalAdjoin w ≤ (thetaGeneratorAlgebra2 g M).map psiAlg := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Subalgebra.mem_map.2 ⟨thetaGenerator2 g M o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩)
    exact fun t ht => Subalgebra.mem_map.1 (hle ht)
  let f : thetaGeneratorAlgebra2 g M →ₐ[ℚ] rationalAdjoin w :=
    (psiAlg.comp (thetaGeneratorAlgebra2 g M).val).codRestrict _ fun r => hPsiMem r r.2
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨r, hr, rfl⟩ := hSurjOn t ht
    exact ⟨⟨r, hr⟩, rfl⟩
  have hcomm : (algebraMap (rationalAdjoin w) E.K).comp f.toRingHom =
      ψ.comp (algebraMap (thetaGeneratorAlgebra2 g M) (FunctionField3 g)) := RingHom.ext fun _ => rfl
  have hIntegralPullback : ∀ x, IsIntegral (rationalAdjoin w) (ψ x) → IsIntegral (thetaGeneratorAlgebra2 g M) x := by
    rintro x ⟨p, hpMonic, hp⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f.toRingHom hf p)) hpMonic
    refine ⟨q, hqm, hinj ?_⟩
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hq, hp, map_zero]
  choose z hZMem10 hPsiZeroAux using fun i => hgen (z' i) (hz' i).1
  obtain rfl : z' = fun i => ψ (z i) := funext fun i => (hPsiZeroAux i).symm
  refine ⟨z, hProductLe, fun i => ⟨hZMem10 i, hIntegralPullback _ (hz' i).2⟩, fun x hx hxi => ?_⟩
  have hmem : ψ x ∈ gen w := by
    have hle : thetaGeneratorField g M ≤ (gen w).toSubfield.comap ψ := Subfield.closure_le.2 (by
      rintro _ ⟨o, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩)
    exact hle hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hZRel _ hmem (IsIntegral.map_of_comp_eq f.toRingHom ψ hcomm hxi))
  choose r hr using fun i => hf (c i)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨r, hinj ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr i]
  rfl

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

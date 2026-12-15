/- Reading edition
Unites the valuation supports of finitely many bounded-height elements and bounds the
normalized logarithmic norm sum by twice their number times the height bound.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain

open scoped Classical in
private theorem normalized_log_norm_biUnion_le {F ι : Type} [Field F] [NumberField F] (Y : Finset ι)
    (f : ι → Finset (HeightOneSpectrum (𝓞 F))) :
    normalizedLogNormSum (Y.biUnion f) ≤ ∑ y ∈ Y, normalizedLogNormSum (f y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp [normalizedLogNormSum]
  | insert a Y ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (normalized_log_norm_union_le _ _).trans (add_le_add le_rfl ih)

theorem exists_bounded_valuation_support : BoundedNonunitPrimeSupport := by
  classical
  intro F _ _ Y b hY
  refine ⟨Y.biUnion valuationSupport, ?_, fun v hWitness y hy hy0 ↦ ?_⟩
  · calc normalizedLogNormSum (Y.biUnion valuationSupport)
        ≤ ∑ y ∈ Y, normalizedLogNormSum (valuationSupport y) := normalized_log_norm_biUnion_le Y valuationSupport
      _ ≤ ∑ _y ∈ Y, 2 * b :=
        Finset.sum_le_sum fun y hy ↦ (support_log_norm_le_twice_ht y).trans (by linarith [hY y hy])
      _ = 2 * Y.card * b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · by_contra h
    exact hWitness (Finset.mem_biUnion.mpr ⟨y, hy, (mem_valuationSupport_iff hy0).mpr h⟩)

end ArithmeticResults.HomogeneousMap

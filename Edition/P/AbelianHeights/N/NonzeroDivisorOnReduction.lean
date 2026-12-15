/- Reading edition
Shows the coordinate ratios remain nonzero divisors after reducing a localized base, using
monotonicity and localization properties of principal opens.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem localization_of_le_principal {A : Subalgebra R K} {h : R}
    [IsLocalization.Away h (adjoinInverse K h)] (hle : A ≤ adjoinInverse K h) :
    letI := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (algebraMap R A h) (adjoinInverse K h) := by
  let := (Subalgebra.inclusion hle).toAlgebra
  have hAlgebraMap : ∀ r : R, algebraMap A (adjoinInverse K h) (algebraMap R A r) = algebraMap R (adjoinInverse K h) r :=
    fun _ ↦ rfl
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun a b hab ↦ ⟨0, ?_⟩)
  · rw [hAlgebraMap]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨⟨a, -, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨n, algebraMap R A a, by simpa [hAlgebraMap] using hz⟩
  · simpa using (Subalgebra.inclusion_injective hle) hab

theorem nonzeroDivisorReduction_holds : nonzeroDivisorReduction := by
  intro hloc hAux R K _ _ _ g F k _ ρ i h L _ _ _ _ hh hd hL
  obtain ⟨_, hmono⟩ := hloc R K F.injective h hh
  have hle : adjoinInverse K (F.den i) ≤ adjoinInverse K h := hmono _ hd
  let : Algebra (adjoinInverse K (F.den i)) (adjoinInverse K h) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (adjoinInverse K (F.den i)) (adjoinInverse K h) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra (adjoinInverse K (F.den i)) L :=
    ((algebraMap (adjoinInverse K h) L).comp (algebraMap (adjoinInverse K (F.den i)) (adjoinInverse K h))).toAlgebra
  have : IsScalarTower (adjoinInverse K (F.den i)) (adjoinInverse K h) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := localization_of_le_principal hle
  exact (hAux _ _ K _ (Submonoid.powers (algebraMap R _ h)) F.coord).2.1 L
    (ρ.regular i L hL)

end ArithmeticCore.AbelianHeights2.LogChartPatching

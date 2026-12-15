/- Reading edition
Constructs compatible form data by identifying base-changed graded pieces with regular
functions and transporting forms along linear maps assembled from chart fields.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  {π : PolynomialFrameModel F B} {𝒟 : PatchDatum F B T}

private theorem mem_regular_functions_iff_mem_range (hT : isGoodPatch F B T) (hScale44 : π.IsNormalized 𝒟) {m : ℕ}
    (hm : F.order ≤ m) (z : T ⊗[B] ratioAlgebra B F.coord) :
    z ∈ 𝒟.poleBoundedSubmodule2 m ↔ z ∈ LinearMap.range (gradedToChartBase F B T m) := by
  obtain ⟨-, -, -, hPoleSpec, hMemPole, -⟩ := hScale44
  change (∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.chart2 c) ↔ _
  simp only [hPoleSpec, hMemPole]
  exact (hT.2.2.2.2 m hm).2 z

private def regularPieceEquiv (hT : isGoodPatch F B T) (hScale44 : π.IsNormalized 𝒟) {m : ℕ}
    (hm : F.order ≤ m) : T ⊗[B] gradedPiece B F.coord m ≃ₗ[T] 𝒟.poleBoundedSubmodule2 m :=
  (LinearEquiv.ofInjective _ (hT.2.2.2.2 m hm).1).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun z => (mem_regular_functions_iff_mem_range hT hScale44 hm z).symm))

private theorem prod_chartUnit_mem_regular (hT : isGoodPatch F B T) (hScale44 : π.IsNormalized 𝒟)
    (β : Fin F.order → F.Source2) :
    ∏ i, (chartUnit F B T (β i) : T ⊗[B] ratioAlgebra B F.coord) ∈ 𝒟.poleBoundedSubmodule2 F.order := by
  refine (mem_regular_functions_iff_mem_range hT hScale44 le_rfl _).2
    ⟨1 ⊗ₜ ⟨indexedProduct F.coord β, monomialProduct_mem_gradedPiece _ _ _⟩, ?_⟩
  rw [LinearMap.baseChange_tmul]
  simp only [chartUnit, baseChangeRatioUnit, Units.coe_map, ← map_prod]
  congr 1
  ext
  simp [gradedPieceToTorus, indexedProduct, coordRatioUnit, Finset.prod_div_distrib]

variable (π 𝒟) in
private def formsToRegularMap (E : Fin g → F.Target5) (j : Fin g) :
    𝒟.forms2 →ₗ[T] 𝒟.poleBoundedSubmodule2 (F.order + 2) :=
  LinearMap.codRestrict _ ((↑(π.minorUnit.map (algebraMap B T)).unit⁻¹ : T) •
    ∑ i, algebraMap B T (π.weightedReplacementMinor E j i) • (LinearMap.proj i ∘ₗ 𝒟.forms2.subtype)) fun ω => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (ω.2 i (Set.mem_univ i)))

theorem compatibleFormsExist_holds : compatibleFormsExist := by
  intro R K _ _ _ g F B T _ _ _ _ _ π 𝒟 hT hScale44
  let e := regularPieceEquiv hT hScale44 (Nat.le_add_right F.order 2)
  refine ⟨⟨fun β => ⟨_, prod_chartUnit_mem_regular hT hScale44 β⟩, fun q =>
    baseChangeForm B T (π.form q.2.2) ∘ₗ e.symm.toLinearMap ∘ₗ formsToRegularMap π 𝒟 q.1 q.2.1⟩,
    fun β => rfl, fun E j l ω t ht => ?_⟩
  change baseChangeForm B T (π.form l) (e.symm (formsToRegularMap π 𝒟 E j ω)) = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext
  change _ = gradedToChartBase F B T _ t
  simp only [formsToRegularMap, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [← ht, smul_smul, IsUnit.val_inv_mul, one_smul]

end ArithmeticCore.AbelianHeights2.LogChartPatching

/- Reading edition
Bounds the reduced valuation of differential combinations of regular functions under a
separating reduction, and shows a finite set of good constants ensures reductions preserve
the genus.
-/

module
public import P.Arithmetic.F.FiniteCoefficientControlForReduction
public import P.Arithmetic.R.RegularDifferentialsFromDerivatives
public import P.Arithmetic.G.GoodReductionRiemannRochLifts
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

theorem reduced_differential_valuation_le [IsAlgClosed k] [hasGraphSizeBound k L] {hFirstCoord2 ExtendedLabel : Type} [Field hFirstCoord2] [Field ExtendedLabel] [Algebra hFirstCoord2 ExtendedLabel]
    [IsAlgClosed hFirstCoord2] [hasGraphSizeBound hFirstCoord2 ExtendedLabel] {R : FrobeniusPointReduction k L hFirstCoord2 ExtendedLabel} (hP : R.IsSeparatingReduction x) {t : L} (ht : R.IsGoodReductionParameter t) {n : ℕ}
    {a b : Fin n → L} (ha : ∀ i, a i ∈ affineRegularRing k t) (hb : ∀ i, b i ∈ affineRegularRing k t)
    (haCondition : ∀ i, a i ∈ R.W) (hProdNe3 : ∀ i, b i ∈ R.W) {Q : Place2 hFirstCoord2 ExtendedLabel} (hQ : Q.1 (R.localBallFamily t) ≤ 1) :
    Q.1 (R.localBallFamily (∑ i, a i * derivWithRespectTo k x (b i))) ≤ WithZero.exp (differentialDivisor hFirstCoord2 (R.localBallFamily x) Q) := by
  rw [reduce_sum2 fun i _ => mul_mem (haCondition i) (hP.derivMem _ (hProdNe3 i))]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [reduce_mul3 (haCondition i) (hP.derivMem _ (hProdNe3 i)), hP.mapDeriv _ (hProdNe3 i), map_mul]
  exact mul_le_of_le_one_of_le (ht.reduce_mem_integral_closure (ha i) Q hQ)
    (valuation_deriv_le_exp_divisor hP.reductionCondition (ht.reduce_mem_integral_closure (hb i) Q hQ))

theorem genus_eq_of_good_reduction [IsAlgClosed k] [hasGraphSizeBound k L] (hx : isSeparatingParameter k x)
    (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) :
    ∃ T : Finset k, ∀ (hFirstCoord2 ExtendedLabel : Type) [Field hFirstCoord2] [Field ExtendedLabel] [Algebra hFirstCoord2 ExtendedLabel] [IsAlgClosed hFirstCoord2] [hasGraphSizeBound hFirstCoord2 ExtendedLabel]
      (R : FrobeniusPointReduction k L hFirstCoord2 ExtendedLabel), R.IsFrame2 x y → (∀ a ∈ T, a ∈ R.baseValuationSubring) → R.IsSeparatingReduction x →
        genus2 k L = genus2 hFirstCoord2 ExtendedLabel := by
  classical
  let e := Module.finBasis k (combinedStageValue (differentialDivisor k x))
  let u : Fin (finrank k (combinedStageValue (differentialDivisor k x))) → L := fun i => (e i : L)
  have hu : LinearIndependent k u := e.linearIndependent.map' _ (combinedStageValue (differentialDivisor k x)).ker_subtype
  have hmem : ∀ i, u i ∈ combinedStageValue (differentialDivisor k x) := fun i => (e i).2
  have hxi : Transcendental k x⁻¹ := fun h => hx.1 (IsAlgebraic.inv_iff.1 h)
  choose n a b ha hb hab using fun i => exists_sum_regular_mul_deriv hx hx.1 (hmem i)
  choose n' a' b' ha' hb' hab' using fun i => exists_sum_regular_mul_deriv hx hxi (hmem i)
  obtain ⟨T₁, hT₁⟩ := exists_finite_coeffs_for_independence hy hu
  let s : Finset L := Finset.univ.biUnion fun i =>
    (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪ (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i))
  obtain ⟨T₂, hT₂⟩ := exists_finite_coeffs_for_mem hy s
  refine ⟨T₁ ∪ T₂, fun hFirstCoord2 ExtendedLabel _ _ _ _ _ R hF hT hP => le_antisymm ?_ hF.regular4.residue_genus_le_genus⟩
  have hO := hT₁ hFirstCoord2 ExtendedLabel R hF fun c hc => hT c (Finset.mem_union_left _ hc)
  have hW := hT₂ hFirstCoord2 ExtendedLabel R hF fun c hc => hT c (Finset.mem_union_right _ hc)
  have hISpec : ∀ i, ∀ {f : L}, f ∈ (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪
      (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i)) → f ∈ s :=
    fun i _ hf => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩
  have hMapAux4 : ∀ {m : ℕ} {g : Fin m → L} (j : Fin m), g j ∈ Finset.univ.image g :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hs : ∀ i, (∀ j, a i j ∈ R.W) ∧ (∀ j, b i j ∈ R.W) ∧ (∀ j, a' i j ∈ R.W) ∧ (∀ j, b' i j ∈ R.W) :=
    fun i => ⟨fun j => hW _ (hISpec i (Finset.mem_union_left _ (Finset.mem_union_left _ (hMapAux4 j)))),
      fun j => hW _ (hISpec i (Finset.mem_union_left _ (Finset.mem_union_right _ (hMapAux4 j)))),
      fun j => hW _ (hISpec i (Finset.mem_union_right _ (Finset.mem_union_left _ (hMapAux4 j)))),
      fun j => hW _ (hISpec i (Finset.mem_union_right _ (Finset.mem_union_right _ (hMapAux4 j))))⟩
  have hres : ∀ i, R.localBallFamily (u i) ∈ combinedStageValue (differentialDivisor hFirstCoord2 (R.localBallFamily x)) := by
    intro i Q
    by_cases hQ : Q.1 (R.localBallFamily x) ≤ 1
    · rw [hab i]
      exact reduced_differential_valuation_le hP hF.regular4 (ha i) (hb i) (hs i).1 (hs i).2.1 hQ
    · have hQ' : Q.1 (R.localBallFamily x⁻¹) ≤ 1 := by
        rw [reduce_inv, map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hQ))
      rw [hab' i]
      exact reduced_differential_valuation_le hP hF.regular4.inv2 (ha' i) (hb' i) (hs i).2.2.1 (hs i).2.2.2 hQ'
  have hli : LinearIndependent hFirstCoord2 fun i => (⟨R.localBallFamily (u i), hres i⟩ : combinedStageValue (differentialDivisor hFirstCoord2 (R.localBallFamily x))) :=
    LinearIndependent.of_comp (combinedStageValue (differentialDivisor hFirstCoord2 (R.localBallFamily x))).subtype hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := (canonical_degree_and_dimension hx).2
  have h2 := (canonical_degree_and_dimension hP.reductionCondition).2
  unfold divisorSpaceDimension at h1 h2
  omega

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration

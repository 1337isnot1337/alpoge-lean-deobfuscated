/- Reading edition
Proves that finitely many elements of a field with a place and transcendence frame descend
to a number field model. The model is compatible with the given embeddings and with the
valuation on constants.
-/

module
public import P.AbelianHeights.V.ValuedNumberFieldModelDescent

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ExistsBelowPlace
open NumberField
open scoped NNReal

public theorem number_field_model_descent : ValuedModelDescentProp := by
  intro hNormAux rescaledSupportFiber L K F _ _ _ _ _ _ a ψ hClosed g s v T S hv hT
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers3 F).injective
  obtain ⟨hfin, hFiber⟩ := rescaledSupportFiber L K F a ψ hClosed
  obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin (S ∪ Finset.univ.image T) ∅
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let b₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a₁ : L₁ →+* AlgebraicNumbers3 := algebraMap L₁ AlgebraicNumbers3
  have hab₁ : a₁.comp b₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, hExtension2⟩ := hFiber L₁ b₁ a₁ hab₁
  obtain ⟨ψ₁, hPsiClosure, hψ₁, hPsiRange⟩ := hExtension2 K₁ hK₁
  have hS₁ : ∀ z ∈ (S ∪ Finset.univ.image T : Finset F), z ∈ ψ₁.fieldRange := by
    intro z hz
    rw [hPsiRange]
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (show (L₁ : Set AlgebraicNumbers3) ⊆ Set.range a₁ from fun c hc => ⟨⟨c, hc⟩, rfl⟩))) (hS hz)
  choose T₁ hT₁ using fun i => RingHom.mem_fieldRange.mp (hS₁ (T i) (by simp))
  have hCompEq : ψ₁ ∘ T₁ = T := funext hT₁
  have hB₁ : IsFiniteTranscendenceBasis2 L₁ T₁ := (hNormAux L₁ K₁ F a₁ ψ₁ hPsiClosure g 0 T₁).1.mpr (by rw [hCompEq]; exact hT)
  haveI : FiniteDimensional (IntermediateField.adjoin L₁ (Set.range T₁)) K₁ := hB₁.2
  let basisK := Module.finBasis (IntermediateField.adjoin L₁ (Set.range T₁)) K₁
  let bQ := Module.finBasis ℚ L₁
  let f : L₁ →+* F := (algebraMap AlgebraicNumbers3 F).comp a₁
  let G : Finset F := Finset.univ.image (fun i => ψ₁ (T₁ i)) ∪ Finset.univ.image (fun k => ψ₁ (basisK k)) ∪
    Finset.univ.image (fun k => f (bQ k))
  obtain ⟨levelIdx, π, hLevel, hπ, -, -, signBit⟩ := hv.level G
  have hImageMem14 : ∀ c : L₁, f c ∈ levelIdx := by
    intro c
    rw [← bQ.sum_repr c, map_sum]
    exact sum_mem fun k _ => by
      rw [map_rat_smul]
      exact SubfieldClass.qsmul_mem levelIdx _ (hLevel (by simp [G]))
  have hPsiMem9 : ∀ y : K₁, ψ₁ y ∈ levelIdx := by
    let P : IntermediateField L₁ K₁ := (levelIdx.comap ψ₁).toIntermediateField fun c => by
      show ψ₁ (algebraMap L₁ K₁ c) ∈ levelIdx
      rw [← RingHom.comp_apply, hPsiClosure.1]
      exact hImageMem14 c
    have hM : IntermediateField.adjoin L₁ (Set.range T₁) ≤ P := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hLevel (by simp [G])
    intro y
    rw [← basisK.sum_repr y, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hM (basisK.repr y k).2) (hLevel (by simp [G]))
  let L' : IntermediateField ℚ AlgebraicNumbers3 := L₁ ⊔ IntermediateField.adjoin ℚ {π}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
  haveI : FiniteDimensional ℚ L' := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L' := ⟨⟩
  have hBaseLeSup : L₁ ≤ L' := le_sup_left
  have hPiMemSup : π ∈ L' := (le_sup_right : IntermediateField.adjoin ℚ {π} ≤ L₁ ⊔ IntermediateField.adjoin ℚ {π})
    (IntermediateField.mem_adjoin_simple_self ℚ π)
  have hAlgebraMapMem : ∀ c : L', algebraMap AlgebraicNumbers3 F (c : AlgebraicNumbers3) ∈ levelIdx := by
    let Q : IntermediateField ℚ AlgebraicNumbers3 := (levelIdx.comap (algebraMap AlgebraicNumbers3 F)).toIntermediateField fun r => by
      show algebraMap AlgebraicNumbers3 F (algebraMap ℚ AlgebraicNumbers3 r) ∈ levelIdx
      rw [eq_ratCast (algebraMap ℚ AlgebraicNumbers3) r, map_ratCast]
      exact SubfieldClass.ratCast_mem levelIdx r
    have hQ : L' ≤ Q := sup_le (fun c hc => hImageMem14 ⟨c, hc⟩) (IntermediateField.adjoin_simple_le_iff.mpr hπ)
    exact fun c => hQ c.2
  let b : L →+* L' := a.codRestrict L' fun x => hBaseLeSup (hra ⟨x, rfl⟩)
  let a' : L' →+* AlgebraicNumbers3 := algebraMap L' AlgebraicNumbers3
  have hab : a'.comp b = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, hExtension⟩ := hFiber L' b a' hab
  obtain ⟨ψ', hClosure, hPsiProp, hrange⟩ := hExtension K' hK'
  refine ⟨L', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, a', ψ', hK', hab,
    hClosure, hPsiProp, ?_, ?_⟩
  · intro z hz
    have h1 := hS (show z ∈ ((S ∪ Finset.univ.image T : Finset F) : Set F) by simp [Finset.mem_coe.mp hz])
    have h2 : z ∈ ψ'.fieldRange := by
      rw [hrange]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
        (show (L₁ : Set AlgebraicNumbers3) ⊆ Set.range a' from fun c hc => ⟨⟨c, hBaseLeSup hc⟩, rfl⟩))) h1
    exact RingHom.mem_fieldRange.mp h2
  · intro x
    have hx : ψ' x ∈ levelIdx := by
      have h1 : ψ' x ∈ ψ'.fieldRange := RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
      rw [hrange] at h1
      refine (Subfield.closure_le.mpr ?_) h1
      rintro _ (⟨y, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [← hψ₁]
        exact hPsiMem9 _
      · exact hAlgebraMapMem c
    by_cases h0 : ψ' x = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := signBit _ hx h0
      refine ⟨⟨π, hPiMemSup⟩ ^ n, ?_⟩
      rw [hn, map_zpow₀, map_zpow₀]
      rfl

end ExistsBelowPlace
end ArithmeticCore.AbelianHeights2.Dual

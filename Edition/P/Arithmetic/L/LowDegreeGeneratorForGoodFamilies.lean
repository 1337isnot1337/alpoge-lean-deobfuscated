/- Reading edition
Proves that every good family member admits an intermediate field and transcendental
element over which the field has positive degree at most 2g − 2, assembling canonical and
form estimates.
-/

import P.Arithmetic.S.SpecializingUniversalElements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3

open Module IntermediateField Polynomial ArithmeticCore.ValuedFunctionFields UniversalSpecialization

theorem good_family_low_degree_generator : LowDegreeGeneratorStep := by
  intro hAlg form canon g hg Ω F _ _ _ _ hG n K _ _ hP
  obtain ⟨i, p, hip, hgen, hP2⟩ := hP
  obtain ⟨hMU, -, hind⟩ := form g hg Ω F hG
  obtain ⟨t₀, ht₀, hT0, hMonic⟩ := canon g hg Ω F hG
  have := hG.saturated_of_lift_base
  have : FiniteDimensional Ω⟮t₀⟯ F :=
    (hAlg.saturated_of_lift_base.poleDegree Ω F t₀ fun c hc => hT0 (hc ▸ isAlgebraic_algebraMap c)).1
  have hU : ∀ μ : fieldOfModuli Ω F, algebraMap Ω F μ ∈ semilinearFixedField Ω F := fun μ => (hMU μ).2 μ.2
  have hpi : ∀ l, (p l).comp (rigidToUniversal hU) = i.toRingHom := fun l => RingHom.ext fun μ => hip l μ _ rfl
  let L : IntermediateField ℂ K := adjoin ℂ (Set.range i ∪ ⋃ l : Fin n, Set.range (p l.castSucc))
  have hIMem : ∀ μ, i μ ∈ L := fun μ => subset_adjoin _ _ (Or.inl ⟨μ, rfl⟩)
  have hAdjoinTop : adjoin ℂ ((L : Set K) ∪ Set.range (p (Fin.last n))) = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro x (⟨μ, rfl⟩ | hx)
    · exact subset_adjoin _ _ (Or.inl (hIMem μ))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact subset_adjoin _ _ (Or.inr hl)
      | cast l =>
        exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
  obtain ⟨hfd, hle⟩ := finite_dimensional_and_finrank_le_of_adjoin hU hind ht₀ hT0 L (p (Fin.last n)) i.toRingHom (hpi _) hIMem hAdjoinTop
  refine ⟨L, p (Fin.last n) ⟨t₀, ht₀⟩, ?_, Module.finrank_pos, hle.trans hMonic⟩
  intro halg
  let : Algebra (fieldOfModuli Ω F) K := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ (fieldOfModuli Ω F) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let s : Set K := Set.range fun l : Fin n => p l.castSucc ⟨t₀, ht₀⟩
  let R := Algebra.adjoin (fieldOfModuli Ω F) s
  have hR : ∀ x ∈ R, IsAlgebraic R x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : R)
  have hIMemR : ∀ μ, i μ ∈ R := fun μ => R.algebraMap_mem μ
  let algHom := algebraicIntermediateField ℂ R K fun c => by rw [← i.commutes]; exact hR _ (hIMemR _)
  have hIMemS : ∀ μ, i μ ∈ algHom := fun μ => hR _ (hIMemR μ)
  have hClosed : ∀ l, p l ⟨t₀, ht₀⟩ ∈ algHom → ∀ u, p l u ∈ algHom := fun l ht u =>
    isAlgebraic_quotient hU hind ht₀ hT0 algHom.toSubfield (fun _ hx => hx) (p l) i.toRingHom (hpi l) hIMemS ht u
  have hcast : ∀ (l : Fin n) u, p l.castSucc u ∈ algHom := fun l =>
    hClosed _ (hR _ (Algebra.subset_adjoin ⟨l, rfl⟩))
  have hLLe : L ≤ algHom := by
    rw [adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact hIMemS μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact hcast l u
  have ht : p (Fin.last n) ⟨t₀, ht₀⟩ ∈ algHom := by
    obtain ⟨Q, hQ2, hQ⟩ := halg
    refine is_algebraic_of_eval_eq_zero (Q.map (algebraMap L K))
      ((Polynomial.map_ne_zero_iff (algebraMap L K).injective).mpr hQ2) (fun m => ?_)
      (by rw [eval_map, ← aeval_def, hQ])
    rw [coeff_map]
    exact hLLe (Q.coeff m).2
  have hTop : algHom = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact hIMemS μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact hClosed _ ht u
      | cast l => exact hcast l u
  have : Algebra.IsAlgebraic R K := ⟨fun x => (hTop ▸ IntermediateField.mem_top : x ∈ algHom)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (fieldOfModuli Ω F) s
  have h2 : Cardinal.mk s ≤ n := Cardinal.mk_range_le.trans (by simp)
  have h3 : Algebra.trdeg ℂ (fieldOfModuli Ω F) ≤ Algebra.trdeg ℂ Ω :=
    trdeg_le_of_injective (fieldOfModuli Ω F).val Subtype.val_injective
  have : FaithfulSMul ℂ (fieldOfModuli Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (fieldOfModuli Ω F)).injective
  have : FaithfulSMul (fieldOfModuli Ω F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (fieldOfModuli Ω F) K).injective
  have h4 := trdeg_add_eq ℂ (fieldOfModuli Ω F) (A := K)
  rw [hP2] at h4
  rw [hG.dim] at h3
  have h5 : ((3 * g - 3 + (n + 1) : ℕ) : Cardinal) ≤ ((3 * g - 3 + n : ℕ) : Cardinal) := by
    rw [← h4, Nat.cast_add]
    exact add_le_add h3 (h1.trans h2)
  norm_cast at h5
  omega

end ArithmeticCore.ValuedFunctionFields.Slope3

/- Reading edition
Proves that two number field extensions with places admit a common compositum carrying
compatible places, using that a place above restricts to the original prime ideal.
-/

module
public import P.AbelianHeights.P.PlaceOrderArithmetic
public import P.AbelianHeights.P.PlaceOrdersInComposita
public import P.AbelianHeights.C.CompositumTransitivity
public import P.AbelianHeights.R.RelativeAlgebraicClosureCompositum

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly
open NumberField IsDedekindDomain Module

private lemma under_eq_of_isAbovePlace {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : IsAbovePlace2 v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

theorem common_compositum_with_places : CommonCompositumWithPlaces := by
  intro L K _ _ _ _ L₁ K₁ _ _ _ _ _ _ L₃ K₃ _ _ _ _ _ _ _ _ _ w w₁ w₃ halg hK₁ hinj hadj hw₁ hw₃
  classical
  have hW := under_eq_of_isAbovePlace w w₁ hw₁
  obtain ⟨F, _, _, ι, ι₂, w₄, e₀, hι, hMulBound, he₀, hValEq⟩ :=
    PlaceOrderCompositum.exists_common_place_extension (K := L) (L := L₁) w w₁ hW (L'' := L₃) w₃ hw₃
  have hIntegralRange : ∀ x : K, IsIntegral L x → x ∈ Set.range (algebraMap L K) := fun x hx => halg x hx.isAlgebraic
  letI : Algebra L₁ F := ι₂.toAlgebra
  obtain ⟨auxField, _, _, _, _, _, _, κ, -, hKappa10, hKappa, hLAux⟩ :=
    PlaceOrderCompositum.compositum_place_compat (K := L) (L := L₁) (algebraMap K K₁) hK₁ hIntegralRange hadj ι ι₂ hι
  letI : Algebra L F := (ι₂.comp (algebraMap L L₁)).toAlgebra
  haveI : IsScalarTower L L₁ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : FiniteDimensional L₁ F := Module.Finite.of_restrictScalars_finite ℚ L₁ F
  set φ : K →+* auxField := (algebraMap K₁ auxField).comp (algebraMap K K₁) with hφ
  have hL₁ : ∀ l : L₁, algebraMap K₁ auxField (algebraMap L₁ K₁ l) = algebraMap F auxField (ι₂ l) := fun l => by
    rw [← IsScalarTower.algebraMap_apply L₁ K₁ auxField, IsScalarTower.algebraMap_apply L₁ F auxField]
    rfl
  have hgen : Subfield.closure (Set.range (algebraMap F auxField) ∪ Set.range φ) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K₁) ∪ Set.range (algebraMap K K₁)) ≤
        (Subfield.closure (Set.range (algebraMap F auxField) ∪ Set.range φ)).comap (algebraMap K₁ auxField) := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨ι₂ l, (hL₁ l).symm⟩)
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    rw [hK₁.2.2] at hle
    have hsub : Set.range (algebraMap K₁ auxField) ⊆ Subfield.closure (Set.range (algebraMap F auxField) ∪ Set.range φ) := by
      rintro _ ⟨y, rfl⟩
      exact hle (Subfield.mem_top y)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (Set.range (algebraMap K₁ auxField)) := by
      rw [hKappa10]
      trivial
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    exact (Subfield.closure_le.2 (Set.union_subset (fun x hx => Subfield.subset_closure (Or.inl hx)) hsub)) hz
  have hpq : (algebraMap F auxField).comp (algebraMap L F) = φ.comp (algebraMap L K) := by
    ext x
    have h1 := RingHom.congr_fun hK₁.1 x
    simp only [RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, φ, h1, hL₁]
    rfl
  have hc1 : IsCompositum2 ((algebraMap L₁ F).comp (algebraMap L L₁)) (algebraMap L K) (algebraMap F auxField) φ :=
    thetaFormIdealBound.scaledChartsAtEachPlace.isCompositum_of_closure_eq_top (algebraMap F auxField) φ halg hpq hgen
  obtain ⟨f, hfSpec, hfc⟩ := formHeightBaseChangeInvariant.compositum_of_tower (K := L) (L := L₁) (algebraMap L₁ F) (algebraMap F auxField) φ
    hK₁ hc1 inferInstance
  have hfeq : f = algebraMap K₁ auxField := by
    apply RingHom.eq_of_eqOn_subfield_top
    rw [← hK₁.2.2]
    apply RingHom.eqOn_field_closure
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · have h1 := RingHom.congr_fun hfc.1 l
      simp only [RingHom.comp_apply] at h1
      rw [h1, hL₁]
      rfl
    · have h1 := RingHom.congr_fun hfSpec k
      simp only [RingHom.comp_apply] at h1
      exact h1
  rw [hfeq] at hfc
  letI : Algebra L₃ F := ι.toAlgebra
  letI : Algebra K auxField := φ.toAlgebra
  letI : Algebra K₃ auxField := κ.toAlgebra
  letI : Algebra L₃ auxField := ((algebraMap F auxField).comp ι).toAlgebra
  have hCompat : IsAbovePlace2 w₃ w₄ := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hc' : ι c ≠ 0 := (_root_.map_ne_zero _).2 hc
    change w₄.valuation F (ι c) < 1 ↔ _
    rw [valuation_lt_one_iff_order_pos2 _ hc', valuation_lt_one_iff_order_pos2 _ hc, hValEq c]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      nlinarith
    · intro h
      positivity
  exact ⟨F, auxField, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x => (hι x).symm, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ => rfl, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun x => (hLAux x).symm, IsScalarTower.of_algebraMap_eq fun x => (hKappa x).symm,
    w₄, fun c => hMulBound c, hCompat, hc1, hfc⟩

end ArithmeticCore.AbelianHeights2.Neron2.faltingsComparisonAssembly

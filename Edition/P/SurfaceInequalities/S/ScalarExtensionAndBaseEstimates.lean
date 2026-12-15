/- Reading edition
Shows that scalar extension preserves the dimension of a subspace when it preserves linear
independence, then assembles the required base estimates.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace base_estimates_of_scheme_inputs

theorem map_smul' {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F Qbar]
    [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F Qbar K]
    (c : F) (x : K₀) : algebraMap K₀ K (c • x) = algebraMap F Qbar c • algebraMap K₀ K x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F K₀ K,
    ← IsScalarTower.algebraMap_apply F Qbar K]

theorem finrank_span_image_eq_of_independent {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
    [Algebra F Qbar] [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K]
    [IsScalarTower F Qbar K]
    (hind : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e →
      LinearIndependent Qbar (algebraMap K₀ K ∘ e))
    (S : Submodule F K₀) :
    finrank Qbar (Submodule.span Qbar (algebraMap K₀ K '' (S : Set K₀))) = finrank F S := by
  by_cases hfin : FiniteDimensional F S
  · let b := Module.finBasis F S
    have hli : LinearIndependent F (S.subtype ∘ b) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have heq : Submodule.span Qbar (algebraMap K₀ K '' (S : Set K₀)) =
        Submodule.span Qbar (Set.range (algebraMap K₀ K ∘ S.subtype ∘ b)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hsum := b.sum_repr ⟨x, hx⟩
        have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : K₀) := by
          conv_lhs => rw [show x = ((⟨x, hx⟩ : S) : K₀) from rfl, ← hsum]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [hx', map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨(b i : K₀), (b i).2, rfl⟩
    rw [heq, finrank_span_eq_card hQ, Fintype.card_fin]
  · rw [Module.finrank_of_not_finite hfin]
    by_contra hNonzero
    set T := Submodule.span Qbar (algebraMap K₀ K '' (S : Set K₀))
    have : FiniteDimensional Qbar T := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hNonzero)
    let B := Basis.ofVectorSpace F S
    have : Infinite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hI
      rw [not_infinite_iff_finite] at hI
      exact hfin (Module.Finite.of_basis B)
    let m := finrank Qbar T
    let emb : Fin (m + 1) → Basis.ofVectorSpaceIndex F S :=
      fun i => Infinite.natEmbedding _ i
    have hEmbInj : Function.Injective emb := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective h)
    have hli : LinearIndependent F (S.subtype ∘ B ∘ emb) :=
      (B.linearIndependent.comp emb hEmbInj).map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have hmem : ∀ i, (algebraMap K₀ K ∘ S.subtype ∘ B ∘ emb) i ∈ T := fun i =>
      Submodule.subset_span ⟨_, (B (emb i)).2, rfl⟩
    let g : Fin (m + 1) → T := fun i => ⟨_, hmem i⟩
    have hg : LinearIndependent Qbar g := by
      apply LinearIndependent.of_comp T.subtype
      exact hQ
    have := hg.fintype_card_le_finrank
    simp [m] at this

end base_estimates_of_scheme_inputs

theorem base_estimates_of_scheme_inputs : BaseOfSchemeInputs := by
  intro hSlopeInput schemeData2 twoVarietyResultProof varietyBounds towerInput3 hFinalInput F _ _ C n z G hG
  obtain ⟨hff, hFieldData, -, -⟩ := hSlopeInput.curveFieldComparison F C
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hSlopeInput.separable2 F C.field hff.1
  obtain ⟨d, hdt, -, -, hdSpec, -⟩ := schemeData2 F C t ht.1
  obtain ⟨K, iK, hEmbedding3, hAgreeL, hKLeft, hKRight, hKCompat2, hKSpec13, hKFinal, t0, t1, t2, hAdSumZero, hReduction, X, hBoundedPow, hi, hadj, hx,
    hD0, hD1⟩ := hFinalInput F F C.field C.field (RingHom.id _) t d d hff hff (fun a => rfl)
      (by rw [RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]) hdt hdt
  clear hD1 hi hBoundedPow t2 hAdSumZero
  clear hKFinal hKCompat2 hAgreeL
  have hxr : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, hx.symm⟩
  obtain ⟨P, hH, hHNonneg, hHBound, -⟩ := towerInput3 F C.field hff K X d hadj hxr hD0 n z G hG
  obtain ⟨-, -, hind⟩ := twoVarietyResultProof F C.field hff K X d hadj hxr hD0
  obtain ⟨hR, hgen, -⟩ := varietyBounds F C.field hff K X d hadj hxr hD0 1
  refine ⟨K, iK, hEmbedding3, hKLeft, hReduction, algebraMap C.field K, P, ⟨fun a => ?_, hadj⟩, ?_, hH, hHNonneg, hHBound⟩
  · rw [← IsScalarTower.algebraMap_apply F C.field K, IsScalarTower.algebraMap_apply F Qbar K]
  · let L : C.field →ₗ[F] Ω[C.field⁄F] :=
      (LinearMap.toSpanSingleton C.field _ (KaehlerDifferential.D F C.field t)).restrictScalars F
    have hL : Function.Bijective L := hbij t ht
    have hS : {φ | Scheme.IsRegular3 d 1 φ} = ((C.forms2.comap L : Submodule F C.field) : Set C.field) := by
      ext φ
      simp [L, hdSpec]
    rw [← hgen]
    simp only [Nat.cast_one] at hR
    rw [hR, hS, base_estimates_of_scheme_inputs.finrank_span_image_eq_of_independent hind,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL.1 _),
      Submodule.map_comap_eq_of_surjective hL.2]
    rfl

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

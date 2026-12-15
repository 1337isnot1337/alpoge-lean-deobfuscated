/- Reading edition
Uses affine chart maps and Lang bounds to obtain a companion condition and show that every
general type intermediate field equals the base field.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.AdditionalResults.R.RationalPointPropertyTransfer
import P.AdditionalResults.L.LinearlyDisjointBaseChangeDescent
import P.AdditionalResults.U.UltraproductSpecialization

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.LangFieldBounds.AffineChartAlgebraicity
open IntermediateField Set GT UniformBounds2
open UniformBounds2.LangFieldBounds (hasPoints_of_algHom relAlgClosed_of_hasPoints)
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem hom {W : Type} [Field W] [Algebra k W] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (j : W →ₐ[k] R) (b : HasPointsOnFGSubalgebras Ω R) (S : Finset W) :
    Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω) := by
  classical
  obtain ⟨T, t⟩ : ∃ T : Finset R, ∀ s ∈ S, j s ∈ T := ⟨S.image j, fun _ => Finset.mem_image_of_mem j⟩
  obtain ⟨φ⟩ := b T
  have l : Algebra.adjoin k (S : Set W) ≤ ((Algebra.adjoin Ω (T : Set R)).restrictScalars k).comap j := Algebra.adjoin_le fun s h => Algebra.subset_adjoin (R := Ω) (s := (T : Set R)) (t s h)
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set W) →+* Algebra.adjoin Ω (T : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(j.toRingHom.comp (algebraMap _ W)).codRestrict _ fun x => l x.2, fun c => Subtype.ext ((j.commutes c).trans (IsScalarTower.algebraMap_apply k Ω R c))⟩
  exact ⟨⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩⟩

theorem isAlgebraic_transfer (pow : GenericCompositumExists) (highFiber : HighFiberPowerGeneralType) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (holdsLocal : ∀ (W : Type) [Field W] [Algebra k W], GeneralType2 k W → (∀ S : Finset W, Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω)) → Algebra.IsAlgebraic k W)
    (b : HasPointsOnFGSubalgebras Ω R) (g : GeneralType2 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := highFiber k Ω R (relAlgClosed_of_hasPoints b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, hWMem, al⟩ := h (n + 1) n.le_succ L ι p
  have w := holdsLocal W hWMem (hom W.val ((pow.2 Ω R g.1 (relAlgClosed_of_hasPoints b) L _ ι p).2.2.1 b))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem companion_and_general_type_eq_bot (hHomogHeight : UniformPoints2.LangDescends) (lc : UniformPoints2.LangImpliesAlgebraic) (pow : GenericCompositumExists) (highFiber : HighFiberPowerGeneralType) [CharZero Ω] [Algebra Ω R] {E : ℕ → ℕ} (a : UniformPoints2.Lang2 Ω E) (b : HasPointsOnFGSubalgebras Ω R) :
    FinitenessOverClosure Ω R ∧ ∀ C : IntermediateField Ω R, GeneralType2 Ω C → C = ⊥ := by
  refine ⟨relAlgClosed_of_hasPoints b, fun C g => eq_bot_iff.2 fun x m => relAlgClosed_of_hasPoints b x (((isAlgebraic_transfer (k := ℚ) pow highFiber (fun W _ i => ?_) (hasPoints_of_algHom C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact fun g h => lc E W g (hHomogHeight E W Ω h a)

theorem _root_.UniformPoints2.LangFieldBounds.lang_field_consequence_of_inputs (hHomogHeight : UniformPoints2.LangDescends) (lc : UniformPoints2.LangImpliesAlgebraic) (pow : UniformBounds2.GenericCompositumExists) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (hGaloisAction3 : UniformBounds2.GeneralTypeSubfieldsBoundedByDescent) (highFiber : UniformBounds2.HighFiberPowerGeneralType) : UniformPoints2.noGeneralTypeSubfield := by
  intro E Ω F L _ _ _ _ _ _ _ _ ac pt U hU ν _ ξ top h W gt
  obtain ⟨K, M, _, _, _, _, _, _, j, C, φ, fg, pc, hl, hφ⟩ := ChartConstruction.reduction_main U hU ξ top h
  obtain ⟨j', h1, h2⟩ := CommonExtensionBounds.exists_restrict_trdeg_eq j hl C
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨φ'⟩ : Nonempty (L →ₐ[F] adjoin F (j '' C)) := ⟨φ.codRestrict (adjoin F (j '' C)).toSubalgebra hφ⟩
  have s := companion_and_general_type_eq_bot hHomogHeight lc pow highFiber pt pc
  have t : adjoin F (range (W.equivMap φ' : W →ₐ[F] W.map φ')) = ⊤ :=
    top_le_iff.1 fun a _ => subset_adjoin F _ ((W.equivMap φ').surjective a)
  have g' : GeneralType2 F (W.map φ') := sub F F (W.map φ') W _ gt (CommonExtensionBounds.fg_top_of_generating_embedding _ t gt.1) (CommonExtensionBounds.isAlgebraic_of_eq_top2 _ t)
  obtain ⟨C', g, le⟩ := hGaloisAction3 Ω F _ C j' ac (CommonExtensionBounds.fg_top_of_fg C fg) s.1 ⟨h1, h2⟩ _ g'
  rw [s.2 C' g] at le
  have b : adjoin F (j' '' (⊥ : IntermediateField Ω C)) ≤ ⊥ := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := mem_bot.1 ha
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω F]
    exact IntermediateField.algebraMap_mem _ _)
  refine le_bot_iff.1 fun w hw => ?_
  obtain ⟨c, e⟩ := mem_bot.1 (b (le ⟨w, hw, rfl⟩))
  exact mem_bot.2 ⟨c, φ'.injective ((φ'.commutes c).trans e)⟩

end UniformPoints2.LangFieldBounds.AffineChartAlgebraicity

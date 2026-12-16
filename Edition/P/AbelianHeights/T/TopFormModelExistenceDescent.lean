/- Reading edition
Uses algebraicity of the compositum and invariance of transcendence degree to descend
existence of a top form model along a finite base field extension.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open IntermediateField Algebra

private theorem compositum_is_algebraic_of_generators {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] [Algebra E E']
    [Algebra K E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (h : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) = ⊤) :
    Algebra.IsAlgebraic E E' := by
  have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) ≤
      (algebraicClosure E E').toSubfield := by
    rw [Subfield.closure_le]
    rintro x (⟨l, rfl⟩ | ⟨e, rfl⟩)
    · exact mem_algebraicClosure_iff.2
        (((Algebra.IsAlgebraic.isAlgebraic (R := K) l).algebraMap (A := E')).tower_top E)
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap e)
  rw [h] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.1 (hle (Subfield.mem_top x))⟩

private theorem is_fraction_ring_of_adjoin_eq_top {K E : Type} [Field K] [Field E] [Algebra K E]
    (T : Set E) (hT : IntermediateField.adjoin K T = ⊤) :
    IsFractionRing (Algebra.adjoin K T) E := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y (Subtype.ext ?_)
    simp at h
  · have hz : z ∈ IntermediateField.adjoin K T := hT ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hz
    by_cases h0 : s = 0
    · exact ⟨(0, 1), by simp [h0]⟩
    · refine ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
      · exact fun h => h0 (congrArg Subtype.val h)
      · simp [div_mul_cancel₀ r h0]
  · have : x = y := Subtype.ext (by simpa using hxy)
    rw [this]

private theorem trdeg_eq_of_algebraic_square {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] [Algebra E E']
    [Algebra K E'] [IsScalarTower K L E'] [IsScalarTower K E E'] [Algebra.IsAlgebraic E E'] :
    Algebra.trdeg K E = Algebra.trdeg L E' := by
  have h1 := trdeg_add_eq K L (A := E')
  have h2 := trdeg_add_eq K E (A := E')
  rw [trdeg_eq_zero_iff.2 (inferInstance : Algebra.IsAlgebraic K L), zero_add] at h1
  rw [trdeg_eq_zero_iff.2 (inferInstance : Algebra.IsAlgebraic E E'), add_zero] at h2
  rw [h2, h1]

theorem top_form_model_existence_descent : topFormModelExistenceDescent := by
  intro g K L E E' _ _ _ _ _ _ _ _ φ hφ ⟨m₁⟩
  classical
  obtain ⟨hsq, -, hPhiSpec⟩ := hφ
  let : Algebra E E' := φ.toAlgebra
  let : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E E' :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hsq x).symm
  have : Algebra.IsAlgebraic E E' := compositum_is_algebraic_of_generators (K := K) hPhiSpec
  have hTrdeg : Algebra.trdeg K E = g := by
    rw [trdeg_eq_of_algebraic_square (L := L) (E' := E'), ← m₁.isTranscendenceBasis.cardinalMk_eq_trdeg,
      Cardinal.mk_fin]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  have hcard : Cardinal.mk s = g := by rw [hs.cardinalMk_eq_trdeg, hTrdeg]
  obtain ⟨eqv⟩ := Cardinal.mk_eq_nat_iff.1 hcard
  set t : Fin g → E := fun j => (eqv.symm j : E)
  have ht : IsTranscendenceBasis K t := hs.comp_equiv eqv.symm
  have hAlgebraic := ht.isAlgebraic_field
  generalize hF : IntermediateField.adjoin K (Set.range t) = F at hAlgebraic
  have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.trans F E E'
  have : Algebra.FiniteType L m₁.ring := (Subalgebra.fg_iff_finiteType _).1 m₁.ringFinitelyGenerated
  have := m₁.isFractionRing
  have : Algebra.EssFiniteType m₁.ring E' :=
    Algebra.EssFiniteType.of_isLocalization E' (nonZeroDivisors m₁.ring)
  have : Algebra.EssFiniteType L E' := Algebra.EssFiniteType.comp L m₁.ring E'
  have : Algebra.EssFiniteType K E' := Algebra.EssFiniteType.comp K L E'
  have : Algebra.EssFiniteType F E' := Algebra.EssFiniteType.of_comp K F E'
  have : Module.Finite F E' := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Module.Finite F E :=
    FiniteDimensional.of_injective (IsScalarTower.toAlgHom F E E').toLinearMap φ.injective
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := F) (M := E)
  set T : Finset E := Finset.univ.image t ∪ S
  have hT : IntermediateField.adjoin K (T : Set E) = ⊤ := by
    rw [_root_.eq_top_iff]
    rintro e -
    have hFLe : F ≤ IntermediateField.adjoin K (T : Set E) :=
      hF ▸ IntermediateField.adjoin.mono _ _ _ (by rintro x ⟨j, rfl⟩; simp [T])
    have he : e ∈ Submodule.span F (S : Set E) := hS ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (by simp [T, hx])
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul f x _ hx => rw [Algebra.smul_def]; exact mul_mem (hFLe f.2) hx
  exact ⟨{ ring := Algebra.adjoin K (T : Set E)
           ringFinitelyGenerated := ⟨T, rfl⟩
           isFractionRing := is_fraction_ring_of_adjoin_eq_top _ hT
           coord := fun j => ⟨t j, Algebra.subset_adjoin (by simp [T])⟩
           isTranscendenceBasis := ht
           coeff := 1
           coeff_ne_zero := one_ne_zero }⟩

end ArithmeticCore.AbelianHeights2

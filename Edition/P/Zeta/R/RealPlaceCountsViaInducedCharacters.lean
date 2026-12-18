/- Reading edition
Studies embeddings of a subfield obtained by composing a fixed embedding with Galois
elements, counts their fibres, and expresses real and complex place counts through induced
character values at identity and complex conjugation.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField NumberField.InfinitePlace IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace InducedSignCounting

open scoped Classical

variable {F : Type} [Field F] [NumberField F] [Algebra F M]

theorem mem_fixingSubgroup_iff3 (σ : Gal(M/ℚ)) :
    σ ∈ fixingSubgroup3 F M ↔ ∀ a : F, σ (algebraMap F M a) = algebraMap F M a :=
  Iff.rfl

noncomputable def restrictedEmbedding (φ : M →+* ℂ) (x : Gal(M/ℚ)) : F →+* ℂ :=
  (φ.comp (x : M →+* M)).comp (algebraMap F M)

theorem restrictedEmbedding_apply (φ : M →+* ℂ) (x : Gal(M/ℚ)) (a : F) :
    restrictedEmbedding (F := F) φ x a = φ (x (algebraMap F M a)) :=
  rfl

theorem restrictedEmbedding_eq_iff (φ : M →+* ℂ) (x y : Gal(M/ℚ)) :
    restrictedEmbedding (F := F) φ x = restrictedEmbedding φ y ↔ x⁻¹ * y ∈ fixingSubgroup3 F M := by
  rw [mem_fixingSubgroup_iff3]
  constructor
  · intro h a
    have h2 : x (algebraMap F M a) = y (algebraMap F M a) := φ.injective (RingHom.congr_fun h a)
    change x.symm (y (algebraMap F M a)) = algebraMap F M a
    rw [← h2]
    exact x.symm_apply_apply _
  · intro h
    ext a
    rw [restrictedEmbedding_apply, restrictedEmbedding_apply]
    have h2 : x.symm (y (algebraMap F M a)) = algebraMap F M a := h a
    congr 1
    calc x (algebraMap F M a) = x (x.symm (y (algebraMap F M a))) := by rw [h2]
      _ = y (algebraMap F M a) := x.apply_symm_apply _

theorem card_fiber_eq (φ : M →+* ℂ) (x₀ : Gal(M/ℚ)) :
    Nat.card {x : Gal(M/ℚ) // restrictedEmbedding (F := F) φ x = restrictedEmbedding φ x₀} = Nat.card (fixingSubgroup3 F M) :=
  Nat.card_congr
    { toFun := fun x => ⟨x₀⁻¹ * x.1, (restrictedEmbedding_eq_iff φ x₀ x.1).1 x.2.symm⟩
      invFun := fun h => ⟨x₀ * h.1, ((restrictedEmbedding_eq_iff φ x₀ (x₀ * h.1)).2 (by simpa using h.2)).symm⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }

theorem exists_restrictedEmbedding_eq (φ : M →+* ℂ) (η : F →+* ℂ) : ∃ x : Gal(M/ℚ), restrictedEmbedding φ x = η := by
  haveI : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.lift M η) (Subsingleton.elim _ _)
  refine ⟨σ.symm, ?_⟩
  ext a
  exact (RingHom.congr_fun hσ (algebraMap F M a)).trans
    (RingHom.congr_fun (ComplexEmbedding.lift_comp_algebraMap M η) a)

theorem sum_galois_restrictedEmbedding (φ : M →+* ℂ) (f : (F →+* ℂ) → ℂ) :
    ∑ x : Gal(M/ℚ), f (restrictedEmbedding φ x) = (Nat.card (fixingSubgroup3 F M) : ℂ) * ∑ η : F →+* ℂ, f η := by
  rw [← Fintype.sum_fiberwise (restrictedEmbedding (F := F) φ) (fun x => f (restrictedEmbedding φ x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  obtain ⟨x₀, rfl⟩ := exists_restrictedEmbedding_eq (F := F) φ η
  rw [Finset.sum_congr rfl fun i _ => congrArg f i.2, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_fiber_eq, nsmul_eq_mul]

theorem conj_mem_fixing_iff_isReal (φ : M →+* ℂ) {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ)
    (x : Gal(M/ℚ)) :
    x⁻¹ * τ * x ∈ fixingSubgroup3 F M ↔ ComplexEmbedding.IsReal (restrictedEmbedding (F := F) φ x) := by
  have hc := hτ.comp x
  have key : ∀ a : F, star (restrictedEmbedding (F := F) φ x a) =
      φ (x ((x⁻¹ * τ * x) (algebraMap F M a))) := fun a => (hc.eq (algebraMap F M a)).symm
  rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, mem_fixingSubgroup_iff3]
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply, starRingEnd_apply, key]
  exact ⟨fun h a => by rw [h a, restrictedEmbedding_apply],
    fun h a => (φ.comp (x : M →+* M)).injective (by simpa [restrictedEmbedding_apply] using h a)⟩

noncomputable def signChar (c : HeckeCharacter F) (η : F →+* ℂ) : ℂ :=
  if hη : ComplexEmbedding.IsReal η then (if mkReal ⟨η, hη⟩ ∈ c.realSignPlaces then -1 else 1) else 0

theorem conjugate_character_eq_sign_char {ψ : Gal(M/F) →* ℂˣ} {c : HeckeCharacter F} (hc : matchesAtRealPlaces ψ c) (φ : M →+* ℂ)
    {τ : Gal(M/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ) (x : Gal(M/ℚ)) :
    (if h : x⁻¹ * τ * x ∈ fixingSubgroup3 F M then ((restrictCharacter ψ ⟨x⁻¹ * τ * x, h⟩ : ℂˣ) : ℂ) else 0) =
      signChar c (restrictedEmbedding φ x) := by
  by_cases h : x⁻¹ * τ * x ∈ fixingSubgroup3 F M
  · have hr := (conj_mem_fixing_iff_isReal φ hτ x).1 h
    rw [dif_pos h, signChar, dif_pos hr]
    have hconj : ComplexEmbedding.IsConj (φ.comp (x : M →+* M))
        (toRelativeGal (K := F) ⟨x⁻¹ * τ * x, h⟩) := by
      have h3 := hτ.comp x
      ext y
      exact RingHom.congr_fun h3 y
    have hCompAlgebraMapEq : (φ.comp (x : M →+* M)).comp (algebraMap F M) =
        (mkReal ⟨restrictedEmbedding φ x, hr⟩ : {v : InfinitePlace F // v.IsReal}).1.embedding := by
      rw [mkReal_coe]
      exact (embedding_mk_eq_of_isReal hr).symm
    change ((ψ (toRelativeGal ⟨x⁻¹ * τ * x, h⟩) : ℂˣ) : ℂ) = _
    generalize toRelativeGal (K := F) ⟨x⁻¹ * τ * x, h⟩ = τ' at hconj ⊢
    have hiff := hc (mkReal ⟨restrictedEmbedding φ x, hr⟩) (φ.comp (x : M →+* M)) τ' hCompAlgebraMapEq hconj
    have hsq : τ' * τ' = 1 := AlgEquiv.ext fun y => ComplexEmbedding.isConj_apply_apply hconj y
    have hu : ((ψ τ' : ℂˣ) : ℂ) * ((ψ τ' : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    split_ifs with hA
    · rcases mul_self_eq_one_iff.1 hu with h1 | h1
      · exact absurd (Units.val_eq_one.1 h1) (hiff.1 hA)
      · exact h1
    · have h1 : ψ τ' = 1 := by
        by_contra hNonzero
        exact hA (hiff.2 hNonzero)
      rw [h1, Units.val_one]
  · rw [dif_neg h, signChar, dif_neg (mt (conj_mem_fixing_iff_isReal φ hτ x).2 h)]

theorem sum_realPlaceSign (c : HeckeCharacter F) :
    ∑ η : F →+* ℂ, signChar c η = (nrRealPlaces F : ℂ) - 2 * c.realSignPlaces.card := by
  rw [← Fintype.sum_subtype_add_sum_subtype ComplexEmbedding.IsReal (signChar c)]
  have h2 : ∑ a : {η : F →+* ℂ // ¬ComplexEmbedding.IsReal η}, signChar c a.1 = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [signChar, dif_neg a.2]
  have h1 : ∑ a : {η : F →+* ℂ // ComplexEmbedding.IsReal η}, signChar c a.1 =
      ∑ w : {w : InfinitePlace F // w.IsReal}, (if w ∈ c.realSignPlaces then (-1 : ℂ) else 1) := by
    rw [← Equiv.sum_comp mkReal]
    exact Finset.sum_congr rfl fun a _ => by rw [signChar, dif_pos a.2]
  have h3 : ∀ w : {w : InfinitePlace F // w.IsReal},
      (if w ∈ c.realSignPlaces then (-1 : ℂ) else 1) = 1 - 2 * (if w ∈ c.realSignPlaces then 1 else 0) := by
    intro w
    split_ifs <;> ring
  rw [h1, h2, add_zero, Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]

end InducedSignCounting

open InducedSignCounting in
theorem induced_character_place_counts {F : Type} [Field F] [NumberField F] [Algebra F M] (ψ : Gal(M/F) →* ℂˣ)
    (c : HeckeCharacter F) (hc : matchesAtRealPlaces ψ c) (φ : M →+* ℂ) (τ : Gal(M/ℚ))
    (hτ : ComplexEmbedding.IsConj φ τ) :
    ((nrRealPlaces F - c.realSignPlaces.card + nrComplexPlaces F : ℕ) : ℂ) =
        (inducedCharacter (fixingSubgroup3 F M) (restrictCharacter ψ) 1 + inducedCharacter (fixingSubgroup3 F M) (restrictCharacter ψ) τ) / 2 ∧
      ((c.realSignPlaces.card + nrComplexPlaces F : ℕ) : ℂ) =
        (inducedCharacter (fixingSubgroup3 F M) (restrictCharacter ψ) 1 - inducedCharacter (fixingSubgroup3 F M) (restrictCharacter ψ) τ) / 2 := by
  classical
  have hH : (Nat.card (fixingSubgroup3 F M) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hValueAtTau : inducedCharacter (fixingSubgroup3 F M) (restrictCharacter ψ) τ =
      (nrRealPlaces F : ℂ) - 2 * c.realSignPlaces.card := by
    simp only [inducedCharacter, inducedFunction2]
    rw [Finset.sum_congr rfl fun x _ => conjugate_character_eq_sign_char hc φ hτ x, sum_galois_restrictedEmbedding φ (signChar c), sum_realPlaceSign,
      ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have hValueAtOne : inducedCharacter (fixingSubgroup3 F M) (restrictCharacter ψ) 1 =
      (nrRealPlaces F : ℂ) + 2 * nrComplexPlaces F := by
    simp only [inducedCharacter, inducedFunction2]
    have hConjOneSummandEq : ∀ x : Gal(M/ℚ),
        (if h : x⁻¹ * 1 * x ∈ fixingSubgroup3 F M then ((restrictCharacter ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0) =
          (fun _ => (1 : ℂ)) (restrictedEmbedding (F := F) φ x) := by
      intro x
      have hm : x⁻¹ * 1 * x ∈ fixingSubgroup3 F M := by simp
      rw [dif_pos hm]
      have h1 : (⟨x⁻¹ * 1 * x, hm⟩ : fixingSubgroup3 F M) = 1 := Subtype.ext (by simp)
      rw [h1, map_one, Units.val_one]
    rw [Finset.sum_congr rfl fun x _ => hConjOneSummandEq x, sum_galois_restrictedEmbedding (F := F) φ (fun _ => (1 : ℂ)), ← mul_assoc, inv_mul_cancel₀ hH,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      NumberField.Embeddings.card, ← card_add_two_mul_card_eq_rank]
    push_cast
    ring
  have hA : c.realSignPlaces.card ≤ nrRealPlaces F :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_congr (Equiv.refl _))
  rw [hValueAtOne, hValueAtTau]
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_sub hA]
    ring
  · push_cast
    ring

end ZetaTheory.LocalFactors

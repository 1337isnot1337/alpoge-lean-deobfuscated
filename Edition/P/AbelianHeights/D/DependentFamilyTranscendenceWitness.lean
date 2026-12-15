/- Reading edition
Proves that if one family is algebraically independent and another is not, some
algebraically closed subfield contains the second family yet leaves a member of the first
transcendental, via the algebraic matroid.
-/

module
public import P.AbelianHeights.R.ResidueTranscendenceAndGaussValuations

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
open Dual

theorem isAlgebraic_of_compatible_injective {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

theorem is_algebraic_of_subfield_le4 {κ : Type} [Field κ] {M M' : Subfield κ} (h : M ≤ M') {x : κ} (hx : IsAlgebraic M x) :
    IsAlgebraic M' x :=
  isAlgebraic_of_compatible_injective (Subfield.inclusion h) (fun a b e => Subtype.ext (congrArg (fun y : M' => (y : κ)) e :))
    (fun _ => rfl) hx

private theorem encard_range_lt_of_not_injective {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : ¬Function.Injective U) :
    (Set.range U).encard < g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  have hcard : (Finset.univ.image U).card < g := by
    refine lt_of_le_of_ne (by simpa using Finset.card_image_le (s := Finset.univ) (f := U)) fun h => hU ?_
    have h' : (Finset.univ.image U).card = (Finset.univ : Finset (Fin g)).card := by simpa using h
    exact Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp h')
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

private theorem encard_range_of_injective {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

theorem exists_closed_subfield_transcendental : ExistsClosedSubfieldTranscendental := by
  intro κ _ K g T U hT hU
  classical
  let algMatroid := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, hClosureEq⟩ :=
    AlgebraicIndependent.matroid_isFlat_iff.mp (algMatroid.isFlat_closure (X := Set.range U))
  have hC : ∀ x, x ∈ S ↔ x ∈ algMatroid.closure (Set.range U) := fun x => by rw [← hS]; rfl
  have inv_mem : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx =>
    (hC _).2 (hClosureEq _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : S))))
  let κ' : Subfield κ := { S.toSubring with inv_mem' := inv_mem }
  let φ : κ' →+* S :=
    { toFun := fun y => ⟨y.1, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have closed : ∀ x, IsAlgebraic κ' x → x ∈ κ' := fun x hx =>
    (hC x).2 (hClosureEq x (isAlgebraic_of_compatible_injective φ (fun a b e => Subtype.ext (congrArg Subtype.val e)) (fun _ => rfl) hx))
  obtain ⟨i, hi⟩ : ∃ i, T i ∉ algMatroid.closure (Set.range U) := by
    by_contra! imported_bound_spec
    have hsub : Set.range T ⊆ algMatroid.closure (Set.range U) := by
      rintro _ ⟨i, rfl⟩
      exact imported_bound_spec i
    have h1 : algMatroid.eRk (Set.range T) = g := by
      rw [Matroid.Indep.eRk_eq_encard (AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range),
        encard_range_of_injective T hT.injective]
    have h2 : algMatroid.eRk (Set.range U) < g := by
      by_cases hinj : Function.Injective U
      · have hNotIndep : ¬algMatroid.Indep (Set.range U) := fun h =>
          hU ((algebraicIndependent_subtype_range hinj).mp (AlgebraicIndependent.matroid_indep_iff.mp h))
        have hRankLt := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U)).not.mp hNotIndep
        have hle := algMatroid.eRk_le_encard (Set.range U)
        rw [encard_range_of_injective U hinj] at hRankLt hle
        exact lt_of_le_of_ne hle hRankLt
      · exact (algMatroid.eRk_le_encard _).trans_lt (encard_range_lt_of_not_injective U hinj)
    have h3 := algMatroid.eRk_mono hsub
    rw [Matroid.eRk_closure_eq, h1] at h3
    exact absurd h3 (not_le.mpr h2)
  refine ⟨κ', i, fun k hk => ?_, ?_, closed, fun halg => hi ((hC _).1 (closed _ halg))⟩
  · show k ∈ S
    exact S.algebraMap_mem (⟨k, hk⟩ : K)
  · rintro _ ⟨j, rfl⟩
    show U j ∈ S
    exact (hC _).2 (algMatroid.subset_closure (Set.range U) (by simp [algMatroid]) ⟨j, rfl⟩)

end ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant

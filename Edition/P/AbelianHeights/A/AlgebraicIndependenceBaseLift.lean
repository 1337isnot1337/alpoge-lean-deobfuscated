/- Reading edition
Bounds the cardinality of ranges of finite families and uses the algebraic independence
matroid closure to show independence persists when the base field is enlarged suitably.
-/

module
public import P.AbelianHeights.A.AlgIndependenceAndResidueClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.GaussUnitTransfer

private theorem is_algebraic_of_injective_ring_hom {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

private theorem encard_range_le {κ : Type} {g : ℕ} (U : Fin g → κ) : (Set.range U).encard ≤ g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (by simp)

private theorem encard_range_of_injective {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

private theorem mem_matroid_closure_of_is_algebraic {κ : Type} [Field κ] (K : Subfield κ) (s : Set κ) (R : Type) [CommRing R] [Algebra R κ]
    (hinj : Function.Injective (algebraMap R κ)) (hR : ∀ r, algebraMap R κ r ∈ IntermediateField.adjoin K s)
    {x : κ} (hx : IsAlgebraic R x) : x ∈ (AlgebraicIndependent.matroid K κ).closure s := by
  classical
  let SquareMatrix := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, hClosureEq⟩ := AlgebraicIndependent.matroid_isFlat_iff.mp (SquareMatrix.isFlat_closure (X := s))
  have hC : ∀ y, y ∈ S ↔ y ∈ SquareMatrix.closure s := fun y => by rw [← hS]; rfl
  have inv_mem : ∀ y ∈ S, y⁻¹ ∈ S := fun y hy =>
    (hC _).2 (hClosureEq _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨y, hy⟩ : S))))
  let L : IntermediateField K κ := { S with inv_mem' := fun y hy => inv_mem y hy }
  have hsL : s ⊆ L := fun y hy => (hC y).2 (SquareMatrix.subset_closure s (by simp [SquareMatrix]) hy)
  have hle : IntermediateField.adjoin K s ≤ L := IntermediateField.adjoin_le_iff.mpr hsL
  let φ : R →+* S := (algebraMap R κ).codRestrict S (fun r => hle (hR r))
  exact hClosureEq x (is_algebraic_of_injective_ring_hom φ (fun a b e => hinj (congrArg Subtype.val e)) (fun _ => rfl) hx)

public theorem alg_indep_lift_base_of_basis : AlgIndepOverLargerBase := by
  intro κ _ K K' g T U hUT2 hU hT halg
  classical
  let SquareMatrix := AlgebraicIndependent.matroid K κ
  let isTwistedConj := AlgebraicIndependent.matroid K' κ
  have hIndep : SquareMatrix.Indep (Set.range U) := AlgebraicIndependent.matroid_indep_iff.mpr hU.to_subtype_range
  have hUT : Set.range U ⊆ SquareMatrix.closure (Set.range T) := by
    rintro _ ⟨j, rfl⟩
    exact mem_matroid_closure_of_is_algebraic K _ _ (algebraMap (IntermediateField.adjoin K (Set.range T)) κ).injective (fun r => r.2)
      (halg j)
  have hTU : Set.range T ⊆ SquareMatrix.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have hnot : T i ∉ Set.range U := fun h => hi (SquareMatrix.subset_closure _ (by simp [SquareMatrix]) h)
    have hind : SquareMatrix.Indep (insert (T i) (Set.range U)) :=
      (hIndep.insert_indep_iff_of_notMem hnot).mpr ⟨by simp [SquareMatrix], hi⟩
    have hsub : insert (T i) (Set.range U) ⊆ SquareMatrix.closure (Set.range T) :=
      Set.insert_subset (SquareMatrix.subset_closure _ (by simp [SquareMatrix]) ⟨i, rfl⟩) hUT
    have h1 := SquareMatrix.eRk_mono hsub
    rw [hind.eRk_eq_encard, Set.encard_insert_of_notMem hnot, encard_range_of_injective U hU.injective,
      Matroid.eRk_closure_eq] at h1
    have h2 : ((g + 1 : ℕ) : ℕ∞) ≤ g := by
      exact_mod_cast h1.trans ((SquareMatrix.eRk_le_encard (Set.range T)).trans (encard_range_le T))
    exact absurd (by exact_mod_cast h2 : g + 1 ≤ g) (by omega)
  have hRangeSub : Set.range T ⊆ isTwistedConj.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    have hx : IsAlgebraic (Algebra.adjoin K (Set.range U)) (T i) := by
      have h := hTU ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at h
      exact h
    refine mem_matroid_closure_of_is_algebraic K' _ _ Subtype.val_injective (fun r => ?_) hx
    have hr : (r : κ) ∈ (Algebra.adjoin K (Set.range U)).toSubring := r.2
    rw [Algebra.adjoin_eq_ring_closure] at hr
    refine (Subring.closure_le (t := (IntermediateField.adjoin K' (Set.range U)).toSubalgebra.toSubring)).mpr
      ?_ hr
    rintro _ (⟨k, rfl⟩ | hy)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K' (Set.range U)) (⟨k.1, hUT2 k.2⟩ : K')
    · exact IntermediateField.subset_adjoin _ _ hy
  have hTi : isTwistedConj.Indep (Set.range T) := AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range
  have h1 := isTwistedConj.eRk_mono hRangeSub
  rw [hTi.eRk_eq_encard, encard_range_of_injective T hT.injective, Matroid.eRk_closure_eq] at h1
  have hind : isTwistedConj.Indep (Set.range U) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U), encard_range_of_injective U hU.injective]
    exact le_antisymm ((isTwistedConj.eRk_le_encard _).trans (encard_range_le U)) h1
  exact (algebraicIndependent_subtype_range hU.injective).mp (AlgebraicIndependent.matroid_indep_iff.mp hind)

end ArithmeticCore.AbelianHeights2.Semistable2.GaussUnitTransfer

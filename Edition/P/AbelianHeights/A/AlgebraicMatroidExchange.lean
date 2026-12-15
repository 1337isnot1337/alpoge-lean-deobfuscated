/- Reading edition
Uses the algebraic independence matroid of ℂ over algebraic numbers to prove exchange and
replacement lemmas, then derives relative algebraic independence over intermediate fields.
-/

module

public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Dual Set IntermediateField AlgebraicIndependent

namespace AlgMatroidExchange

section Matroid

variable {α : Type*} {M : Matroid α}

theorem indep_union_of_closure_card_le {S X Z : Set α} (hS : S.Finite) (hX : X.Finite) (hDataZ : M.Indep Z)
    (hZSubsetClosure : Z ⊆ M.closure (S ∪ X)) (hle : S.encard + X.encard ≤ Z.encard) :
    M.Indep (S ∪ X) ∧ Disjoint S X := by
  have hrk : Z.encard ≤ M.eRk (S ∪ X) := by
    rw [← M.eRk_closure_eq]
    exact hDataZ.encard_le_eRk_of_subset hZSubsetClosure
  have hsum : S.encard + X.encard ≤ (S ∪ X).encard :=
    hle.trans (hrk.trans (M.eRk_le_encard _))
  refine ⟨(M.indep_iff_eRk_eq_encard_of_finite (hS.union hX)).mpr
    (le_antisymm (M.eRk_le_encard _) ((encard_union_le S X).trans (hle.trans hrk))), ?_⟩
  have hfin : (S ∪ X).encard ≠ ⊤ := (hS.union hX).encard_lt_top.ne
  have hEncardLe : (S ∪ X).encard + (S ∩ X).encard ≤ (S ∪ X).encard + 0 := by
    rw [encard_union_add_encard_inter, add_zero]
    exact hsum
  rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left hfin).mp hEncardLe)

theorem indep_union_of_replace {S U T : Set α} (hU : U.Finite) (hT : T.Finite)
    (hUT : M.Indep (U ∪ T)) (hd : Disjoint U T) (hS : M.Indep S) (hSU : S ⊆ M.closure U) :
    M.Indep (S ∪ T) ∧ Disjoint S T ∧ S.Finite := by
  have hUIndep : M.Indep U := hUT.subset subset_union_left
  obtain ⟨J, hJBasis, hSubJ⟩ :=
    hS.subset_isBasis_of_subset subset_union_left (union_subset hS.subset_ground hUIndep.subset_ground)
  have hJCardLe : J.encard ≤ U.encard := by
    rw [hJBasis.encard_eq_eRk, ← hUIndep.eRk_eq_encard, ← M.eRk_closure_eq U]
    exact M.eRk_mono (union_subset hSU (M.subset_closure U hUIndep.subset_ground))
  have hJFinite : J.Finite := encard_lt_top_iff.mp (hJCardLe.trans_lt hU.encard_lt_top)
  have hTGround : T ⊆ M.E := (hUT.subset subset_union_right).subset_ground
  have hSpanTop7 : U ∪ T ⊆ M.closure (J ∪ T) := union_subset
    ((hJBasis.subset_closure.trans (M.closure_mono subset_union_left)).trans' subset_union_right)
    ((M.subset_closure (J ∪ T) (union_subset hJBasis.indep.subset_ground hTGround)).trans'
      subset_union_right)
  obtain ⟨hind, hdis⟩ := indep_union_of_closure_card_le hJFinite hT hUT hSpanTop7
    (by rw [encard_union_eq hd]; exact add_le_add_left hJCardLe _)
  exact ⟨hind.subset (union_subset_union_left T hSubJ), hdis.mono_left hSubJ, hJFinite.subset hSubJ⟩

end Matroid

variable [Algebra AlgebraicNumbers3 ℂ]

theorem subset_matroid_ground (s : Set ℂ) : s ⊆ (matroid AlgebraicNumbers3 ℂ).E := by
  rw [matroid_e]
  exact subset_univ s

theorem mem_closure_iff_isAlgebraic3 {s : Set ℂ} {y : ℂ} :
    y ∈ (matroid AlgebraicNumbers3 ℂ).closure s ↔ IsAlgebraic (IntermediateField.adjoin AlgebraicNumbers3 s) y := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

theorem algIndependent_over_of_indep {B : IntermediateField AlgebraicNumbers3 ℂ} {S X : Set ℂ} (hSB : S ⊆ B)
    (hBS : ∀ b ∈ B, b ∈ (matroid AlgebraicNumbers3 ℂ).closure S) (h : (matroid AlgebraicNumbers3 ℂ).Indep (S ∪ X))
    (hd : Disjoint S X) : AlgebraicIndependent B ((↑) : X → ℂ) := by
  have hsum : AlgebraicIndependent AlgebraicNumbers3 (Sum.elim ((↑) : X → ℂ) ((↑) : S → ℂ)) := by
    have hinj : Function.Injective (Sum.elim (inclusion (subset_union_right : X ⊆ S ∪ X))
        (inclusion (subset_union_left : S ⊆ S ∪ X))) :=
      (Set.inclusion_injective _).sumElim (Set.inclusion_injective _)
        fun a b hab => hd.ne_of_mem b.2 a.2 (congrArg Subtype.val hab).symm
    have := (matroid_indep_iff.mp h).comp _ hinj
    convert this using 1
    ext (_ | _) <;> rfl
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [Subtype.range_coe] at hadj
  have hle : Algebra.adjoin AlgebraicNumbers3 S ≤ B.toSubalgebra := Algebra.adjoin_le hSB
  let : Algebra (Algebra.adjoin AlgebraicNumbers3 S) B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin AlgebraicNumbers3 S) B ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin AlgebraicNumbers3 S) B := ⟨fun b => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin AlgebraicNumbers3 S) B ℂ)
      Subtype.val_injective]
    have hb := hBS b b.2
    rw [matroid_closure_eq] at hb
    exact hb⟩
  exact hadj.extendScalars B

end AlgMatroidExchange

open AlgMatroidExchange in
public theorem exchange_data_holds : ExchangeData := by
  intro _ I J _ _ u t B hut
  have hinj := hut.injective
  have hu : Function.Injective u := hinj.comp Sum.inl_injective
  have ht : Function.Injective t := hinj.comp Sum.inr_injective
  have hUT : (matroid AlgebraicNumbers3 ℂ).Indep (range u ∪ range t) := by
    rw [← Sum.elim_range]
    exact hut.to_subtype_range
  have hd : Disjoint (range u) (range t) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hinj (hj.symm : Sum.elim u t (.inl i) = Sum.elim u t (.inr j)))
  obtain ⟨S, hS⟩ := (matroid AlgebraicNumbers3 ℂ).exists_isBasis (B : Set ℂ) (subset_matroid_ground _)
  have hSB : S ⊆ B := hS.subset
  have hBS : ∀ b ∈ B, b ∈ (matroid AlgebraicNumbers3 ℂ).closure S := fun b hb => hS.subset_closure hb
  refine ⟨fun hBasis J' x hx hxt => ?_, fun hB huAlgebraic => ?_⟩
  · have hSU : S ⊆ (matroid AlgebraicNumbers3 ℂ).closure (range u) := fun s hs =>
      mem_closure_iff_isAlgebraic3.mpr (hBasis s (hSB hs))
    obtain ⟨hUSubset3, hST, hSFinite⟩ :=
      indep_union_of_replace (finite_range u) (finite_range t) hUT hd hS.indep hSU
    have hRangeSub : range x ⊆ (matroid AlgebraicNumbers3 ℂ).closure (range t) := by
      rintro _ ⟨j, rfl⟩
      exact mem_closure_iff_isAlgebraic3.mpr (hxt j)
    obtain ⟨basisSet, hSTSubset, -⟩ := indep_union_of_replace (finite_range t) hSFinite
      (by rwa [union_comm]) hST.symm hx.to_subtype_range hRangeSub
    exact (algebraicIndependent_subtype_range hx.injective).mp
      (algIndependent_over_of_indep hSB hBS (union_comm S _ ▸ basisSet) hSTSubset.symm)
  · have hSCardLe : S.encard ≤ Fintype.card I := by
      by_contra hlt
      have hle : ((Fintype.card (Option I) : ℕ) : ℕ∞) ≤ S.encard := by
        rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.mp hlt)
      obtain ⟨s, hsS, hs⟩ := exists_subset_encard_eq hle
      have hsfin : s.Finite := finite_of_encard_eq_coe hs
      have : Finite s := hsfin.to_subtype
      have hcard : Nat.card (Option I) = Nat.card s := by
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact_mod_cast (hs ▸ hsfin.cast_ncard_eq).symm
      obtain ⟨e⟩ := Finite.card_eq.mp hcard
      exact hB (fun o => ⟨e o, hSB (hsS (e o).2)⟩) (AlgebraicIndependent.of_comp B.val
        ((matroid_indep_iff.mp (hS.indep.subset hsS)).comp e e.injective))
    have hSFinite : S.Finite := finite_of_encard_le_coe hSCardLe
    have hSpanTop7 : range u ∪ range t ⊆ (matroid AlgebraicNumbers3 ℂ).closure (S ∪ range t) := by
      obtain ⟨A, hAFlat, hFlatEq⟩ :=
        matroid_isFlat_iff.mp ((matroid AlgebraicNumbers3 ℂ).isFlat_closure (X := S ∪ range t))
      have hmem : ∀ r ∈ Algebra.adjoin B (range t), r ∈ A := fun r hr => by
        induction hr using Algebra.adjoin_induction with
        | mem y hy =>
          rw [← SetLike.mem_coe, hAFlat]
          exact (matroid AlgebraicNumbers3 ℂ).subset_closure _ (subset_matroid_ground _) (subset_union_right hy)
        | algebraMap b =>
          rw [← SetLike.mem_coe, hAFlat]
          exact (matroid AlgebraicNumbers3 ℂ).closure_mono subset_union_left (hBS b b.2)
        | add y z _ _ hy hz => exact A.add_mem hy hz
        | mul y z _ _ hy hz => exact A.mul_mem hy hz
      rintro _ (⟨i, rfl⟩ | hy)
      · apply hFlatEq
        have hui := IntermediateField.isAlgebraic_adjoin_iff.mp (huAlgebraic i)
        let : Algebra (Algebra.adjoin B (range t)) A :=
          ((algebraMap (Algebra.adjoin B (range t)) ℂ).codRestrict A
            fun r => hmem r r.2).toAlgebra
        have : IsScalarTower (Algebra.adjoin B (range t)) A ℂ := .of_algebraMap_eq fun _ => rfl
        exact IsAlgebraic.extendScalars (R := Algebra.adjoin B (range t)) (S := A)
          (fun a b hab => Subtype.val_injective (congrArg (fun z : A => (z : ℂ)) hab)) hui
      · exact (matroid AlgebraicNumbers3 ℂ).subset_closure _ (subset_matroid_ground _) (subset_union_right hy)
    obtain ⟨hind, hdis⟩ := indep_union_of_closure_card_le hSFinite (finite_range t) hUT hSpanTop7 (by
      rw [encard_union_eq hd, hu.encard_range, ht.encard_range, ENat.card_eq_coe_fintype_card,
        ENat.card_eq_coe_fintype_card]
      exact add_le_add_left hSCardLe _)
    exact (algebraicIndependent_subtype_range ht).mp (algIndependent_over_of_indep hSB hBS hind hdis)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm

/- Reading edition
Shows that graded families built from closed subspace systems are again closed and
independent of graded images, using distributivity of tensor-like row products over
leading-coefficient spaces.
-/

module
public import P.Auxiliary.A.AssociatedGradedOfFiltrationChain
public import P.Auxiliary.C.ClosedSystemsAndDimensionIndependence

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem SubmoduleModel.Sub.mem_rowColumnProduct {M : SubmoduleModel.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr mem_pi2 ?_)
  refine mem_comap2.trans (mem_pi2.trans ?_)
  refine forall_congr' fun i => iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  refine (arithmeticAction_apply _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq => ?_).trans ?_)
  · have hNeSwap : (k, i) ≠ q.swap := fun e => hq (by rw [← Prod.swap_swap q, ← e]; rfl)
    simp [hNeSwap]
  · simp
private theorem vectorTimesRow_le_pow {M : SubmoduleModel.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.vectorTimesRow T ≤ U.pow (ι × κ) := fun _ hx =>
  mem_step_iff_fixed.2 fun p => mem_step_iff_fixed.1 (h ((mem_rowColumnProduct.1 hx).1 p.2)) p.1

namespace SubmoduleModel.Closed2
variable {M : SubmoduleModel.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleModel.Closed2 𝒲)
include c
theorem top_mem2 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem pow_mem_scaled_span {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]
  exact Finset.inf_induction (c.top_mem2 ι) (fun A hA B hB => c.inf A hA B hB) fun i _ => c.comap _ U
      h
end SubmoduleModel.Closed2

namespace FiniteRankModel
variable {M : FiniteRankModel.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily)
include h c c'
theorem sup_inf_pow_distrib {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (eq_of_le_of_dim_le (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := dim_sup_add_dim_inf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.val_inf_pow_eq_mul c c' (c.sup S hS S' hS') hU - m - h.val_inf_pow_eq_mul c c' hS hU -
    h.val_inf_pow_eq_mul c c' hS' hU + h.val_inf_pow_eq_mul c c' (c.inf S hS S' hS') hU + size2 U * dim_sup_add_dim_inf S S'
theorem map_inf_pow (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (eq_of_le_of_dim_le (le_inf (map_mono2 t inf_le_left)
    ((map_mono2 t inf_le_right).trans (map_pow_le t U))) ?_).symm
  have hK : S ⊓ SubmoduleModel.Sub.comap2 t ⊥ ∈ 𝒲 ι := c.inf _ hS _ (c.comap t ⊥ (c.bot κ))
  have e := dim_eq_map_add_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.val_inf_pow_eq_mul c c' (c.map t S hS) hU + e - h.val_inf_pow_eq_mul c c' hS hU +
    h.val_inf_pow_eq_mul c c' hK hU - size2 U * dim_eq_map_add_ker t S
end Indep
theorem dim_comap_eq_dim_block_sum_sub_dim_map (t : Matrix κ ι R) (B : M.Sub κ) : size2 (M := M) (B.comap2 t) =
    size2 (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (size2 (⊤ : M.Sub ι) - size2 (M := M) ((⊤ : M.Sub ι).map t))
             := by
  have e1 := dim_eq_map_add_ker t (B.comap2 t)
  have e2 := dim_eq_map_add_ker t (⊤ : M.Sub ι)
  rw [SubmoduleModel.Sub.map_comap_eq2, inf_eq_right.2 (comap_mono2 t bot_le)] at e1
  rw [top_inf_eq] at e2
  linarith

namespace DescendingFlag
variable (C : M.DescendingFlag)

def gradedFamilies (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.inducedMap.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.gradedFamily S}
def gradedImages (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.inducedMap.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.gradedMap ι S}

variable {C}
theorem leadingCoefficientSpace_mem (c : SubmoduleModel.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.leadingCoefficientSpace j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.pow_mem_scaled_span (hC _))) _ (c.pow_mem_scaled_span (hC _))

theorem closed_gradedFamilies (c : SubmoduleModel.Closed2 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : SubmoduleModel.Closed2 (C.gradedFamilies 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.graded_family_eq_bot fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (leadingCoefficientSpace_mem c hC j (hS j)) _ (leadingCoefficientSpace_mem c hC j (hS' j)), C.graded_family_inf S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (leadingCoefficientSpace_mem c hC j (hS j)) _ (leadingCoefficientSpace_mem c hC j (hS' j)), C.graded_family_sup S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.pow_mem_scaled_span (hC _))), C.map_graded_family t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (leadingCoefficientSpace_mem c hC j (hS j)), C.comap_graded_family t S⟩
private theorem leadingCoefficientSpace_of_le_up {j : Fin C.n} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.leadingCoefficientSpace j Z = Z ⊔ C.low ι j := by
  rw [leadingCoefficientSpace, inf_eq_left.2 h]
theorem product_leading_spaces_eq_sup_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.leadingCoefficientSpace j S).vectorTimesRow (C.leadingCoefficientSpace j T) = (C.leadingCoefficientSpace j S).vectorTimesRow T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨hcol, hRowEq2⟩ := mem_rowColumnProduct.1 hx
    choose a ha b hb e using fun i => Submodule.mem_sup.1 (hRowEq2 i)
    refine Submodule.mem_sup.2 ⟨fun p => a p.1 p.2,
      mem_rowColumnProduct.2 ⟨fun k => ?_, fun i => (Submodule.mem_inf.1 (ha i)).1⟩, fun p => b p.1 p.2,
      mem_step_iff_fixed.2 fun p => mem_step_iff_fixed.1 (hb p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have hk : (fun i => a i k) = (fun i => x (i, k)) - fun i => b i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    exact hk ▸ sub_mem (hcol k) (C.low_le_interval_projection j S (mem_step_iff_fixed.2 fun i => mem_step_iff_fixed.1 (hb i) k))
  · obtain ⟨hcol, hRowEq2⟩ := mem_rowColumnProduct.1 hx
    have hxUp : x ∈ (C.up (ι × κ) j).1 := vectorTimesRow_le_pow (C.interval_projection_le_up j S) hx
    exact mem_rowColumnProduct.2 ⟨hcol, fun i => (le_sup_left : T ⊓ C.up κ j ≤ C.leadingCoefficientSpace j T)
      (Submodule.mem_inf.2 ⟨hRowEq2 i, mem_step_iff_fixed.2 fun k => mem_step_iff_fixed.1 hxUp (i, k)⟩)⟩
  · exact mem_rowColumnProduct.2 ⟨fun k => C.low_le_interval_projection j S (mem_step_iff_fixed.2 fun i => mem_step_iff_fixed.1 hx (i, k)),
      fun i => C.low_le_interval_projection j T (mem_step_iff_fixed.2 fun k => mem_step_iff_fixed.1 hx (i, k))⟩
theorem product_leading_inf_low (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.leadingCoefficientSpace j S).vectorTimesRow T ⊓ C.low (ι × κ) j = (C.low ι j).vectorTimesRow T := by
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (vectorTimesRow_le_pow le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact mem_rowColumnProduct.2 ⟨fun k => mem_step_iff_fixed.2 fun i => mem_step_iff_fixed.1 hl (i, k), (mem_rowColumnProduct.1 hx).2⟩
  · obtain ⟨hcol, hRowEq2⟩ := mem_rowColumnProduct.1 hx
    exact mem_rowColumnProduct.2 ⟨fun k => C.low_le_interval_projection j S (hcol k), hRowEq2⟩
theorem gradedFamily_product_gradedMap (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.gradedFamily S).vectorTimesRow (C.gradedMap κ T) = C.gradedFamily fun j => (C.leadingCoefficientSpace j (S j)).vectorTimesRow T := by
  have key : ∀ j, C.leadingCoefficientSpace j ((C.leadingCoefficientSpace j (S j)).vectorTimesRow T) = (C.leadingCoefficientSpace j (S j)).vectorTimesRow (C.leadingCoefficientSpace j T) := fun j
      => by
    rw [leadingCoefficientSpace_of_le_up (vectorTimesRow_le_pow (C.interval_projection_le_up j _)), product_leading_spaces_eq_sup_low]
  refine C.ext_of_quotient_mem_iff fun x => ?_
  rw [quotient_mem_graded_family_iff, mem_rowColumnProduct, graded_eq_constant_family]
  simp only [key, mem_rowColumnProduct]
  refine ⟨fun ⟨hc, hr⟩ j => ⟨fun k => (C.quotient_mem_graded_family_iff (x := fun i => x (i, k))).1 (hc k) j,
      fun i => (C.quotient_mem_graded_family_iff (S := fun _ => T) (x := fun k => x (i, k))).1 (hr i) j⟩, fun hx => ?_⟩
  exact ⟨fun k => (C.quotient_mem_graded_family_iff (x := fun i => x (i, k))).2 fun j => (hx j).1 k,
    fun i => (C.quotient_mem_graded_family_iff (S := fun _ => T) (x := fun k => x (i, k))).2 fun j => (hx j).2 i⟩
variable (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indep_gradedFamilies_gradedImages : C.inducedMap.Indep (C.gradedFamilies 𝒲) (C.gradedImages otherFamily) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [gradedFamily_product_gradedMap, measure_graded_family, measure_graded_family, C.measure_graded, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := dim_sup_add_dim_inf ((C.leadingCoefficientSpace j (S j)).vectorTimesRow T) (C.low (ι × κ) j)
  rw [product_leading_inf_low, h _ (leadingCoefficientSpace_mem c hC j (hS j)) _ hT, h _ (c.pow_mem_scaled_span (hC _)) _ hT] at m
  rw [leadingCoefficientSpace_of_le_up (vectorTimesRow_le_pow (C.interval_projection_le_up j _)), sub_mul]
  linarith
include c'
theorem gradedMap_sup {S S' : M.Sub ι} (hS : S ∈ otherFamily ι) (hS' : S' ∈ otherFamily ι) :
    C.gradedMap ι (S ⊔ S') = C.gradedMap ι S ⊔ C.gradedMap ι S' := by
  rw [graded_eq_constant_family, graded_eq_constant_family, graded_eq_constant_family, graded_family_sup]
  refine C.graded_family_eq_of_projection_eq fun j => ?_
  rw [C.interval_projection_eq_self (le_sup_of_le_left (C.low_le_interval_projection j S)) (sup_le (C.interval_projection_le_up j S)
      (C.interval_projection_le_up j S')),
    leadingCoefficientSpace, leadingCoefficientSpace, leadingCoefficientSpace, Indep.sup_inf_pow_distrib h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem gradedMap_inf {S S' : M.Sub ι} (hS : S ∈ otherFamily ι) (hS' : S' ∈ otherFamily ι) :
    C.gradedMap ι (S ⊓ S') = C.gradedMap ι S ⊓ C.gradedMap ι S' := by
  refine eq_of_le_of_dim_le ((C.gradedMap ι).monotone.map_inf_le S S') ?_
  have m1 := dim_sup_add_dim_inf (C.gradedMap ι S) (C.gradedMap ι S')
  rw [← gradedMap_sup h c c' hC hS hS', C.measure_graded, C.measure_graded, C.measure_graded] at m1
  rw [C.measure_graded]
  linarith [dim_sup_add_dim_inf S S']
theorem gradedMap_map (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ otherFamily ι) :
    C.gradedMap κ (S.map t) = (C.gradedMap ι S).map t := by
  rw [graded_eq_constant_family, graded_eq_constant_family, map_graded_family]
  refine C.graded_family_eq_of_projection_eq fun j => ?_
  rw [leadingCoefficientSpace, leadingCoefficientSpace, ← Indep.map_inf_pow h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem gradedMap_comap (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ otherFamily κ) :
    C.gradedMap ι (S.comap2 t) = (C.gradedMap κ S).comap2 t := by
  refine eq_of_le_of_dim_le (C.graded_map_comap_le t S) ?_
  have e2 : (⊤ : C.inducedMap.Sub ι).map t = C.gradedMap κ ((⊤ : M.Sub ι).map t) := by
    rw [gradedMap_map h c c' hC t (c'.top_mem2 ι), C.graded_top]
  have e1 : (⊤ : C.inducedMap.Sub ι).map t ⊓ C.gradedMap κ S = C.gradedMap κ ((⊤ : M.Sub ι).map t ⊓ S) := by
    rw [e2, gradedMap_inf h c c' hC (c'.map t ⊤ (c'.top_mem2 ι)) hS]
  have a1 := dim_comap_eq_dim_block_sum_sub_dim_map (M := C.inducedMap) t (C.gradedMap κ S)
  rw [e1, C.measure_graded, e2, C.measure_graded, ← C.graded_top, C.measure_graded] at a1
  rw [C.measure_graded]
  linarith [dim_comap_eq_dim_block_sum_sub_dim_map t S]
theorem closed_gradedImages : SubmoduleModel.Closed2 (C.gradedImages otherFamily) where
  bot ι _ := ⟨⊥, c'.bot ι, C.graded_bot.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (gradedMap_inf h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (gradedMap_sup h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (gradedMap_map h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (gradedMap_comap h c c' hC t hS).symm⟩
theorem inf_leading_le_leading_inf (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ otherFamily Unit) :
    C.leadingCoefficientSpace j U ⊓ C.leadingCoefficientSpace j V ≤ C.leadingCoefficientSpace j (U ⊓ V) := by
  have e := Indep.sup_inf_pow_distrib h c c' (c.inf _ hU _ (c.pow_mem_scaled_span (hC j.castSucc))) (c.pow_mem_scaled_span (hC
      j.succ)) hV
  rw [SubmoduleModel.Sub.pow_unit V] at e
  calc C.leadingCoefficientSpace j U ⊓ C.leadingCoefficientSpace j V ≤ C.leadingCoefficientSpace j U ⊓ (V ⊔ C.low Unit j) :=
        inf_le_inf_left _ (sup_le_sup_right inf_le_left _)
    _ = C.leadingCoefficientSpace j U ⊓ V ⊔ C.low Unit j := (inf_sup_assoc_of_le V (C.low_le_interval_projection j U)).symm
    _ = U ⊓ C.up Unit j ⊓ V ⊔ C.low Unit j ⊓ V ⊔ C.low Unit j := congrArg (· ⊔ C.low Unit j) e
    _ ≤ C.leadingCoefficientSpace j (U ⊓ V) := sup_le (sup_le (le_sup_of_le_left (le_of_eq (inf_right_comm _ _ _)))
        (inf_le_left.trans (C.low_le_interval_projection j _))) (C.low_le_interval_projection j _)
end DescendingFlag
end FiniteRankModel
end AuxiliaryTheory

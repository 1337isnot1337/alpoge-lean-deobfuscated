/- Reading edition
Verifies the measured system and dimension theory axioms for positive rescalings,
subquotients of finite relative measure and finite products.
-/

module

public import P.Auxiliary.S.SubmoduleReindexingAndGradedPieces

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.DimensionConstructions
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R]

theorem rel_axioms_scale (M : MeasuredSystem.{u} R) (c : ℝ≥0) : IsMeasuredSystem M.toSubmoduleModel fun A B => c * M.rel A B where
  rel_eq_zero_of_le h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  rel_refl A B := by rw [M.rel_refl]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem iSup_ne_top_of_mul_ne_top {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_const_mul_zero (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem structure_axioms_scale (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 M.toSubmoduleModel (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (iSup_ne_top_of_mul_ne_top hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_const_mul_zero c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (iSup_ne_top_of_mul_ne_top hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_const_mul_zero c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section ReducedFourVertexData
variable {κ : Type} [Fintype κ]

theorem rel_axioms_subquotient (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A) :
    IsMeasuredSystem (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) fun S T => M.rel (quotientEmbed S) (quotientEmbed T) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le (quotientEmbed_le_iff.2 h)
  rel_refl S T := by rw [quotientEmbed_inf, M.rel_refl]
  rel_add h h' := M.rel_add (quotientEmbed_le_iff.2 h) (quotientEmbed_le_iff.2 h')
  rel_map t S T := by
    rw [quotientEmbed_sup, quotientEmbed_map, quotientEmbed_comap, sup_assoc, sup_eq_right.2 (replicate_le_quotientEmbed T), M.rel_map]
    refine M.rel_eq_of_inf_eq ?_
    rw [inf_comm (Sub.comap2 _ _), ← inf_assoc, inf_eq_left.2 (quotientEmbed_le_replicate S)]

theorem structure_axioms_subquotient (M : StrictMeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) (fun S T => M.rel (quotientEmbed S) (quotientEmbed T)) h') where
  strict e := quotientEmbed_le_iff.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => quotientEmbed (S n)) (fun _ _ l => quotientEmbed_le_iff.2 (hS l)) hb
        have low : B.importedIteratedJumpAckermannBound _ ≤ X := (replicate_le_quotientEmbed (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.importedIteratedJumpAckermannBound _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_anti_right X (quotientEmbed_le_replicate (S n))
        refine ⟨quotientOf hBA X, ?_⟩
        change (∀ n, M.rel _ (quotientEmbed _) = 0) ∧ Tendsto (fun n => M.rel (quotientEmbed _) _) _ _
        rw [quotientEmbed_quotientOf_of_between low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => quotientEmbed (S n)) (fun _ _ l => quotientEmbed_le_iff.2 (hS l)) hb
        have high : X ≤ A.importedIteratedJumpAckermannBound _ := (M.strict (h₀ 0)).trans (quotientEmbed_le_replicate (S 0))
        have low : B.importedIteratedJumpAckermannBound _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.rel_mono_left (replicate_le_quotientEmbed (S n)) X
        refine ⟨quotientOf hBA X, ?_⟩
        change (∀ n, M.rel (quotientEmbed _) _ = 0) ∧ Tendsto (fun n => M.rel _ (quotientEmbed _)) _ _
        rw [quotientEmbed_quotientOf_of_between low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (quotientEmbed _) (quotientEmbed _) ≠ ∞
    rw [quotientEmbed_top, quotientEmbed_bot, M.rel_replicate]
    simpa using h
end ReducedFourVertexData

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → SubmoduleModel.{u} R}
def piSubOrderIso (N : J → SubmoduleModel.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (SubmoduleModel.stack N).Sub ι where
  toFun := piSub
  invFun := piComponent
  left_inv := piComponent_piSub
  right_inv := piSub_piComponent
  map_rel_iff' := piSub_le_iff
theorem piComponent_mono {A B : (SubmoduleModel.stack N).Sub ι} (h : A ≤ B) (j : J) : piComponent A j ≤ piComponent B j :=
  (piSubOrderIso N ι).symm.monotone h j
theorem piComponent_inf (A B : (SubmoduleModel.stack N).Sub ι) (j : J) : piComponent (A ⊓ B) j = piComponent A j ⊓ piComponent B j :=
  congrFun ((piSubOrderIso N ι).symm.map_inf A B) j
theorem piComponent_sup (A B : (SubmoduleModel.stack N).Sub ι) (j : J) : piComponent (A ⊔ B) j = piComponent A j ⊔ piComponent B j :=
  congrFun ((piSubOrderIso N ι).symm.map_sup A B) j
theorem piComponent_map (t : Matrix κ ι R) (A : (SubmoduleModel.stack N).Sub ι) (j : J) : piComponent (A.map t) j = (piComponent A j).map t := by
  conv_lhs => rw [← piSub_piComponent A, ← piSub_map, piComponent_piSub]
theorem piComponent_comap (t : Matrix κ ι R) (A : (SubmoduleModel.stack N).Sub κ) (j : J) :
    piComponent (A.comap2 t) j = (piComponent A j).comap2 t := by
  conv_lhs => rw [← piSub_piComponent A, ← piSub_comap, piComponent_piSub]
end Comp

variable [Fintype J]
theorem rel_axioms_product (M : J → FiniteRankModel.{u} R) : IsMeasuredSystem (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    fun A B => ∑ j, (M j).rel (piComponent A j) (piComponent B j) where
  rel_eq_zero_of_le h := Finset.sum_eq_zero fun j _ => (M j).rel_eq_zero_of_le (piComponent_mono h j)
  rel_refl A B := by simp only [piComponent_inf, MeasuredSystem.rel_refl]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (piComponent_mono h j) (piComponent_mono h' j)
  rel_map t A B := by simp only [piComponent_sup, piComponent_map, piComponent_comap, MeasuredSystem.rel_map]

private theorem iSup_ne_top_of_sum_ne_top {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_finsetSum_zero {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem structure_axioms_product (M : J → FiniteRankModel.{u} R) (h) : IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    (fun A B => ∑ j, (M j).rel (piComponent A j) (piComponent B j)) h) where
  strict {_ _ A B} e := (piSubOrderIso _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => piComponent (A n) j)
          (fun _ _ l => piComponent_mono (hA l) j) (iSup_ne_top_of_sum_ne_top hb j)
        refine ⟨piSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piComponent_piSub, h₀]
        · exact tendsto_finsetSum_zero fun j => by simpa only [piComponent_piSub] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => piComponent (A n) j)
          (fun _ _ l => piComponent_mono (hA l) j) (iSup_ne_top_of_sum_ne_top hb j)
        refine ⟨piSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piComponent_piSub, h₀]
        · exact tendsto_finsetSum_zero fun j => by simpa only [piComponent_piSub] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => FiniteRankModel.rel_ne_top _ _

end Pi

end AuxiliaryTheory.DimensionConstructions

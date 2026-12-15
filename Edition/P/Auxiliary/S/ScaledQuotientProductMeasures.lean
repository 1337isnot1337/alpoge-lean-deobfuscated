/- Reading edition
Shows scaling a relative measure by a positive constant, restricting to a quotient between
two subobjects, and summing over a finite product each yield measured systems that stay
strict, complete and finite.
-/

module

public import P.Auxiliary.K.KroneckerReindexAndBlockLemmas

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.SubobjectBounds
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R]

theorem rel_axioms_scale (M : MeasuredSystem.{u} R) (c : ℝ≥0) :
    IsMeasuredSystem M.toSubmoduleModel fun A B => c * M.rel A B where
  rel_eq_zero_of_le h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  rel_refl A B := by rw [M.rel_refl]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem iSup_ne_top_of_mul_ne_top {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' => h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

theorem isStrictCompleteFinite_smul (M : FiniteRankModel.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 M.toSubmoduleModel (fun A B => c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (iSup_ne_top_of_mul_ne_top hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (iSup_ne_top_of_mul_ne_top hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section SubmoduleSequence
variable {κ : Type} [Fintype κ]

theorem rel_axioms_subquotient (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A) :
    IsMeasuredSystem (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) fun S T => M.rel (quotientEmbed S) (quotientEmbed T) where
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le (quotientEmbed_le_iff.mpr h)
  rel_refl S T := by rw [quotientEmbed_inf, M.rel_refl]
  rel_add h₁ h₂ := M.rel_add (quotientEmbed_le_iff.mpr h₁) (quotientEmbed_le_iff.mpr h₂)
  rel_map t S T := by
    rw [quotientEmbed_sup, quotientEmbed_map, sup_assoc, sup_eq_right.mpr (lower_le_quotient_embed T), M.rel_map,
      quotientEmbed_comap, ← M.rel_refl _ (_ ⊓ A.rowProductSubmodule _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (quotient_embed_le_upper S), M.rel_refl]

theorem is_strict_complete_finite_subquotient (M : StrictMeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.exists_lattice_matrix_factorization A B hBA) (fun S T => M.rel (quotientEmbed S) (quotientEmbed T)) h') where
  strict hST := quotientEmbed_le_iff.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs => ?_, fun {ι} _ S hS hs => ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n => quotientEmbed (S n)) (fun m n hmn => quotientEmbed_le_iff.mpr (hS hmn)) hs
      have hle n : quotientEmbed (S n) ≤ X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (quotient_embed_le_upper _))
      have hX : X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι ≤ X :=
        sup_le inf_le_left ((lower_le_quotient_embed (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨quotientOf hBA X, fun n => ?_, ?_⟩ <;> simp only [quotientEmbed_quotientOf]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n => quotientEmbed (S n)) (fun m n hmn => quotientEmbed_le_iff.mpr (hS hmn)) hs
      have hle n : X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι ≤ quotientEmbed (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (lower_le_quotient_embed _)
      have hX : X ≤ X ⊓ A.rowProductSubmodule ι ⊔ B.rowProductSubmodule ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (quotient_embed_le_upper _)))
      refine ⟨quotientOf hBA X, fun n => ?_, ?_⟩ <;> simp only [quotientEmbed_quotientOf]
      · exact M.rel_eq_zero_of_le (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.toSubmoduleModel.Sub κ) : reindex2 (Equiv.punitProd κ).symm C = C.rowProductSubmodule Unit := by
      ext x
      rw [mem_reindex2, Sub.mem_product_iff]
      exact ⟨fun hx _ => hx, fun hx => hx ()⟩
    simpa only [quotientEmbed_top, quotientEmbed_bot, ← e, rel_reindex]
end SubmoduleSequence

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

theorem piComponent_inf (A B : (SubmoduleModel.stack N).Sub ι) (j : J) :
    piComponent (A ⊓ B) j = piComponent A j ⊓ piComponent B j :=
  congrFun ((piSubOrderIso N ι).symm.map_inf A B) j

theorem piComponent_sup (A B : (SubmoduleModel.stack N).Sub ι) (j : J) :
    piComponent (A ⊔ B) j = piComponent A j ⊔ piComponent B j :=
  congrFun ((piSubOrderIso N ι).symm.map_sup A B) j

theorem piComponent_map (t : Matrix κ ι R) (A : (SubmoduleModel.stack N).Sub ι) (j : J) :
    piComponent (A.map t) j = (piComponent A j).map t := by
  rw [← piSub_piComponent A, ← piSub_map, piComponent_piSub, piComponent_piSub]

theorem piComponent_comap (t : Matrix κ ι R) (A : (SubmoduleModel.stack N).Sub κ) (j : J) :
    piComponent (A.comap2 t) j = (piComponent A j).comap2 t := by
  rw [← piSub_piComponent A, ← piSub_comap, piComponent_piSub, piComponent_piSub]
end Comp

variable [Fintype J]
theorem isMeasuredSystem_pi (M : J → FiniteRankModel.{u} R) : IsMeasuredSystem (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    fun A B => ∑ j, (M j).rel (piComponent A j) (piComponent B j) where
  rel_eq_zero_of_le h := Finset.sum_eq_zero fun j _ => (M j).rel_eq_zero_of_le (piComponent_mono h j)
  rel_refl A B := Finset.sum_congr rfl fun j _ => by rw [piComponent_inf, (M j).rel_refl]
  rel_add h₁ h₂ := (Finset.sum_congr rfl fun j _ =>
    (M j).rel_add (piComponent_mono h₁ j) (piComponent_mono h₂ j)).trans Finset.sum_add_distrib
  rel_map t A B := Finset.sum_congr rfl fun j _ => by
    rw [piComponent_sup, piComponent_map, piComponent_comap, (M j).rel_map]

private theorem iSup_ne_top_of_sum_ne_top {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) :
    (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h <| iSup_mono fun _ =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

theorem isStrictCompleteFinite_pi (M : J → FiniteRankModel.{u} R) (h) : IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    (fun A B => ∑ j, (M j).rel (piComponent A j) (piComponent B j)) h) where
  strict hAB := (piSubOrderIso _ _).symm.le_iff_le.mp fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.mp hAB j (Finset.mem_univ j))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · choose X h₁ h₂ using fun j => (M j).complete.up (fun n => piComponent (A n) j)
        (fun m n hmn => piComponent_mono (hA hmn) j) (iSup_ne_top_of_sum_ne_top hs j)
      refine ⟨piSub X, fun n => ?_, ?_⟩ <;> simp only [piComponent_piSub]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
    · choose X h₁ h₂ using fun j => (M j).complete.down (fun n => piComponent (A n) j)
        (fun m n hmn => piComponent_mono (hA hmn) j) (iSup_ne_top_of_sum_ne_top hs j)
      refine ⟨piSub X, fun n => ?_, ?_⟩ <;> simp only [piComponent_piSub]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
  fin := by
    simp only [← piSub_top, ← piSub_bot, piComponent_piSub]
    exact ENNReal.sum_ne_top.mpr fun j _ => (M j).fin

end Pi

end AuxiliaryTheory.SubobjectBounds

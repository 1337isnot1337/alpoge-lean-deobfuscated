/- Reading edition
Uses finite set induction to combine coordinate eigen estimates into an ordered product
estimate for indicator filtrations with error proportional to cardinality.
-/

import P.NumberFields.G.GaussianWittApproximationCriteriaPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields MetricCone

namespace OrderedProductIndicatorEstimate
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

omit [Fintype σ] in
theorem rat_indicator_insert2 {β : σ} {T : Finset σ} (h : β ∉ T) : finsetIndicator (insert β T) = Pi.single β 1 + finsetIndicator T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [finsetIndicator, e, h]
  · simp [finsetIndicator, e]

omit [Fintype σ] in
theorem rat_indicator_empty : finsetIndicator (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [finsetIndicator]

theorem sheared_filtration_zero_weights (d : GaussianFiltrationData ζ κ j E) : shearedFiltration ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (shearFrame 0 E) 0 (pairedLevelWeights n j 0 0) (d.nondegenerate_shearFrame 0)
  have w : pairedLevelWeights n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [pairedLevelWeights]
  simp only [zero_smul, MetricCone.zero_smul2] at h
  change ζ (shearFrame 0 E) (pairedLevelWeights n j 0 0) = 0
  rw [w]
  exact h

theorem sheared_filtration_zero_indicator_insert (d : GaussianFiltrationData ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    shearedFiltration ζ j E 0 (finsetIndicator (insert β T)) 0 = (d.shearedGrading β 0).up ⊞₂ shearedFiltration ζ j E 0 (finsetIndicator T) 0 := by
  have single := d.shearedFiltration_single_left 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.shearedFiltration_add, rat_indicator_insert2 h, add_zero]

theorem is_eigen_zero {K : Type} [Field K] {M : FiniteRankModel.{0} K} (φ : EndomorphismAlgebra M) : EndoShift φ 0 0 0 := fun a => by
  rw [sub_zero, Filtration2.zero_step]
  split_ifs
  · exact le_top
  · exact (SubmoduleModel.Sub.endoMap_bot φ).le

theorem ordered_prod_is_eigen_of_component (d : GaussianFiltrationData ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, WittOperatorExpansion (d.shearedGrading β) D c)
    (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : EndoShift ((u β).U (ξ β)).1 (d.shearedGrading β 0).up y ε) :
    EndoShift (orderedProd fun β => ((u β).U (ξ β)).1) (d.shearedGrading β 0).up y ε := by
  set f : σ → EndomorphismAlgebra W.M := fun β => ((u β).U (ξ β)).1
  have hfCommute : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).commute_of_cross_cancellation (d.sheared_gradings_cancel_of_ne ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : orderedProd f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [orderedProd, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => hfCommute a b))
  have hProdStab : ∀ a, PrimeCoordinates.Stab ((Finset.univ.toList.erase β).map f).prod ((d.shearedGrading β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => PrimeCoordinates.Stab φ _) (fun _ _ h h' => h.mul h') (PrimeCoordinates.Stab.one2 _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stab_of_cellSplit (ξ β') fun z => (d.sheared_gradings_cancel_of_ne ne z 0).1 a
  rw [split]
  simpa using h.mul (EndoShift.of_stab hProdStab)

end OrderedProductIndicatorEstimate

open OrderedProductIndicatorEstimate in
theorem ordered_prod_indicator_is_eigen : OrderedProductIndicatorEstimate := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε hEpsPos3 hEpsSmall2 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [rat_indicator_empty, sheared_filtration_zero_weights d, hEpsPos3, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact is_eigen_zero _
  | insert β T hβ ih =>
    rw [sheared_filtration_zero_indicator_insert d hβ, hEpsSmall2 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((ordered_prod_is_eigen_of_component d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation

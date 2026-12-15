/- Reading edition
Shows constants are never Gauss points while an orthonormal pair one and x yields one,
then builds cofinitely many single-branch admissible models whose valuations are exactly
the Gauss valuations.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace cofinite_single_branch_model

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem cofinite_reduction_finset_forall2 {t : Ω}
    (hA : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    {J : Type} (s : Finset J) (p : J → NormalizedPlace L t → Prop) (hp : ∀ j ∈ s, AlmostEverywhereOnPlaces (p j)) :
    AlmostEverywhereOnPlaces fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ j hj => by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha, h⟩ := hA _ _ (hp j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hp j' (Finset.mem_insert_of_mem hj'))
    refine ⟨a, ha, fun b hb j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact (h b hb).1
    · exact (h b hb).2 j' hj'

theorem x_ne_algebra_map (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro hc
  have h := X.hD
  rw [hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

theorem not_gaussUnit_algebraMap (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (c : Ω) :
    ¬IsGaussValuation2 b w (algebraMap Ω F c) := by
  intro h
  have h' := (h c).2
  rw [sub_self, map_zero] at h'
  exact (zero_lt_one.trans_le (le_max_left 1 (b c))).ne' h'.symm

theorem linear_independent_one_x (X : Frame Ω F) : LinearIndependent Ω ![(1 : F), X.x] := by
  rw [LinearIndependent.pair_iff]
  intro s u hUProp
  by_cases hu : u = 0
  · subst hu
    simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one] at hUProp
    exact ⟨(map_eq_zero_iff _ (algebraMap Ω F).injective).1 hUProp, rfl⟩
  · exfalso
    apply x_ne_algebra_map X (-(s / u))
    have hu' : algebraMap Ω F u ≠ 0 := (map_ne_zero _).2 hu
    simp only [Algebra.smul_def, mul_one] at hUProp
    rw [map_neg, map_div₀]
    field_simp
    linear_combination hUProp

theorem sup_fin_two (f : Fin 2 → ℝ≥0) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [Fin.univ_succ]
  simp

theorem gaussUnit_of_orthonormal_pair (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (h : IsOrthonormal2 b w ![(1 : F), x]) : IsGaussValuation2 b w x := by
  intro c
  have h1 := h ![c, 0]
  have h2 := h ![-c, 1]
  rw [sup_fin_two] at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one, map_zero, zero_mul, add_zero, map_neg, map_one, one_mul, Valuation.map_neg] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [sub_eq_neg_add, h2, sup_comm]

end cofinite_single_branch_model

theorem cofinite_single_branch_model : SingleBranchModelReduction := by
  intro k hFieldAux hPlaceAux L Ω F _ _ _ _ _ _ t h X Φ
  classical
  have hA := (k.hMoment3 h).both
  set B : Finset Ω := insert 0 (insert 1 (X.K.support.image fun y => y.val X.x)) with hBDef
  have hZeroOneMem : ((0 : Ω), (1 : Ω)) ∈ B.offDiag := by
    simp [B, Finset.mem_offDiag]
  have hBNe : B.offDiag.Nonempty := ⟨_, hZeroOneMem⟩
  have hValMemB : ∀ y : Place5 Ω F, y.OrderAtLeast3 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff]
    exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have hBSpec := k.unitData2 L Ω F t h X.x B
  have hon : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ u ∈ Φ, ∀ w, IsGaussValuation2 b.1 w u → IsGaussValuation2 b.1 w X.x := by
    refine cofinite_single_branch_model.cofinite_reduction_finset_forall2 hA Φ (fun u b => ∀ w, IsGaussValuation2 b.1 w u → IsGaussValuation2 b.1 w X.x)
      fun u _ => ?_
    by_cases hu : ∃ c, u = algebraMap Ω F c
    · obtain ⟨c, rfl⟩ := hu
      exact ⟨1, one_ne_zero, fun b _ w hw => absurd hw (cofinite_single_branch_model.not_gaussUnit_algebraMap _ _ c)⟩
    · obtain ⟨a, ha, hh⟩ := hFieldAux L Ω F t h u 2 ![1, X.x] (fun c hc => hu ⟨c, hc⟩) (cofinite_single_branch_model.linear_independent_one_x X)
      exact ⟨a, ha, fun b hb w hw => cofinite_single_branch_model.gaussUnit_of_orthonormal_pair _ _ _ (hh b hb w hw)⟩
  obtain ⟨a, ha, hh⟩ := hA _ _ hBSpec hon
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨hfl, hgu⟩ := hh b hb
  obtain ⟨S, M, hM, hMV, hMSpec⟩ := k.tree L Ω F b.1 (k.valuation_property_of_scaled_point h b) X B hBNe hValMemB
  have hGaussIff : ∀ w, IsGaussValuation2 b.1 w X.x ↔ ∃ i, M.v i = w := fun w => by
    rw [hMV w]
    constructor
    · intro hw
      exact ⟨_, hZeroOneMem, (hfl _ hZeroOneMem w).2 hw⟩
    · rintro ⟨π, hπ, hw⟩
      exact (hfl π hπ w).1 hw
  have hno : ∀ β : S.ComponentPlace, S.other4 β = β := by
    intro β
    by_contra hNonzero
    have hβ : β ∈ S.nodeSupport2 := by simp [NodalConfiguration.nodeSupport2, hNonzero]
    obtain ⟨c, hc⟩ := hMSpec β hβ
    have g1 := ((hGaussIff _).2 ⟨β.1, rfl⟩ c).2
    have g2 := ((hGaussIff _).2 ⟨(S.other4 β).1, rfl⟩ c).2
    exact hc (g1.trans g2.symm)
  have hconn : S.IsConnected2 := k.connect L Ω F b.1 (k.valuation_property_of_scaled_point h b) X S M hM
  have hsub : Subsingleton S.ι := ⟨fun i j => by
    have hi := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hno β]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := by rw [hi]; trivial
    exact (Set.mem_singleton_iff.1 hj).symm⟩
  refine ⟨S, M, hM, fun u hu β => ?_, hsub, hGaussIff⟩
  exact hPlaceAux L Ω F t h X b S M hM.pre u (fun w hw => (hGaussIff w).1 (hgu u hu w hw)) β

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

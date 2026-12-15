/- Reading edition
Derives an equivariant renaming statement from an exchange hypothesis using locality,
independence, and compatibility with the action fixing the given point.
-/

import P.NumberFields.I.IndependentPairExchangeAndRenamingPart2
import P.NumberFields.R.RelabelingAndModularDistance

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace EquivariantRenamingTransfer
open AuxiliaryTheory.PrimeCoordinates (pair2 restrictTo)
open AuxiliaryTheory.PrimeCoordinates.Locality (fst_factors_through_pair snd_factors_through_pair factors_through_self)

theorem equivariant_renaming_of_exchange : boxInvarianceStep := by
  intro exchange K _ W Γ E I₀ x δ ind fix patchState
  classical
  have loc := ind.1
  have target_matches : ∀ a b : finiteRenamingGroup, CancelsOnSteps I₀ a → CancelsOnSteps I₀ b → rename2 a E = rename2 b E → a • x = b • x := fun a b hCancelsA hCancelB e => by
    have := fix (b⁻¹ * a) (hCancelB.inv2.mul hCancelsA) ((congrArg (rename2 b⁻¹) e).trans (rename_inv_rename b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have pairwise_first_rows_independent : ∀ a b : finiteRenamingGroup, CancelsOnSteps I₀ a → CancelsOnSteps I₀ b → Indep (rename2 a E) (pair2 (rename2 b E) (restrictTo I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b hCancelsA hCancelB h => by
    have h' : Indep (rename2 (b⁻¹ * a) E) (pair2 (rename2 b⁻¹ (rename2 b E)) (rename2 b⁻¹ (restrictTo I₀))) := h.rename2 b⁻¹
    rw [rename_inv_rename, hCancelB.inv2] at h'
    have := patchState (b⁻¹ * a) (hCancelB.inv2.mul hCancelsA) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h kTwo => ?_, fun g g' dot_killing_invariant hSameOrbit h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := PrimeCoordinates.Locality.exists_common_dependence loc (loc.rename2 h)
    obtain ⟨g, I', hDisjoint7, swapSupport⟩ := PrimeCoordinates.exists_involutive_swap_disjoint (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at hDisjoint7
    have sub : (I : Set CoordSlot) ⊆ (I₀ ∪ I \ I₀ : Finset CoordSlot) :=
      Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨dot_killing_invariant, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hDisjoint7.2.symm⟩) hDisjoint7.1
      (hE.mono sub) swapSupport ind
    have copy : ∀ E' : SampleDomain → Γ, DependsOn E' (I : Set CoordSlot) → Indep (rename2 g E) (pair2 E' (restrictTo I₀)) := fun E' d =>
      free.mono (factors_through_self _) fun _ _ e => Prod.ext (pair_index_mutual_dependence (d.mono sub) _ _ e) (pair_index_mutual_dependence
        ((PrimeCoordinates.Locality.restrict_dependsOn I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (patchState g dot_killing_invariant (copy E hE)) (pairwise_first_rows_independent g h dot_killing_invariant kTwo (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (pair2 (rename2 (g' * g) E) (rename2 g' E)) (pair2 (pair2 (rename2 g E) E) (restrictTo I₀)) := h
    have hDistAux4 : dist x (g' • x) ≤ δ := patchState g' hSameOrbit (h'.mono (snd_factors_through_pair _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have hDistMul : dist (g • x) ((g' * g) • x) ≤ δ := pairwise_first_rows_independent _ g (hSameOrbit.mul dot_killing_invariant) dot_killing_invariant (h'.mono (fst_factors_through_pair _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (rename2 g E) E := h₂₁.mono (factors_through_self _) (fst_factors_through_pair _ _)
    have four := (h'.box_assoc2 (h₂₁.box_assoc2 ind).1).1
    have pow_four_mul : Indep (pair2 (pair2 (rename2 (g' * g) E) E) (pair2 (rename2 g E) (rename2 g' E))) (restrictTo I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (factors_through_self _)
    obtain ⟨γ, hγ⟩ := PrimeCoordinates.conj' (four.1.pair2 four.2.1) (pow_four_mul.1.pair2 pow_four_mul.2.1)
      (PrimeCoordinates.Locality.same_law_pair_of_indep four pow_four_mul (approx_joint_laws_swap_of_indep (h'.mono (factors_through_self _) (fst_factors_through_pair _ _)) (two.rename2 g')
        two (PrimeCoordinates.Locality.same_law_of_action loc g')) fun _ => rfl)
    have hCancel6 : CancelsOnSteps I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (target_matches _ _ (hCancel6.mul (hSameOrbit.mul dot_killing_invariant)) (hSameOrbit.mul dot_killing_invariant) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (hCancel6.mul hSameOrbit) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (target_matches _ _ (hCancel6.mul dot_killing_invariant) dot_killing_invariant (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := target_matches _ _ hCancel6 hSameOrbit (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
    have box : ∀ (a : finiteRenamingGroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.actOn_add
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_box_eq_of_compatible _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_box_eq_of_compatible _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistAux4
    have q := normalize_to_quadric (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end ArithmeticCore.NumberFields.SlopeEstimates

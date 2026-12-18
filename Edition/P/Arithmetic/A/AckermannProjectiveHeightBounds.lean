/- Reading edition
Combines iterated growth estimates and section criteria to derive explicit Ackermann
bounds for specialization heights, bounded specialization domains, and projected
coordinate tuples.
-/

import P.Arithmetic.P.ProjectedHeightBoundFromDescent
import P.Arithmetic.A.AckermannGrowthAssembly
import P.Arithmetic.H.HeightTransferGrowthAssembly
import P.Arithmetic.P.PoleBoundedSpaceDimension
import P.Arithmetic.F.FunctionFieldDegreeBound
import P.Arithmetic.S.SpecialLinearFromSectionGrowth
import P.Arithmetic.U.UniformPoleDenominator
import P.Arithmetic.F.FewSectionsFromPoleBounds

namespace ArithmeticCore.ProjectiveHeights2

open V.Vojta HeightTransfer2 MilnorWood2 Brody2 EffectiveSectionBounds

theorem few_sections_above_five_jumps {G : ℕ → ℕ} (h : Good G) : HoldsAbove (jump2^[5] G) FewSectionsBound := by
  have t := CombinedExplicitBoundsForm.assemble_quantitative_inputs (h.jump_iterate_step_bounded 3) fun _ h' => size_holds_of_iterated_lift _ _ ⟨h, h'⟩
  have hIterFive : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[5] G = f (f (f^[3] G)) := fun _ => rfl
  rw [hIterFive]
  generalize jump2 (jump2^[3] G) = H at t
  have h₀ := t.good
  have e := CombinedExplicitBoundsForm.log_jacobian_and_span_steps
  have p := Cone.cone_height_reduction_steps
  have hDivisors := p.divisors p.present (e.divisorData t.firstInput3 t.extension6 t.derivativeInput)
    (e.dualExtension t.extension6 t.dual t.ext)
  have ul := h₀.holds_above_succ_of_lift 0 fun _ h => e.conductor2 t.conductor _ _ h (t.additionLawsExistIff.at h₀ 0) (t.generator.at h₀ 0)
  have hPole := h₀.holds_above_succ_of_lift 0 fun _ h => e.poleLift t.pole _ _ h (t.additionLawsExistIff.at h₀ 0) (t.generator.at h₀ 0)
  have hCut := h₀.holds_above_succ_of_lift 0 fun _ h => e.cut _ _ h (t.additionLawsExistIff.at h₀ 0)
  have cl := h₀.holds_above_succ_of_lift 0 fun _ h => p.clear _ _ h
  have hLiftStage := h₀.holds_above_succ_of_lift 1 fun _ h => p.bounds2 p.present _ _ h (ul.at h₀ 1) (hPole.at h₀ 1)
    (e.pole2 t.pole _ (t.reduceSubspacePreservingImage.at h₀ 1)) (hCut.at h₀ 1)
  have ce := h₀.holds_above_succ_of_lift 2 fun _ h => PoleDenominator t.pole hDivisors _ _ h (t.additionLawsExistIff.at h₀ 2) (hLiftStage.at h₀ 2) (cl.at h₀ 2)
  exact (h₀.holds_above_succ_of_lift 3 fun _ h => FewSectionsProof (PoleSpaceBound t.pole) finrank_adjoin_coords_le_pow _ _ h (ce.at h₀ 3)).next h₀

theorem ack_five_iterates_mono_level {m k : ℕ} (h : m ≤ k) (b : ℕ) : (ack m)^[5] b ≤ (ack k)^[5] b :=
  (ack_mono_right _).iterate_le_of_le (fun x => ack_mono_left x h) 5 b

theorem iterate_ack_five_le_ack_succ (k b : ℕ) : (ack k)^[5] b ≤ ack (k + 1) (b + 5) := Nat.add_comm 5 b ▸ iterate_ack_le_ack_succ k 5 b

theorem ack_five_iterates_jump_condition {m : ℕ} (hm : 16 ≤ m) : GaloisBasis (jump2 (ack m)^[5]) :=
  jump_bound_of_imported_pair_height (ack_iterate_isGrowthFunction (m := 4) (by norm_num)) (ack_iterate_isGrowthFunction (by omega))
    (fun b => (iterate_amplify_le_ack_iterate (fun _ => le_rfl) 9 b).trans (ack_five_iterates_mono_level (by omega) b))
    (fun b => (effective_bound_le_ack b).trans (ack_five_iterates_mono_level hm b)) explicit_inequalities_proved.1.2.1

theorem section_bound_above_ack_jump (mono : BasicProperties2) {m : ℕ} (hm : 16 ≤ m) : HoldsAbove (jump2 (ack m)^[5])^[99 ^ 1] importedProjectiveLevelWith :=
  have k := ack_five_iterates_jump_condition hm
  have hK : Good (ack m)^[5] := ack_iterate_isGrowthFunction (by omega)
  k.good.holds_above_succ_of_lift 0 fun _ h => logarithmic_sections_of_few_sections mono SpecialLinearFromGrowth height_transfer_from_companion ⟨hK, hK.iterate_le_of_le_ninety_nine (i := 1) (by norm_num)⟩
    (few_sections_above_five_jumps (ack_iterate_isGrowthFunction (m := 4) (by norm_num)) _ fun b =>
      (iterate_amplify_le_ack_iterate (fun _ => le_rfl) 5 b).trans (ack_five_iterates_mono_level (by omega) b)) h (k.periodBounds_simplify _ fun _ => le_rfl)

theorem double_jump_ack_iterates_le {m : ℕ} (hm : 4 ≤ m) (b : ℕ) : jump2 (jump2 (ack m)^[5]) b ≤ ack (m + 3) (b + 5) :=
  (amplify_growth_le_ack_succ_iterate (by omega) (amplify_growth_le_ack_succ_iterate hm fun _ => le_rfl) b).trans (iterate_ack_five_le_ack_succ _ b)

theorem logarithmic_sections_ack_bound (mono : BasicProperties2) {m : ℕ} (hm : 16 ≤ m) : importedProjectiveLevelWith fun g => ack (m + 3) (g + 5) :=
  (section_bound_above_ack_jump mono hm).next (ack_five_iterates_jump_condition hm).good (by norm_num) _ (double_jump_ack_iterates_le (by omega))

theorem projective_height_ack_bounds (mono : BasicProperties2) {j m : ℕ} (hj : j ≤ m) (hm : 16 ≤ m) (levels : OrderedLevels fun n => n * ack j (n + 1)) :
    (SpecializationHeightBound2 fun g => ack (m + 3) (g + 5)) ∧ (finiteFamilyBounds fun g => ack (m + 5) (g + 5)) ∧
      (SearchHeights2.DualBasisAndAlgebraicRelations → generalTypeImpliesSearchCondition → projectedTupleHeightBound fun g => ack (m + 5) (g + 5)) := by
  have k := ack_five_iterates_jump_condition hm
  have k' := ack_five_iterates_jump_condition (hm.trans m.le_succ)
  have hK : Good (ack m)^[5] := ack_iterate_isGrowthFunction (by omega)
  have hK' : Good (ack (m + 1))^[5] := ack_iterate_isGrowthFunction (by omega)
  have up : ∀ b, jump2 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := amplify_growth_le_ack_succ_iterate (by omega) fun _ => le_rfl
  have small : ∀ b, ack j b ≤ jump2 (ack m)^[5] b := fun b => ((ack_mono_left b hj).trans
    (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right m x).le) 4 _)).trans (hK.le_jump b)
  have top : ∀ b, jump2 (jump2 (jump2 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (amplify_growth_le_ack_succ_iterate (by omega) (amplify_growth_le_ack_succ_iterate (by omega) (amplify_growth_le_ack_succ_iterate (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (iterate_ack_five_le_ack_succ _ b)
  have two := double_jump_ack_iterates_le (m := m) (by omega)
  have le := section_bound_above_ack_jump mono hm
  have mid := hK'.iterate_le_of_le_ninety_nine (i := 2) (by norm_num)
  generalize jump2 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have hGOne := hG.holds_above_succ_of_lift 1 fun _ h => specialization_bound_of_projective_level levels (fun n hn => Nat.mul_pos hn (ack_pos _ _))
    (fun n => hG.up (hG.val_prod_le_add (hG.le_growth_iterate 2 n) ((small _).trans (hG.growth_le_step (i := 1)
      ((Nat.le_succ _).trans (hG.add_two_le_growth n))))) (by norm_num)) h (le.at hG 1)
  have lift : Lift (jump2 (jump2 K)) fun g => ack (m + 5) (g + 5) :=
    ⟨k'.good.jump2, fun b => (k'.good.jump2.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b).trans (top b)⟩
  have field := hGOne _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b)
  exact ⟨hGOne.next hG (by norm_num) _ two, bounded_specialisation_domain_of_lift k'.good k'.good.le_jump lift k'.additionLawsExistIff k'.sectionFamily_exists field,
    fun dual all => projected_height_bound_of_descent dual all k'.good k'.good.le_jump lift k'.additionLawsExistIff k'.sectionFamily_exists field⟩

end ArithmeticCore.ProjectiveHeights2
